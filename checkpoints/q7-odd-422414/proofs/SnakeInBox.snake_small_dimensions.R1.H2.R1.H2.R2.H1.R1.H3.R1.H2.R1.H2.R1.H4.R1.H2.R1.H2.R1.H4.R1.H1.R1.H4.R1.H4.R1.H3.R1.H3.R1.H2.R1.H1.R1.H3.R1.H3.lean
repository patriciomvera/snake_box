import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12684992653) (lf 15101141145) (lf 3260741)) (node (lf 25840603750407) (lf 12416622745) (lf 860261) (lf 128653330300956)) (node (lf 1253401) (lf 1646665) (lf 7449960551) (lf 15704342582)) (node (lf 10805813393) (lf 114912858284177) (lf 576527280676601912) (lf 131957099724906))) (node (node (lf 10134610055) (lf 11879686289) (lf 53332555817045) (lf 3252619)) (node (lf 97316510998665) (lf 33539064504349) (lf 66527500754985) (lf 15435874334)) (node (lf 32437673631771) (lf 99740291233316286277107722) (lf 1990771) (lf 13825065027)) (node (lf 1384611) (lf 8855446076609772716176) (lf 2072701) (lf 1384611))) (node (node (lf 1812062219) (lf 133052920774802) (lf 1135030266232406172) (lf 126453501706256)) (node (lf 10403094675) (lf 1515697) (lf 59930564976683) (lf 1335386)) (node (lf 103914386186381) (lf 14027432077) (lf 68727597867061) (lf 136353267253326)) (node (lf 3825541159) (lf 6241820693) (lf 1056887) (lf 3825541159))) (node (node (lf 86321394720907) (lf 31339772796967) (lf 4722803383716721328160) (lf 126454038577176)) (node (lf 1237015) (lf 47834057990151) (lf 132507057873069) (lf 15033172014)) (node (lf 423355959239426062) (lf 114363102478478) (lf 1135041812513849524) (lf 16241279066)) (node (lf 58827831894059) (lf 14430134423) (lf 3187075) (lf 58827831894059)))) (node (node (node (lf 1204363) (lf 61026184060967) (lf 1008923978503880856) (lf 3211591)) (node (lf 113809185431691) (lf 16711622809) (lf 4353927054535982596134) (lf 138548935098396)) (node (lf 84122774184073) (lf 15638012103) (lf 7449927727) (lf 16912449590)) (node (lf 123705863905425) (lf 132506252353741) (lf 16712016057) (lf 133057014022256))) (node (node (lf 13355901063) (lf 16174686377) (lf 68725718605853) (lf 85771570872336)) (node (lf 6493974569610265067656) (lf 68723570860061) (lf 132506789404841) (lf 16643981342)) (node (lf 32437673615371) (lf 129206509461643) (lf 4501537042520552914994) (lf 15704342595)) (node (lf 1482925) (lf 50033618214931) (lf 4722929499900524331068) (lf 1482925))) (node (node (lf 10403029131) (lf 4279914871868140961812) (lf 6510338127) (lf 136349106503696)) (node (lf 12013723795) (lf 581699) (lf 4501501008774590709802) (lf 15704342563)) (node (lf 121508719730829) (lf 8707854109071898132620) (lf 136905641320661) (lf 14362124374)) (node (lf 12416524455) (lf 1810645) (lf 1007727) (lf 12416524455))) (node (node (lf 95118293082253) (lf 30239992635415) (lf 123709890896033) (lf 136349643374616)) (node (lf 47830836387863) (lf 127007486189767) (lf 139104396091597) (lf 16107044910)) (node (lf 18144022470673) (lf 53331750412365) (lf 8121147479) (lf 126458870415456)) (node (lf 94569476931722) (lf 16711868629) (lf 3326211) (lf 94569476931722)))) (node (node (node (lf 1006706695) (lf 495422350444281894) (lf 51133398278171) (lf 3342675)) (node (lf 113259362508934) (lf 32439015923739) (lf 128108608413863) (lf 442398)) (node (lf 10268893321) (lf 1908937) (lf 132507057856689) (lf 737338)) (node (lf 352291) (lf 123709085524113) (lf 8389615707) (lf 138554706460786))) (node (node (lf 92919001325703) (lf 1466419) (lf 139103322218701) (lf 9664053264)) (node (lf 7674638256168252850312) (lf 16980091053) (lf 136905372803241) (lf 442403)) (node (lf 10470252690) (lf 5167996941) (lf 134156727894226) (lf 117661569302606)) (node (lf 56628540153895) (lf 133605092925651) (lf 139104664395965) (lf 56628540153895))) (node (node (lf 11476787339) (lf 16443154611) (lf 6376087583) (lf 10939990040)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 129758144512170) (lf 16644333688)) (node (lf 8117414157133615939724) (lf 4058707078566841499718) (lf 134706483601589) (lf 133055269191766)) (node (lf 15637815465) (lf 14832803989) (lf 576527830432464990) (lf 15637815465))) (node (node (lf 918828891648401546) (lf 531455546046693398) (lf 106993846205060452603936802) (lf 10469359644)) (node (lf 30238650327047) (lf 127008023109831) (lf 1135039063399415980) (lf 475190)) (node (lf 53328528793617) (lf 62127843434513) (lf 7986896951) (lf 136354475212896)) (node (lf 4094042157) (lf 15101255833) (lf 3326245) (lf 4094042157)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 4501428942933745877018) (lf 3342691)) (node (lf 97316511015053) (lf 549472143847866394) (lf 127558852591782) (lf 14362001438)) (node (lf 12416393365) (lf 50033081294923) (lf 132506990739632) (lf 16107044922)) (node (lf 1400995) (lf 8265082710607389065360) (lf 8255332411) (lf 1400995))) (node (node (lf 900812294115631238) (lf 92487031319405306755432466) (lf 139103053652125) (lf 117657408552976)) (node (lf 1812127763) (lf 1135011022027194524) (lf 1080992019110232232) (lf 13825761358)) (node (lf 3394471143134332141588) (lf 15906480331) (lf 133605831098546) (lf 126457662455886)) (node (lf 127004935774343) (lf 133055135768722) (lf 139104597278908) (lf 127004935774343))) (node (node (lf 13624500363) (lf 12685058197) (lf 1843297) (lf 113259898847256)) (node (lf 99516339658901) (lf 14228750536) (lf 68727060930667) (lf 548910)) (node (lf 17044242358287) (lf 114912858300615) (lf 139104664330421) (lf 827482)) (node (lf 8560118009301034123400) (lf 531476438915366934) (lf 8658034801) (lf 8560118009301034123400))) (node (node (lf 43432789811215) (lf 66524279136309) (lf 128658297348258) (lf 117658213859356)) (node (lf 83573018345606) (lf 1035945575865450695) (lf 7584211051) (lf 737334)) (node (lf 53328528744465) (lf 132505178595533) (lf 2039929) (lf 131956831289446)) (node (lf 15906218155) (lf 16711950549) (lf 3309875) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 16711950489) (lf 3293509)) (node (lf 43432789794823) (lf 16711622837) (lf 958565) (lf 131951865233436)) (node (lf 31338296188951) (lf 5436416009) (lf 7449960527) (lf 16107044918)) (node (lf 123705863938193) (lf 132506252353743) (lf 16712114409) (lf 133056611369066))) (node (node (lf 11208351879) (lf 16174686381) (lf 53332555817037) (lf 3187075)) (node (lf 114910844559501) (lf 68723570860085) (lf 66528037642313) (lf 15704342558)) (node (lf 50029859676187) (lf 129206509478091) (lf 64329148555347) (lf 14362001475)) (node (lf 1482915) (lf 1728595) (lf 4722929499901061333084) (lf 1482915))) (node (node (lf 2885804043) (lf 1482805) (lf 1135028616360984732) (lf 128652524994576)) (node (lf 12013707411) (lf 1515681) (lf 4501501009324950700106) (lf 15033172003)) (node (lf 103914654638221) (lf 15906611405) (lf 112434676543674628493180980) (lf 138552290541646)) (node (lf 3825606697) (lf 1745107) (lf 1056879) (lf 3825606697))) (node (node (lf 112709673787531) (lf 31339772796951) (lf 576514084926259232) (lf 128653061865496)) (node (lf 17044108140563) (lf 98531217785703672605851654) (lf 139104127639757) (lf 827438)) (node (lf 423355409148067854) (lf 114363102445710) (lf 1135043461982617780) (lf 16643981402)) (node (lf 90068884478223274941366282) (lf 14430036119) (lf 3195139) (lf 90068884478223274941366282)))) (node (node (node (lf 1335435) (lf 61026049810471) (lf 1117010369560772760) (lf 3244363)) (node (lf 113809185431687) (lf 1116994424494424216) (lf 4353927054535982366758) (lf 286750)) (node (lf 101715094462613) (lf 13490512009) (lf 7449731119) (lf 548922)) (node (lf 15100813465) (lf 123709085556881) (lf 136905574121656) (lf 136355548954736))) (node (node (lf 13356032135) (lf 132503030800529) (lf 68725987057693) (lf 9663922192)) (node (lf 7674566190327676371080) (lf 12685058205) (lf 136904835915977) (lf 16912449566)) (node (lf 50029859659787) (lf 113263389532298) (lf 4501537041969656250418) (lf 16107044931)) (node (lf 98967590600866) (lf 63228026183699) (lf 4612235521360850026556) (lf 98967590600866))) (node (node (lf 11476770955) (lf 12416622771) (lf 6510338079) (lf 138548129792016)) (node (lf 14161207443) (lf 614467) (lf 130307900334283) (lf 15704809578)) (node (lf 6936696433977169445004) (lf 1695823) (lf 136905641320629) (lf 126458199326806)) (node (lf 11342766217) (lf 2007253) (lf 974959) (lf 11342766217))) (node (node (lf 112710479126669) (lf 65424633258023) (lf 123709823778976) (lf 138548666662936)) (node (lf 47832447000599) (lf 113812943986823) (lf 139104396091565) (lf 16241279022)) (node (lf 53328528793629) (lf 53331750412361) (lf 8121147447) (lf 128657893703776)) (node (lf 3288703019) (lf 14430150809) (lf 3350935) (lf 3288703019)))) (node (node (node (lf 1543626759) (lf 495422350444281870) (lf 51133398212635) (lf 3318163)) (node (lf 113259295359110) (lf 67623924949019) (lf 127558852821190) (lf 475166)) (node (lf 12416393367) (lf 1646729) (lf 132507057660081) (lf 15033172026)) (node (lf 417827) (lf 132505178546321) (lf 8389615675) (lf 138555109113976))) (node (node (lf 92919001391241) (lf 32439284441139) (lf 123709890863261) (lf 9664118800)) (node (lf 7674638256168252833928) (lf 16980091037) (lf 132506789159081) (lf 1335350)) (node (lf 10470252682) (lf 6241787981) (lf 134156727894194) (lf 13825163342)) (node (lf 30239724199943) (lf 133604958691475) (lf 139104127525053) (lf 30239724199943))) (node (node (lf 13624270987) (lf 12685090997) (lf 6376054863) (lf 10200924184)) (node (lf 1220629) (lf 1679561) (lf 129758144315562) (lf 16912769148)) (node (lf 8117414155484147122316) (lf 4058707078566841499662) (lf 139104933028053) (lf 136353804124246)) (node (lf 12416524425) (lf 1761367) (lf 8658067577) (lf 12416524425))) (node (node (lf 918828892453707914) (lf 531455546046595094) (lf 106994141352965631956762658) (lf 10469425180)) (node (lf 47832447049751) (lf 118211393151111) (lf 1080994218401956012) (lf 548918)) (node (lf 18143888220177) (lf 62128917192777) (lf 7986798679) (lf 138553498501216)) (node (lf 11879686315) (lf 16711868617) (lf 3309863) (lf 11879686315)))) (node (node (node (lf 4764917767) (lf 62125695688749) (lf 4501428942933745811482) (lf 3285391)) (node (lf 97316511015049) (lf 549472143847800858) (lf 127008761233574) (lf 737310)) (node (lf 12416393353) (lf 58829979639883) (lf 132506990543024) (lf 16241279034)) (node (lf 1466531) (lf 8855378520966094717072) (lf 8255266907) (lf 1466531))) (node (node (lf 900812294652502150) (lf 133602810945683) (lf 1135030266232471756) (lf 9664413712)) (node (lf 3422740499) (lf 1548473) (lf 1117020816129196200) (lf 14362001443)) (node (lf 3394471143134332141580) (lf 13758980237) (lf 2007157) (lf 128656685744206)) (node (lf 92370185240710) (lf 1744981) (lf 139104060407996) (lf 92370185240710))) (node (node (lf 7453250302387237781643) (lf 16443220149) (lf 576514084926357584) (lf 117657945423896)) (node (lf 117108525703317) (lf 1630279) (lf 62129722712109) (lf 13825065006)) (node (lf 144132232251097102) (lf 113813078204559) (lf 1135043461982863572) (lf 15435874394)) (node (lf 1400875) (lf 531476438915268630) (lf 8658034785) (lf 1400875))) (node (node (lf 43433863553039) (lf 31339772715033) (lf 133056343859362) (lf 10469720092)) (node (lf 117657945956498) (lf 963883583378350214) (lf 7584211047) (lf 15033172022)) (node (lf 88521223381137) (lf 114912858316945) (lf 576527280676700264) (lf 133056342933606)) (node (lf 12685025453) (lf 15101239449) (lf 3350935) (lf 12685025453))))) (node (node (node (node (lf 1204359) (lf 15906218125) (lf 16711753881) (lf 3342661)) (node (lf 43433863536647) (lf 12416524441) (lf 1892455) (lf 133051376877596)) (node (lf 252219172996694036) (lf 14027399367) (lf 7449960495) (lf 16241279030)) (node (lf 15100813469) (lf 123709085573265) (lf 136905641238713) (lf 136355146301546))) (node (node (lf 13355835527) (lf 132503030833297) (lf 68725987057755) (lf 3219847)) (node (lf 114910844559497) (lf 33539064438813) (lf 136905372803303) (lf 16107044894)) (node (lf 50031738724379) (lf 113813212455051) (lf 4501537042520553046098) (lf 737347)) (node (lf 1417385) (lf 50033618231379) (lf 4722929499901061333052) (lf 1417385))) (node (node (lf 2885902347) (lf 3825639475) (lf 6510338139) (lf 131951059927056)) (node (lf 14161191059) (lf 1450145) (lf 4501501009324950700074) (lf 15033720928)) (node (lf 103914386137229) (lf 14832738445) (lf 112434676557187076642734132) (lf 14362034262)) (node (lf 7046897705) (lf 14832804051) (lf 1056863) (lf 7046897705))) (node (node (lf 95118293049483) (lf 31339772698647) (lf 15101305041) (lf 131951596797976)) (node (lf 17044108140551) (lf 98531217821732469624815622) (lf 139104127639725) (lf 15435874350)) (node (lf 1318945) (lf 113813011087502) (lf 8121147507) (lf 16912449626)) (node (lf 90068884532266470469812234) (lf 118211594469526) (lf 3227907) (lf 90068884532266470469812234)))) (node (node (node (lf 1335443) (lf 61026049777679) (lf 1117015867118911640) (lf 3342667)) (node (lf 79174434898054) (lf 33539064487979) (lf 4353927053985891008550) (lf 1335326)) (node (lf 10268893333) (lf 1712329) (lf 1974385) (lf 13825065018)) (node (lf 15100813457) (lf 132505178579089) (lf 8389615731) (lf 138554572243056))) (node (node (lf 7305658333200028598407) (lf 16174686353) (lf 139103322218709) (lf 9663963152)) (node (lf 7674638247921714299016) (lf 16980091061) (lf 136904835915945) (lf 376867)) (node (lf 50031738740763) (lf 128656552321162) (lf 134706483716307) (lf 16643981379)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 139104664527069) (lf 1368103))) (node (node (lf 13624254603) (lf 12685058227) (lf 6376087639) (lf 85772107743256)) (node (lf 12013756563) (lf 680003) (lf 130307900137643) (lf 16107462768)) (node (lf 8117288054694580748428) (lf 44535523139655) (lf 139104664576213) (lf 128657222615126)) (node (lf 15637749927) (lf 1745045) (lf 974943) (lf 15637749927))) (node (node (lf 112711552868493) (lf 252231819058266134) (lf 1859683) (lf 10469228572)) (node (lf 30238650327059) (lf 127008023060679) (lf 132507057627309) (lf 16643981358)) (node (lf 18144022437905) (lf 62128917192783) (lf 7986896999) (lf 131956428636256)) (node (lf 4094009387) (lf 15101255881) (lf 3178789) (lf 4094009387)))) (node (node (node (lf 2617368583) (lf 495422350444249102) (lf 50033349713947) (lf 3162467)) (node (lf 2951695242168969052172) (lf 67623924883483) (lf 127558852821158) (lf 548894)) (node (lf 101715094446217) (lf 15638012041) (lf 132506789224625) (lf 15435874362)) (node (lf 811043) (lf 132506252353681) (lf 8255332459) (lf 811043))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 139103322218653) (lf 9664151568)) (node (lf 1204243) (lf 139100905971869) (lf 136904835670185) (lf 475171)) (node (lf 10403070090) (lf 14027432139) (lf 134156727763122) (lf 123159127523406)) (node (lf 56628540203047) (lf 133605092909203) (lf 139104597410012) (lf 56628540203047))) (node (node (lf 11476885643) (lf 12416622741) (lf 6376054815) (lf 10200989720)) (node (lf 86321931657363) (lf 1745097) (lf 129207784521898) (lf 442414)) (node (lf 8117414157133615890572) (lf 4058707078566841466894) (lf 139104933028021) (lf 138552827412566)) (node (lf 15637881001) (lf 47834326425623) (lf 8658067569) (lf 15637881001))) (node (node (lf 1171471) (lf 531454995955236886) (lf 106994141370980030466244642) (lf 10469457948)) (node (lf 118207768879251) (lf 127007486173319) (lf 1135037413930401964) (lf 13825065014)) (node (lf 53328528777241) (lf 62128917192721) (lf 7986798647) (lf 15704342629)) (node (lf 12684992683) (lf 14430052505) (lf 3309867) (lf 12684992683)))) (node (node (node (lf 9597689991) (lf 62125695688745) (lf 4501428942383386017818) (lf 3277173)) (node (lf 97317584773263) (lf 549471593488007194) (lf 1908841) (lf 15033171998)) (node (lf 6789122479188201341064) (lf 50033081278475) (lf 132506722107568) (lf 16643981370)) (node (lf 1859747) (lf 8855446076609906966672) (lf 8255266875) (lf 1859747))) (node (node (lf 900812294652559497) (lf 98968060313746) (lf 1008927826794610844) (lf 123154966773776)) (node (lf 3422773267) (lf 1548465) (lf 1117024664621220008) (lf 14362632278)) (node (lf 86322065875085) (lf 14832771277) (lf 68727597867123) (lf 131955220676686)) (node (lf 126455112851618) (lf 6241820755) (lf 1139544861982818492) (lf 126455112851618))) (node (node (lf 1155085) (lf 16443154581) (lf 436900847076114464) (lf 10201284632)) (node (lf 954862087250813074) (lf 47834058006599) (lf 139104396091627) (lf 14362001454)) (node (lf 423355959239458838) (lf 114363102478534) (lf 1135043461982863540) (lf 15704342618)) (node (lf 32438747504683) (lf 4353854987594686316566) (lf 8657969249) (lf 32438747504683))) (node (node (lf 25840603750411) (lf 66524279136297) (lf 133056612294818) (lf 123155772080156)) (node (lf 117657945956486) (lf 1035941177416278150) (lf 7584211023) (lf 827446)) (node (lf 10805813401) (lf 123709085573321) (lf 4722911483303528562744) (lf 136354877866086)) (node (lf 11879686285) (lf 16711852185) (lf 3178821) (lf 11879686285))))) (node (node (node (node (lf 1335431) (lf 61026184060971) (lf 1117015867253227720) (lf 3162439)) (node (lf 43433863667727) (lf 16711622825) (lf 4353927054535982596166) (lf 136349911810076)) (node (lf 252219172996694024) (lf 1646791) (lf 7449927759) (lf 16643981366)) (node (lf 10805780625) (lf 132505178595473) (lf 16712114361) (lf 138554169589866))) (node (node (lf 11208417415) (lf 11879653521) (lf 53332555816989) (lf 83572547584016)) (node (lf 114910844690577) (lf 68723570860077) (lf 132506789404873) (lf 16241279006)) (node (lf 32437673615379) (lf 129206375243915) (lf 4501537042520553046066) (lf 15435874371)) (node (lf 1482921) (lf 63228026216531) (lf 4722929499901061201980) (lf 1482921))) (node (node (lf 9597722763) (lf 7852204085) (lf 6510338135) (lf 133050571571216)) (node (lf 10403111059) (lf 103366442483872) (lf 4501501009324950503466) (lf 15436374118)) (node (lf 121508719730837) (lf 15906480269) (lf 139104933028083) (lf 123159664394326)) (node (lf 11879653543) (lf 16443416787) (lf 1007735) (lf 11879653543))) (node (node (lf 112710479093899) (lf 65424767508519) (lf 15101304993) (lf 133051108442136)) (node (lf 30238650343447) (lf 118211393167559) (lf 130307900154029) (lf 15704342574)) (node (lf 18144022470681) (lf 1712209) (lf 8121147495) (lf 15033213024)) (node (lf 129204227498123) (lf 15101255893) (lf 3293443) (lf 129204227498123)))) (node (node (node (lf 89070240874630) (lf 216198623455920142) (lf 51133398278219) (lf 3277139)) (node (lf 113259362508938) (lf 33539064487963) (lf 128108608643271) (lf 376862)) (node (lf 101715094462601) (lf 15638077641) (lf 132507057856721) (lf 14362001466)) (node (lf 319523) (lf 132506252353737) (lf 8389615723) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 1080961228892078224) (lf 123709890928797) (lf 10939924496)) (node (lf 7674638256168252850316) (lf 12684992669) (lf 136905372803273) (lf 1335342)) (node (lf 50031738707979) (lf 1679437) (lf 134706483716275) (lf 16912449603)) (node (lf 30239724216359) (lf 102158438002440724053245970) (lf 139104664527037) (lf 30239724216359))) (node (node (lf 10403045515) (lf 12148170901) (lf 6376087631) (lf 10200793112)) (node (lf 14161240211) (lf 811075) (lf 129758144512202) (lf 16241680498)) (node (lf 8117414157133615939732) (lf 44535523106831) (lf 139104664576181) (lf 131955757547606)) (node (lf 11879653513) (lf 16443482325) (lf 909407) (lf 11879653513))) (node (node (lf 112711552966797) (lf 531455546046693414) (lf 63229100089443) (lf 10940022812)) (node (lf 47832446984211) (lf 127007083520135) (lf 139104127393965) (lf 16912449582)) (node (lf 53328528793625) (lf 53331750412305) (lf 7986896983) (lf 133055940280416)) (node (lf 3020251149) (lf 16711950551) (lf 3309861) (lf 3020251149)))) (node (node (node (lf 4764852231) (lf 495421800352890894) (lf 4501428942933745877066) (lf 3309923)) (node (lf 79724190736521) (lf 549472143847866410) (lf 1044962122311188646) (lf 13825064990)) (node (lf 10268876937) (lf 1663051) (lf 132506990739664) (lf 15704342586)) (node (lf 1368227) (lf 8855446076609906966728) (lf 8255332443) (lf 1368227))) (node (node (lf 110512261177481) (lf 63225878470707) (lf 139103053717661) (lf 113259361976336)) (node (lf 1812111379) (lf 139100905906333) (lf 1117024664621465800) (lf 1335354)) (node (lf 1286173) (lf 14832738507) (lf 1099011914909499570) (lf 13825253454)) (node (lf 88859811084653856798556166) (lf 117661972979858) (lf 139104597409980) (lf 88859811084653856798556166))) (node (node (lf 13624369291) (lf 16443187381) (lf 6375989279) (lf 10201022488)) (node (lf 117108257235091) (lf 1745101) (lf 1941613) (lf 475182)) (node (lf 18144022454287) (lf 4058707078016750108686) (lf 136905641074869) (lf 15033172058)) (node (lf 15637749897) (lf 531476438915366982) (lf 8658067553) (lf 15637749897))) (node (node (lf 25840603766799) (lf 1515577) (lf 133606435250403) (lf 113260167282716)) (node (lf 118207768879239) (lf 127008023044231) (lf 1135039063399170220) (lf 14362001462)) (node (lf 53328528777233) (lf 123709085573325) (lf 7986667575) (lf 128658296356966)) (node (lf 11611234445) (lf 16711868569) (lf 3326251) (lf 11611234445)))) (node (node (node (lf 13355786375) (lf 62125695688721) (lf 1810525) (lf 3342709)) (node (lf 114910844559503) (lf 1548349) (lf 66528037642343) (lf 827422)) (node (lf 1269787) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 16912449594)) (node (lf 10773348927599370633250) (lf 8855446076609906933904) (lf 8255135803) (lf 10773348927599370633250))) (node (node (lf 2885787659) (lf 133052988022946) (lf 1135030266232471708) (lf 9664503824)) (node (lf 5570256915) (lf 1548449) (lf 1925227) (lf 737315)) (node (lf 103914386186389) (lf 15906513101) (lf 68727597867093) (lf 133054732320846)) (node (lf 126455045701766) (lf 7852433491) (lf 1056891) (lf 126455045701766))) (node (node (lf 42333143965709) (lf 9002857885867424759956) (lf 576514084926357536) (lf 123155503644696)) (node (lf 954862087519248530) (lf 56630687948871) (lf 132507057873101) (lf 737326)) (node (lf 423355959239458830) (lf 936862535504150670) (lf 1117027414004367540) (lf 16107044954)) (node (lf 32438747488267) (lf 14430134471) (lf 3162371) (lf 32438747488267))) (node (node (lf 43432789794827) (lf 66524279136281) (lf 827491) (lf 126454307012636)) (node (lf 117657878806662) (lf 1035945575462789254) (lf 7584210991) (lf 15435874358)) (node (lf 123705863938201) (lf 132505178595529) (lf 576527280676700216) (lf 138553901154406)) (node (lf 15906250925) (lf 16711950537) (lf 3195205) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5631e821f0dc1 0xdb427e844906a1 0x13ec27e87388f2f 0x1e6e18682d88f33) (w 0x1e761b2830506c1 0x1b923cfc567090d 0x1ba23d0c77909fe 0x1e863d084fb0a12)) (q (w 0x12323d1c0770425 0x4b40ae47a5836a 0x1ea61bd83608f4f 0x10323d5c12d0e25) (w 0x11dc24947ad861a 0x1ec61fa82d88f5f 0x1ece24f85670af5 0x1ed63ad812d0e29))) (q (q (w 0x17423dbc59f0ba1 0x1eee2b387b989f6 0x15f23dec1cd0979 0xcd43cd47bf8ad6) (w 0xb623e1c3630f83 0xf5a3e2c37b0702 0x6d410847c785b6 0x1f2e1b384628f93)) (q (w 0x118a3e6c49d0af5 0x1c423e7c37502f2 0x1de23e8c59b0b3a 0x57a3e9c4f90a02) (w 0x15a436e47d5825a 0x15dc38347d78dda 0x15ac37b45698ad2 0xd923ecc5690ea6)))) (q (q (q (w 0x15ac37f47c38f86 0x15d43be47db8ace 0x1a6a3edc7db0e0e 0x1a723eec4450896) (w 0x1f763ee875708a2 0x158a3efc1e10425 0x127c24547e184ae 0x1f9624f85808fc7)) (q (w 0xc1417e837905b1 0x1fa607381608fcf 0x92c11e47eb82de 0x7d40fc85b68fdb) (w 0x1fc626e85168fdf 0x14d23f9c3c30f81 0xacc38f47f58a8e 0x1fe615986aa8fef))) (q (q (w 0x1c7a3fdc44d0d35 0x3a3fec7110b22 0x1b4c00746c18d82 0x1b16362800e8fff) (w 0xd7235bc6b7001d 0xddc235480185e2 0x10041fd82d90862 0x10c421682d89007)) (q (w 0x1ec61f587b0900b 0x201e22784530e89 0x4c609980090261 0x1cc2099c37705b1) (w 0x201e403869708aa 0x1bd2404c2310531 0x20363a0880b8ad6 0x1a62407c0c701fd))))) (q (q (q (q (w 0x3a408c6910aee 0x13fc10a46b38d66 0x1bd440187089027 0x205e2c685a6902b) (w 0xb4235ec6bd0355 0x1b4c0d548198bfa 0xfc420187d88da7 0x20762b586a89037)) (q (w 0x13f434b481f8d22 0x17ac2f848218d4a 0x15ac3b845eb833e 0x151c29945f18df6) (w 0x209623b84d09047 0x1aaa413c38f1009 0xb9c1b148298ba6 0x20b61d384189057))) (q (q (w 0x20be3a183830f19 0x20c63a784a50e95 0x20ce2eb85d30ee1 0x20d634e85db0d51) (w 0x20de2ec85dd0ee1 0x1c1a41cc4e90a35 0x1ba241dc6fb0bb6 0x199241ec6e5094a)) (q (w 0x37a41fc66b0baa 0x37e12c83d1028e 0x2320a3c1610d1d 0x9661b1835d00a6) (w 0x11ac1ae833705b1 0x1c5c2cf875c9083 0xddc42047d18fa2 0x1fee3fd86989087)))) (q (q (q (w 0x1fec22a84510e89 0x1a9427c86a28ff7 0x1a842838696908b 0x1a5c28186a2908f) (w 0x1aa422887629093 0x2136357800e9097 0x1df235cc6b9001d 0x1472427c7690bb6)) (q (w 0x13b428b47e78fce 0x71c0e6851c90a3 0x140427d878090a7 0x1db42ed878a90ab) (w 0xc4428e4837906e 0x14143744857861a 0x13e437348598f02 0x11f242cc85909fe))) (q (q (w 0x1daa42dc05709a6 0x1d5a42ec6e10a0a 0x217e33e87730852 0x21860fa820309a5) (w 0xd8a431c33f09ed 0x78414d486585ea 0xa2a434c2a910cf 0x85a435c1a50352)) (q (w 0xa62436c1b500ee 0xcfc27a486f846e 0x1d6a438c51d0a32 0x168a439c6f9036a) (w 0x8dc293487589b2 0x21e61b3836290ef 0x16a243dc5c50fc9 0x8dc13a487d8552)))))) (q (q (q (q (q (w 0x85a440c1b510ff 0x188c2ef488383c2 0x67c00085ed110b 0x222624e857c910f) (w 0x472445c53d0d51 0xc4c01c488d8136 0x222e44586aa911f 0x2448c2a9102d)) (q (w 0x13122efc5e10bbe 0x9fc2bf45e188de 0x225626c85a89127 0x14a244bc02906c5) (w 0x8dc14b48998a7a 0x227613f82729137 0x9ca44fc23104e1 0x65c0de48a1835a))) (q (q (w 0x1c740f086ec837b 0x22961bf82d89147 0x11ea453c1b5042d 0x14c26a447b833a) (w 0x6d410a48a980a2 0x22b626e84d09157 0x9ba457c53b0a4d 0xa7c2dc48b1846e)) (q (w 0x22d626e85b49167 0x14aa45bc21f0421 0x87c10948b9846e 0x22f61e5855e9177) (w 0x9fc45fc0e704e1 0x16ec12d85b49183 0x231628984f29187 0x145a463c4a70a2d)))) (q (q (q (w 0xf3c2dd48c989ae 0x233618980b29197 0xb6243dc5cd10f5 0xba41b148cf860e) (w 0xb9c1f382d891a3 0xf0c16c48d387ca 0x235e1f688d311ab 0xd8246cc2f106c9)) (q (w 0xf2416c48db809e 0x237e19e830d11bb 0xbf2470c3ed05b1 0x74425d42fd860e) (w 0xb62471c5170a36 0x15c19648e58796 0x23861f388e091cf 0x146a474c2f307c9))) (q (q (w 0xffc16c48eb8706 0x23be26b85a291db 0x84a478c3c505b1 0x6d424448f380f6) (w 0x23de23684c291eb 0xd72099c37d0265 0x1944007437d8706 0x444285fc8ca3)) (q (w 0x8d444345fd85a2 0x96c2b148858466 0x3a47dc5b111f3 0xe3c16c41a18342) (w 0xb4c16b840a91fb 0x240610f821491ff 0x16d2481c30d08d5 0x114c36e49058796))))) (q (q (q (q (w 0x6d413a49078db6 0x1b7422686de9213 0x243621485a89217 0x1b8201bc03705b1) (w 0xbea487c6db0892 0xb5c2204911860e 0xdd4231443f887e 0x244e1e785308883)) (q (w 0x18ca48ac30707c9 0x13ca48bc6d500ee 0x14c419c82030996 0x224a48cc5b90b6a) (w 0x3a40ae491b8ad6 0xe2c235491d88aa 0x15942e8491f831a 0x11142eb85d09243))) (q (q (w 0x24962cf882c9247 0xc6618c831d0bf9 0xc7618783050931 0x2472493c4770a61) (w 0x80c2da49298242 0x24b61a184f49257 0x1462497c53b0af5 0xdb41a949318452)) (q (w 0x1364261493389fa 0xea49ac58f09f2 0x147249bc01f0616 0x245c0b04939894a) (w 0x24f6096841a9277 0x24fe1d483a50bf9 0x250620083fb05b1 0x23f2476c3f911d9)))) (q (q (q (w 0x48c20d48fd8712 0x24b24a1c59b0636 0x251628e851703fe 0x57a4a3c31b0991) (w 0x4840ae494980f2 0x189c0b4864c9297 0x2bc00e803a929b 0xbc41f2401d8166)) (q (w 0x1644212841a929f 0xd8c011825892a3 0x236e02b88da92a7 0x18324aac50b0ba1) (w 0x418f85e90bf6 0x25662b385d092af 0x133a4adc7a10dca 0x1b7a4aec32309c6))) (q (q (w 0x16442d1495f8b22 0x3ac1ed4961884a 0x227c29a49638ca6 0x25961b78352913f) (w 0x174c37484dd0ddd 0x3cc1ed49678bb2 0x25ae0b7891c92d3 0x117a4b1c3fd12c5)) (q (w 0x3cc0ae496d884e 0x25c6254849492df 0x117a4b9c42508bd 0x5bc3294975883e) (w 0xa7c0a9867092ef 0x25e62d185a50852 0x17424bdc4250b45 0x25fe372897d8a0e))))))) (q (q (q (q (q (q (w 0x1742302c60505a1 0xbc08e49818b26 0x13dc0dc89709307 0x1ecc37441b98356) (w 0x25c60b2815c8f67 0x1e844c2c49f0f3d 0x1a3a4c3c6e50dd2 0x8c43728575117e)) (q (w 0x1b541f5865304fe 0xfa437683cb0a6a 0x262e0c588029313 0x1bbc4c6c42508b5) (w 0x26460b88462931f 0x1bbc4c9c5910ba1 0x1b5a4cbc54d132b 0x3cc0b18999825a))) (q (q (w 0x266e36a80750d1e 0x1b723dbc7b70dad 0x9fc2c0499b9336 0xbfc4cd8364933b) (w 0x262636f89891216 0x17423f2c5670fc9 0x1bbc2c8899b889e 0x9fc3f286e909ba)) (q (w 0x159c32985070daa 0x1b941f583e90dda 0xb7c2b98962933f 0x258e372844f0daa) (w 0x1b824cac4dd1329 0x141c4cb49a187f2 0x265e36d8573089e 0x14c42368995130d)))) (q (q (q (w 0x15cc2278507132e 0x1bb437286db05be 0x1b6c4cf86dd12c6 0x121a4b1c6df1312) (w 0x240f4448788da 0x15cc2e84987847a 0x265615482989313 0x17424cbc97d0db5)) (q (w 0x16444bc499f8f42 0x268e1e5853092f3 0x258e4b189a58996 0xa623d9c7b30dc9) (w 0xfa437649a7824a 0x111437289930ace 0x26a616b88e10dc2 0x1b944d5c9890db9))) (q (q (w 0x26a436f85911216 0x941ae49a98dbe 0xd9c22d49ad86c2 0x1b742b98992935f) (w 0xe0c4c686e09363 0x141c36d89ad06ce 0x1b944d485cf0f42 0x1b524b1c6df12c6)) (q (w 0x1bb43f289a984fe 0x1f961f583e90ca6 0x1eda4d9c9850dd9 0x1b742b989b58f42) (w 0x1b9426e86e90fca 0x137437487e51216 0x1b7c37289630dde 0x11dc4d147e5934a))))) (q (q (q (q (w 0x1b823f2c7e512c7 0x269637485dd11da 0x137437785d71341 0x1f944b386ed134a) (w 0x17542e847e585ae 0x15d43d086e91343 0xbfa4dbc6e50daa 0x26da4dcc35d135a)) (q (w 0x137c22289b78b22 0x1f9416c84e30dde 0x26f602881e89377 0x135423683ef1365) (w 0x1b9437486af137a 0xd844dc82db0f42 0xfbc4d849b386ba 0x1e8437286e90baa))) (q (q (w 0x256437649b1889e 0x1ba42ea89b1137f 0x1bbc2c887a10dca 0x1b844d986db089e) (w 0x137c19f84e71376 0x1f9416c833909c6 0x194c07483da9363 0x26c64d886de9367)) (q (w 0x261a4ddc36d08b5 0x14c429c84d504a2 0xce427389b108ee 0x1f9635787e505b2) (w 0x1bba4c3c12d0831 0x235422284e3136e 0xf5a4d8c6e10fca 0x137c46a49b785be)))) (q (q (q (w 0x26c63f289b11383 0x18c44e1c1710d1d 0x26c64d886de938b 0x26e436d8907136d) (w 0xe8c4768339067e 0x26c41f786dd0ae6 0x23b24d8c6e50fca 0x11442e849c789be)) (q (w 0x272e1ef835c9393 0x1b7c4e5899b0db5 0x1b943d0856712be 0xb7c2b383d69337) (w 0x1b744dc86db120e 0x138c19f86ef1336 0x259c3f283a30672 0x266e37289b10dda))) (q (q (w 0x23524d8c317082d 0x1f944e087e51336 0x27364dd86da9337 0x105c0fc831709a9) (w 0x13524e7c2d709ee 0xce4273800903d2 0x2352273c2d9076e 0x258436f49d189c6)) (q (w 0x135c29d85470dde 0xcfc40089cc92c3 0x34416c83b70672 0x266c23b89610a66) (w 0x164421289cf0fca 0x11dc3f283a3088a 0x1b7c2d086e91336 0x25863f289d10dde)))))) (q (q (q (q (q (w 0x11dc35783c709cd 0x139e3f283ef1336 0x3444e7c3c3076d 0x11dc27389d38a66) (w 0x258437083ef1336 0xac17d44e78fca 0x27562498961892a 0x1ef624987bd0935)) (q (w 0x1bbc299853b12f1 0xd1c06780d1018a 0xb641db84e30686 0x266c23b87e509ae) (w 0x25e41ef87e492f3 0x139c4cd84770f7a 0x139e36f87e50786 0xbd424d802306c5))) (q (q (w 0x1f944e084e692f3 0x1ba44e386e089cf 0x274437785d50bae 0x1f9427389670dda) (w 0x9fc0c5865289cf 0x11144c647e58daa 0x16d24c6c36d12cf 0xcf44c7899b8a8e)) (q (w 0x1114028836106ce 0x264a4c7c32309a6 0x271e22289c18f42 0x1bbc2a387ef03d1) (w 0x263c36a8575138e 0xc8c26986e50d5e 0x25de4bb868e8fdf 0x263e357800f01ea)))) (q (q (q (w 0x1b6a3f7c4e70fdd 0x117a4c6c6e9131a 0x107c21c867102ea 0x263437789c79336) (w 0x11143f783f70ca6 0x1fbe36f82d909ce 0x1fbe3f783ef0dc1 0x1b5c4c6c12d0539)) (q (w 0x275e20f845a93a3 0x266a4ecc0e702b9 0x177437786e1100a 0x15cc4e049db8baa) (w 0x1b7422389c18dca 0xc8c4dc49dd8dbe 0x278616c813313bf 0x278448389c10db9))) (q (q (w 0x276c3f789dd0dc2 0x241e36f84e70dd2 0x26e448589cd0dc1 0x107c19b833d0862) (w 0xb6448386ef1336 0x139c37489db0fde 0x11ac0c186308fdf 0x26fa483c36706e2)) (q (w 0x180c16849bf8b22 0x270621286de8c07 0x158a4e4c5911391 0x2736298853904a2) (w 0x159c2ec89c90d1d 0x1b9437487a10dda 0x1b5a4eec7ef0dbe 0x11143db49e38b3e))))) (q (q (q (q (w 0x159c2ec87a10dc2 0x1b9437487ef0dda 0x201449785b493cb 0x159c2ec84e713ca) (w 0x1ba43f786ed093e 0x1fbe4ee86ef0dca 0x127c2b385d90af5 0x1fbe3f786de925f)) (q (w 0xd8428d81f31379 0x26f6191837909a6 0x1a3a4eec16f08bd 0x279e22f89e582de) (w 0x27ae1fb89e98ca6 0x10942eb86db089e 0x141c2c885d71356 0x26f436d844f0dca))) (q (q (w 0x1abc27382d90fde 0xc9c0f981e89357 0xb7c24384cf09a2 0x12741f786dd0ae6) (w 0x1b841c485170a36 0x26f436d85071356 0xb6437284e70d5e 0xde447144878fde)) (q (w 0x121c3f782d909ce 0x16443708445132e 0x1b9437685670ba6 0xe2447149ab890e) (w 0x139c24389ab137b 0x6aa243c7ef05b2 0x93443085170962 0x14d42db8337067a)))) (q (q (q (w 0x1eda4d5c5471336 0x1b8448785070bb6 0x159c1bc88fd0db6 0x1bbc4d586ed11c6) (w 0x1b9427386af090e 0xd4a243c7ef05b2 0x121c36f47b780f2 0x1bbc21289e6890f)) (q (w 0xf241fe899b0ca6 0x18c23f7c2d7134a 0x25cc3478171045a 0x139c48587ef0a36) (w 0x18c44e18460921f 0x1fbc4878367070e 0x265c21284e71216 0x1b9436e85730b22))) (q (q (w 0x167c4d347ef9216 0x10dc14f86710dae 0x8c42a4899b0b6e 0x1bbc2eb87ee921f) (w 0x1fbe37084e7121e 0x1fba487c0f304e1 0x14d416b83e911da 0x1fbe36f84870a92)) (q (w 0x106a4cbc59f1279 0x269e2cf89a5824a 0x121a4d5c9af11c5 0x76c4e849ed8796) (w 0x16444ad49d18462 0x16444e8868e92b7 0x10944d5895a93a3 0x238a4adc6ed09ce)))))))) (q (q (q (q (q (q (q (w 0x1b844c987a10706 0x1b942b386df12b6 0x139c1e485b50dde 0x121c3f786ed13da) (w 0x1b9428389be92b7 0x1bbc4ad86db0dbe 0x121c27383c90b6a 0x1b5a4adc9ed0fde)) (q (w 0xf9c37049ab824a 0x256c36f890b088a 0x164195495b890e 0x16d24dfc4d1099e) (w 0x27be2a689ed885a 0x174c2ed86ef0dc2 0x10942da86ee93e3 0x3cc36a49f3883e))) (q (q (w 0x1bb44f8895a93eb 0x121e27384870fde 0x11aa3f7c231052d 0x20142da495b8792) (w 0x27de0fa81e893e3 0x27e61f7858313a9 0x1bba4b1c963090d 0xcdc36f85bb13a2)) (q (w 0x1644fb896305b2 0x209423b8539099e 0x121e35784e7090e 0x2522357c4a50a2d) (w 0xa6c36b49638246 0x276c2ec86ec93a3 0x11e60ce847893b7 0x6fa0ddc1970375)))) (q (q (q (w 0x67423e41bf832e 0x7a60cc81e888fb 0x8fa120c19b0481 0x66c11e423f8336) (w 0x1fb60cd87ec847b 0x27da47dc3cf11f5 0x6440f149f78336 0x150e241854283c7)) (q (w 0xc82172c2c905c9 0xb2c18f43218596 0x7960c881e4863f 0x8e22a2c4830a89) (w 0xb341d642398326 0xebe16683ae875b 0xb8a0dbc18f036d 0x65423942e38592))) (q (q (w 0x11c60ca847088e7 0x1faa23ac19508e9 0x176c48d47eb8896 0x27ee22887a69237) (w 0x1f3a4a8c44512a1 0x177422047cf8bba 0x27f62c988688883 0x255a491c5911245)) (q (w 0x67442d49578596 0x27fe22383da90b7 0x118a18cc2cb0631 0x115c4a44a018892) (w 0x25ce22289729293 0x57249fc2cd127d 0x177422d4a038896 0x281e2228418940b))))) (q (q (q (q (w 0x210a4b4c57712d1 0x15dc2e8484385a6 0x6e600381b89413 0x22f3c5e70001) (w 0x178c00045e98bd2 0x62f280008bc7 0x67a2f2c5ed033d 0x17fc168419f8bde)) (q (w 0xb4630082d08bdb 0x181a2f7c6230c29 0x18942f145ff8c46 0x17b631285ec8bc7) (w 0xb42000c6210001 0x184c2f342d18c36 0x180630986028bcf 0x17a22fbc5fb0bed))) (q (q (w 0x65c00745e98bf6 0x68e0d1800e832f 0x3a0cec19d001d 0x66c00741998332) (w 0x17ee346800e8337 0x3a301c6c7001d 0x1b3400746078d9e 0x1856337800e8c27)) (q (w 0x3a30dc6d1001d 0x18bc00746218d96 0x1e00381aa801f 0x6aa005c00b0355) (w 0xb3c239400d801a 0x11c616784708357 0x6aa239c2cf08e9 0x11fc23841ab88fe)))) (q (q (q (w 0x11ce23f847288e3 0x25ba23ac33f1189 0x1124499462388aa 0x18be22889968c4b) (w 0x2302337c05510b5 0x59c494468d8ad6 0x1b2e0b889488d8f 0x25a2366c5d712e5)) (q (w 0x113449246cf88aa 0x216e2eb89c88da3 0xf5a462c8d5090d 0x15cc24389258746) (w 0x278436d82df0dca 0xb5c372890b0dba 0x26a42c04933918a 0x26f437449698ace))) (q (q (w 0x1bb43298969093e 0x139c37283ef07e2 0xb6c1ae4969918a 0xe241f788e292df) (w 0x24cc4b489db0dd2 0x8f2499c8c509ce 0x25a606881e90352 0x1bb44ea87d70f99)) (q (w 0x1b543f287be9417 0x282c1ef8493093a 0x14cc29d89f90dda 0xcd402c846b12d2) (w 0x209446a83370646 0x139c23b84cf090e 0xbdc1db47e59266 0x146a505c0d10336)))))) (q (q (q (q (q (w 0x276c3748a0d858a 0xcd419b846b0fca 0x11dc267848711aa 0x17423f2c93309ce) (w 0x12ec28e48d58a02 0x24ce27a81ff034a 0x11e42984a0f91c6 0xf2c509c7e51423)) (q (w 0xafc2dc4a1585b2 0xb641e18a14942f 0x2c003819a942b 0x1a3c096891c9433) (w 0xcdc1b04a1b8ca6 0x287e2cd85d0943b 0x287c510c4510d1d 0x1b7c3f286e70a02))) (q (q (w 0x19c2511c6e50ace 0x107c2198419024a 0x288e51186ec944b 0x14ca513c31b082d) (w 0xfbc514c3b701a2 0x11e45118a131457 0x284e3f28a1505ae 0x27c2516c3430a35)) (q (w 0x176437786e909d2 0x28ac3764a2f8ba6 0x11e45098531145e 0x284e3f28a1505ae) (w 0x238a515c3890f65 0x28ac3d98a2f89d2 0x285416b8479139a 0x284c376853b0fca)))) (q (q (q (w 0x1b7448589889457 0x166c372850107de 0x28ac3f286e70dbe 0xf64074868e9313) (w 0x242c32985731457 0x288c1f784030dba 0x262637289890746 0x1b5c511c12d0531)) (q (w 0x16ec118829f0d1e 0x1ba421884e90a72 0x1bb42e985d90dde 0x1b9c2cd8a1508f2) (w 0x13042d54a318fca 0xaa42cd829b0836 0x10cc33881250b57 0x171429d86e7083e))) (q (q (w 0x286a519c6d70dde 0x11ac36e81650316 0xe2436b8a3307de 0x151c37785d50dd2) (w 0x286e50a87e51462 0x1bbc37484e91379 0x28c637685d30bb2 0x28922fcc5e70bf1)) (q (w 0xe8c37386df0b36 0x4b421485aa944b 0x11ac0c2868f0ce2 0x1ba41c486d7144a) (w 0x28c42a386ef0baa 0x14ec4c485c51436 0x28543f286e71426 0x276c37445ab8dbe))))) (q (q (q (q (w 0x188a4c4c33f0712 0xf144894a138246 0x14cc1e385389227 0x1bbc2e986ec878f) (w 0x287a50ac54d0a92 0x21642e84a1b8a06 0x28c628185d0944b 0xd74519c0530659)) (q (w 0x28de2478a3586c6 0x174251cc56b0da9 0xf9c4768a3b8fae 0x1b9c36f859b0a06) (w 0x13d251ec7e505b2 0x13d628b851d03fe 0x264c42c8383146e 0xafc2354a3f8b42))) (q (q (w 0x80c27983831483 0x28fc37789ed0b72 0xf241f388ed0fae 0x28f436d87e505b2) (w 0xb641e586df0b56 0x252a4d1c2d91346 0x287c3734a3d81d2 0x80c2794a1f90b2)) (q (w 0x27b64f685b9147f 0x268e16c83c31345 0x268c485c3e71215 0xaa448649a385b2) (w 0x290e2148942921b 0x130c16d846d0f79 0x291e4d5841a948b 0xeda524c9530931)))) (q (q (q (w 0xdc43db4a4b8196 0x29360c1846a8f6f 0x1b5a527c4330716 0x1a3a528c59b121a) (w 0x18c4529c35300f2 0x19c42198907149e 0x21644d1831b14a2 0x1f9437386e909b2)) (q (w 0x1a3c36786d4920f 0x29560c2846a94a3 0xd7436e82db14a1 0x291a528c3771002) (w 0x6143384a478852 0xc5c19b846b148e 0x241c36d837714a2 0x1b9c2cd89a30b56))) (q (q (w 0x200436d49078fca 0x572523c3170636 0x19c4116863102d2 0x4b41a184330a36) (w 0x1b5436b846b01e6 0x1b7434783890316 0x29464d182d70816 0x251452bc2c508d5)) (q (w 0x1f9452884a50a3a 0x268c1c485ab0b42 0x27262b589c894a3 0xbc419c8a0d1085) (w 0x272428186db1002 0xe2416b868f0daa 0x1b9c52883ef0dda 0x268c48385ab0fca))))))) (q (q (q (q (q (q (w 0x34003884c920f 0xe8c29a49c98016 0x294a52cc23114a3 0x18c442c86db0636) (w 0xd9c1c5838906ee 0x62c2354a538dce 0x1f9416b840b14a6 0x241c37789a30862)) (q (w 0x16e419f8a4094b7 0x10c452d85471336 0x296e4d189070dde 0x294a52ec56b0ba1) (w 0x16ea529c9a30fca 0x200419c8a5f857e 0x298e2748a5e94c3 0x1b6c28187b70dd2))) (q (q (w 0x247c347863114c2 0x1ede218846b148e 0x1eda523c07502bd 0x16ac3f286e714a6) (w 0x296c4d189070dde 0x241e091891c8f6f 0x62c0c286530ce2 0x12944a2491d82ca)) (q (w 0x294e07981609347 0x1b7a4fac9f50d1d 0x288436f47b78f6e 0x8c434647b78f6e) (w 0xfec36a85350ca6 0xfe4376868f0786 0x28563db82d9142a 0x1ba42e989a30dd9)))) (q (q (q (w 0xd0c40289db0dde 0x28544c485ab0fca 0x13a450647e58f6e 0x174c2ec86ef0dd2) (w 0x1bbc2a38a1693b7 0x11ac4ed86ed0baa 0x1edc50a89890fca 0x1294162851c9443)) (q (w 0x276c3768a210dd2 0x28544c485ab08d6 0x1a3a3dbc7e50f6e 0xfbc36e87e5923a) (w 0x174248ec5d30dda 0x276e2b289898b2e 0x1742416c5971059 0x26ac4164a1589fa))) (q (q (w 0xa0c14389c8905b 0x288609284189357 0x14c00182ff06c5 0x28ae515865294b7) (w 0x7e427b4a6182fe 0x1bb2533c4d514cb 0x14f43d94a699242 0x15944fa83d894d7)) (q (w 0xb641f386dd074e 0x29b637687b70dd6 0x1496236853b0a49 0x1072537c9b70dc9) (w 0x19c436b831b024a 0x26fa538c2b30dce 0x258c3384a7389ba 0x29d631889638d1e))))) (q (q (q (q (w 0x258e0b2818512c5 0x130a4dbc3a7136d 0x159450a4a7788de 0x1ba453dc6ed14f3) (w 0x242c53686de94fb 0x1594518490b85b2 0x2246214889094db 0x1b9a53fca150dd1)) (q (w 0x3a40b04a819436 0x242c1fc82d89507 0x28c651886e69217 0x2a1609184290831) (w 0x157a543c25b0b75 0x30406e4a8984b6 0xf9206ec15502a2 0x1f3428b4a8b804a))) (q (q (w 0x276c27e86e90f9b 0x14f42b28343067a 0xe2453c86e893b7 0x1b6c4ed859708d6) (w 0x276e3db86eb1216 0x14f42b284df0f99 0x276e4ed86ec8f9b 0x29e62da8a890b75)) (q (w 0x242c218833f08d5 0x10c43db82d714f2 0xcfc53c4a899216 0x276c54486ee951b) (w 0x139c51f49db8dbe 0x153420f89f30b72 0x18241724a3f85b2 0x128c00b85ed05cb)))) (q (q (q (w 0x13f42bd879706a6 0xcdc26744a386da 0x13a415985ba8bdb 0x18262138671083e) (w 0x7ec544c2ad1391 0xcf428b851b0952 0x2a3e27485b50b6e 0x146c25481fb1391)) (q (w 0x2a4622d83670a2e 0x146c25482231391 0x2a442dd833d0a2e 0x133a548ca8f0a9e) (w 0x26ec37449b19362 0x11405c85e89527 0x2a5618d84c7083a 0x146428b822b0731))) (q (q (w 0xd3422d4a978952 0x125254cc3d7082e 0x20c2fe4a9b835a 0xd441ab836b0086) (w 0x15ec24e849305b6 0x266420e83ab0a46 0x131c23786e50d1e 0x1b6437184d70986)) (q (w 0xc6c2cb85650d5a 0x20e29084bf08fa 0xb5c15b8a971391 0xc6c53b43ab8ab2) (w 0x130e26b84dd0dce 0xb62291c3a71531 0x16ec4ccc4370872 0x29de0b586710566)))))) (q (q (q (q (q (w 0x105a261c5970985 0xe8c4d84a978746 0x14c24d8c48708ee 0x7ec2dd48f791ee) (w 0xcd419b81e90a36 0x26fc26884cf064e 0x1ba4373847709ce 0x141c27e85030dca)) (q (w 0x2a4c3704a9d8db6 0x165c53e86da953f 0x1b94522879694fb 0x166c18d8a7f0ace) (w 0x1bb426b84e70dce 0x291637586e909fa 0x1b9c14d81db1049 0x1b8c251831b0826))) (q (q (w 0x167c21084230db2 0xa7c3d98a39090a 0x27cc2dd86d70a76 0xb5c20383d3148a) (w 0x107c53e86eb147e 0x1bb437086e9153e 0x28c2209c6ef0db6 0x1bb42b286ef09ba)) (q (w 0x8b428d44a38b2e 0xd9c1b7863113e7 0xf244824a3f88b6 0x1b842518a3e920b) (w 0x15341e188f68947 0x1b9c16c859b0636 0x23de26b84e709d2 0x28c44d8c9b111c5)))) (q (q (q (w 0x2722522c45b06ce 0x2a443724a7d844a 0xb643768a450ace 0x2a744f188f7120a) (w 0x1b6c37084a30dd6 0x128e36f84130dde 0x137437385030105 0x29164828a788107)) (q (w 0x20e37685210106 0x2a7436f88f70db5 0xb6247bc6ef0dd6 0x20c47b89050c12) (w 0x128c20f84230842 0x1b7c36d86e10826 0x14f42d140838dde 0xbb425384928827))) (q (q (w 0x23de53686ec8947 0x28fe37784dd147d 0x15ec2d1849d1191 0xd9c2b28a3f0a7a) (w 0x1bb42b28a3108b6 0x149a464ca7b0dd2 0x128c0414a3f88da 0x1374261847d0dca)) (q (w 0x1bbc29084590696 0x20c16a8a788987 0x1bbc22c834b0107 0x1b9a261c5210986) (w 0x1b6426b84dd152a 0xb7430280830d5a 0xe9c1ec83d705c2 0x1b6437184c30dba))))) (q (q (q (q (w 0x159429084590696 0x1084211841f0dda 0x1ba446484250dde 0xb541d5408394f6) (w 0x137453c85b50b76 0x141c28186e50dce 0x109c37786710106 0x1ba4464841f084a)) (q (w 0x11641a5852114f6 0xeae17684928107 0x128a261c2d3137d 0x2fc1d748c988ee) (w 0x146c1878518817f 0x29b646484e6875f 0x2fe4a880bf082d 0x127453dc22d0a39))) (q (q (w 0x2fc239834d0f3e 0x1804318860f0c2e 0xd9c1b4836f05a2 0x141c2d1845b0a7e) (w 0x139c37786e50602 0x1b8c25f84dd14da 0x135c1e986eb0db2 0xd9c4d840bf9462)) (q (w 0x1bac37680bf08b6 0xd364dd86e90106 0x116c1b383110a2d 0x26ec37480bf069a) (w 0x2fe51886ed0106 0xd5a1a6c4771399 0xc642ef841b0082 0x11cc1ed848d0032)))) (q (q (q (w 0xda430088190c2e 0x2a641d283a908b6 0x1b9400cc50705be 0xb54180834d0633) (w 0x1b8c25f84dd09ce 0x20c37586ad0db2 0x2a641d189bb0dd2 0xd5a29fc0bf0dba)) (q (w 0xb8617083db0026 0x1141b58369127e 0xc6c20d84c708b6 0x135c29f86e70a06) (w 0x1b7454c86ad0dc6 0x11dc372453f817e 0xb4c18089bf0032 0x1b6437184bf090e))) (q (q (w 0xe8c375834b0d5a 0xb7c0d540199532 0x10402283570992 0x206430b82e10bbe) (w 0x116c1b583690c02 0x1b9c281831b0836 0xea41d2853f0032 0x1b8c05f86dd1532)) (q (w 0x28e404186ad0db2 0x1ebc37340198dda 0xda623b84ce817f 0xe962c082470a85) (w 0x1b9a29fc3b10a61 0x17442818a9d1192 0x29fc04186eb0696 0x150e00c84250dde))))))))) (q (q (q (q (q (q (q (q (w 0x15ea29fc54d0a7d 0x150c4bf43a5874a 0xf5c20787968a87 0x1b9450d80be8c03) (w 0xe9424e82df0dd6 0xb6c16e82d10c3a 0x108c36c86e30c02 0x29ca05fc421084a)) (q (w 0x174428186e708ee 0x1bac1a586e50c12 0x150c36e80bf0dd2 0x109437786ed0106) (w 0x131c37342d18032 0x274216ec4d709ba 0x10c16e85bb053e 0xd441ab836b127e))) (q (q (w 0xf5c207841105c2 0x1ba4168850705be 0x1b8c2a186dd017e 0x108c20f86ed0d5a) (w 0x20c00c84250dde 0x20e2a785328033 0x663768a390031 0x2a05fc16b0d1d)) (q (w 0x3dc4bb42d18556 0x6436f42dd931e 0xb862548a7c8033 0x6ea1a8c22d058d) (w 0xb5424343a5804e 0x14f443a440f869a 0x7e416984f68823 0x11dc1b484d509ce)))) (q (q (q (w 0x126c18484948a87 0x18761b684628c1f 0x6600c89e30dbd 0x11dc1b48337137d) (w 0xc3418887f08f2f 0x21d61b689d68f3f 0x232607b80f51099 0x242c37683890f99)) (q (w 0x1f5c53f80190dc2 0x24fe47e846a8f9b 0x298437789030f99 0x1b743eb86df074e) (w 0x224433880190dc2 0x1bb436f86ef0a7a 0x106414785a68f9b 0xe9c3e6841f0a52))) (q (q (w 0x14f43eb86dd0dbe 0x28c437686ef0dd6 0x1eba147c6d70fae 0x1edc25387cd860e) (w 0x6437087d712fe 0x10044d9428f851e 0x1f5c1478a309123 0x103c18b8a96851f)) (q (w 0xa3c53f45438a86 0x241db428f8fae 0xe8c53749778656 0x1bbc4af828e92ff) (w 0x257e1f3893e851f 0x263e23383ed13b5 0x13d24d8c3ed0f6d 0x1b7a4d9c2d3094e))))) (q (q (q (q (w 0x257c48f863112c6 0x64370828f1216 0x1b84147834b131e 0x1b8414783ed0032) (w 0x15942c68a7f0032 0x26c437786ed0dd6 0xa3e00c86e1051e 0x258e19f82d714f1)) (q (w 0x263e481846b1216 0x1b7c41683ed0db9 0x107c40284350ce2 0x64370828f131e) (w 0x1654490482d8dd6 0x138c27486e710b2 0x1bb4375828f14f2 0x13a453c498f85ae))) (q (q (w 0x1b844c7890a9363 0x1f9436f498f8032 0x20b400c86e10dba 0x64370898f07da) (w 0x26fc253847a931f 0x23da4e8c4dd0fe2 0x23de37586df0b2e 0x23dc37389d114fd)) (q (w 0x10c423486df0b2e 0xd2c416898f100a 0x159400c86e1051e 0x1fc2416c6ed0dd6) (w 0x140c37286e7094e 0xb7c44848f78a0e 0xe3c47b85d09123 0x1edc1f687d7051e)))) (q (q (q (w 0x23de00c86e1105a 0x23dc4c7c59b0dbd 0x1edc147879f0dce 0xa3e00c86e1105a) (w 0xd4a47bc3ed1475 0x23dc3db49d18636 0x13f441680190dc2 0x1a3a147c28f0dd2)) (q (w 0x1b7414785c71122 0x1b8441687b707da 0x263c37348918032 0xc4444886e50f5e) (w 0x20b43db828f060e 0xb6200cc0190dc2 0xd0c532428f87fa 0x194a416c4cf09aa))) (q (q (w 0x1182448c9e507ee 0x15b44be48f786da 0xae01581ba92fb 0x124a4c7c4e90b69) (w 0x57a015c4950056 0x137c26749d7823e 0x28ee25782d893b7 0x29861f983e905b1)) (q (w 0x27521d5c4ab0755 0xa3a4eac493060e 0x137c28b428f880a 0x29b6090829a94cb) (w 0x29be27288610b75 0x1f2a539c4e305b1 0x12943cf851714ee 0x26243754a7d89ba)))))) (q (q (q (q (q (w 0x165c4be4a7f8dbe 0x2a4615b85ba92fb 0xb5c4854a9589ca 0x13f441e4a9d85aa) (w 0x23f43f8483d8a0e 0x29fe27e8a7e953f 0xad615a82b71391 0x1094549c4a51525)) (q (w 0x18c2550c0190dbe 0xdb41b786e914f6 0x2a84551c45b06ce 0x16e2550c6df084a) (w 0x107c2138671056a 0x1bac2b886d4954b 0x109c54a8670954f 0x20f42e84aa9883e))) (q (q (w 0x29fc53e86e8907b 0x1a3c55086ef0032 0x1bac36f85971462 0x26da53ec6e1154e) (w 0x25f43724a7f8ada 0x25f637586df14fa 0xe9c2b784031455 0x25f4515c3ef0dba)) (q (w 0x25f636f86eb0032 0x1b52532c8fd14c9 0xf7c2434a7d8aea 0x1ebc23b830713aa) (w 0x139c3cb899a93ab 0x2a4c3724aa18956 0x642128a7d1527 0x2aac2128aa29557)))) (q (q (q (w 0x2ab618689b29557 0x2abe36e85770da9 0x2aae3708aab0ddd 0x1b9454984ad1549) (w 0x16e415986709527 0x2a4c551841f084e 0x25f400c854714fa 0x254253ec6e11556)) (q (w 0x29f436f4a93825a 0x194c4f286cc94fb 0x2a8e370801907ee 0x29f42c8883d0031) (w 0x27541808318907b 0x1b6437184bf090e 0x25f4290834b0d5a 0x29f43708a990746))) (q (q (w 0x1b7441e8a310603 0x1b842c884251546 0xc6637786df14fa 0xfdc27189c70ca5) (w 0xc6400c86e114c2 0x25fc24346ad92fa 0x1b741a583111542 0x1b843008300907b)) (q (w 0x20f44ea86e505be 0x25f400c8a7d0632 0x180635686dd0696 0x180420f88b50dd1) (w 0x29f441e89e30602 0x25f418c80190a8e 0x2a0436f86ad0dba 0x2a2180c6df14fa))))) (q (q (q (q (w 0x13ac2db431980d2 0xb64274899a8c03 0x20f651485308d5b 0x1eda1d5c4770755) (w 0x644be830107fe 0xc0618b896e8033 0x200423d89db0f41 0xc0420b496f8646)) (q (w 0x1294372430187ae 0x25f6373850110b2 0x124a4bfc4df05b1 0xe9c1eb49c785e2) (w 0xd7418389b893ab 0x28c646f85b49453 0xc0253ec9eb0dc1 0x15bc540c3a7135e))) (q (q (w 0x1b6c2cb8a7d0dba 0x1b7c37586e10032 0x2a6619182d894fb 0x7a2550c40507fa) (w 0x2244264aa383f2 0x13942db4aab8116 0x2ace3d089889563 0xb8a4f4c7b113d1)) (q (w 0xb8e1ec83d70036 0xd7255ac3a70601 0x3840a34ab78f8e 0x138c53c414780ea) (w 0x25bc4f44a7985b2 0x1b6c2b285d1135e 0x1bb437585970032 0x2ae6028836092df)))) (q (q (q (w 0x1b7a55dc32909aa 0x2a0436e496f92de 0x1b8436f859712de 0x1bac53e86ed0aca) (w 0x104a4b7c0190db6 0xc8c4ed44138b1a 0x2a0601181ba93b7 0x126c55ec1cd06c6)) (q (w 0x25bc23e89c705e2 0x1b8255fc0190db6 0x2afe55f836708b6 0x1b6c37385950601) (w 0x159436f83a70032 0x2af42494ac1935e 0x2b0436e4abd8936 0x14f440b4ac18dd6))) (q (q (w 0x1b8455f8ac0902f 0x2afe4b78a7d0dda 0x105c16e83a307c9 0xd741b1831700a6) (w 0x235646a86e485bb 0x25bc3738595157e 0x1bac53e86ed0aca 0x29f61588a8892df)) (q (w 0x1222544c2d50879 0x16e20d8c4a10362 0xecc16c44a194fa 0xbd4174884d090e) (w 0xb641918368957f 0x11dc1d5853f09ce 0xe8c1918ab68757 0x1b7424382d90aee))))))) (q (q (q (q (q (q (w 0x1b541fb840507fa 0x116c4f283670ca6 0x2ade00c86db08be 0x2b0637089eb0dd9) (w 0x287a561c33711b9 0x1b7c36a8577156e 0x1b843768ac10dba 0xc443de4ab792de)) (q (w 0xbc423b87af1583 0x166c51c85d0958b 0x2b1437388590dbe 0x1b6c4b78ab70af2) (w 0xc8c2674ac78032 0x2af41748abf09ce 0x11dc22d83671576 0x1f5c50f80190db6))) (q (q (w 0x1b8456386df0af2 0x26d255ec96f156e 0x2af436f86e50ace 0xca41b04ab7956e) (w 0x1ea619187a8957b 0x129440083390a2d 0x117c3704ac786f2 0x174428086e69593)) (q (w 0xc8c4e584869597 0x2b361e184869397 0x1ebc4ed82e91189 0xe1c53d48c588ee) (w 0x2b244e18631159f 0x129437080190db6 0xc8c1ae4ad1956e 0x194c5508a2895a7)))) (q (q (q (w 0x279e22d89e706ce 0xce428b85831079 0x10141c382d91452 0x270c329863107fa) (w 0x279c23c845f13ca 0x279e4f580190db6 0x279a452c3791149 0x2adc4b786e115a2)) (q (w 0x277e16989de93cf 0x20f24f3c9e70dd9 0x2a3c4ef89eb88f2 0x241416c4a8f85ae) (w 0x126a550c4dd0f3e 0xd8a568c84d0046 0x28ce17888011466 0x232436f8a97129d))) (q (q (w 0x23264008317064a 0x117c1ef82dd0dbd 0x163c4648479139a 0xb5c4e5840d0dce) (w 0x1b6c4b786e105a6 0x1bbc4f385790032 0x1b844d786e113d2 0xb4c16b840685bb)) (q (w 0x272e07989fa9193 0xf0c4f4c311080d 0x14c2207c40f118a 0x23161e583c3146e) (w 0x13d44628aad080d 0x101a207c8c9081e 0x29ec4e248c5959a 0xf0c5084a378622))))) (q (q (q (q (w 0x28dc20388c50796 0x6436d8ac9081e 0x15e455b896f0dc2 0x1b844d782dd13ce) (w 0x103e1738a3485bb 0xce449948c585a6 0xecc56883629267 0x276c55d82d9157e)) (q (w 0x8f21d9c48708ee 0x24cc47149af849a 0x284625489309267 0x13a423c853f05b1) (w 0x13741d988e2952f 0x2ab621b85b88767 0x2aac1da80f507c9 0x2a5c4714abf86c6))) (q (q (w 0xe1c1d98abf05e2 0x1a3c2748a76952f 0xb8253bc387146a 0x145c28d88e30a9e) (w 0xb861c384e9151e 0x2724338824d1559 0x1474275822b017e 0x14d4298848f0a2e)) (q (w 0x249429884790a9a 0xb6c17082d90a9a 0xecc54b86dd14ee 0x18c436a83870ad6) (w 0x117c4f289c30ca6 0x2fe00c86db0af2 0x117a170c4dd075d 0xb7405f837f146e)))) (q (q (q (w 0x6436d8ab713ce 0x23c205fc96f0dc2 0x150c3d042dd866e 0xece37785910ba2) (w 0x1b9423b89d30a61 0x1b743eb85730a8e 0x15ee29e857a8a87 0x2fc37089c10ddd)) (q (w 0x24961e183b891e3 0x14c4268021129e 0x2136178880106c6 0x1d434787d50dad) (w 0xd9c4e0c36312df 0x1b6c36e82f108c6 0x274e37086df0032 0x133c268832903d1))) (q (q (w 0x2b2c4f3c4dd1552 0x274c372847b1566 0x1b7c55386eb0b2e 0x1b6c05f88f10dc2) (w 0x279c4cf49d38032 0x160c5524a3788f6 0x2b042494a77895a 0x20642ff82e2951f)) (q (w 0x6436c86e305c7 0x118a2ffc3a70ade 0x108421185ff06e6 0x1b7c4e986e9090a) (w 0x17fe37080bf0dd6 0xb8e231837305c5 0x17fc4f385251169 0x1b8405f8597083e)))))) (q (q (q (q (q (w 0x1bac4e983a70ade 0x23c400c86db0dbe 0x23c400c86db146e 0x15bc37080bf0b2e) (w 0x149636f86eb13a6 0x17fe25287c70925 0x28d24d8c2d71361 0x17fc20f89b10f8e)) (q (w 0x11f405f8597144a 0x15bc36f83a70a4a 0x1b6c47889d30dd6 0x13ac4e445ff8032) (w 0xb642dd8559144b 0x12a425382b5154a 0x28de2138671083e 0x235437087cb0bfd))) (q (q (w 0x15bc2cb85250dce 0x149636f86eb13a6 0xb622ffc1c70375 0xeac56248d5867e) (w 0x124c0e689c88757 0x14c4174860f04a2 0x274e23b84870a72 0x150c4e983a305c5)) (q (w 0x279c37483ab0dba 0x1b64371848508ee 0x108421180190db6 0x1b8436f80bf1552) (w 0x139a171c8f10a4a 0x159c376899b07e6 0x1fc21d5c41f0a86 0xad424384b306fe)))) (q (q (q (w 0x137445a85bb0a5a 0x109c338841f13ce 0x1e841d585d0856b 0xad417186e513c6) (w 0x2fc47885250dbe 0xb8e00c86db0dc2 0x24621d5ca390dd9 0x51c1b287c30a9a)) (q (w 0x1b7a0a3c2f1129e 0x1bb2243c2f11382 0xb6436a856b07e6 0xd92296c3b1066a) (w 0x51c243852d12de 0x6436d82f10dbe 0x23c429280bf083e 0x18243e58a32828f))) (q (q (w 0x6436d8aaf028e 0x1b7c47880bf0dc2 0xacc2dc414785c6 0x28d417482d90a9a) (w 0x19c420f80190db6 0x51c50f8609084e 0x23c436f852505c6 0x1b843e586e1017e)) (q (w 0xcfc19c835c828f 0x14c41f982d907be 0x1bb429f85471336 0x107c2b985670dba) (w 0x13a44cd88e2890f 0x14fc462852d85b2 0xb5c196454388f2 0x150c4dc852d14b6))))) (q (q (q (q (w 0x140424385d08a5b 0x1b6c0a386e508f2 0x2fc47885250032 0x1b7c17186e70b36) (w 0xb8e1758362828f 0x15bc37688910db9 0x2aac4e244878aca 0x150e1d383d88a4b)) (q (w 0xd8c371c3a70f8d 0x1b7c42685250dba 0x1b840a386eb090e 0x2622292c0190db6) (w 0x1f1e3708147090e 0xb6c17889d50db9 0x22f2243c48706c6 0x47414787cb8502))) (q (q (w 0x53c0aa80c7012e 0x16e432984e301aa 0x1a3c159816f0b76 0x14943e38859090e) (w 0x59420f80190db6 0x109c33888f1028e 0x1bac37080bf0dbe 0x25e3708147138a)) (q (w 0x11b42498a770f79 0xe9c1eb852b05b6 0x1b5c11b87b10dba 0x165c4f286d50ca6) (w 0xdec1c08aa70dd6 0x23c405f86df012e 0x6436d86e1028e 0x267c3708147138a)))) (q (q (q (w 0x1b7c3758597154e 0x2abc44883aa812f 0x2afc1bd87b08757 0x27d41ed448785e2) (w 0x121c36e836305b6 0x1b840a389e50ca6 0x13ca243c0190db6 0x16d42dc84e7056e)) (q (w 0xdec1c082d90a9a 0x8144e984f289cf 0x53c0aa80cf068e 0x2aac06a82b30b76) (w 0x5944f28653090e 0x19c427381470756 0x107c47886e1084e 0x26d400c86db017e))) (q (q (w 0x271437081470756 0x1b8436f8147012e 0xb1c14487ca812f 0x107c159822d0b72) (w 0x1b7c213867102ca 0x23c44f28653017e 0xeae3708097028e 0x14b2243c6090dbd)) (q (w 0x28d453d8309146e 0xe1c1d582b5090e 0x1b7c04b89c30c62 0x51c20f80190db6) (w 0x25e47886e1017e 0x2fe36e8a830d1d 0x25c54e81331569 0x51e2c880190db6)))))))) (q (q (q (q (q (q (q (w 0x29ec0a383b30dd5 0x1b743eb86df146a 0x238420f8311060e 0x293c235890b11da) (w 0x6436d8a9d0266 0x51e04b81830dde 0xad62b780e90a85 0x25c54e813314a9)) (q (w 0x194a1d5c0190db6 0x1d44708941017e 0x10cc485830706c6 0x25c54e81330756) (w 0x1a3a1d9c0190db6 0x250432983b302da 0xeac21981470c62 0xc8c23e4147812e))) (q (q (w 0xeae16987bd06ba 0xbc437688e314d5 0x25c54e813307de 0xc021d9c0190db6) (w 0xc0636e83a70ade 0xb4c42183430766 0x2a74099846b0886 0x163400c86db012e)) (q (w 0x19c437786df0852 0xbc41d54487828e 0x25c54e81330f66 0xeae37680190db6) (w 0x146c24d809d12a5 0xc8c19c893308fa 0xeca04ec36306ba 0x14f41d5809d11de)))) (q (q (q (w 0xfbc1f688e10dda 0x1b6c04b8a9d0266 0x10a42c685210032 0x51c33886ef0dbe) (w 0x2a740998301090e 0x163400c86db012e 0x19c437786df0852 0x1d405f409d828e)) (q (w 0xc1c0b2865306c6 0x110c23583ed0802 0x6436d8a9d0266 0x1bac3db82d3028e) (w 0x1a3a04ec097013a 0x51e32980bf856a 0x29e2180ca2b012d 0x10040a343ab900a))) (q (q (w 0xeac04b83ed0dba 0xc0404b809d153a 0xc0453441478dd6 0xc1c51a43018b2e) (w 0x51c42c83008767 0x17420a3c6eb0dbe 0x15bc25289e112fa 0xfbc27486dd0a2e)) (q (w 0x2a7409983ff11da 0x6436d8097013a 0x242c40289b08603 0x165c1808097013a) (w 0x1e7c51a43018dd6 0xc04243c2d3060e 0x25c54e8133028e 0x1b7c04e80190db6))))) (q (q (q (q (w 0xffc4d486ec828f 0x16043db84010ca6 0x28d43d786e5093e 0x6436d8a9d0266) (w 0xc1c18886e905a6 0xffc1f687d70dda 0xc0604b81470f6e 0xc02273c62f0dad)) (q (w 0x4cc0a387b7090e 0x27400c86db153a 0x107c22e4019812e 0x12c42c184a0812f) (w 0x29f42aa85b8813b 0x147427582291392 0x16da0a3c09d0a2e 0x160c16c8a7d0686))) (q (q (w 0xc061e483110962 0x16b427589ab0b15 0x1bb40a383010a2e 0x1bbc2ee86e90bb6) (w 0x24c453e44a18bae 0xf2c2c545258b76 0x13ac16c89ab0a5b 0x237c04e852509d2)) (q (w 0x1ba42ed86ed061a 0x12842eb86ef0bba 0x12862aa85b6813b 0x1b7204ec09d0dc1) (w 0x1bb42e083ef136e 0x63453a45258ba6 0x1baa2c0c165030a 0x12bc37285ab0a4a)))) (q (q (q (w 0x175437486db094a 0x149600c85d30dda 0x1bb4476834314ad 0x149428b851d0ba6) (w 0x1754374809d0dbe 0x1b42292c0190dde 0xfe447e45ab824a 0x14942e986ed0c13)) (q (w 0x1bbc2ea86e9013a 0xffc40245258032 0x160436bc46b0da3 0x149404e86db0dbe) (w 0x1b9600c85d90dda 0x1b7432980bf0dd5 0xc341f784030f6e 0x1ece11b88be817f))) (q (q (w 0x176437680bf0dc9 0x6404e86df0dd2 0x20142c0846a817f 0x153c2dc45818622) (w 0x1f1e3f2846a8dcb 0x1f1c20f84e70d1d 0x13a418d88e10dba 0x16043f885170dce)) (q (w 0x16062a785b689cf 0x27436d84e70dbd 0x139e05f85250032 0xe9c2dc8aa114e1) (w 0x16fc1e583e70dba 0x10b41c486db0032 0xe3c3db86eb11fa 0x1b7c29280bf09ce)))))) (q (q (q (q (q (w 0x145a04ec019013a 0xc0405fc2d90686 0x1bb40a383c9090e 0x1ba42eb86ef0bb6) (w 0x109c22e41478bba 0x154c2dc82b30ce2 0x237c31882d91386 0xd9c1c3837906fe)) (q (w 0x176c37686df028e 0x177437485d70dde 0x620a3c09d0032 0x1abc5144301923a) (w 0xcdc292c34309cf 0x23b41f7830108d6 0xe0c2e986ed0dbe 0x27400c85d50dd2))) (q (q (w 0xc0637781470dc2 0x20141bb87c70db9 0x1b7c1ff88ed07de 0xc040a386e1013a) (w 0x1b744d888e08c63 0xc0436f87b70fca 0x1764374838308d6 0x6431886ed013a)) (q (w 0x121c40281470dc2 0x1bb42ec86e90706 0x1b8404e80190c62 0x23b200cc301028e) (w 0x7fc2db409d86ee 0xc061e58560828f 0x11b424445618b16 0xc440e884bc8c63)))) (q (q (q (w 0x1b7e19d80708db7 0x1f6a373c4770f79 0x84a376c7d905e2 0x110438147bd83b6) (w 0x1f1e23b84d48883 0x23a417983c30f85 0x111e22384628f97 0x22523ebc5930de1)) (q (w 0x21c0af47e58b1e 0x17a2448c6f5109b 0xb6244ac1270252 0x20e2477c433085e) (w 0x2c3594839871a 0x10b42dd48f1801a 0x246628586d49217 0x247638085050da9))) (q (q (w 0x25be38184ff0da9 0x25ba2ffc0230bfd 0x1bfc24c85ff0a3a 0x246437a830d06c6) (w 0x1b524bec3070622 0x25f64be899f8a12 0x23c24cfc99f0dfd 0x17b445a48f1800e)) (q (w 0x2a84252858308f6 0x267a2f6c7f109ba 0x1bd24d4c517094a 0x1bdc2128523156a) (w 0x137c4768a610df6 0x170c2f687091352 0x24742e785cb0b92 0x170c4bd45238e0a))))) (q (q (q (q (w 0x1a422f6c53d0b92 0x238432a86f7056a 0x1c242f686fb1282 0x173c26b84df09ba) (w 0x15ea15ac705123a 0x127438285cb0b86 0x148c38382b50a2e 0x17b648c86f4856b)) (q (w 0x2a844d8833706ba 0x247429182b50e12 0xf0c29842b58df2 0x276c2f645238796) (w 0x267c23b852305b2 0x25bc48e897d056a 0xe1c4c88632856b 0x264623b852292f7))) (q (q (w 0x25ba4d4c38312dd 0x1a444d486fb12f6 0x173c2e189190dea 0xa6a15ac2b506ce) (w 0x9342dc4919853e 0x172c37182b492f7 0x145a371c6f70b9e 0x276c1bc84df091e)) (q (w 0x26a615a899f12de 0x1b8e38286e30df1 0xad437182f1133d 0xad44c8899e856b) (w 0x24744be89a905b2 0xfe453288ec856b 0x247626f851a8dc7 0x292a15ac2b50bd9)))) (q (q (q (w 0xe14235497d8786 0x26a65278940933f 0x2ac05781cf126d 0xabc15588f09357) (w 0x5440608154936b 0x75c18a801c8183 0x22435949b78166 0x11dc53349c18116)) (q (w 0xc4416c49c386d2 0xdb42248a04938b 0x150e2b7854293a7 0x5340a7820100e1) (w 0x279609289fc93c7 0x1aca4f3c31b0835 0x23c2502c0c711b6 0x57a50fc281050a))) (q (q (w 0xb62515c12308a2 0xc3446a4a3785d2 0x5de0bb866c91ab 0x131251cc08d06c1) (w 0x22c1b14a4b83c2 0x6b410a4a5785e6 0x299e23684c894b7 0x1262534c49d0911)) (q (w 0x78426448a19142 0x29ae3de84d28993 0x8f2538c0c90335 0x29d629c853104a2) (w 0xf923f9c7f306c5 0x7b444342fd85fa 0x246e29e891a83db 0x124c24d81cd0375))))))) (q (q (q (q (q (q (w 0x29e60f0876a94ef 0x1c4a53ec3c311d1 0x2a8c2674a7994f2 0xc4424c4a9789aa) (w 0x2a961fb8658953b 0xb62553c2f10935 0xbc453b4aa985da 0x2ab6236848c9557)) (q (w 0x16e42db83430879 0x2ace10f8634955f 0x253a1d0c33d0741 0x1fce17888d90fe6) (w 0x126255ac2190421 0x78414b4ab785e2 0x8c012849a957f 0x2b1642b82d89583))) (q (q (w 0xd8a564c1b50ed1 0x13d61bf84f50612 0x14b2565c4a50929 0x14b624a802b0392) (w 0x4cc566c43308d5 0x2272568c3fb1282 0x2b0c235489d81d6 0x2a761748a9c95ab)) (q (w 0x201256bc09d0dad 0x215c4bf4ad985d2 0x2b6e18382fe92ff 0x145a56ec46f0a4d) (w 0x298441e4adf895e 0x16da571c54715c3 0x2b8a572c4e3135e 0x14c40688ae50a46)))) (q (q (q (w 0x2b82571c5470a66 0xce426a4ae18a46 0x17544c04ae589a2 0x29dc1ef82fa95cf) (w 0x7a2574c0031576 0x2ba44b44aeb8352 0xb4c19f84df0972 0x344572823d034e)) (q (w 0x2ba619381e892d3 0x6a42c58969099e 0x2b84572823d0fda 0x25a6299853101a2) (w 0x2b8603d80870c55 0x2b8434b80770c6d 0x1d0c366873295db 0x18762ee861c95df))) (q (q (w 0x1bea578c08702c1 0x15dc1ec4ac99592 0x1ac0594af381e6 0x1a94090868295eb) (w 0x13842684af78e32 0x2c003860695f3 0x2c00386b695f7 0x2c2fd4afd801a)) (q (w 0x168a57fc00d000e 0xf1c3f045a38852 0x183c17d47e18a66 0x2c0e23b84949603) (w 0x15762ae88cb0abd 0x157e1b783750e79 0x232e21284270d11 0x12ea036c06d0165))))) (q (q (q (q (w 0x23f428e4b058622 0x1c4c2138674960f 0x2c2e26e85189613 0x10cc235834102a9) (w 0xbf61da82fc961b 0x232c33d842b0ec9 0x192c29e86469197 0x2c462a385b6961f)) (q (w 0x2a4058834100e5 0x2c561a184f29627 0x131a528c53b14a1 0xb542214b178636) (w 0x232c42f4b1985a6 0x232e58c890290bf 0x1a8a58dc46d0989 0x2c542dc4b1d89b2))) (q (q (w 0xe4416c4b158b6e 0x242c47e4b1f8716 0xcf4402843c9643 0x134a591c3cf1332) (w 0xb4c1cf4b2589c2 0x22c2fd439d873a 0x164434d439f8112 0x2ca64028b278d56)) (q (w 0x2cae12b824b0a65 0x1254249830510a5 0x23f44d944938966 0x71c1634b2d85aa) (w 0x2a1c45a4b2f8392 0x2c8c2dd48b589ba 0x129428c4a878b6e 0x13ac11183ae9647)))) (q (q (q (w 0x274622789d09663 0x13ac59882b1150d 0x28862cf8a209663 0x14aa599c4dd0b6d) (w 0x2bb41094b35874e 0x2ce6143858a966f 0xb6259dc31b0d35 0x12943504b3d8726)) (q (w 0x2d0618884bc967f 0x20941b4805913ed 0x2d16212869a9687 0x2a5a3e6c3110f99) (w 0x152c5a3c23d0012 0x2d2623b85310a72 0x1a442bb87fb07ad 0xc8c34c8b490746))) (q (q (w 0xbc416d899105b2 0x168c33643d785d2 0x33c34d81530b22 0x168e55d85fa82a7) (w 0x14ec2b1825b02a5 0x27342d180c5107a 0xd1c19f84e30d56 0xda42ec84d70686)) (q (w 0xb5c4ed83230d4a 0x2d1a0a9c6a908ee 0x12f401545a388ee 0x264416c4b47834a) (w 0xba41eb81531693 0x7a20a9c2f105ea 0xb5c4e642f580b2 0x7d43cb832b0b76)))))) (q (q (q (q (w 0x54c23b80d105ea 0x8f21ebc059099a 0x282c4e6883d0a9e 0x17ec17b832b05ae) (w 0x11dc0a9805907ae 0x282e4aa868e87af 0x2d2e17d8005076d 0x2d3617b83b50bf5)) (q (w 0xf1c5a684c31695 0x133402c83d70a72 0xd5a1ebc15308ee 0x22a402680ad15c2) (w 0x71c347832b062e 0x1374272882115fe 0x14c429c89cd04a2 0xc2c307880712ee))) (q (q (w 0xb6c16a830505da 0x2b9426881530d2e 0x282a182c47707ae 0x1aac2e98591103e) (w 0x113c00182fb0a7e 0xc1416c869b0656 0x1a5c23b83d715ca 0x168a182c6a902a6)) (q (w 0xf1c1d885310aa2 0xf7c4e6430b88ee 0xbec18582d909c6 0xc141b481530006) (w 0x29cc4e643d788ee 0xda423b8b4d0616 0x138c4e6430b860a 0x264423b82d91696)))) (q (q (q (w 0xda40a983d70616 0x14743524305860a 0x18ac570835506e2 0xc12185c50b015a) (w 0x160c0154305860e 0xb6457281e9034a 0xc1c23b83050a92 0x14c44c88b4a87af)) (q (w 0x3442fd82ef08ee 0xf5c2988533169a 0x2b8a177c15308ee 0x152c11e43d788ee) (w 0x25a418282ef0012 0xc2a261c30508ee 0x218c34781c70396 0x1a5c0fc804b15fe))) (q (q (w 0xb6417689768617 0x14e40a984d515ca 0xbb623b84c3078e 0xc2c16989f90fb9) (w 0x22a40a982db1386 0x12b424a805906d2 0xbbc17681e715fe 0x130c299854b07ae)) (q (w 0x71c4bf8477060a 0xda457f84ad092a 0x152c176805903ce 0xbbc2618533078e) (w 0xa9c477060a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,770094),(14,515043509127709532471063355532),(21,127558852821160),(27,954875282531164297),(54,62871706577759590912499848),(65,1139544311555596466),(75,995348850271715360),(78,136904298864847),(95,8892375600151817486536),(96,8117414157133615882380),(110,544757697290793403921059741836),(111,121508719665298),(152,1278107),(153,123709286916303),(163,1139544858761240749),(169,1094503917571072030),(187,702614870398582801),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,99515601338502),(213,194621209362531),(216,36574359970396518425747497),(219,10847144907794660253702),(220,623993417178057513059625566343),(221,11275657350),(222,15436415143),(223,15436406918),(241,10994736874783114616842),(242,10994736881380184383498),(244,11544125578),(246,16616688737389691836617105506075492358),(284,11289920815357093109778),(286,12081062034),(287,16241819827),(288,16241811602),(300,936862535235272838),(327,16711778457),(346,909366),(360,851274898848587915),(366,121510196502728),(368,1139543212648112304),(369,936862535436583047),(370,14462706768234112671750),(378,13624508587),(382,73450730012249808406995078),(384,138554908754100),(396,53199119357155448965939336),(398,127007620407462),(399,12175328513094859710474),(400,12175328519691929477130),(422,76171477315286115515269330),(424,1085470876638642321),(436,1094504467595583690),(446,1085491219147604166),(462,1080987069898670224),(463,932325396946477086),(464,8855446083207178027152),(466,11275657367),(469,76473708765686172778922184),(470,12470404365078758055954),(471,132506990485680),(473,1053956675907190985),(483,133605831123122),(491,1139547611231772903),(519,8634044614779057307849),(520,316950433490470860305430569052),(521,4722929499351238410332),(543,138553499295900),(544,8854874056225110360081),(547,576514084456497184),(568,194620672491619),(569,194621209395299),(570,1067481768574460076),(572,15705358563),(573,16242229475),(574,16242262243),(579,1139543210836222153),(585,1085494518957547689),(592,1139547610761625781),(593,1085494518957662409),(612,36876296263881447094837295),(627,75264524664621367893287114),(634,76171219020321291960393870),(657,16309305557),(658,616566985499175923570521514186),(662,1121523866068074709),(671,1139544311555875029),(673,517965640301731862),(674,13724936103172250435636),(686,9150688575525389566132),(687,1080977166776803345),(688,9298280542513306992820),(692,16643973207),(701,4722929499351439794280),(704,1139544312226742453),(725,4243165518152532975645),(751,14351864145614343323654),(752,36876480744838482845556778),(753,14499438098204019736582),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,13825335350),(759,3187043),(760,136354475204704),(763,3350827),(764,11326598117525976858630),(765,80273610948638),(766,2028448957264014187361744988487686),(767,11879637135),(768,1139544862318100653),(769,1035908187906162790),(770,15052993570294320398402),(771,1089951383434608754),(772,136905372737745),(775,127008761258150),(777,1080944184179867760),(778,702641815480746012),(781,1116972981198831736),(782,508960090515693600),(784,1053922586415644778),(785,391843406298734618),(786,508960089509019662),(791,414381198463688735),(792,8375353294700285845542),(808,684627416971264024),(823,1090000867430719627),(838,544965794837291033),(854,76473745663681218024734920),(855,1121528814205984976),(857,80273610948662),(859,80273610948666),(860,927821796849270862),(862,963869287847886934),(864,80273610948698),(866,1008886590141939808),(867,391845605254864921),(869,436892596644823057),(870,68725987041312),(871,47833453879327),(872,139104932864221),(873,1135006073687965820),(875,1139547610023592096),(877,136355549880497),(879,914325292021031050),(881,1121528814138884321),(882,1139544311153000629),(883,74962367014719950362837190),(886,136353335009399),(970,1008885488952279089),(971,8966180598543021744334),(972,126457662546031),(973,14228791500),(974,113813011112078),(975,139104396075209),(976,16108011631),(977,4058499894839557218321),(978,35667370426252419142180911),(979,3468397745861227175958),(980,1058459725644046478),(981,1008859099196284955),(982,1117015867118985368),(983,1094503917638443206),(984,14430077081),(985,35667554695511681882382361),(986,126450682552347),(987,133605763907630),(988,4722915986902954598494),(989,4722915988552222040158),(990,770176012641493006),(991,4722911482203211235383),(992,14228791499),(993,116562125701262),(994,116562259992721),(995,1094503917571096746),(996,4058747597217511890986),(997,968387729405624455),(998,133606435250377),(999,508960090515251217),(1000,1917051),(1001,131956831281259),(1002,3468397745861227175950),(1003,8389615670),(1004,16644751479),(1005,16644882551),(1006,1835103),(1007,4058765613815044628494),(1008,9298276039463032791218),(1009,36574359983911165934223398),(1010,4722929494952654897212),(1011,72846340956976084891861126),(1012,3468235601431167705102),(1013,436879402505281550),(1014,12416606354),(1015,806211407535628330),(1016,1139543212648366288),(1017,1040449725315334286),(1018,1139547611231568050),(1019,103914385932346),(1020,103914385932318),(1021,1753183),(1022,16912441402),(1023,1134987379708313724),(1024,1040449725382910154),(1025,1139534414675706009),(1026,139103322218696),(1027,14362984543),(1028,806211407535628314),(1029,113257818808398),(1030,136353267245134),(1031,117658147283078),(1032,14362271774),(1033,508933149326360590),(1034,8301755493230639169590),(1035,4722929499351238279228),(1036,14315123807345938333762),(1037,15100747895),(1038,136347428249630),(1039,16643973150),(1040,131955220668446),(1041,1139547611231699122),(1042,1094504467595583658),(1043,1139543211977187537),(1044,138547123134494),(1045,968388282987126926),(1046,9298240006267967611082),(1047,9298172437973059895374),(1048,9187528005075795230806),(1049,136354475286653),(1050,136354475286558),(1051,136355549806721),(1052,1139543210634641553),(1053,136354475286582),(1054,1099011914909532372),(1055,1135039057694302232),(1056,68009899709672679297040544),(1057,8301989710103513186464),(1058,131957099716638),(1059,126457662529566),(1060,128656685785118),(1061,16643981407),(1062,3468343696068628963354),(1063,1117019166458519654),(1064,1085495067505434797),(1065,132505111175335),(1066,131957099716711),(1067,16174882992),(1068,16108044399),(1069,4612217503663067455519),(1070,128657893744736),(1071,138553498763357),(1072,129206173802669),(1073,1135039063399211180),(1074,1040445877024571527),(1075,4501487472134567878682),(1076,37783433350428745716178970),(1077,136351858401432),(1078,33249260316405307319509009),(1079,4501523500931586908186),(1080,9298244509318241452204),(1081,126449877377063),(1082,8154037403460842537039),(1083,36876591452328370553446455),(1084,113812742193233),(1085,544997684231790648),(1086,38690238463185095320100893),(1087,4353949547791886106646),(1088,35667554893671714754256918),(1089,4058765613814977445902),(1090,16616688732438838669006218255830958086),(1091,2028404384168011861222355525255174),(1092,8596759265629327753272),(1093,1135043453391888414),(1094,455615435328185125307208048783),(1095,92368641532038),(1096,62263147941259480442069018),(1097,4722911483303528161305),(1098,123615100291544634567647238),(1099,936862532081139847),(1100,37783433413511580656222258),(1101,4501523500931586908202),(1102,4464643538426188316697),(1103,73753441059932999191552022),(1104,70126220825188147109748758),(1105,136347495784491),(1106,132505379938511),(1107,4058747597217444741134),(1109,4058747597217511890958),(1110,1139543212648317098),(1111,9039454100151123853362),(1112,4353949547791953354790),(1113,139104597278781),(1114,1139543212648267957),(1115,4169459582458711556113),(1116,36876591447815424003498039),(1117,4169459582458711384078),(1118,136355885498548),(1119,4353683833214512390169),(1120,4464643520833666670617),(1121,139104060407989),(1122,1053960524265021641),(1123,1085497268072218825),(1124,136354475983053),(1125,1135030814645682332),(1126,7674750854956036792460),(1127,14228750535),(1128,1040445877025054862),(1129,8302003222551797006486),(1130,15906537681),(1131,1013428127551553686),(1132,1040449725315760270),(1133,114363102093451),(1134,14832730312),(1135,1810641),(1136,15101255884),(1137,9150670557827942711496),(1138,16443343048),(1139,128656552321179),(1140,968389382498336903),(1141,1085497267669557424),(1142,16711950540),(1143,123709890822301),(1144,98967590600758),(1145,4058639506978097152017),(1146,35667370430758769427669039),(1147,38689795628729639025369120),(1148,1135043461982617789),(1149,136355885326525),(1150,132506252378321),(1151,136353804820632),(1152,4169459582458442948622),(1153,123709823721632),(1154,16980476117),(1155,3357699252176986284057),(1156,4353895502396998934550),(1157,1139540463198052540),(1158,38690238463185095252992029),(1159,4353823445353052389407),(1160,117661570228358),(1161,133605831188693),(1162,118211594494102),(1163,79168461332495),(1164,851247403742085146),(1165,4612231017210728341529),(1166,1085496716772876464),(1167,123709823754385),(1168,4722915988552356315230),(1169,563014831990120539),(1170,16242073746),(1171,1099011915513651410),(1172,3209999198797743497241),(1173,1139544860908822701),(1174,1135037413930541228),(1175,66528239034471),(1176,132506990739625),(1177,623996742093032377856596467912),(1178,563012083009732682),(1179,109412682498185),(1180,1121528813870252208),(1181,5313085661282285379606),(1182,36875705900513245687930911),(1183,1085491220020101280),(1184,15101165721),(1185,32342234076958386618097693),(1186,9298244509318241820880),(1187,36876296263881448235851818),(1188,355801964828901393),(1189,3468253615829677219862),(1190,5756068777307792465944),(1191,1040449725517127830),(1192,563003285842771994),(1193,936862535235461264),(1194,4722915986901679333423),(1195,262466865186225991416331452422),(1196,4722915988552020713566),(1197,123709354016928),(1198,1139539913509298381),(1199,1085491220020125856),(1200,70126220951341723301773511),(1201,9335169527060293624013),(1202,33249039131134402605752334),(1203,576529478290464848),(1204,1121530463943221474),(1205,436896994691334169),(1206,4722803383716653826077),(1207,16107036726),(1208,725131219133743126),(1209,576529478290464800),(1210,995365892903387168),(1212,1040455772696862855),(1213,1139544860908757171),(1214,14363025559),(1215,1085497818096500912),(1216,4722929497701635309627),(1217,55616491349509745386070151),(1218,4464621033075656900678),(1219,36875705900513246224801823),(1220,4722897970854976274523),(1221,139103322103961),(1222,4501415413990170116127),(1223,1139544862318362829),(1224,133606435250389),(1225,4722929497701635309659),(1226,4612235490020875804698),(1227,3468402267055859392543),(1228,139103053611165),(1229,1139547611231781084),(1230,4722911483302722854937),(1231,1013430876330262673),(1232,4612235522460697346142),(1233,76171514199766513923891408),(1234,36875705900513245687930909),(1235,3468402267055859392541),(1236,123705595469969),(1237,62871485144761566481203340),(1238,114363102478471),(1239,12685041810),(1240,9335169527061703000269),(1241,9298244509318174605513),(1242,103915124400182),(1243,70427603630808318149271692),(1244,8486466158589753508040),(1245,4722875442960161013839),(1246,74962293209726507833467080),(1247,1062978719843991756),(1248,932325396946477110),(1249,76171292834334579537576138),(1250,15638102220),(1251,1044962122311327951),(1252,98967590600750),(1253,3357699267022003896351),(1254,9298276039463033012434),(1255,14363025554),(1256,4058765631409378418702),(1257,62128917282895),(1258,4353949567035755913286),(1259,698109621436669966),(1260,3468235601431167713305),(1261,1085496717980852429),(1262,4722803383716720926745),(1263,8671005660219488985293),(1264,71032878418060948539039944),(1265,544755278406032920444406988938),(1266,4612167953619255418909),(1267,36876185524866912287842330),(1268,1117020815726657748),(1269,9003105611338009460948),(1270,626471413208890032881827225804),(1271,1139544312227045589),(1272,1139544861982859464),(1273,132506990542993),(1274,5838848023),(1275,103915862712458),(1277,409860003831472150),(1278,4612167936026263920666),(1279,531478088182710294),(1280,576514083986726944),(1281,436866758121570326),(1282,7674777865008324853814),(1283,4501442453732627988506),(1284,4722915982503632887863),(1286,132506990543009),(1287,623996742093032377856596476104),(1288,132506990731433),(1289,3357699264821437128733),(1290,4722915986902954524751),(1291,139104597278881),(1292,810746350761476242),(1293,4722897966455855997007),(1294,995409880751382670),(1295,101716369547318),(1296,3468402267056396263453),(1297,4501415414540529975327),(1298,9335137999111438270510),(1299,36876185524866912287866959),(1300,1035945575999725770),(1301,409845160357371918),(1302,1085489020191482032),(1303,76473708761179823231574216),(1304,139104597410001),(1305,8634116676221453066444),(1306,1053956675907190982),(1307,1040448076048335047),(1308,7674777890846378377350),(1309,1121528814004502732),(1310,28412966760142583349092377),(1311,8375371313497647243314),(1312,123709823779005),(1313,37782879889577333607358493),(1314,1139547061408858332),(1315,644066425908224026),(1316,8560329696078256980112),(1317,36876296268389996135145519),(1318,1013430876397346961),(1319,123708816728209),(1320,133602609111123),(1321,3468379729263694438414),(1322,123709823778973),(1323,968388282986668167),(1324,134156726722611),(1325,752161614132011022),(1326,4722915988552020639799),(1327,139104060407969),(1328,16711868620),(1329,1139543211641512097),(1330,8892389116998885998797),(1331,8375371309098996416554),(1332,8596714223584733315110),(1333,71335294236765365886902286),(1334,4501275802401184669725),(1335,1139539913106604205),(1336,98416425255046),(1338,133605831098514),(1339,127008761233542),(1340,1053965464549842987),(1341,132506722107537),(1342,968391031765778567),(1343,4243215059397970157647),(1344,11275657359),(1345,3468379716619243560974),(1346,37783433291899545095233565),(1347,1139540462124204220),(1348,1008927826257715356),(1349,968389378673074311),(1350,76473708765677925569274061),(1351,1117024664487215302),(1352,1139540462862180509),(1353,4612122917623988445215),(1354,1139539913106366621),(1355,129207784521866),(1356,1058462474557808840),(1357,127558852821031),(1358,127007486189734),(1359,9335137998015416770772),(1360,139104396075212),(1361,15906201738),(1362,1121514518540304408),(1363,1040455773166624934),(1364,1040449725651321031),(1365,1040455773166624902),(1366,8375353294700218466342),(1367,9335151502765642449052),(1368,1139544861915447469),(1369,648580472641036335),(1370,797197610338566182),(1371,1044962121573064870),(1372,936862535503929483),(1373,1058470171206344843),(1374,1058460275534053515),(1375,4501487472134567903279),(1376,127008760782983),(1377,14832722120),(1378,132505379897520),(1379,9187564043225576104141),(1380,1035951066040360999),(1381,1121528813870399654),(1382,1013424279126278301),(1383,132506722099345),(1384,1013423726350540953),(1385,1058460275534569670),(1386,1013424278992388256),(1387,1139547610023583904),(1388,9335092956520846581959),(1389,126458200121478),(1390,36876591452328371157786674),(1391,1121528814205796553),(1393,1139547611231772898),(1394,129207784546474),(1395,4612217505313207337019),(1396,1058458625998422187),(1397,12148105354),(1398,113259361722383),(1399,1135020362305224736),(1400,3468343696068628963350),(1401,423386199232012319),(1402,62871706577752443885592712),(1403,131951865233435),(1404,1085496717980573866),(1405,8929034874177625145458),(1406,98967590600762),(1407,98967590600734),(1408,69823804974949734867583110),(1409,1094503917638443174),(1410,136355080093864),(1411,1085495068646342832),(1412,1008892084679827514),(1413,1139543212648366256),(1414,8301958174457740894356),(1415,9298248963432396005392),(1416,1139547611231781052),(1417,435806883542358030672054009992),(1418,9335151511563211866284),(1419,36876296268389995665547306),(1420,138553297805468),(1421,8375371309099063795754),(1422,1053911039865626654),(1423,123709286916241),(1424,9335137998564702691516),(1425,1121528814205984944),(1426,1085496716369961130),(1427,16912441374),(1428,1013431425616011294),(1429,133605830893749),(1430,9298244509318174744777),(1431,103365435777184),(1432,139104395862189),(1433,1139544862318485692),(1434,36876591447815424607707186),(1435,7600707137191037755434),(1436,136905574121641),(1437,58829174300702),(1438,1085484072456257681),(1439,1121528814003601438),(1440,136355549880488),(1441,8966180598543021482163),(1442,68725987057694),(1443,9150666051479267770541),(1444,1094503917571113160),(1445,7896161342680993431751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c176c4a705b1 0x11dc0018a7685df 0xc2e551830582a6 0x8f2261c30515d5) (w 0x160c2b145a381a2 0x16842d18533078e 0x54c3d784770986 0x8f40028a769153)) (q (w 0x105c20f85ba92ef 0x7d41858369062e 0x1aac1da87fb0746 0x14e434d859f1152) (w 0x130c57f869312ee 0x1ebc23b849b039a 0x2cc428d441782a6 0x2b445b862a93f3))) (q (q (w 0xc3c18a85fb1582 0x1a9425e841709fe 0x22a4355854713f2 0x1a3c4bb85330a72) (w 0x130c57f81f303ee 0x6b40ed83050616 0x1ebc23b849b039a 0x1374547430582a6)) (q (w 0xc14268815307ae 0x54c4bb430b88ee 0xb542b1853308ee 0x1ebc24d81cd097a) (w 0x2b9427b81a902a6 0x11dc18284d10616 0xb642a48968839b 0x2b940a987af0956)))) (q (q (q (w 0x7360e68477060a 0x734185c99105dd 0xc1426881530f5e 0x15c09a415388ee) (w 0x1dcc2ed8792839b 0xc3c25e43059066 0xb5416b839a882f 0x12ae2138a208737)) (q (w 0x2bfa261c31b0f0d 0x1c227bc2af0556 0x5542dd8049068e 0xb4c4a04833829e) (w 0x8a41118afe9153 0x207c2ba8b3e916f 0xe5457649778d22 0xa0c57f49f98706))) (q (q (w 0x54c3534a0b850e 0x25fa551c6a114e7 0x25fe438858b0796 0x21c227ac2d309e9) (w 0x59c4ec4ae18962 0x27fe16f89fe93b3 0x1ec22fbc5f70c19 0x167c37c460d80d6)) (q (w 0x1bc4575c4ff0ba2 0xa3c2b487dd1076 0x1c0c36a86f71282 0x15a6035822d0c1a) (w 0x4740558021101d 0xd82306c4070626 0x295c19b8a05111a 0x2502407c8df0f62))))) (q (q (q (q (w 0xf24407860d161a 0x15a40a5815511be 0x31c446460d858e 0xa3c19b813506c2) (w 0x55446f860d11b6 0x183616385690296 0x1c0437f87970e09 0x1be418d85730ade)) (q (w 0xd0c043862515d6 0x36430681550dea 0x1ac38188f10bba 0xb141168221044e) (w 0x1a4436a82bd0582 0x275c0a7480f8de2 0x139a04bc171012e 0x1492273c33b068e))) (q (q (w 0x139c0aa85259586 0xdd41b787030dea 0xa3c1fb8405012e 0x25e20186fb0fba) (w 0xdd6114822311e1 0x5c404b80d90882 0xb1440789170c66 0x1bdc1478691057a)) (q (w 0x100c37d87dd07ee 0x11060b5896c812f 0x2ac37a833b06c1 0x1b5403a8087122e) (w 0x223627185ba89cf 0x25b60b5812102bd 0xdd2220c4410df1 0x1c2438184e90942)))) (q (q (q (w 0x19cc22085d70bba 0xa3c3ee86fb012e 0x25e34882bd0806 0x1bd4113893706c5) (w 0x1d4043891709ce 0x110634886d5058a 0x1a44090816702bd 0x25c22086550de2)) (q (w 0x275e3ea86f889cf 0x19cc56686fb02de 0x1a44162844109ce 0x139e04b86550de2) (w 0x5bc5308a830ded 0x195427388ed0df6 0x66a502c691012e 0x97c25c80cd10ca))) (q (q (w 0xf2c1e6858b029e 0xc1c4d5804d05b2 0x89c1b1836111e2 0x245c37a822d0442) (w 0xb145028075010e 0x1a4436a82bd0582 0x1bd2432c4e7012e 0x1b5403a80870f86)) (q (w 0xb6418381610d22 0x1bc2502c6910792 0x23b437d816f1296 0x1a4453086f701d2) (w 0x5bc50288650ce6 0x23b437b86fb01d2 0x195434884e714c2 0xfbc37b4097812e)))))) (q (q (q (q (q (w 0x134a273c7dd08aa 0x2196109870103b6 0x18cc074816d1275 0x100c476891f0caa) (w 0x24ee46f869109ce 0x47c319817102bd 0x25b43398151101e 0xb1416b83410812)) (q (w 0x237c3788691057a 0x203e37d86f7061a 0x1954074816f02c1 0x24ec37d880f051e) (w 0x1a4427380970dee 0x280c0908672901f 0xf34074816f02aa 0xdec14782d90caa))) (q (q (w 0x21c48b86f50146 0x1bdc49d86fb101e 0x1bc436a82bd058a 0x139c04b830d11be) (w 0xdec37a480f8d22 0x24ee36a8087122e 0x16ec38485d708c5 0x195419f86fb02de)) (q (w 0x203c1fb8a6107de 0x139c04b836711be 0x19ca04bc691057a 0x47c090841f02a2) (w 0x2540af846100ba 0x88411388f080bb 0x245c4eb86f0812b 0x134a230c0950d22)))) (q (q (q (w 0x10cc4a044e7867e 0x1bfc52d8498901f 0x1bd41aa82db05be 0xfec1b381330dee) (w 0x203c23586db07e2 0x5a437d86550ce6 0x864230817102da 0x1c0c36a84ff058a)) (q (w 0x1a4448b809706ea 0x4ca230c0950c66 0x25b623586db87ce 0x28aa502c4510df1) (w 0x2b3437c867302ce 0xfc447086550882 0x1c02220c2c50d22 0x2624382836913ca))) (q (q (w 0x205433986f90ba6 0x23fc56683431372 0xad438382d3066e 0x27f24c4c7d90696) (w 0x265c37c49b98242 0xb64183835d062e 0x1bc436a84411312 0x107c3488a05012e)) (q (w 0x58a220c2c50792 0x275a4c4c12d01d2 0x2384566867302ce 0x281437c89890dee) (w 0x269418d88649313 0xcdc56683430ce6 0x167c4c486551282 0x110437a80870df2))))) (q (q (q (q (w 0x1bc436a8219056a 0x107c1628691140a 0x23f458f822e8883 0xaa4090829890cb) (w 0x19cc11889898b26 0x10b4217825f0e12 0x110443283cf07a2 0x69c37882bd0582)) (q (w 0x1a4450284610352 0x265e04386f48883 0x1d404383610de9 0x97a4d2c6910daa) (w 0x34c11889e58a76 0xaa409c82990b4e 0x281422f41398b26 0x20ec37d841f0d22))) (q (q (w 0x1bd252dc0970882 0x364381860d10ea 0x18cc32a8673045a 0x296c0b8816f02d6) (w 0xb0422086fb1076 0x28142308097057a 0x28e2220c2c50d22 0x3040e6460d935a)) (q (w 0x1bd446d860d0dbe 0x6a434886330d96 0x73608f846b0df6 0x17a2365c4770e01) (w 0x3940af860500fa 0x574199837301c6 0xeec0b7845f08c6 0xf3406c840c81c7)))) (q (q (q (w 0x1034071870281cb 0x7342b4822d0caa 0x3940a78155023e 0xaf437e86b10de6) (w 0x1a4450284610daa 0x1104235883b0df6 0x4e2071c097058a 0x16e438480e58856)) (q (w 0x118415e82c104ba 0x48404b883b140a 0x1bec348816b0de2 0x4e6162844108d6) (w 0x3960b5812101c9 0xb6419c89a513ad 0x1c242dd85b90ab2 0x38c339816b01ca))) (q (q (w 0x118437882bd0582 0x20ec37d8691140a 0x25c162844108d6 0x1bd4183836281c7) (w 0x1b540af8075010e 0x1bec0b5812101c6 0xb143488a0508d6 0x1bda072c6f10882)) (q (w 0x7361b182e712d6 0x15a432a816f1122 0x47c02480710132 0x394339814f02aa) (w 0x11840d486d5057a 0x11ac37d8691140a 0x38c16982c50882 0x1bd452381cc81cb))))))) (q (q (q (q (q (q (w 0x5bc07186d5109a 0x4e433980d90caa 0x1bec0728a0508c2 0x1a44162844108d6) (w 0x39609686f881c7 0x38e34886f101c6 0xcfc2dc855905b1 0xaa09cc1a910c6)) (q (w 0x1f6c3ef87050d96 0x1c242c985d10aca 0x176418681390b76 0x8641168703082e) (w 0x25c38386f1057a 0x11045028461034e 0x1b54043850b01c6 0xfec43241cd8d22))) (q (q (w 0x5c40b686fb0caa 0x281423081a9034e 0x25221b9c0e30d22 0x18cc1b9863301ca) (w 0x39634886f1039a 0x1720e6c5050fbd 0xdcc1c186fb1076 0xaf410c8633045e)) (q (w 0x6a40d380970de2 0xb143488a0508c2 0x39437a80e306ce 0x1bb4373870480bb) (w 0x174438085650fb6 0x16ec38485930fbe 0x1c0c09c883b09fe 0x1741168381070a)))) (q (q (q (w 0x1bc436a82bd0432 0x281423080970e0e 0x1bd407184410d22 0xe9424c405d81ca) (w 0x1f6c3ec86ed0fe6 0x16ec38485930ba2 0x105c09c883b09fe 0x8b41c083850e06)) (q (w 0x1bd402e8075122e 0x69c22080e301ca 0x1bc404b8a0508c2 0x17615e86d50d22) (w 0x2a1c2dc833f11c9 0x11d204bc30d11be 0xf844be40e383fe 0x4e602686de81cb))) (q (q (w 0x2b7a1b9c00d1431 0x174c40b438186fe 0xeee2ea87e4874b 0x150a20bc45515e5) (w 0x113c4a14441889a 0x11d62288a8488c3 0x1f522b4c44f1485 0x113c53f460588a2)) (q (w 0x6c62b581b08d97 0x241a36fc56f13a9 0xc3424346ed82ce 0x1bf63ee8018890f) (w 0x18723eac45514a5 0x177447b461d8892 0x1f962ce8a4a8fbf 0x243240bc2d71085))))) (q (q (q (q (w 0x165420848438b26 0x21362bb88928823 0x2482431c1a515c1 0x177450a48758ba6) (w 0x2396226841c9123 0x274222ac4551505 0x13e44d048f78a06 0x24362e985d0920f)) (q (w 0x242490c44508bd 0x3f2047c08f0006 0x11d2048c0fb000a 0x113436f40fb8b22) (w 0x113622487de81fb 0x104223ac5050fc9 0x163443a44118bb2 0x1f7e28189468dbf))) (q (q (w 0x286a224c4491121 0x163c48347e5889e 0x1dcc0b5868890eb 0xf1c2b185329123) (w 0x250e0108a8a920f 0x25824a3c4fb1309 0x11ca4b0c7af08ee 0xdb4500496b8c32)) (q (w 0xd8418b88e492fb 0x125430784bc930b 0x1a740c6862a934b 0x134417a84ce93ab) (w 0x1640f981e885eb 0x162a4ebc82506d2 0xdc439a4a0184b6 0xe9c4724a158c7a)))) (q (q (q (w 0x2c006861a91cb 0x2c0424d461b800e 0x1d4429e87549433 0x28e618a803a9437) (w 0xe92521c34700e5 0x15743004a478852 0x10cc4704a4b89d6 0x2c006819c94a7)) (q (w 0x340cb4a5b800e 0x1a1c214876294ff 0x2a1607584409507 0x2372545c4250775) (w 0x146a566c3e5060e 0x87c3154adf89da 0x106452885a695c3 0x23ae11488ea94a3))) (q (q (w 0x1a82575c3a50d51 0xb7c34b4af389f6 0x2cc60a986a29603 0x12b42b04b3f8d4e) (w 0xa0c52d4b4d850e 0x233a59cc58b1672 0x193a296c4a50a5a 0x20125a7c65d08a2)) (q (w 0x343284b5187da 0x16e2328c0070016 0x1c310492b9256 0x6625a9c00d0016) (w 0x1ae25aac00d000e 0x1ae6006800b000e 0x2d5e39c81b50de9 0x2d662c585af0a31)))))) (q (q (q (q (q (w 0x12c45adc0970a39 0x2a1c28d4b5d8452 0x154c16c8b5f89d2 0x11bc2ba88f496c3) (w 0x13a446e4b638a0a 0x12bc5b085b70b72 0x14442c54b6196b6 0x14143bb4b658b6e)) (q (w 0x48433d4b678a12 0x2dae0af860516d3 0x11d25b2cb6516c1 0x1294015446f88de) (w 0x2db456e860296db 0x296c02e8571046e 0x2d4c35b82230b2a 0x1c57d8199115a))) (q (q (w 0x155452d800d0016 0x2d745b2853b0a8e 0x2afa56ecb610446 0x2d4c4e482370b32) (w 0x66457e829f115a 0x296c1b9882315f6 0xac4006800b000e 0xac44788add055a)) (q (w 0x8525aecadd055a 0x151c2c54b6180ee 0x1cd418d875696cb 0x2dc62ce829a96df) (w 0x2da2437c59910dd 0x12c45ac4b69825a 0x2b7656e8b5d0452 0x2b725acc2c10a31)))) (q (q (q (w 0x16142dc4b5d8576 0x18ba5aecb5d15ba 0x282c35c8b738636 0xa1c14489b70c1a) (w 0xcb403982c30506 0x2d7420f89990d82 0x1444257850f15fa 0x1c26e8b5309d2)) (q (w 0xa1c275800b001a 0x2892161cadd0506 0xcb656e82870506 0xac301846f15f9) (w 0x208c30382c3065a 0xdcc006800716a6 0x13742758a5b0016 0x2b74143828309ae))) (q (q (w 0x15d40da88b08587 0x180c4118afb15fa 0x296c47882770336 0x1c56e8283050e) (w 0x2c56e82870506 0x3456e8283050e 0x2db456e82870506 0x2b74141828714b6)) (q (w 0x2b7414382831392 0x14642c28600865b 0xcb4158822315ba 0x1ec39f42c38586) (w 0x12be2ba877a865b 0x161607980e70cb5 0x180611b857104e1 0x181e37881e10e01))))) (q (q (q (q (w 0x1b12306c46f0eb5 0x2726005800d000e 0x5540a7804900e1 0x2b762b888b0944b) (w 0x2d76092812d0cd9 0x2dd622784510d2d 0x1c3a5bbc1230ce9 0x2de632b869301d2)) (q (w 0x161432a80e90ded 0x5b40b7863c8b0b 0x2df6005800e96f7 0x2c00680070c05) (w 0x2dfe2ed85d08c07 0x22aa57dc00d15f5 0x18d438a869300ee 0x19d403b8a2a9703))) (q (q (w 0x2e1603b81cc9707 0x2e1e03b81710c09 0x145a5c4c3870a39 0xd5a4a2c9450996) (w 0x10c0f64b8b88ae 0xb1a021c2150422 0x4844ec41ed84ee 0x2e3e11a8274971b)) (q (w 0x21c39a40b98172 0x2e4e1e5855a9723 0xbb601589db05d9 0x132c26f88cf06b9) (w 0x12944528b6d0a2e 0x1fc22abc1a70aae 0x2b4a5cac55b114a 0x231c16c89db091e)))) (q (q (q (w 0x156c4528b9509ba 0x2e5c23b82ec972f 0x1d42176c1a70aae 0x17425ccc5710aee) (w 0x141439d4b9b8fba 0x203c33c4b9d8a16 0x2411e4b9f87e2 0x102a4fbc9f71743)) (q (w 0x141c1aa4ba38796 0x7fc0574ba585be 0x1dc0af4ba7840a 0x233c1be4ba9825a) (w 0x233e03a860486fb 0x17aa5d5c1dd0421 0x18ba5d6c27d04f2 0x286c43b4baf862e))) (q (q (w 0x286e3aa85930ea2 0x15d45cc84770e95 0x2ece03a83629763 0x177a5dac1c70055) (w 0x4b43a24bb78252 0x162a5ddc29b1773 0x226c3a84bbd894a 0x158e1e58562977f)) (q (w 0xe0c28e848f06c5 0x2f0e1ca851a9783 0x2a4e18b8a930e89 0x2f1626f832309a5) (w 0x1d125cdc5931735 0x2f1e34c8a239446 0x2f2629c83c7076d 0x13062d484c10835)))))))) (q (q (q (q (q (q (q (w 0x177a5e5c7eb0cb5 0xddc4a04bcd81e2 0x2f463ec85d0979f 0x2c2a225c44b0f4d) (w 0x14ec4444bd38952 0x2f5e01480fe97ab 0x15125ecc09708d5 0x2e642e84545877e)) (q (w 0x8dc2cc8a2297b7 0x2f7e1fc893e97bb 0x2f8623583fb163d 0xd825f1c5470b71) (w 0x1bda1d0c79d0742 0x1af23cec65b13b2 0x139458849d98562 0x16742cc874d0ea2))) (q (q (w 0x2f9e135829697cb 0x276c2964be98422 0xa62296c4770f5e 0x11d205cc2350172) (w 0x164c5f44beb89ae 0x29dc2918a3697d3 0xb6251bc47713b6 0x146c42b8bed8686)) (q (w 0x2fbe4ad893f10af 0x164c5364bf1872a 0x2fd62c2827297e7 0xf1c29982ed120d) (w 0x8dc3a882ed88ee 0xbb25fbc2710462 0x1d5438785930fde 0x14143a684ff0e9e)))) (q (q (q (w 0x142c39885090e96 0x164c37b8bbf0dba 0x1f1a3f7c7550e1e 0x1d42549c7551526) (w 0x82c2e58a931162 0x1c3c37b87ef03b6 0x1d2c282874d0e8e 0x19e25dfc6dd0a12)) (q (w 0x286a5f9c17d17e6 0x2eb430c84711526 0x2efc3f781db03ba 0x1c3c37b86bb0e92) (w 0x1d342e587470d32 0x1b74284874b0a0a 0x9fc5fb47ef8ea6 0x1bdc0be865b0b0a))) (q (q (w 0x1d3427f874f0b96 0x1cc4284874b0a0a 0x9c25dfc7530a16 0x183c5a44bf78b0a) (w 0x11dc4ed820f035a 0x13fc3a785090e96 0x14143a6850b0e62 0x2e9c02581e8841f)) (q (w 0x8b41c380af0a36 0x1d403b86391526 0x13fc3a78747041e 0x14243a585050e9a) (w 0x19e45df850b0e62 0x1a643aa87ef0552 0x286a107c70f0dba 0x1d242f5861908e2))))) (q (q (q (q (w 0x142428285cb0d76 0x2d263aa82a3054e 0x2d245d3c1af04dd 0x1c3c1078751046e) (w 0x1d4c36e85cb0dee 0x1444015420f8fde 0x11c450d847713ae 0x2eb416386190452)) (q (w 0x1aec3a4820f04ee 0x13fc3a785cb0dee 0x14243a585050e9a 0x2efc153829f0ea6) (w 0x1d543f782a90cf2 0x83e38786dd0d32 0x3b4078827d110d 0x2a4c3a882751162))) (q (q (w 0x76c10581df051a 0x1fbc15382a3041e 0x1c3c35d87490e46 0x1d1c34c87550dee) (w 0x1d2c282874d0b96 0x83e3a986dd0a12 0x9ba3f7c2a90cf1 0x172c37b82ed0462)) (q (w 0x142c39884ff0e9e 0x14243a585050e9a 0x1fbc5f94a1b8dba 0x2a4a3f7c755177e) (w 0xbb4163824d13ee 0x9dc13f865b0fde 0x1d1c37b870f1436 0x14143a684ff0e9e)))) (q (q (q (w 0x142c39885090e96 0x22c2176c7530dba 0x22c63a882090b96 0x1fbc163829f1445) (w 0x22c413b827f0cb6 0x8241768751046e 0x1d4c1078219040e 0x1a6438785930dee)) (q (w 0xc02103c6dd0eaa 0x14b41448bbd0aae 0x18e436e80771796 0x1d343a58747159e) (w 0x1cc410388310dee 0x1414284850b0e9e 0x81e34c86dd09fe 0x2f42104c27d174d))) (q (q (w 0x1d543a385d70b26 0x9d2107c70f0fba 0x83a176c21702b2 0x9a40b1420f840e) (w 0x26043874301842e 0x85a2abc7550bae 0x1fbe3aa859317ce 0x22c63a788311711)) (q (w 0x86c10e8885052d 0x1d2439182191162 0x2fa439885930d76 0x20404380770c72) (w 0x1d5436e87ef00fa 0x1bdc2ab85750e1e 0x27de0938bb68fdf 0x9ac0d785e5053a)))))) (q (q (q (q (q (w 0x1c8c10b81b304d7 0x164c36e86bb0e92 0x286e15182a70dee 0x8742c2888504d9) (w 0xb1c45882770512 0x1d2439182110432 0x9aa136c6f70d76 0x164c35d87490e46)) (q (w 0x18e40c0826d0102 0x20404380770e62 0xa8c33c8a1b00fa 0x1fbc14f82a9054e) (w 0x1b7437b85570aea 0x2e6a135c70f0eaa 0x1c3c3aa87470bae 0xa9e3e682d884db))) (q (q (w 0x1d2c4b4854915ca 0x1d3413685751762 0x1c3c13581db03c2 0x1d1c3ee86dd0dee) (w 0x9ac5cc898084d7 0x1d1c2eb8207041e 0x1c3c3aa86f70fba 0x25e451b42078d32)) (q (w 0x125a107c38308ee 0x129c174894512a6 0x215c205837d045a 0x256c2358b9f0866) (w 0x14243a58679030a 0x1d3c28587310706 0x21ba135c6dd09fe 0xdf6154826d8242)))) (q (q (q (w 0x1d4434c875504d6 0x9ac41886e284d7 0x1d343a58731041e 0x1414284850b0e9e) (w 0x83e36e86f709fe 0x1d4c2e987d91302 0x1fec103870f0eaa 0x15260768bcc84d7)) (q (w 0x23b2180c3010ded 0x1dc31c8557949e 0xa6c15486790602 0x1a645dc8593053a) (w 0x6bc44243018ff6 0x1fbe0ee81df0366 0x2ee40b184030b09 0x1c3c103826b0d32))) (q (q (w 0x18e43d488ec9163 0x1d404380770e62 0x25143fd88b0928b 0x9ac18081e10e9a) (w 0x83c34c87550dba 0x6c2103c70f040e 0x8d444285e912d6 0x11ac21988ec8363)) (q (w 0x1d341188abe841f 0x11b4571882304d7 0x151c2c5849d0912 0x1bdc2ba8509036a) (w 0x1d56585874e8603 0xf1a458c59f0e89 0xebc4528a871686 0x137423b89d70a36))))) (q (q (q (q (w 0x142c3a7874d0e62 0x81c36e84ff0a0a 0x4be0978744928b 0x1abc51885531149) (w 0x142c3a7873109ba 0x14aa4a9c74b09fe 0x187c23885270a8a 0x15162f285eb0bde)) (q (w 0x11dc2998bd50929 0x26642538b948bdf 0x13742dd85b7086e 0x142c3a7874d0e62) (w 0x1d3230fc4ff0a0a 0x1a624a9c50512a6 0x48434c496b82b2 0x275e15989798cf2))) (q (q (w 0x275c163817d12f1 0x9cc13b827f0cb6 0x84410b821912d6 0x6d4284829b13af) (w 0x127424f87549437 0x6c10a848b0432 0x2c2a00dc5090026 0x5c3a782150432)) (q (w 0x1224246849d093e 0x9cc5d6861908e6 0x77c0ee81b10036 0x1d24391874d1436) (w 0x5e0da85090d76 0x6c60f089d716e1 0x77413c801b110d 0x824137827503be)))) (q (q (q (w 0x1aec3a48723052e 0x8dc00b401b836a 0x2e40d8874d0036 0x187a00bc509036a) (w 0xab44ec401b8566 0x16dc1e78b968173 0x137450880b90b76 0x25143a7874d0e62)) (q (w 0x1b7427f85050a16 0xc7446341b1840e 0x136c2dd874f1332 0x185c0d5847509ae) (w 0xacc09785e7110a 0x17bc14d874d12f2 0x8c411a82610fde 0x148435d87490e46))) (q (q (w 0x6bc0d981ad0e96 0x1d2c0d885d0825f 0x1b7437b870f002e 0x176c3ec87dd040e) (w 0x1c3c45887470ea6 0x208c27284788357 0x2e435e82311622 0x9dc141828704de)) (q (w 0x15d40da84850602 0x8dc5e342098dee 0x82637b82090ea2 0x2e4180c4ad1671) (w 0x2fac58844758562 0x208c23ac46d08ea 0x122e3a685470e96 0x9aa23ac54708e9))))))) (q (q (q (q (q (q (w 0x1b74387820707ae 0x8243a583d70916 0x6ac38786dd040e 0x13fc3ee86f717b6) (w 0xb0c3a785dd0dba 0x8263a382070356 0x9ae040807d0bcd 0xa1c05c8be50d79)) (q (w 0x29a45b2448b8506 0x1d2c0da848b09b7 0x1d4457183d708da 0x171c2ce85990e9a) (w 0xb0c3a784ff0412 0x1b7437b870f0356 0x7c45d541ab840e 0x122e5bf87528413))) (q (q (w 0x208c29881a90b45 0x17742e844f389e6 0x122c161874f0b47 0x1b7437b85750a12) (w 0x185e3a387dd040e 0x185c3a581b10915 0x6c63ee87470fb2 0x13ca245c54d0b71)) (q (w 0x2f8c3a6834308ea 0x1c3c1eb85471622 0xb0c0d5829f0dba 0x185c3a581b1040e) (w 0x254c3ee85a28357 0xb0c3a786dd0c2e 0x6c63a382070362 0x1bdc0d881ab1731)))) (q (q (q (w 0x146a0d5c70f1162 0xe5452641b189ba 0x13ce2c2869888eb 0x1b7428489450e95) (w 0xa6c4b582728b47 0x6c44f788fc8c2f 0x185c10b461f89ba 0x6d42f7874a8c2f)) (q (w 0x13ca3a3c751035a 0x16bc35e8b2f0316 0x2094041853309ca 0x1d2c13984770bde) (w 0x1bdc3a38751002e 0x2e42c086bc802f 0x137430f82230452 0x185c0ed80168bdf))) (q (q (w 0x8dc118874d0e8e 0x78430b40178dee 0x8dc09787508c2f 0x6344cf412f836a) (w 0x5c09786168c3f 0xf2442b40178dee 0x185e5dd8698825f 0x1d3c2f7874d03c2)) (q (w 0x8dc3a880170bb2 0x9ac0cf40178dee 0x85c108821d0d32 0x1aec3a487230412) (w 0x201c4c585848413 0x1fec2e845ef8d32 0x16e42a6893e8e8f 0x1d560c588a9100a))))) (q (q (q (q (w 0x1f6434c8bf50ded 0x147242bc29f0eaa 0xb6435e84a70452 0x13a42a6854f11fa) (w 0x221e2dd85b909d6 0x129c4a2c3070931 0x6d43a58887100a 0x17643a78857035a)) (q (w 0x1d4c00b829f0e8e 0x1bdc11b87510fb2 0x1a644038162802f 0xa4444280850e8f) (w 0x1c8c30b81df03ba 0x98c13e86bb0e92 0x9fc32d898b0e62 0x1d54104874e810b))) (q (q (w 0x196c042829f051a 0x168c00b827f04c2 0x8dc11982350ea2 0x81c36e86f70e1e) (w 0x174200bc7530356 0x21637b82710bde 0x1d5434c8bf70ded 0xa7c04285d90e9e)) (q (w 0x99410a4085978e 0x2ee404382190e8e 0x62c34c8731058e 0x9dc13f865b1316) (w 0x168c5e3829f010a 0x81c36e86f70e1e 0x5c3ec87530356 0x2ee43ce8678810b)))) (q (q (q (w 0x1d2c398801b1316 0x6e2e785090a16 0x201c4c5868d0cb5 0x2f7434c42098d32) (w 0x22ba11ac6f70ea2 0x137445685b708da 0xa740ed81e10e9a 0x17643a78235053e)) (q (w 0x6c5dc82090ba2 0x1f643a986f70d32 0xe0c28e401b8ea2 0x6e00d86dc8413) (w 0x8d6398880712a9 0x1c3c00b80850035 0x23b200bc1ab040e 0x2e435e8b1109de))) (q (q (w 0x27aa00dc283050e 0x2f8c27180b9095a 0xffc1fc843113e2 0x151c00d8b6511da) (w 0x6e00b81ab040e 0x21603b816d02b5 0x18e40c683850dad 0x196c2c28235010a)) (q (w 0x21634c8bb90806 0x1a645dc886f0ded 0x25c404b86d68173 0x2e414f84030b0a) (w 0x1a645dc80850b8a 0x5c00d87511732 0x81c36e86f70e1e 0x5e38788b10356)))))) (q (q (q (q (q (w 0x164c212812d14a1 0x6e2c9812d1012 0x2160f981ff09a5 0x146c28e84ed1475) (w 0x56e1c68b3c8173 0x94c2db41ab8172 0xc444cc420784ae 0x147211acb6517c6)) (q (w 0x2c52130c4a70726 0x21c30242638aaa 0xa3625286e284fb 0x20121c9c4b305b1) (w 0x6245f043918722 0x10bc47e820e89df 0x173e08880aa8b47 0x14622f7c06902a9))) (q (q (w 0x21543bb461792fe 0x16443ae46398fa6 0x16343b0465b8b1e 0x8e62fc82388d77) (w 0x17e63c984250ec5 0x2e2235ec6cd0df1 0x164452846dd8952 0xb2416683dc8e1f)) (q (w 0x64c05e82388e63 0x1a940a98af2817b 0xe9c20b4239908a 0x1aee2c886ba882f) (w 0x211a3a3c2df0f49 0x243a0a9c84902a6 0x7ec59147498aee 0x13e439e47538406)))) (q (q (q (w 0xc5401c44f98a06 0x18dc1b686448eab 0x165c3c8455f8abe 0x1ce235dc6bb0eca) (w 0x1db23cec50b0a12 0x15cc37f47a58baa 0xc4420447d38aee 0x1472403c58b0792)) (q (w 0x20261c384b10456 0x193a424c9970d21 0x215e1e9858501d6 0x14b2443c6bd0e11) (w 0x2c5aa452d894a 0x22c62a3883c915f 0x243e2cb859b0f05 0x24824a9c5091155))) (q (q (w 0x13fc39e4955884e 0x1f94351496b8a16 0x192c212863a92e3 0xe6619e839892f3) (w 0x1d7a4bfcb450d55 0x1a824cbc6830246 0x49433b49d7967e 0x164c3b249d98e66)) (q (w 0x288e03b86049437 0x28c6339856b0d0d 0x1d163a280f30df1 0x1d8251bc47d0929) (w 0x1656487875d0b2a 0x2df2487c0330151 0xdca51dc007001a 0x1409a4a4d84a2))))) (q (q (q (q (w 0x11dc42c4a518006 0x4b43784a938f42 0x2c2e035814c95e7 0x47259ec3cf029d) (w 0x2e0c3884b4381b2 0x167c50d4b458c6a 0x228e45187849437 0x2c425a4c4a90a39)) (q (w 0x1b725aac4e5056e 0x25643b4422b8456 0x2dc65b7876a8dbb 0x2a8a5bec0330239) (w 0x1e1a551c5750ae2 0x196e32d87650b36 0x5323a3c5770e8d 0x15d437b4b7f91be))) (q (q (w 0x18525c1c7d30e96 0x18560058007001a 0x2e5635485670d41 0x2c003800d0c25) (w 0x2cd611b8b348c27 0x2e5e28c820310e1 0x2e6e3c384250eb9 0x162a509c16b1425)) (q (w 0x11b443b4b9f8a96 0x26360f0898c90ef 0x2542230c42708c1 0x7cc4574ba7862e) (w 0x15c434841f383a2 0x15b437f4bab8d4e 0x12bc3824bad8ae2 0x5ac33a44af975a)))) (q (q (q (w 0x2ede1588a4a9763 0x1e1c3c082c30f09 0x22ce459829a9773 0x2eee1b9800d1791) (w 0x1c5c3518ba90c85 0x21c0b58b6a9753 0x17425dfc69b0cf6 0x2efc3994bc78fb6)) (q (w 0x2f2e1118a5a977f 0x2f3615882ad14b5 0x2f463b1856b0df1 0x1a4a5eac4ad1799) (w 0x18a25edc6a30b3a 0x186a5eec16b02e2 0x2c525f0c2b1055a 0x26925f2c1a9055a))) (q (q (w 0x2b843524be78376 0x2fa610a815f15c3 0x1aa25e4c3731791 0x1c743c986871372) (w 0x2fae09089489373 0x1e325f9c1710c69 0x1aaa5fac5dd0bae 0x167438048919122)) (q (w 0x7843c04bf78de2 0x15ac3c94bf98e32 0x1ec0e64bfb8e12 0x69c0d4822e97fb) (w 0x2f740bb862a97ff 0x1c34043869282ef 0x30060e6869297bb 0x1a9a559cab30e31))))))))) (q (q (q (q (q (q (q (q (w 0x286c3fe4c038b32 0x286e55186908ffb 0x301633a8a2b0e21 0x301e349859f0d35) (w 0x3026378856b0e39 0x1d72605c1690cf9 0x2e143244ba99752 0x112e0b8844a981b)) (q (w 0x303e2cb859f0e35 0x303c38885990ec1 0x19742cf8656981f 0x1c0c2b5878a9823) (w 0x19542ba86609827 0x1be42cf86f0982b 0x3452d8bc8982f 0x2c00386c09793))) (q (q (w 0x5ac3264c19801a 0x5d43364c1b82de 0x284260dcc1b0c9e 0x166c4f34c1d89ba) (w 0x1d8c096871c93cf 0x8841168612983f 0x308e226875e9843 0x5e60b881790c9d)) (q (w 0x5e4315816f0c4d 0x19640ba867682f3 0x19940ba8682984b 0x60411082c6984f) (w 0x30ae1558afa9853 0x3062616c07708a9 0x1cca617c2af0556 0x30ce3868c3193f6)))) (q (q (q (w 0x102261ac3731045 0x10265b28523096a 0x1c5a25acaf11865 0x6a45db4c3393f6) (w 0x30de26e82f4976f 0x12e261cc21f0399 0xabc6144c3b87e6 0x30f60b789fa9853)) (q (w 0x30fe38f812d0ec9 0x28cc40083390a35 0x310e1c3822d1883 0x311638a85670e39) (w 0x18d201dc3130075 0x57403b863b025a 0xabc1684c4782c2 0x26e64dc87849893))) (q (q (w 0x2a3a248c4910a39 0x7843c34c4b85e2 0x1e8c3244c4d8e3e 0x2c0038a7e989f) (w 0x51e0a38b1494ff 0x1cca558c2b11561 0x1f0a628c70d0b3e 0x15745584c5385e2)) (q (w 0x1c422aec2b109ca 0x6040a74b099612 0x8a4254887098ab 0xf8c4884c57834a) (w 0x312416340298052 0x27ec33d491182fa 0x1ec3a04c599296 0xcb43234c5b8c92))))) (q (q (q (q (w 0x239e19b88e6865b 0x290a51cc1d71471 0x89c6104a43840a 0x114e2298ba49843) (w 0x2eda255c4450955 0x6a42ae4ba58586 0x1f7e2cd87de8abb 0x1d1a5a6c1a71699)) (q (w 0x164c43e47478a0e 0x27b621689ec90fb 0x2272525c1a91495 0x167455f489d8ad6) (w 0x1fbe0c987ee957f 0x263259ac5971669 0x176c2bf498d8b36 0x2ede28582128aff))) (q (q (w 0x2bc2442c1931109 0x11142a14af188ae 0x220e28288828a87 0x2682260c58f0981) (w 0x111400d49a18b1a 0x111622789e68037 0x2cd2227c54d13d9 0x8940d549e78aee)) (q (w 0x8960b58a2a8357 0x250a00dc5d70035 0x7e44574943924a 0x1c3403d896483f3) (w 0x13643b549658c6a 0x28ae03d845293db 0x195a580cb010d41 0x18ea59ac6630b3a)))) (q (q (q (w 0x1c4a62ec6350b3e 0x240262fc75713f6 0x256c205490180ee 0x291e1548a4698c3) (w 0x1972631c1250d11 0x319634d863b02da 0x193a633c16d0c51 0x59c344494d929a)) (q (w 0x59c3414c698d56 0xaac4e44c6b8d4a 0x31be0b3894a98db 0x319a638c2ab058d) (w 0x24fa633c94d02ce 0xecc6304c7387f6 0x1cc439143b391fe 0x2336466801c8e63))) (q (q (w 0x1e643bc85070e79 0x31d629e866a8f33 0x31de3b485070e69 0x5dc31e8c0b0d39) (w 0x19fc51e86a09817 0x1d2e3a587150cc2 0x1db251ecc6b0cc9 0x59c33e4c798f2a)) (q (w 0x31f60b6864898f7 0x1da230ec61d0e19 0x29645104c7f8f76 0x2b846004a598532) (w 0x1e8a600caed0d46 0x59c3424c81843e 0x2e143b54c838cce 0x32163028756970b)))))) (q (q (q (q (q (w 0xaa40f08b5d0535 0x19b435586a30d36 0x16ea32dc65b0d26 0x167c3ad4c87900a) (w 0x5cc3154c898e2a 0x2536633894d0cda 0x1dba601cc030d25 0x1daa633c7130b32)) (q (w 0x1a6a645c7130b3a 0x1112646cb5d16d2 0x2d143494c8f824a 0x324611382c6968b) (w 0x1c4a4a3c2db128d 0x50c0564b85970a 0xf3c29a41438162 0x1c343d387329927))) (q (q (w 0x2af60448abc992b 0x1ade35b859f0d81 0x325e06a817b0239 0x47264cc17b0295) (w 0x167c3b1488f911e 0x16455c4c9b8e3a 0x327613e86a09573 0x292a517ca2f05b1)) (q (w 0x292e61b88ad03ea 0xd74169833911c5 0x1b3438f4c9f946a 0x22b40fa8c369943) (w 0x1c54283870c9947 0x25ee128897a994b 0x1a5a653c8a506b9 0x10ea654c6a3088a)))) (q (q (q (w 0x115c3994cab9226 0x1f7222bcb750d36 0x7843c14b7591c2 0x1d6c22886a08f07) (w 0x1d9422886aa995b 0x29f41dc88e8995f 0x144a143b9800a 0xb4c27189f091d3)) (q (w 0x1d7c22886a49287 0x29f61f789cc93e3 0xddc09983b111a5 0x1d7422886a291a7) (w 0x1d8422886a69963 0xf9c1f68a2e88a3 0x1f74659c38307de 0x238c1a18a0e996b))) (q (q (w 0x2382507cc9f05ce 0x18024b1c3ef12c6 0x17fc28d4cb781ce 0x2a9c6298a330672) (w 0x28143484cb99002 0xfc44498b4e940b 0x1fec3ee85cd0b8a 0x1144425853d140a)) (q (w 0x32ee19188e09127 0x200447184df11c1 0x200265ec3ed1976 0x32ba65fc7dd1976) (w 0x2dd43fd48939126 0x9fc0c58b4e96eb 0x15f4660ca050fba 0x33161bb8b749987))))) (q (q (q (q (w 0x1fec3ee83ef1125 0x11f465c8c4a9127 0x32d443d89f09973 0xf9c6608cb9195a) (w 0x224c22b87fb08d6 0x1f741f7884b0fba 0x115c3fd86db0ff6 0xfb41d54cb98fba)) (q (w 0x32e43ee83ef07ce 0x13ca449c7fb1126 0x113c09944f390ae 0x32b242bc38306ee) (w 0xce4506487b90f6 0xf7c53e4cb99002 0x32e423c8cb5193e 0x11ac47083e707de))) (q (q (w 0x297c6574a7d8fba 0xc5c19c846d126a 0x115c40082f1151e 0x11ac3fd83ef11c2) (w 0x27c443d89f10fba 0x32c422b889314fa 0x212c1f88b4f04fe 0x28143fd87dd07de)) (q (w 0x1fec22b87dd0db6 0x200413f887a8db7 0xfc465d887b969e 0x32f44f8884b140a) (w 0x1fec22b83ef0db6 0x1f7422b8cc50fba 0x224e0c68aec8db7 0x28ca457c223115d)))) (q (q (q (w 0x283c49ac801066e 0x1fec36d87dd0706 0x10444f84a0f88ae 0x212c20f8cb1141e) (w 0xfb44028caf08a2 0x10463ee86db0ff6 0xcdc1a1880111c5 0x1fec1c18a5f91c2)) (q (w 0x29f622b87dd0db6 0x1b6c40283371059 0x330c4ad4b4f8fba 0xb643ee85cd0b8a) (w 0x32b423d849f169e 0x2014657853d197e 0x29f44f8884b0db6 0x1fec22b83ed0822))) (q (q (w 0x1f7423284510fba 0x10c420744118db6 0x1b6c3ee8a0f100a 0x21ea207c4570ff6) (w 0x281422b83f11586 0x103c4f887fb1096 0x1fec46287dd0db6 0x1b6c3ee846508ae)) (q (w 0x273416e882c881f 0x119c36d42dd9226 0x251c40b44518fba 0x115c42587dd16ea) (w 0xb742368477195a 0x20142288a5f13e2 0x10443fd86db0fba 0x1f741f68457081e))))))) (q (q (q (q (q (q (w 0x1b6c3ee84650ff6 0x103e55c81e885bb 0x1f743fd83ef05b9 0x104603d8c3885bb) (w 0xd72228c0750399 0x71c43144578996 0x71e5b684a5092a 0x2502233c0eb0c01)) (q (w 0x15ac38045c58712 0x1b6e16e85d08b9b 0x1f762ec85d30f19 0x1e1c3a184450ec9) (w 0x205e63187648ff7 0x20b627c84fd0f01 0x19d2425c1e1176d 0x1c3438b871f0ad2))) (q (q (w 0x1fea2b4c6930e22 0xb7462c4817902e 0x23165ae844490f7 0x251e2e985d50f15) (w 0x1e9c0b080790c75 0x25c434b47a785ba 0x1e9c64a49718d36 0xb744c347a785ba)) (q (w 0x27c62b587e4930f 0x281637d8a5d0ee1 0x2dbc507c62f0d39 0x2dec34e4a5d8ed6) (w 0x1d5a0bcc1790cbe 0x18bc3554a5f94ba 0x2f446478a3094fb 0x27644344b4f8ba2)))) (q (q (q (w 0x21a639d87430cee 0x2d3a5b6c2dd134d 0x323c3434b4f85ba 0x2d3e5a785d30ec6) (w 0x117a573c2dd15cd 0x17343c24b7585ba 0x25d616e89748b9b 0x110a4c9c2dd1325)) (q (w 0x1e5c23b83431226 0x174c2e6899296f7 0x27ea462c8c50f0a 0xb5421d4bb781ce) (w 0x8643e44c3985a6 0xd0c6554c5983b6 0x264a631c79708ee 0xcf45164c958ace))) (q (q (w 0x25c640f8970945b 0x32ae09684450b99 0x202e3a0880b1325 0x107c4058cab1325) (w 0xcf41a188e29017 0x1dc464a87689957 0xcdc0428a2c995b 0xb745ce8018995f)) (q (w 0x32d61168a2c9963 0x1cea65cc5750df1 0x1e0227cc4f9105a 0x87c4a9482d8892) (w 0x1a5c4ee86589977 0x330616e8735197f 0x323e3c08c8f0d05 0x330e39c85750de9))))) (q (q (q (q (w 0x33163bb85750e01 0x331e19e8345136d 0x113261ec0e71879 0x2c74352444d82de) (w 0x33260c2820e963b 0x332e3bc85750e05 0x1e4a666c5750c65 0x1ff44344ccf8fba)) (q (w 0x23145a7875c90d3 0x107c5bd8b9d10d2 0xb7400c83ef0ffa 0x2316471879890d3) (w 0x251a5a7c2dd178e 0x21a41a18b4f11c6 0xfbc1f68a5311c2 0x1db2434c7fd08ca))) (q (q (w 0x159c57349ed93da 0xc6c20f8a0e969f 0x1d5c507c7350ed6 0x175c405897099a3) (w 0x18ea405c86919a2 0x117c3af817113e6 0x1ccc34d8bd10892 0xcf43fe841f1016)) (q (w 0x175c1e4843b0686 0xb74658886919a2 0x175c20f8cbe9017 0x5e422f497185ba) (w 0x27ce16e841f196a 0x19943528c3d0e05 0x27cc16e85d71376 0xf2421d841f12e2)))) (q (q (q (w 0x25c61fb8cd10bae 0x25c432e89dd0d35 0x33442eb880b07ee 0x202e16e8869083e) (w 0xc143ab8c771959 0x27763ed899292e3 0x277439984490ebd 0x1f6c4b888c511c6)) (q (w 0x62462c7fd060a 0x1bec0738163010e 0x1a7432f82dd025a 0x27760ed87a292e3) (w 0xfdc3ab89710e69 0xd0c4058c63118a 0x21a461c843b067a 0xb7465f49718792))) (q (q (w 0x19940b786a4987b 0x31de16e845f0892 0x286c665844d1829 0x175c61e89f318ee) (w 0x25c43fe841f07ee 0xcf41a18c63118a 0xf244348c390876 0x32e43ad480b9016)) (q (w 0x1f743dd878c90d3 0x205c5bd8cab0efe 0xfb452988e10f26 0x202c3fe841f07de) (w 0x238c3c647bb85ba 0x24f435547dd8892 0x1d943c3831b0ffa 0x1f7240bc2dd0e86)))))) (q (q (q (q (q (w 0x107c40b8bfb18c6 0x30e446f87430ffa 0x10ec1a1880b0ee6 0x29f23eec3c90f76) (w 0x1d943c3831b083e 0x15d438448178e86 0x1dcc20f89f318ee 0x1ec3de48c58e86)) (q (w 0x192c26982190dde 0x23145fa8cb5025e 0xd0c561877311be 0x318c3bf87430a0e) (w 0x10ec3ee83f7102e 0xf2440587bb1872 0xb7420c46ef8ffa 0xb7422f87568833))) (q (q (w 0x19f45b789a68f77 0x29723dec2dd0ed6 0x5723eec2dd08be 0x14fc21e415d85ba) (w 0x202e3cb84770686 0x1a9240bc2d31511 0x261a462c69706da 0x25c61d1893d8b3e)) (q (w 0x2efa4c3c5750df5 0x297c3ee89a785ba 0x1d045b98bb88fbb 0x10f24f9c5db106a) (w 0x306c1168a2d07d6 0x269c4f987dd1816 0x14342d0841f14be 0x1d8a3eec2dd0032)))) (q (q (q (w 0x269e52f85db13e6 0x1cf23efc1e10fbd 0x1e024f9c7410bb2 0x1d7a52ec7850bb2) (w 0x1d0252fc7630bb2 0x186a53ec7350bb6 0x88c544c9c90bb6 0x17643524b6f8452)) (q (w 0x176c3b54b738d52 0xb7400c81e11146 0x1d8c2ed8756977f 0x1df42ec8778982b) (w 0x32e63cf82d8995b 0xdc62ec83710c91 0x28c44068461103d 0x57265fc5f10b9a))) (q (q (w 0x202c6554ccb81ce 0x7845334817902e 0x2d4420f87bc94cf 0x1f3463f4cd18dde) (w 0x20344dd8c1298ff 0x10d450749bb85ba 0x205a507c6ef19a2 0x1b72668caa10872)) (q (w 0x20dc3b8859f1016 0x1cd4668876d09fa 0xb743778a0f16a2 0x1b7463f89988dbb) (w 0x1dc466888370eda 0x167c3778a0f16a2 0x1f7437746dd85ba 0x1a0a3eec6dd08b2))))) (q (q (q (q (w 0x283e0b586770892 0x167c22f8b5d1952 0x116441b8cbf05ba 0x1f7636e841f0fba) (w 0x107c22f8a7b02f1 0xf2420683110f5a 0x107c4d382dd08b2 0x143436e84590b42)) (q (w 0x1bbc21c87b10dde 0x31dc66047ad8fba 0x116441b859f1376 0x1f7421c87b10f5a) (w 0x1eb636e86ef083e 0x117c22d8a0f1189 0xb7422c88370fb6 0x107c405843d102e))) (q (q (w 0x11642cf83c90dde 0x30f221ec7ad0dba 0x116441b87db18ee 0x2a844cc87b10f9a) (w 0x1b743d6843d0872 0x10f6377841f0b3e 0x107c22f816b0d35 0x19ec3b187570bb6)) (q (w 0xb74377843d16a2 0x1eec0b7869a8dbb 0x19743b187570bb6 0x107c36e84390f62) (w 0x10f621e86ef16a2 0x117a36ec3ef0f79 0x29623d6c2dd184a 0xdb461347bb824a)))) (q (q (q (w 0xb743d6845f08b6 0x1774647873c88bf 0xc0423c445f88be 0x1b74161845e8f5b) (w 0x10f437783f7083e 0x2d94256886888bf 0x1d7c60c8449050e 0x1d5c1618be50562)) (q (w 0xf24557845f0e66 0x1bbc21e854707de 0xfcc37789990fa2 0x296433b445f887a) (w 0x1b7616e859f13b2 0x1eee16e859f0f75 0x19ca3dec5470cfa 0x19fc34184490aea))) (q (q (w 0x1ef42cf86dd0f76 0xa7c2a383ef0586 0x5d41618c228dbb 0x1ccc3ab865d0cf6) (w 0x107c4058aaf0dba 0x1bbc2a383ef0792 0x266422f843d07ee 0x10f6377843d07e6)) (q (w 0x2f1a22fccab11c1 0x15a236ec2dd0f32 0x251c6674569887a 0x19dc0b386588ddf) (w 0x1ee616e87b88f77 0x332a36ec6ef0db9 0xfc433587bd82ce 0x2ca434487090246)))))))) (q (q (q (q (q (q (q (w 0x2c6422f86dd0b22 0x1b762b48b7b087e 0x127c1f8899d0cb9 0x1d8c3ad875f0df2) (w 0x117c37787db0dba 0x10fc58c856916f6 0x19040da863288bf 0x10fc1f7845e8ad3)) (q (w 0x10cc59682d8887f 0x268c206442f885e 0x324a206cc390792 0xb74502445f878a) (w 0x57e16e815e8dbb 0x1c3438b89f10de1 0xcf420647dd8e3a 0x10361e483f70876))) (q (q (w 0x248a3f2cc450fc9 0x10bc38986f10ad6 0x1c3438b8503087e 0x174c3f2843d0e3e) (w 0x1c3438b871f0e3a 0x10bc20647e5887a 0x10ec65a8964881b 0x140c18d83ef0e26)) (q (w 0xb7438687170032 0x205e4c387689017 0x231639a85d70e85 0x103423c89131015) (w 0x1c4421f87e5087a 0x27b43b9440d887a 0x202e5e888748fcb 0x10f420686ef0fb9)))) (q (q (q (w 0x1d7c16e880a9247 0x103449187650eba 0x1c345ee86249017 0x1c64389831b0dfa) (w 0x1c441f7870d0e2e 0x1036206843d1016 0x318c6528c450ba1 0x1ff4206843f14a6)) (q (w 0x10f438f871d0ba6 0x86459b443f85ba 0x10fe1f7843e8ba3 0x28b42698c590031) (w 0x189616e83370686 0x15d431284490e31 0x329438a86f10e26 0x10ec21e870d0ffa))) (q (q (w 0x103421f8c630792 0x2fd43d28772881b 0x10fe03c86348877 0x1a4a312cb510819) (w 0x2982230c70d08c2 0x1f7438846fd8872 0x10f4389871d0bb6 0x118438b47a58c4a)) (q (w 0x1bf421e86750e22 0x1894389840d0f4a 0x2f741124461887a 0x1c4c38880190d26) (w 0x189416e843d0cea 0x11341fa8656844b 0x107c65c87190d26 0x189438984610e1a))))) (q (q (q (q (w 0x10f44cc84370872 0x57a112c40d044a 0xb743f4440d810e 0x10b42188cb8887b) (w 0x11860738af0889b 0x1a8a312c9490c65 0x8a445746fd9676 0x1f7652d8c348f4b)) (q (w 0x166e16e859b144d 0x1fa62b585710f1d 0x1fa438285650e0d 0x1d0c28187869017) (w 0x58616e8160915f 0x58a231c2dd08c5 0xb743e7416385ba 0x106e16e841a8f9f))) (q (q (w 0x116a22ec2dd08b9 0xb741ed445b85ba 0xf7616e83dc87b7 0x10721ecc2dd07b1) (w 0xb741a9441d85ba 0xd5616e835486a7 0x1b7a1abc2dd06ad 0xb744a546df85ba)) (q (w 0x251e16e8a089247 0x62486c2dd1219 0xb74510401985ba 0x21d616e88749297) (w 0x2e324b2c2dd16d5 0xb74260498785ba 0x1c3e16e870e8983 0x26024cec2dd1341)))) (q (q (q (w 0xb745f4498185ba 0x256616e89589343 0x311a4d1c2dd1751 0xb743a549a785ba) (w 0x26ee16e8c6e8e97 0x1cc225ac2dd0969 0x140436d42dd85ba 0x1e2416187908e63)) (q (w 0x1d424ecc5dd0bae 0x149447646ed8dda 0x1a12292c38307de 0x1d840c286a70dda) (w 0xfbc23584030cce 0x14961ff83830a4a 0x1e40c584550ccd 0x149439f818d0c8e))) (q (q (w 0xfbc3a846ed8d4e 0x27c40b286ec93e3 0xcb422a86a68ddb 0x4bc333822d0dd6) (w 0x14944f8846b0806 0x320c353432d8dda 0xcb409b84030a4b 0x4dc6648684826f)) (q (w 0x4840af41378c12 0x1582376c169065b 0xb0c0d384b1050e 0x11e42528b388ac3) (w 0x134a4f8c4ed09be 0x67419383490096 0x6f40478091005a 0x88c01e83730476)))))) (q (q (q (q (q (w 0x12c44f082f9045a 0x146c357851708f2 0x14c447e88ed13e2 0x100c1ff83ef0a6a) (w 0xf62e083d8805b 0x12e2c284f30d21 0xf437b88ab1061 0x8b43db8aed0096)) (q (w 0xffc1f7850d0b86 0x137c28d82190806 0xfbc23c86e313c2 0x24647688fd07fe) (w 0x1abc25284ed1671 0xe8c47e88ed0122 0xb61f7883d005a 0x2db2048cb810de1))) (q (q (w 0xb6c1ed41bd8852 0x21c4162893e85f3 0xb42c183ff0d5a 0x160c47e88ed10a2) (w 0xc6c0de44ed805a 0x160c37184ec837b 0x88c05c402d805a 0x20f42a58bba8173)) (q (w 0x13ce16f835689db 0x1b8e27080850a35 0xb609b83f90059 0x29aa37bc9651809) (w 0x13b4514847915da 0x86411682290d5e 0x2e416c812f0686 0x4dc2e180191586)))) (q (q (q (w 0x11941ff83ef07f2 0x3ac01e402d805a 0x13b62e083da826f 0xf6a418c31706a5) (w 0x21c62e0885185be 0x22ae38a81cd0eed 0x1a4c1d384291295 0xb0c34d866d0d56)) (q (w 0x19ec494865c93e3 0x6140c5802d13e2 0x27ec5bb492982ca 0xb44f88a0582ba) (w 0x1c42504c165030a 0x3ec33549299252 0xe9c50480e90c9a 0x62c0c289f11252))) (q (q (w 0x5a07dc2c3005a 0x58207dc0fb07de 0x229c350492980ee 0x28262e1821293e3) (w 0x2982507c37b14c1 0xee40108363066a 0x1fa42578b9905e2 0xc8c23e8a769443)) (q (w 0x1fa451082f114c2 0x191a510c4af1732 0x199c1bd87890f9e 0xfdc530876f194e) (w 0xbc43f483ef07d2 0x2e642578a211002 0x1fa41fb8b989443 0x1e40b68160944f))))) (q (q (q (q (w 0x39c510873f14b3 0x2982535ca270cce 0x29ac3238a7b071a 0x12bc5cc87e9094a) (w 0x29ae09187bc895f 0x25f258cc0870031 0x17041f7876f02de 0x288439f8b990fd2)) (q (w 0x12bc3c48a270cce 0x2241b144af9756 0x25f630287608fd3 0x582510c4df14c1) (w 0xe5a513c07702e2 0x172c2624397866a 0x2dc2fe4b3b8b8e 0x7fc49c40b78782))) (q (q (w 0x138459141ff8d5e 0x12be25787048783 0x1e242fec4ff0db5 0x2dde25786da96d7) (w 0x116a5bdc50b0db5 0x175c36d4b818bb6 0x12bc2ee85fc971b 0x30a41138afa9733)) (q (w 0x42408580d90152 0x8b45cc87888213 0xcc08789109733 0x303c3758b990152) (w 0x191c3338061009e 0x2ea61408afa9733 0x2ea25d5c4490e7d 0x2e6409a4ba9850a)))) (q (q (q (w 0x1d825ccc685018e 0xcc058836712ce 0xacc57d87910bae 0x1a45d482c70556) (w 0x303c1b18baa92cf 0xf2416c8307095e 0x2bec06c82ab18aa 0x8b411380a30f12)) (q (w 0x1a14034806b12ce 0x2bec113890e92cf 0x4240a582af0556 0x58a084c68512ce) (w 0x1c6c3b0890f825a 0x2e64084807501c2 0x5c40b586670c8e 0x4260b286a702de))) (q (q (w 0x1e3c05983671701 0x52c144841f022a 0x1a41578c2902a2 0xdec5d549678442) (w 0x56c35d82d90f12 0xb1c05982b3061a 0x36457d82270066 0x259c5d484af01b6)) (q (w 0x52c0198c2a9733 0x259c5d48b99023a 0x5146488afa9733 0x2bea5ddcba901b2) (w 0x47401980a118e2 0x259c5d48b991776 0x5c40b586470d0a 0x259e08481650d4e))))))) (q (q (q (q (q (q (w 0x4f416380a10239 0x237c059413d8282 0x2e6603a81628283 0x5545ddc11b0281) (w 0xabc6148119178f 0x2bea5f4c22100d2 0x2ea4155813f16fa 0x1aec1b08baa96fb)) (q (w 0x26c0528ac31332 0x36408e8155006a 0x8b4113878915f6 0x2ea409e8b7d058e) (w 0x5ac323868517d2 0x4240b284af02e2 0x1a9a084c6a712ce 0x426084866702de))) (q (q (w 0x58a09ec0a302a9 0x8b45f84967810e 0x1dec25788a095f7 0x228621a86bb0f72) (w 0x1e3c3c485d916ed 0xacc04b4b7d8d76 0xe1439f84fd16fa 0x4243b78a4f11da)) (q (w 0xc444504b7d8f12 0x2df4630846b060e 0x1e242ec870504fe 0x23b4074878f15f6) (w 0x293c35388e10ea2 0x4243b78165095e 0x5b435340e98cce 0x149433380e90c8e)))) (q (q (q (w 0x191c0b486a681d3 0x23bc342812f045a 0x1dbc0b288a908d6 0x1dbc2e280e90212) (w 0x2f62292c0e90212 0x2b9c3c845c5886a 0x1bac27f871b095e 0x2502375c5250f12)) (q (w 0x11ac1cd8403151a 0x1bac401852509de 0x3a4084876f02ca 0x228620088048a4b) (w 0x1dbc07486eb0a4a 0x13f436d40e98212 0x53408b80b28213 0x14960d384bc822f))) (q (q (w 0x3202375c0871715 0x27643c74a8d89fe 0x165c36d49d98bb6 0x13741708c868b2f) (w 0x29942548a2e96fb 0x2e2e16982d70712 0x107254fc393153d 0xcdc1954ba98636)) (q (w 0x2b40268a428657 0x2b6451a4bab86c2 0xb6435789de95b3 0x4da1c0c381114a) (w 0x121c4024137874e 0x2fa6482893e97b3 0xf24d8c4311361 0x1e41a9403d874e))))) (q (q (q (q (w 0x2a462758a9097e3 0x1c425fac07702bd 0x2a1a43dc87b140a 0xcd44df4a0589ba) (w 0x166436d4c23899e 0x32bc0fa85ba984b 0x78a613c4eb115a 0x1d0a0f1c31f0bee)) (q (w 0x11dc3cc431f8baa 0xe1c28d45f789f2 0x30d63ec86da9857 0x31ca219c4331615) (w 0x57a585c8a911de 0xe340594c3d80ea 0x15dc3804c4580d6 0x94c5004c478e9a))) (q (q (w 0x99e133821084a7 0x2e7a4e7c0cf139d 0x175436d4a018506 0x315601181be973f) (w 0x98a62cc8a109dd 0x129c58342638352 0x1b6a631c805085a 0x5fc58545038a06)) (q (w 0x15fe13f857e9617 0x125c637c5ff06c5 0x31c628286da892f 0x1aa23e4c5090f91) (w 0x13742dd48299052 0x18cc5f5867298ef 0x5940c681850d22 0x31fe19b835c97d7)))) (q (q (q (w 0x2b0a640c3410299 0xd841b18c83860e 0x323e04386e8990f 0xd841b18c8308d5) (w 0x1d4647873d1907 0x191403b86e8991f 0xd9c3528c8f031a 0x10d410786ee8dd3)) (q (w 0x2d443774c8f88d6 0x28f422a4c9187de 0x1152649c4030cca 0xd9c64786e918d6) (w 0x11ac45086ee88ab 0x11561b384550cca 0x83c22a86e91925 0x11aa22ac36708aa))) (q (q (w 0x115435246e99922 0x1db41b386e90e9e 0x1c0c57b8cca88ab 0x5940c586650d4a) (w 0x11563b68455030a 0x1ba63c384290d01 0x1d3e1c2840115a9 0x19b433d862f0ce9)) (q (w 0x31ae1f88a2895ab 0x6432d86cf00b9 0x86410981db09a6 0xd7416d8019002e) (w 0x3a4311465b870a 0x265c3af836901fa 0x13fc42c82b50d4a 0x31ac1ae82db0cb6)))))) (q (q (w 0x5c00c836100ea 0x8b41f889410686 0xe143a789a90c3e 0x4b438c40fd9006) (w 0x16cc496465b8ebe 0x15c436d474f8406 0x2bc0c38a389007 0x2ad44cbcb89015a)) (w 0x642848705036a 0x1dec1798361009a 0x26c36305e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,1753174),(12,46),(13,73446855664506345412321311),(14,515043509127709532471063355532),(20,13826056343),(21,127558852821160),(22,1121528813466951794),(27,954875282531164297),(29,92369178402950),(30,581027579957010454),(33,1226677109833320969141501487879933566155636742),(37,14362542103),(38,40214035465585273880850960321126219818),(46,1450038),(54,62871706577759590912499848),(65,1139544311555596466),(66,129206173704365),(71,13825605775),(72,8486150852729767329839),(74,98967925956662),(75,16980254908),(78,136904298864847),(91,16617236399593237087901235419493253126),(92,1121528812595183789),(94,282270278373146871828672757766),(95,8892375600151817486536),(96,8117414157133615882380),(110,544757697290793403921059741836),(111,121508719665298),(113,130307833077937),(114,1728663),(116,16241279009),(125,1121528813467213953),(126,8301967175609681649809),(132,576527830432489551),(139,4462645149058349939759838223540364),(151,132505983910064),(152,1278107),(153,123709286916303),(155,4759777935007829909529),(156,111611974123661),(158,544756790596415182150296567953),(160,8154253602084701175944),(161,62871116281940435107168392),(163,9335151511563211866289),(169,133604488110110),(173,132505379938449),(174,17594266632214),(175,17594266632206),(176,17594266599438),(177,17044175241230),(187,85771571437601),(188,123155504037921),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,99515601338502),(213,1121528812594897041),(216,1139543212648169648),(219,10847144907794660253702),(220,623993417178057513059625566343),(221,11275657350),(222,4612167953620597694493),(223,15436406918),(227,9298280541963685781730),(230,481917598943272974),(241,262466865186225998015146319882),(242,10994736881380184383498),(244,11544125578),(246,103365905481785),(249,128105185681579),(252,130304208887976),(255,1121528813870252205),(259,139104060121269),(260,1085495068646301872),(263,1121520016233332893),(274,133605495595214),(277,1085494517682217105),(282,9335174031207529119901),(284,133606769811486),(286,12081062034),(287,16241819827),(288,16241811602),(297,136904768463029),(300,936862535235272838),(304,1085494517279621265),(305,9335174029561348718773),(307,35969601673966852600356906),(309,122406174417886809864421391),(310,4243021385370123362333),(318,3357663238224448061471),(326,1121528814138876129),(327,16711778457),(339,1094503917571178700),(346,909366),(353,16980582641),(360,851274898848587915),(366,117655663566870),(368,1139543212648112304),(369,936862535436583047),(370,14462706768234112671750),(374,2393596696664114799487050347438107),(375,8892398125847945208020),(378,129758144512172),(380,109409326522390),(382,73450730012249808406995078),(384,9187577554025263235241),(386,138555109933185),(389,8966203117640938758375),(396,53199119357155448965939336),(398,127007620407462),(399,1135020364452995150),(400,12175328519691929477130),(405,121509860958346),(406,265729972281516046),(422,76171477315286115515269330),(424,1085470876638642321),(425,495439944778072078),(426,495439944778039310),(427,495439394686681102),(436,1094504467595583690),(440,9150233649832362909775),(441,98968060395688),(442,132503232192566),(446,4612203964823819771933),(448,75264524664632913168072911),(456,1139534415615631505),(457,1085495617529675945),(459,8855446076609906958536),(460,8265136755452319170704),(461,1080981022584717456),(462,1080987069898670224),(463,932325396946477086),(464,72543814313632103021019278),(466,563016481593065532),(469,76473708765686172778922184),(470,12470404365078758055954),(471,132506990485680),(473,614088989947994790009343574168),(476,1089989321216409735),(477,563012083009683516),(480,9187564045425672847533),(483,133605831123122),(491,1139547611231772903),(492,64877025181718),(493,64877025083414),(494,531472590289027094),(516,5132066197314019215469570044534936),(518,355810211233259546),(519,114363102232747),(520,4169446089253156413457),(521,4722929499351238410332),(523,517963990765592607),(524,549489738181656602),(525,549489738181591066),(526,549489187821797402),(535,76171219020334487509377181),(537,68009641239055374371422353),(541,138554573062273),(542,247715573772001294),(543,648561780943216655),(544,63228026216470),(546,481935743771074586),(547,576514084456497184),(548,549504033309335631),(549,3579078210303417303057),(550,1139543212648308957),(551,76473524289237686672859340),(552,644073574545883183),(553,463918595744325646),(554,1080934836585889873),(555,8744815161659289624774),(557,70375254491216),(558,53332488618016),(559,133605495578802),(560,2914833287466285522969),(561,70375254392864),(563,4243142982560129671193),(567,4243237584543737667631),(568,194620672491619),(569,194621209395299),(570,1085491220019650705),(572,15705358563),(573,16242229475),(574,16242262243),(579,139104395845833),(581,1139544311153205436),(584,8892371089404491858087),(585,1085494518957547689),(587,70126220951338424833982641),(592,1139547610761625781),(593,1085494518957662409),(597,436899197137412125),(599,16241320050),(602,927767363909312534),(608,316950432936937920507253448730),(609,9298212923638247186507),(612,36876296263881447094837295),(621,5132066197312469211528637899882534),(627,1058460825156141226),(630,70924339036182),(631,123709823328401),(633,4058747614811778531342),(634,9298244509316563935374),(635,103915124400158),(636,131957100494959),(641,576527830432440399),(657,16309305557),(658,1117024664621220021),(662,9187573055923731357903),(671,1139544311555875029),(673,517967289569173526),(674,11327998198126752551818059643479550248442963230754),(676,117570471175457090184601610),(683,136904298438801),(686,1139547061408850093),(687,1080977169931051089),(688,136905439977641),(689,138555110105268),(692,1035907082286850064),(701,4722929499351439794280),(703,4464643554371925631001),(704,1139544312226742453),(706,117657944973335),(714,16242262139),(715,576525631207882843),(717,481935743771099215),(721,9187564039927443488925),(725,4243165518152532975645),(738,1139534413400637597),(742,136355146293354),(743,62870046267198069988769932),(744,7600855774674599403562),(751,14351864145614343323654),(752,36876480744838482845556778),(753,14499438098204019736582),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,13825335350),(759,66497856833787026402869393),(760,136354475204704),(763,1094506666081763439),(764,1135043453593067613),(765,80273610948638),(766,576527830432489519),(767,11879637135),(768,517946396499173398),(769,1035926881885814886),(770,409860003831472142),(771,128646484713515),(772,136905372737745),(774,69517477865425720410857519),(775,127008761258150),(777,1080962878159519856),(778,810742502202245148),(779,76171514199765411257778348),(781,1116991675178483832),(782,927803652155326496),(783,123709823770769),(784,1053922586415644778),(785,391843406298734618),(786,5313018107287874822170),(791,414381198463688735),(792,8375353294700285845542),(796,131957100691567),(808,810742502202212376),(813,131948911779867),(823,1090000867430719627),(838,544965794837291033),(854,76473745663681218024734920),(855,1121528814205984976),(857,80273610948662),(859,80273610948731),(860,927840490828922958),(861,16913416315),(862,68725986738208),(864,80273610948698),(866,1008886590141939808),(867,391845605254864921),(869,517970588104056911),(870,68725987041312),(871,47833453879327),(872,139104932864221),(873,1135006073687965820),(875,1139547610023592096),(877,70376932425838),(878,9150593937253400952928),(879,68727597850734),(881,1085496716772851885),(882,1139544311153000629),(883,74962367014719950362837190),(884,9298212941231439978587),(885,4058639521273291857951),(886,265729422391386126),(887,138555110064257),(891,85764054704142),(894,128648162664478),(903,601692661014597148005957599258),(920,576527830432440423),(930,117653784223767),(931,3800470679781707800623),(932,391843957598208031),(933,8486466129998759378976),(935,130307833176253),(937,1121528813870096557),(938,1049431081818857606),(961,8929278036664350269483),(970,1008885488952279089),(971,8966180598543021744334),(972,131956832059503),(973,14228791500),(974,126457662529583),(975,139104396075209),(976,16108011631),(977,4058499894839557218321),(978,132503232192683),(979,7600707109152417374230),(980,1058459725644046478),(981,1008859099196284955),(982,9187577555674530676905),(983,1094503917638443206),(984,14430077081),(985,35667554695511681882382361),(986,126450682552347),(987,133605763907630),(988,576527830432489575),(989,7600761203478323535903),(990,247715023881977881),(991,4722911482203211235383),(992,14228791499),(993,116562125701262),(994,116562259992721),(995,1094503917571096746),(996,463901001410535466),(997,968387729405624455),(998,133606435250377),(999,62128916733969),(1000,1917051),(1001,15436013655),(1002,391843406298734606),(1003,8389615670),(1004,16644751479),(1005,16644882551),(1006,9335174031206992150696),(1007,3948044634570407501871),(1008,9298276039463032791218),(1009,36574359983911165934223398),(1010,9298240005718076661856),(1011,72846340956976084891861126),(1012,936862535235281035),(1013,436879402505281550),(1014,12416606354),(1015,247607957310063223079140941863),(1016,1139543212648366288),(1017,1040449725315334286),(1018,1139547611231568050),(1019,103914385932346),(1020,103914385932318),(1021,9298212968720438624282),(1022,2064507),(1023,1134987379708313724),(1024,1040449725382910154),(1025,576527830231138359),(1026,139103322218696),(1027,75264635291046463315312792),(1028,1121528812259319953),(1029,16644980855),(1030,136353267245134),(1031,123709890470041),(1032,14362271774),(1033,508933149326360590),(1034,8301755493230639169590),(1035,126458870554720),(1036,14315123807345938333762),(1037,15100747895),(1038,136347428249630),(1039,16643973150),(1040,131955220668446),(1041,1139547611231699122),(1042,1094504467595583658),(1043,1139543211977187537),(1044,138555109154846),(1045,968388282987126926),(1046,72544182802608279392100431),(1047,9298172437973059895374),(1048,914291202865094670),(1049,626464157735231702525732356240),(1050,136354475286558),(1051,136355549806721),(1052,1139543210634641553),(1053,136354475286582),(1054,1099011914909532372),(1055,1135039057694302232),(1056,68009899709672679297040544),(1057,4722929492202801815581),(1058,131957099716638),(1059,126457662529566),(1060,113253321924623),(1061,3947959048583220944910),(1062,4722911482202070376473),(1063,1117019166458519654),(1064,531481386717667350),(1065,132505111175335),(1066,131957099716711),(1067,9335147004664445804751),(1068,16108044399),(1069,4612217503663067455519),(1070,128657893744736),(1071,138553498763357),(1072,129206173802669),(1073,9298280541963685331113),(1074,8301989711201145553064),(1075,4501487472134567878682),(1076,15436013658),(1077,136351858401432),(1078,33249260316405307319509009),(1079,517946946456313882),(1080,581020982618742806),(1081,126449877377063),(1082,68727396507755),(1083,68611041800172726217302071),(1084,113812742193233),(1085,85764054704150),(1086,4722929492202868924445),(1087,4353949547791886106646),(1088,35667554893671714754256918),(1089,481917598876090382),(1090,2028404386284037923462673126735878),(1091,138544975101984),(1092,8596759265629327753272),(1093,1135043453391888414),(1094,1139539913106628796),(1095,455612715245090992391564951686),(1096,1135030261869674529),(1097,1013423176660934671),(1098,123615100291544634567647238),(1099,936862532081139847),(1100,37783433413511580656222258),(1101,4501523500931586908202),(1102,544983387358937113),(1103,73753441059932999191552022),(1104,139103322218649),(1105,136355146301483),(1106,132505379938511),(1107,4058747597217444741134),(1108,15101141145),(1109,8634112110488679997454),(1110,1139543212648317098),(1111,1135035762783256687),(1112,9335174031210079502548),(1113,76473561092592257751924762),(1114,1139543212648267957),(1115,132503232192542),(1116,36876591447815424003498039),(1117,4169459582458711384078),(1118,136355885498548),(1119,4353683833214512390169),(1120,4464643520833666670617),(1121,139104060407989),(1122,1135030265225158734),(1123,1085497268072218825),(1124,136354475983053),(1125,1135030814645682332),(1126,62870636630567371377090700),(1127,644064778452729887),(1128,1040445877025054862),(1129,8966131047950527881366),(1130,15906537681),(1131,1013428127551553686),(1132,1040449725315760270),(1133,114363102093451),(1134,14832730312),(1135,1810641),(1136,15101255884),(1137,9150670557827942711496),(1138,4501523517975896342554),(1139,128657693171867),(1140,133055336538247),(1141,1085497267669557417),(1142,16711950540),(1143,123709890822301),(1144,98967590600758),(1145,4058639506978097152017),(1146,35667370430758769427669039),(1147,481935193277063182),(1148,1135043461982617789),(1149,136355885326525),(1150,132506252378321),(1151,136353804820632),(1152,4169459582458443063313),(1153,123709823721632),(1154,16980476117),(1155,9298276039463032750258),(1156,4353895502396998934550),(1157,1139540463198052540),(1158,563017031751745646),(1159,409860003764289550),(1160,6789194545029046280331),(1161,133605831188693),(1162,118211594494102),(1163,79168461332495),(1164,851247403742085146),(1165,4612231017210728341529),(1166,1085496716772876464),(1167,123709823754385),(1168,576514084792131616),(1169,265729972281516054),(1170,16242073746),(1171,1099011915513651410),(1172,211686776753012753),(1173,139104597278893),(1174,1135037413930541228),(1175,66528239034471),(1176,132506990739625),(1177,623996742093032377856596467912),(1178,8634116679520457720015),(1179,109412682498185),(1180,1121528813870252208),(1181,941365025686413327),(1182,414381199000559647),(1183,1085491220020101280),(1184,15101165721),(1185,1139544861915750605),(1186,127558852616358),(1187,576527829895405623),(1188,355801964828901393),(1189,414381199000559645),(1190,85772108693537),(1191,1040449725517127830),(1192,563003285842771994),(1193,463901001410535438),(1194,576514084724539421),(1195,262466865186225991416331452422),(1196,576527830633791591),(1197,123709354016928),(1198,1139539913509298381),(1199,1085491220020125856),(1200,73450914556265487358607560),(1201,9335142496116680614097),(1202,702593979610554382),(1203,355810211166109718),(1204,1121530463943221474),(1205,131955220668463),(1206,1013430876867518624),(1207,16107036726),(1208,950310105017442335),(1209,576529478290464800),(1210,121504625598496),(1211,132506788487198),(1212,1134986277444886544),(1213,139102986346675),(1214,8928737574470683975694),(1215,138544975421470),(1216,576529479699906619),(1217,55616491349509745386070151),(1218,515045623493308057539496787994),(1219,265742616665235481),(1220,562982392370028573),(1221,139103322103961),(1222,3948013091778883608607),(1223,1139544862318362829),(1224,133606435250389),(1225,576529479699906651),(1226,4612235490020875804698),(1227,596749970715918012992757792902),(1228,139103053611165),(1229,1139547611231781084),(1230,563014832325795950),(1231,1013430876330262673),(1232,594254744244984044893325443086),(1233,1053921484755820576),(1234,9150666051479267508390),(1235,648544187012341782),(1236,123705595469969),(1237,62871485144761566481203340),(1238,114363102478471),(1239,12685041810),(1240,9335169527061703041229),(1241,9298244509318174605513),(1242,103915124400182),(1243,70427603630808318149271692),(1244,9298276034510532313135),(1245,265729422391451670),(1246,74962293209726507833467080),(1247,1062978719843991756),(1248,932325396946477110),(1249,76171292834334579537576138),(1250,15638102220),(1251,1044962122311327951),(1252,1008905284121591904),(1253,3357699267022003896351),(1254,9298276039463033012434),(1255,14363025563),(1256,4058765631409378418702),(1257,62128917282895),(1258,88517128732688),(1259,62679277158430),(1260,133049564938337),(1261,1085496717980852429),(1262,6309281895559110844433),(1263,8671005660219488985293),(1264,71032878418060948539039944),(1265,544755278406032920444406988938),(1266,6936804533563976482933),(1267,4243192539750297198647),(1268,1117020815726657748),(1269,9003105611338009460948),(1270,8855491120847081283680),(1271,1139544312227045589),(1272,69517293159261214494408718),(1273,1117024662808698958),(1274,5838848023),(1275,117570471193471488694116358),(1276,1085491219280551951),(1277,409860003831472150),(1278,4612167936026263920666),(1279,4353895525489226407958),(1280,136905507012789),(1281,436866758121570326),(1282,9335137998013873062076),(1283,4501442453732627988506),(1284,580990743364321294),(1285,136901614207006),(1286,132506990543009),(1287,1121514518742687889),(1288,132506990731433),(1289,3579078225698190778397),(1290,8265069165717538734161),(1291,139104597278881),(1292,8523413693231168536710),(1293,15771557918),(1294,995409880751382670),(1295,101716369547318),(1296,1121528814273126615),(1297,3357573159633824243729),(1298,544755279439118145865691332752),(1299,436875004458745873),(1300,1035945575999725770),(1301,3800421136337515962385),(1302,132505983885488),(1303,76473708761179823500034248),(1304,136349911801884),(1305,8634116676221453066444),(1306,1053956675907190982),(1307,1089999768255258790),(1308,128103306305670),(1309,810742502202146832),(1310,1080949682677350433),(1311,8375371313497647243314),(1312,123709823779005),(1313,130302598029450),(1314,1139547061408858332),(1315,4612231017210325721117),(1316,8560329696078256980112),(1317,9335169527061703123170),(1318,134702188298408),(1319,123708816728209),(1320,1269895),(1321,123709890945181),(1322,123709823778973),(1323,968388282986668167),(1324,355801414670401553),(1325,124806650757288),(1326,1117024664687747178),(1327,136355549028442),(1328,16711868620),(1329,1139543211641512097),(1330,8892389116998885998797),(1331,68611041764138978644549679),(1332,8596714223584733315110),(1333,409857804741091353),(1334,4501275802401184669725),(1335,1139539913106604205),(1336,98416425255046),(1337,129208119345182),(1338,133605831098514),(1339,127008761233542),(1340,1053965464549842987),(1341,132506722107537),(1342,1117015866715676750),(1343,98967590600871),(1344,11275657359),(1345,1116978477884440669),(1346,517963990765592601),(1347,1139540462124204220),(1348,9150593965844059193473),(1349,4612194984015663161404),(1350,508932599234945041),(1351,1117024664487215302),(1352,1139543211641249949),(1353,133606770761839),(1354,1139539913106366621),(1355,129207784521866),(1356,1058462474557808840),(1357,127558852821031),(1358,127007486189734),(1359,76473450479738445022986409),(1360,139104396075212),(1361,129200602669086),(1362,1121514518540304408),(1363,1040455773166624934),(1364,1040449725651321031),(1365,1040455773166624902),(1366,8375353294700218466342),(1367,9335151502765642449052),(1368,139104597401773),(1369,1080943079298834479),(1371,1044962121573064870),(1372,114363102224523),(1373,1058470171206344843),(1374,1058460275534078091),(1375,481918149437308975),(1376,127008760782983),(1377,14832722120),(1378,132505379897520),(1379,9187564043225576104141),(1380,1035951066040360999),(1381,1121528813870399654),(1382,995413729243398294),(1383,132506722099345),(1384,1013423726350540953),(1385,1058460275534569670),(1386,85768081588252),(1387,1139547610023583904),(1388,626468390562259068385643585740),(1389,126458200121478),(1390,517946396499173414),(1391,1085481873164337325),(1392,1080943078694838302),(1393,1139547611231772898),(1394,129207784546474),(1395,563014832191553595),(1396,1058458625998422187),(1397,9150148073741452017694),(1398,113259361722383),(1399,1135020362305224736),(1400,355810211233259542),(1401,50031403196443),(1402,62871706577752443885592712),(1403,131951865233435),(1404,1085496717980573866),(1405,132506251952273),(1406,98967590600762),(1407,98967590600734),(1408,1035941169831927838),(1409,1094503917638443174),(1410,136355080093864),(1411,1085495068646342832),(1412,123155772055610),(1413,132506251927705),(1414,8301958174457740894356),(1415,9298248963432396005392),(1416,1139547611231781052),(1417,435806883542358030672054009992),(1418,9335151511563211866284),(1419,36876296268389995665547306),(1420,5301854223),(1421,8375371309099063795754),(1422,1080992561818869790),(1423,123709286916241),(1424,9335137998564702691516),(1425,1121528814205984944),(1426,1085496716369961130),(1427,16912441374),(1428,1013431425616011294),(1429,133605830893749),(1430,9298244509318174744777),(1431,103365435777184),(1432,133606165790750),(1433,1139544862318485692),(1434,128653062004760),(1435,7600707137191037755434),(1436,1121530463204958380),(1437,535987736466440234),(1438,74054565611136138632970388),(1439,127001244287006),(1440,136355549880488),(1441,55617266144289887205113992),(1442,702640710599696416),(1443,9150666051479267770541),(1444,1085494517749383337),(1445,7896161342680993431751),(1446,1135044011537260713),(1447,4612231016112089522235),(1448,139103322218711),(1449,1053941280395296874),(1450,9335174031210683146397),(1451,1035941169227751463),(1452,132506990739641),(1453,1139543212446679216),(1454,85768014356507),(1455,9335137981520594567344),(1456,4058499894839288782865),(1457,4243233079294842822703),(1458,1139547611231748280),(1459,128658296397871),(1460,85765866643483),(1461,73148867100368276086997039),(1462,414381198463688733),(1463,9150670551227517247617),(1464,1053965471932219467),(1465,136355549028382),(1466,70375254491168),(1467,1089941486756053102),(1468,117657945194519),(1469,576527830432210991),(1470,9335137998014946705584),(1471,7711459685072970612876),(1472,66526963794000),(1473,15436791927),(1474,70730425021172784260440081),(1475,3579078210304491118609),(1477,76473708761182573151494313),(1478,563017031550353505),(1479,4353697344012589121555),(1480,8265069139324829949967),(1481,138555110105330),(1482,136354877857822),(1483,9298244509318241558704),(1484,78617161973782),(1485,1135035756072149085),(1486,128656685785135),(1487,563017031550378094),(1488,12081062027),(1489,1117027412125221016),(1490,139104463233197),(1491,914299450343251994),(1492,4501487489178541875226),(1493,586846450401634976841080094856),(1494,15436013683),(1495,914281307998478367),(1496,702614872076328991),(1497,114363102445583),(1498,1044962122311016615),(1499,3357573164031870754841),(1500,1053910490579599466),(1501,66799977621737040052887692),(1502,1121530463808970936),(1503,9150639026026702135339),(1504,72846304049984285953097870),(1505,1085497267669303441),(1506,1085496716705767594),(1507,3813551096499689358700330731315340),(1508,1094492369276207272),(1509,1085492316847087784),(1510,139103456174248),(1511,123709085573273),(1512,16643973210),(1513,9335137998015349260457),(1514,9335174025712857014461),(1515,117661100073106),(1516,1139543211977187535),(1517,15704481822),(1518,113253590360079),(1519,1121528813467697312),(1520,1139547057851531384),(1521,1139547611231649980),(1522,1139544862251368629),(1523,9150666051479267508358),(1524,9335137998564702781600),(1525,1013398432146481206),(1526,130306960687304),(1527,1085491219214500000),(1528,4058644027621966602257),(1529,648571676547883039),(1530,211686776753045521),(1531,15704481846),(1532,1080992560945946667),(1533,138555109113975),(1534,3947959048583220944913),(1535,131953543487632),(1536,8855491110952751194142),(1537,16241352734),(1538,702593429854740494),(1539,1007646),(1540,16643973178),(1541,123155772473377),(1542,614061785242755238289490698271),(1543,1982587),(1544,10201554968),(1545,136355548946544),(1546,136354475286618),(1547,1007670),(1548,98967590600794),(1549,85772108308513),(1550,1139543212648358057),(1551,136347495161883),(1552,98967925956720),(1553,1062978719844016334),(1554,576525631207882811),(1555,9335137998015013953709),(1556,101166680875153),(1557,1085497266461343889),(1558,3209945155602215018513),(1559,103915124400218),(1560,7600409871577010921494),(1561,8633553658086498230294),(1562,1117010363922989166),(1563,1139543212648317100),(1564,138553499295945),(1565,9187559540726467059880),(1566,78617229123610),(1567,138546786852891),(1568,72846414748457629229113520),(1569,8892384612848831684753),(1570,72845344589573134576918664),(1571,128657222721642),(1572,103915124400267),(1573,9150666051479267893455),(1574,1135035757279698987),(1575,614061785242768743040991707167),(1576,13825433678),(1577,1040449725651345550),(1578,15436406927),(1579,1135039612953878697),(1580,139103321661585),(1581,9150512881256066572303),(1582,9664684048),(1583,1008859095236861974),(1584,74961702814824861019668632),(1585,9335137995815923720368),(1586,83572548124705),(1587,133055940354144),(1588,1134992876326101017),(1590,8264992619920727711840),(1591,936862535235543207),(1592,576527830432440367),(1593,1085491220019675289),(1594,9297843626821280489496),(1595,1139543212648267964),(1596,1080987065535692849),(1597,8264843959342521901081),(1598,9150233644879191466009),(1599,995409880751382726),(1600,66498631741153310279942292),(1601,1013424279260496014),(1602,8264573723023847448590),(1603,121509995208846),(1604,15436046438),(1605,128657893843040),(1606,10469466139),(1610,4722929499350902825051),(1611,55616380669045303061651592),(1612,56825306493165181198278796),(1613,16644006008),(1614,69516998173503215053955104),(1615,74962293200719307437891782),(1616,1134960438518693920),(1617,1139543212648317117),(1619,1085484072322023622),(1621,9150670554528803823816),(1622,1117024664419311718),(1623,1085496717645291693),(1624,15705161839),(1625,9335137995266167857359),(1627,4243016880121228550169),(1629,4169428061659701846030),(1630,74962293205220158755963087),(1633,126457662595150),(1634,128658296463466),(1635,70428083376767420421308561),(1636,136904298856605),(1637,247715573772009497),(1638,79172823998480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6041f58a390161 0xce4102807305b2 0x8b428e8c2b132e 0xd8c17382f306c2) (w 0x2aec3c1804c840b 0xd8c178847b040a 0x2552026c0190e36 0x634342876f0bba)) (q (w 0x26aa102c0e90302 0xcec3b0820507ee 0x12bc3f1878f14c2 0x1c140da850905b6) (w 0x641b0804d0f12 0x1361b182f10ef6 0xe02102c0771975 0x309c61b42e789be))) (q (q (w 0x7d426842f39542 0x11ec525433b8b76 0x3a413e87608703 0x6142e244d18d4e) (w 0x623c1c2b30ec3 0xb43c744d189a2 0x1e3e2ea85d30f12 0x23bc64385ff1539)) (q (w 0xe0c0c2846b025e 0x11ac61e8c868bff 0x1a9c090838301d2 0x199e4c386668fc7) (w 0x17fc34287e30316 0x13fc28487890ef6 0x6438286a716ee 0x17fe38d84d10e7e)))) (q (q (q (w 0x1c14353898b0ccd 0x1e3c3c887830d0a 0x1c6c268873f0bfe 0x27645b580188bff) (w 0x17fe25785ff0ede 0xd8c3a882db0d9d 0x1dc3238387009a 0x6438286a700ea)) (q (w 0x17fc38d84d10e7e 0x1c6c35380e912fa 0x11c039404d981e 0x1ec2023c0b10166) (w 0x5fc23540e985a6 0xb8450244d1886a 0xc4c46e42e18362 0x1ec407f4313823a))) (q (q (w 0x56c452808e8bff 0xfec20083aa8c8f 0x29e053813c8803 0x2ca09ec7c511a1) (w 0x237c0974667830e 0x1a942ee869c825f 0x1c6e3d086da8e0b 0x1a843b4816f0cc1)) (q (w 0x139e19a84e68e7f 0x1a723a8c32709a5 0x28543b6476f92fe 0xc3c1cb455f8abe) (w 0x1a844948640872f 0x1e262b387b88ef7 0x1d5a3c7c4fb169d 0x176c38947918b3e))))) (q (q (q (q (w 0x23123dcc8a3177e 0x1aaa3f1ca7d0586 0x18240ff48d18bae 0xd9419a836283ff) (w 0x18262a3814686cb 0x18a43268c2d0cf1 0x176430d497d8cda 0xc7c39e49978c26)) (q (w 0x186c2e986d2863f 0x2de4196897c93b3 0x176c3244a0582c2 0x2f642354a158c7a) (w 0x174c3a04a398706 0xe4e1c98b0694fb 0x96255ac3390b75 0x167434047e98fd2))) (q (q (w 0xa141634b4f8cea 0xb5c5324b6b844e 0x2dde2a3853094cb 0x113a5b5c18716d5) (w 0x60c219444f85ae 0x1bae28586ea8867 0x3f244cc5651131 0x74c01d40fd8312)) (q (w 0x2de61c18cbc8313 0x32aa5c4c509114d 0x15bc2cb4bbf85a6 0x2f662ba89088b2f) (w 0x100209ec2d50279 0xc3f444018806 0x30b627485ba8fd3 0x22624bec94d12f9)))) (q (q (q (w 0x17643c4458d8b1a 0x104e2e984128f13 0x1a44cc46512c5 0x1c2a4b1c2850502) (w 0x2c42635c7290b3a 0x295a647c5b90686 0x2b046294c918f8a 0x1ec10b4c939556)) (q (w 0xdc61b88454994b 0x176434381210e39 0x1764322445595ee 0x174c3b24ca98c92) (w 0x174c3244cab8ec6 0xab43724cb58c96 0x1c742e9871e8dcb 0x1aa41d3858c9973))) (q (q (w 0x5a433d458d8d36 0x1a1c2ec86829977 0x32fe0b48964997b 0x330638c85d90e39) (w 0x1a0a667c07b0c89 0x1c4a668c6890baa 0x1a62669c7730b26 0x20f266ac6a10ae6)) (q (w 0x30143494cd7844a 0x306c63d865e980b 0x33664bd837298f7 0x308c28d81f30a2d) (w 0x1be20f9cae509be 0x1fea66dc65d01ce 0x5523fdc6ab187e 0x4c609a81310092)))))) (q (q (q (q (q (w 0x1c3261fc56b0db5 0x337634b8733025a 0x19025d4c12d1751 0x2e840f44ccd999a) (w 0x337e02781349743 0x1d925dbcbb70cb1 0x175c5b844c38986 0x130e21d87e30986)) (q (w 0x1cca468c8d10d39 0x2f6242dc69710b6 0x39c5014b7181ce 0x1bc42ba871499c3) (w 0x1bd45db870c99c7 0x266a5dbc6970e66 0x325a672cbe30406 0x2e4434e4ce781ea))) (q (q (w 0x4c6098814e9723 0x7e626781f909a9 0x1c22674c3ed11c5 0x2b0c04247d78fae) (w 0xf2446f80be810b 0x6d414384da817f 0x6452d8c8908da 0xab41eb8ae3182e)) (q (w 0x303c3e885c70b92 0x94c1eb84b889b7 0x2ac426d4ae3834e 0x136e60785470fa2) (w 0x201426d83c9155d 0x136e60785471332 0x2142675c31116c9 0xd7460b8c5101d6)))) (q (q (q (w 0xfcc00b883d0996 0x1014608830d060e 0x2c443e883d71912 0xb5460785470b8e) (w 0xa1c3ee485189b6 0xac42d98207181e 0x303c26d8ceb10a2 0x152c4b444db8ffa)) (q (w 0x18d42c9864a8b67 0x19d42c9868890a3 0x322447a8c1699d7 0x127400c85c70b92) (w 0x10245b2846d095a 0xa3c53088ed050e 0x303c4cd87d109c6 0x2b8a204c7fd09b6))) (q (q (w 0x10243ee82530622 0x266c5f187d109ba 0x303c26d87fd19ca 0x1ada26dcc9b0813) (w 0x23d60058007001a 0x2b8e4cc8c2d05b1 0x902527ca4f11c1 0xb44144c2d8192)) (q (w 0x20441f7881e9937 0x33be25280be99db 0x1a3a4bbc977017d 0x326c4bb89930a0a) (w 0x148440286ab0d36 0x33b45cf49779662 0x25dc11cc6a50472 0x25de40286ab1652))))) (q (q (q (q (w 0x1a641d3894b0d25 0x1a4a4a5c66d07de 0x252c3548b31948e 0x23bc336869b083e) (w 0x201435589770d4e 0x2226444851c9297 0x1aac4778b310cd9 0x1a6c35386a9100a)) (q (w 0x1b2c514869692ef 0xfbc46f8ac30d32 0x1a9c4a586a10d36 0x211c36d469992ee) (w 0xb5c4f589e10d4f 0x14844028c9b1652 0x252c1f78cd50d32 0xaa434946cb91da))) (q (q (w 0x107c365853b0b4e 0x23bc33686ab1652 0x1a6429088051936 0x326c59486a68b4f) (w 0x2e5434c8521100a 0x238a353c94b0b4e 0x1a9c1c1895b17da 0x1a4a353c5a71296)) (q (w 0x19b4355841f10fa 0x1a642908c9b11de 0x252c2d388e309ae 0x169e3538469100a) (w 0x2ca435586990472 0xa041634239900a 0x48c5ae86748d33 0x1a02091cb690e22)))) (q (q (q (w 0x11a353c64302d2 0x1bd201bc227006e 0x11e0ae80f30c4a 0x2d22312c94d1409) (w 0x59c0ae46cb8452 0x13744f78a9e90fb 0x252e57986f891c7 0x5940b080770031)) (q (w 0x19b4073818d0c52 0x21ec33649778ce6 0x27ae13f867293c3 0x193217ec00505f9) (w 0x3bc5c749eb93d6 0x7140e0848881df 0xcee272833a838b 0x2816591833f1271))) (q (q (w 0xcb2173c2d705cd 0x10dc2454a9f80ee 0x28ce51982248917 0x1f22579cc571795) (w 0xc0c05b4b2983c2 0xfac1918ca6816f 0x17d40f243038f62 0x6d4284848c83cb)) (q (w 0x17d62848aac891b 0x24f23aac1d70ea9 0x26441534aad874e 0x2cc62128b80854f) (w 0x10722cdc4250b35 0x1dc352441d825a 0x151c6474b8f8c8a 0x237c19b89ac972b))))))) (q (q (q (q (q (q (w 0x2f2e6508710973f 0x225a5f6c323152d 0x229464f48978042 0x1e463c88712991f) (w 0xca61948ab909a5 0x326e2ed85d71771 0x328619e83430a3d 0xc940318ab900b5)) (q (w 0x2672031c08911b6 0x75c25e499d8aca 0x13ec57344bd862a 0x26764ce86869573) (w 0x19c64ce84ff0ce1 0x32f24cecbcf08d5 0x2f3e1f78b5112be 0x3ac01e889f0d09))) (q (q (w 0xfec1e589eb0c9a 0x19cc2e0893f0786 0x227e16186870cf2 0x107c340831b15a9) (w 0x28e444f8aa10cee 0x19ec161897711fe 0x2ce247fc10107a6 0x24ac23c897797aa)) (q (w 0x10c445889430b72 0x22c647683f90a8e 0x62c4548805113d 0x227c47f864c913f) (w 0xf4c33d88b1197a 0x1a14542864c91ff 0x19cc1e988ff113e 0x39c43d489f8cf6)))) (q (q (q (w 0xfc40b2864d0cda 0x19cc44f8679179e 0x2384531895e913f 0x1a1401e867a91ff) (w 0x3ac36b833f1336 0x19e433984030c9a 0x32f4476843107de 0x23ec29a403d913e)) (q (w 0x2b1c5304685935e 0x23ee5028a60913f 0x250e53f8a5b1595 0x1ab423b8a0115e5) (w 0xfcc1f484a5017e 0x5c2b884af11f6 0x2ed424a49eb8aee 0x5c47d84a513d6))) (q (q (w 0x8b460648fb8aee 0x643c282190d52 0x15c4257847711f6 0x8b462749eb8ad6) (w 0xd0c0718a32940b 0x5c44af85f09467 0x298e2bb801702ca 0x228c572852305b1)) (q (w 0x172c50284a303b6 0x15c42578577002e 0x8642b588fb0d52 0x31ba4f5c01913d6) (w 0xbc44e38aa70a2a 0x16ec5088be0940b 0x128c29f82d909d2 0x23e44d785328947))))) (q (q (q (q (w 0x2a0c0c285f0950b 0x15ac2e384190bf2 0x1f8220ccbfb17a2 0x2a1420c82c70fda) (w 0x148c4e683a3076a 0x15c42578577002e 0x1aa45e8812d13d6 0x5c25188fb0ad6)) (q (w 0x23ec2b884af0aee 0x9c3e544198ad6 0x9e5538aab1502 0x280a251c36505b1) (w 0xe1c3d885f102f2 0x15dc00b83790706 0x11dc620856b0d52 0x2f440968571095e))) (q (q (w 0x23ec35489eb0832 0x3842bb80170ad6 0x1f862bb8017129e 0x3382501c5cb17e1) (w 0x15ac1f5866902de 0xe542f88577002e 0xd9c501864902b6 0x1d0418d86a9025a)) (q (w 0x12bc23b87850fc2 0x10645e8856b0ae2 0x27ac28e4a0391f6 0x4b458c81629507) (w 0x15ac47d86a917a2 0x2a0c24783e501c2 0x5c3f087411406 0x23ec20c856b0aee)))) (q (q (q (w 0x310c3ef87408fc3 0x1aa453186490032 0x15ac23b878508da 0x15dc00b88fb17a2) (w 0x1f7e20c8571095e 0x1e1435485c71751 0x10645e8856b08ee 0x12bc3f083a311f6)) (q (w 0x233c1b144198ae2 0x10643a082f1114a 0x2f443f083b10fbe 0x15c42578577002e) (w 0x10662b588fb0d52 0xd7449a87cd1585 0x237c1aec22505e2 0x10644f5812e8fbf))) (q (q (w 0x1f861f787688833 0x643508b871999 0x180c11d819b0112 0x21a423c85370446) (w 0x1da409788df190e 0x12c45308b9f07de 0x12bc11280bf0b06 0x5c1f985750ae2)) (q (w 0x66e20c87db0aee 0x66c5e28caf081d 0x10643ed88df14c2 0x12bc2bb8017044a) (w 0x24f4350419b8ae2 0x107c434819b0746 0x620cdc4190aea 0x1b8c0f4440f970e)))))) (q (q (q (q (q (w 0x12c61bc8bc50646 0x1da229bc5750e7d 0xfa4356877f0d9a 0xfcc0cd8571095e) (w 0x15d43ed8577002e 0xfdc29b88690832 0x1f6c2bb801707de 0xfdc00b419b8832)) (q (w 0x15d41f7873e8833 0x15dc00b87db07ee 0x14cc1da89ae8a6f 0x266a356c54716ee) (w 0x1ab423c84e312ea 0x29842b884af0b82 0x1b8e3ed8577002e 0x1b8c5f18999155d))) (q (q (w 0x15dc00b83f307d2 0x1f6c2b884af0a8e 0x5c3f0853708b2 0x12be2ba87db0aee) (w 0xfbc29b89730ed1 0x1f6c43484af0efe 0x15dc00b85750b82 0x14de3568be2895f)) (q (w 0x32251c2f10945 0xf92356c2ab055e 0x14c429a848f0192 0x39c49446e38b06) (w 0x21a60b48bf48fc3 0x4ba47dc91f11d9 0x45a07ec4ef01fa 0x12441b1411782f6)))) (q (q (q (w 0xfc02f81e282f7 0x4ec14d841b03de 0x17e0c5899c807f 0x2d020f1c37715a5) (w 0x2b2c63041ef87de 0x5b449443778706 0xeac63a892e8923 0x134c19481e889df)) (q (w 0x19ac40284e314de 0x2004330865d192a 0x176447083ed0646 0x24d632c83ef0cd2) (w 0x17642b387310cc5 0x19a432c8cb30cca 0x1cc63e8866107de 0x1cc4335858f1219))) (q (q (w 0x19842b386630a02 0x1b6a2c7c3ef0cd2 0xaf462047318fa2 0x176433586650b76) (w 0x62486c6690ba6 0x243439889738a0a 0xcdc19c86550ad6 0x2384331858f1002)) (q (w 0x196409983ef0cd2 0x13ec49a433787ce 0x20043308b790cca 0x196409983370646) (w 0xcde1f388e107de 0x6d410f807b1025 0x247c32a87b70c4e 0xd2c47083ed044a))))) (q (q (q (q (w 0x13219cc661066e 0xfb419c866909de 0xce61f7866107ce 0x199447e84df19d1) (w 0xf9c47083ef0672 0x146c162895e8673 0xf9c47e88e109be 0x1342b2857a89df)) (q (w 0x201433587df0ba6 0xfb4532849d09de 0xce41f7866911c2 0x15ee36f804c89df) (w 0x20141a1866b0f2e 0xfbc2bd86688b1f 0xcdc277866509fa 0x1b9c1ef834c8af7))) (q (q (w 0xfb41f785a10af6 0x15ee277833907ce 0x133c412833b15d1 0x19ac1d584e308ee) (w 0x13f42c783e70af6 0xd2c19c84ef0cca 0x23841f78669066e 0xaf428d433987da)) (q (w 0xeae47e84e90b76 0xeac332821f1095 0xcdc1f3865300f6 0x189c32b83390cc6) (w 0xfb440288e1123e 0x13be2e985028757 0x19ac277856b0ca9 0xfbc3348b350756)))) (q (q (q (w 0xcde19b83390cc6 0x206219cc41f1279 0x26aa1d5c4210846 0x10861bd836500d6) (w 0x1992211c5051301 0x176c2ee86690586 0x132277c5d70cd6 0x6c026450390de)) (q (w 0x18cc03c86f48037 0x1c0c2ee86fa80f3 0x13be277865e8af7 0x163e34d89290c75) (w 0x1aa432481710ee1 0x1d7c2ee87568ca7 0x18f4494869c8e63 0x18f451587348f6f))) (q (q (w 0x1b862af86e10ed2 0xb0c5fc85dd14f1 0x1d723dcc0190f72 0x29723efc163025a) (w 0xe140c686d71472 0x21c03b873b0c86 0x20662ee8c9a9027 0x1a8c58589890d01)) (q (w 0x5a425c8190ed6 0x6d41f7827501d6 0x212c0e386630eee 0x2ee4290823708fa) (w 0x17042bc82c3005a 0x1e0440c876b0e02 0x1a8c5ae87bc9097 0x1dac38081850d02)))))))) (q (q (q (q (q (q (q (w 0x2d444af47bd9032 0x243409b8016921b 0x1c0440c876b0f7a 0x1a044c386a2826f) (w 0x20643b58701030a 0x1dac409890e8f7b 0x1d7407586a31032 0x1c043de890d002e)) (q (w 0x31ca3dec8190ed6 0x62c49ac8a9100a 0x174c62687bd0cc6 0x1dac38b884b1146) (w 0x1f7a3dec7811032 0x1c5c380881301ce 0x1dac3de85d50f0e 0x100c33186a31032))) (q (q (w 0x1dac3de850d14ba 0x24d466047bd9032 0x100c65c47df8806 0x1f7e3de81e10fbe) (w 0x1ee438985d71899 0x19d23dcc7bd03c2 0x2f7c38885a314d6 0x313465c85d50e32)) (q (w 0x1f7c32b86930c0e 0x212e3de81e10f72 0x10d460281670ce9 0x296431a48a38d26) (w 0x1c3445188fb126b 0x195c0738ad717ba 0x78434987b90fbe 0x25d642586070f7a)))) (q (q (q (w 0x228c23583951269 0x330451c8bdd0e1a 0x195c073884b12ea 0x181c34987b90fbe) (w 0x1d0a3efc7bd03c2 0x1754322484b94fa 0x175438148a38c96 0x175c36949358e12)) (q (w 0x175435249759392 0x39c19b49ab8d56 0x176438349eb8096 0x1f843494a038e06) (w 0x62c0c686570c6a 0x1ef40f086070f72 0x1dfa303c7df02ca 0x19a23dcc7690bae))) (q (q (w 0x62c3dec66b0ba6 0x175c31e47df860a 0x12745b14a2b8c96 0x206640c876a94b3) (w 0x298e37d85d70e11 0x9445de87b90f92 0x86418289750506 0x13ba532c2230452)) (q (w 0x20d427480e70626 0x8a41628cd90b6e 0x384161883b0446 0x181c532824f04a2) (w 0x20ec079883494d7 0x2a241258a6a94df 0x88c3038a650586 0x170413a4a6b8452))))) (q (q (q (q (w 0x20d4329892894f3 0x2f5a324c2c30c92 0x5e423e83130476 0x13a43db84950932) (w 0xb1466c85b70a22 0x6b412782510496 0x8c453c81b5109e 0x29ac32485db1076)) (q (w 0x8a411182c31512 0x93e116860714ca 0x16dc2888a33146d 0x6d4427824f19b2) (w 0x9445358a79035a 0x2994161883b1512 0x88c11482310c0e 0x253424c877a849f))) (q (q (w 0x6d44028941060e 0x10d42188a79035a 0x24344a0804a8c93 0x9442db85110c92) (w 0x17466c83730862 0x8b41148231058a 0x2822324c24f0446 0xd8c576477b8432)) (q (w 0x1f2430147b780ea 0xdd452d89d9038e 0x8a410c86070496 0x174c38343758446) (w 0x24a40738a098e12 0x3ec3ef8829196a 0x1e8c65a4a3382ca 0x28de30385c31052)))) (q (q (q (w 0x169c2b4894d1251 0x12c2358a7911de 0x162c1f783ff0a2a 0x17451b8bbd0806) (w 0x293432483751466 0x8a41168223049e 0x228a127c2190462 0x26ac10c85c30f46)) (q (w 0x28f42ea866a86eb 0x169e66889ab02ce 0x1d40438c87063d 0x100c02585a702c2) (w 0x155c58f88fb07de 0x10ec4d583f906ea 0xdd612786070dde 0x170c0c687a31951))) (q (q (w 0x171422a829c8b4f 0x20dc6608b730c93 0x51c128823f0c12 0x16fc1278375058a) (w 0x19220a3c2310c0e 0x93e5b98cc10b7e 0x87c332868d0f15 0x62c0c685a71952)) (q (w 0x87e5b98a03049e 0x13ac27483931499 0x153410f88fd0a36 0x131452e421f8462) (w 0x11b423c84d718c6 0x87c29885b70b72 0x16fc11f823d01a2 0x87e0a386070b86)))))) (q (q (q (q (q (w 0xc2423c8c9f19ad 0x93e216880518c6 0x1bdc3488bd90d41 0x318c02583090f6e) (w 0x30b40688acd100a 0x11a428e824f0482 0x10d40b2818b031a 0x25ec58a82c7145a)) (q (w 0x87c0d4824b04a2 0x23b210fc1470462 0x98c11f824f972a 0x14c210fc21f0586) (w 0x344128c4d71636 0x8fc11e85471622 0x170c2df883704c6 0x135c58d43759032))) (q (q (w 0x16fc12885b688d3 0x94611e80d10b86 0x3cc2498bd9109d 0x24542758017149a) (w 0x14bc2a682d9075e 0x20640a3823104a2 0xdd416188351076 0x344064821f0c0e)) (q (w 0xb4c5af4251847a 0x944097897a898b 0x181c1ba8147098a 0x29644274251843e) (w 0xc34307851d0b4f 0x266443d46099076 0x59400b80f30c12 0xb1c51681bb159a)))) (q (q (q (w 0x92c4bd800501a2 0x8fc1208c2d034e 0x20d4128804d08fa 0x20641ba82c31076) (w 0x87e0a38607043e 0x2822128cbeb0de1 0x170441487df117e 0x298c2e088be86eb)) (q (w 0x19262e182168c13 0x9dc144860909dd 0x87c46883050462 0x2ef4297847c8c13) (w 0x1064277452f838e 0x1ee45ec80e701e6 0x10ec11886090a5e 0x87c4688a63060a))) (q (q (w 0x3ec2c482c68833 0x13d449983608a5f 0x14bc41480871096 0x13d603a89f90a3a) (w 0xd8c0e98289126d 0x6341c280b1058e 0x21c03b831f1146 0x74e03a86ef1356)) (q (w 0x63407e802706ed 0x212c65a8bc102f6 0x24e4414808700ee 0x27e427a89b318ae) (w 0x2fba0bdc07503a6 0x253437b41d3831a 0xd0c4778941063f 0x5940c286f686ef))))) (q (q (q (q (w 0x2cb41bb84f588d6 0x14be0e9851b1052 0x273227ac4f51051 0xb5411f823d01a2) (w 0x13d449683770352 0x146c0e9852f08f2 0xc6c35343779052 0x32ac37b8b690836)) (q (w 0x20a42df841f11de 0x212c1ca838f1972 0x278c4a6441b8706 0x25041e68009019a) (w 0x13d60b282c70fda 0xb1c43583cd1449 0x1bdc1e6c1851616 0xe5447e841b09ea))) (q (q (w 0xdde41483770712 0xb1c290824b047d 0xdde1bb80fb005a 0x5940c589eb02c1) (w 0x5a20dc9ab126a 0xb1c13b83ef0e92 0x1bbc49a89ab0836 0x87c20c817b06ee)) (q (w 0xb620a3c231028e 0x83c18688ef1902 0x228c0b48160841f 0x2c7c20188cc843f) (w 0x228c03b821e86ef 0xae40d2820106ee 0x5c079820f19a2 0x24d44d583f907de)))) (q (q (q (w 0x320a100c2bf0dde 0xd1401b420f90ae 0x2bb458f80af08d6 0xda107c075041e) (w 0xde58f846b0862 0x32a465e8cbf1981 0xfbc458421f96e6 0xdcc1078037043e)) (q (w 0x80415982b1089e 0x26bc11f80cd0186 0x30e0a3824d057e 0x7e0ec801f05f5) (w 0x1dc0b4858502c1 0x51c15e80c28403 0xb4290823e8187 0x83e0618147049a))) (q (q (w 0x181c2df82971971 0x83c0a3829f0462 0x87e114800c841f 0x8c42df82970d25) (w 0xdde0a38607053e 0x23f41fd88e10c49 0x102a1fdc3950712 0x147c0c582fd0966)) (q (w 0x16bc2a6846b11d6 0x2d2423c85310b62 0xdcc1bb82c307f6 0x34415980c9043e) (w 0xac4061823f135e 0xbf60a3824d041e 0x16bc23588eb1125 0x11e429889f90b62))))))) (q (q (q (q (q (q (w 0xdcc17e89f91692 0x26bc11f80d1043e 0x934061820f0562 0x2b6c3db40c3828e) (w 0x290c51780ad0a7e 0x147428d84b303ae 0x2410f8b4908f2 0x26bc11f8a89000a)) (q (w 0x93415982b10586 0x2b603a80c3028e 0x2024615820312e9 0x1dc4628a2b045a) (w 0x83e18288d1010e 0x1dc3f183871429 0xb0c0568835010e 0x30c0a3824d041e))) (q (q (w 0x1c4c2ed871c815b 0xa7c3038296841f 0x83c2df8231028e 0x1ee210fc0c30586) (w 0x220c15c81b50ea6 0x1c7a14bca63060a 0x25d217ec7130bae 0x6d415787b918ae)) (q (w 0x298c17e8883052e 0x51c12680ad043e 0x296a056c0c31032 0x151c5bb84790602) (w 0xac44d7823f01a2 0x2b412688370876 0x132056c1470186 0x16fc44d40c39136)))) (q (q (q (w 0x71c500847c81a3 0xbb414e4147894a 0x8dc2e185c10b7e 0x2344303804d05fa) (w 0xd4a10fca63036a 0x229403b88c50986 0x6ac05c8a2b06ce 0xf1c431854b12ea)) (q (w 0xc1405685c30a66 0x87c242847911a2 0x1a242eb867c8357 0x8fe10c87c8843f) (w 0x6ae53186070356 0x51c57984690a31 0x170c2df84a5038e 0xa5c0d587b8852f))) (q (q (w 0x6ae3038819060a 0x282465a886d1051 0x229a14bc6070b86 0x4bc5ef42ed8b86) (w 0xa5e0d58a33052e 0xc063bf85d30ef9 0x71c38a889b0dfd 0x16fc016852108fa)) (q (w 0x6ac14b829f0c0e 0x276415589b886ef 0x1a1c0de8caa87f7 0x32e442583fb055e) (w 0x1e1414b830118ae 0x2fba0dec3770ba6 0x6ac0de83fb8706 0x1a1c5368828837b))))) (q (q (q (q (w 0x16fc2e981bd030a 0xddc65c829f0c0e 0x1dc37641bd8356 0x32e434488290817) (w 0xaac15789d88833 0xc0462b81bd0832 0x6f614b8377196a 0x634235874f1785)) (q (w 0x6f60d581bd072a 0x6ac14bc18d1465 0x174c376868886ef 0x6f40d5817b1372) (w 0x106665a88291972 0x6f420c88ef0799 0xddc5f788fd0712 0xe540d58301165a))) (q (q (w 0xbb40d5837717de 0x6ac0bd86071412 0x181c32443cd837a 0x168c4a6815e8833) (w 0x4b45f78bdf072a 0x19fa20dc6f10d22 0x19845ef89870b46 0x106c0da86a10e2a)) (q (w 0x11f40e3841910e6 0xf3401682890a42 0x6f40bd8377058e 0x1dc455417b8356) (w 0x71c0bd82190d42 0x6ac016852108fa 0xdde1c18360837b 0x11f40e381bd0ad1)))) (q (q (q (w 0x8b40d5802d0a42 0x6d402e41bd82f6 0x170c108817b037a 0x6f6303817b0432) (w 0x8463c385d30f09 0x1321e6c453002d 0x170c47944198a72 0x8b465a86070432)) (q (w 0x321a20dc1bd02f6 0x212c1c1846b08a2 0x6f41088cb90836 0x5ec10c822d1466) (w 0xb143f3417b8356 0x28d456c82eb0612 0x10c4402842d1472 0x10f434b41ab82f6))) (q (q (w 0x1e8c34b41bd95da 0x4bc10c822d0c6e 0x209c30385c30356 0xb1410441ab82f6) (w 0x1962104c17b1472 0x5940c5818d037a 0x19620dec6f508d6 0x1bd40b2818b0fc2)) (q (w 0x22cc38642118d2e 0x24344a08ba319ba 0xe2416185bf0422 0x6f41ca8637071e) (w 0x5ec0d586070412 0x1c3448c85bc837b 0x24fc1e5850f19ba 0x18da104c5bf08d6)))))) (q (q (q (q (q (w 0x62c0c686590fc2 0x1bd434b820902ca 0x6f40bd81ab0c0e 0x23fc5d18a168413) (w 0x82451c898b0622 0x5ec16181ab037a 0xab42ac85b88357 0x13ac2748a8905b2)) (q (w 0x7ec54441bd8586 0xb0c2dd851b1186 0x147423e849683f7 0x2a2425382e90dca) (w 0x1b2c0fd84eb037a 0x229c42741bd8586 0x181c2e181bd03f7 0x1f8c0bd82c31076))) (q (q (w 0x230c54442098356 0x181c2e181fa8423 0x20d450a80771076 0x7ee0d5817b0586) (w 0x8461618a110421 0x5e415980db1065 0x9d2162c1651816 0x3cc10782371536)) (q (w 0x84428789c7002e 0x1704026847d174a 0x1dc10481fb1076 0x5ec1618835142a) (w 0x25920fdc1ab0fc6 0x16e449582b3058a 0x22940fd854d041e 0x20d450a80770412)))) (q (q (q (w 0x6ac3f1817b0586 0x84660586f683f7 0x13423781bd109d 0x135c1c388190dca) (w 0x1f8c1168c2b041e 0x7ec0bd82c30356 0x2c40c08baa837b 0x2a240eb820900ea)) (q (w 0x30ac1c384eb037a 0xb0c0fd822d159e 0x6f60d587e302f6 0x12ec16a8309191d) (w 0xac41568a8883f7 0xb1624e8ace8413 0x20ec11b898d1829 0x20d440c820f0586))) (q (q (w 0xb560d5817b0586 0xbae54482230a35 0x14cc04188a50b5a 0x2922041c2c3078e) (w 0x229425382e9159e 0x14d427483c505b2 0x2294175441b8b6e 0x106c2d683cf0a9e)) (q (w 0xb54026808308f2 0x6ac3f180ad0412 0x20e0de817b0586 0x28443a785ad0835) (w 0x22942d6851a85ab 0xb5423c845f0a66 0x28442d342d58452 0xbae161883b1262))))) (q (q (q (q (w 0x59460a85ab13c1 0x2cbc4cc820f14de 0x271c24a837f002e 0x107c16184a91692) (w 0x1784427420f8452 0x16fc26b874f041e 0x13416188190b86 0x6f404182d508fa)) (q (w 0x2b40bd81ab0fc6 0xb5402682eb0c0e 0x20643f181bd0106 0x20e0bd80ad0356) (w 0x6ae28d83af150d 0x170c0ad8ca51429 0x1341e3883b036a 0x11e4427851b05d6))) (q (q (w 0xb0c05686071422 0x8a440c808302f6 0x83e0438834837b 0xb562e185bf098d) (w 0x181c16a831b1829 0x135c175c8190106 0x6f60bd82c3037a 0xbae0bd82c305d5)) (q (w 0xebe2e185bf162d 0x20c10786070ef5 0x135c0d5817b0586 0xb0c0de820905d6) (w 0x1e8c57f41bd82f6 0x86411682231476 0x83e2e185810356 0x2d4c51d8bfd15f9)))) (q (q (q (w 0x314160825e85d7 0x10b41128535076e 0x8b4175854f0dca 0x83c27580ad0432) (w 0x181c041834b037a 0x2cac12f42eb82f6 0xedc63180c508f2 0x1b9421682250a6a)) (q (w 0x20c1a580ad0a9e 0x2c1a062c17b037a 0x31452d83c7138a 0x83c27584e905d6) (w 0x5ec0de80ad0c0e 0x180c4708a18818b 0x29fc57f808705da 0xd2c30388f1000e))) (q (q (w 0x31423e81bd0106 0x83e0bd84e909d6 0x13a42dc85591589 0x4dc33142eb82f6) (w 0x20c0bd8b5d088a 0x4dc306875c826f 0x2f74176413789ae 0x250409b86f10e2a)) (q (w 0xbac20f843518c6 0x13a4041834b0c0e 0x13410781bd02f6 0x170c59b40c5818a) (w 0x864041834b0c0e 0x2f0a062c0c5045a 0x2c840bd4137845a 0x146a107c1bd018a))))))))) (q (q (q (q (q (q (q (q (w 0x83c09b85c30ba2 0x20c1a58607018a 0x29b457f40c5837a 0xab430a8afd0b7e) (w 0x31414f82b30562 0x147a062c17b0c0e 0x1d3c40288fd0966 0x31411481bd085a)) (q (w 0xebc388420f82f6 0xbae04186070e2e 0x5c0258b0109d9 0x11ac0b283e712ca) (w 0xbb61a586cb1282 0xebe35186a712c9 0x1bf431d8cbf0cf5 0xe541d782d50636))) (q (q (w 0x275423542ed85da 0x1164043807b13f2 0xebc1768ac4875f 0x6f4041860705d6) (w 0x263c15980c50452 0x5ec10785b509ae 0x1bc4302869085d7 0x5940da887305db)) (q (w 0xf1c64e8714878f 0x24fc0b2821710e6 0xebc50886070b86 0x83c06282eb0b5e) (w 0x241404181bd02f6 0x83e0bd82eb0b5e 0xbae23083370c49 0xf1e319840b0ce5)))) (q (q (q (w 0x20c128809717dd 0x314114817b037a 0x5b42304251841e 0xb1c0ea8b5a8837) (w 0x59417544458452 0x11140c681850316 0x6f404380c5041e 0x946128817b0106)) (q (w 0x284426b86fd05a9 0x1a4404189f10d46 0x181c2e180c504a2 0xe4c21683ae84a3) (w 0x8a404184c504a2 0x5ec062820f037a 0x3162058ca88107 0x22ec319417b96e6))) (q (q (w 0x20c30385c30e06 0x1c642ee8712837b 0x1a0c2ee867c841f 0x1e1c2ea878084a3) (w 0x184c2ee89c885ab 0x86400f849885d7 0x170c10b8213035a 0x20dc0c6817a803f)) (q (w 0x49452f417b8106 0xebe56b89aa8727 0xebc03b8ad71145 0x1dc4d543af95da) (w 0xab4131440b9146 0x18f42ee8b8e84c7 0xbaa222c70500ee 0x83a228c221044e))))) (q (q (q (q (w 0x17743bc445f9136 0x11140b044978ed2 0x59404187050302 0x6044c382508303) (w 0x20c107870501ce 0x944222832c8303 0x13bc0be818704a3 0x83c38281650302)) (q (w 0x111410941818106 0x181c2e1821908a2 0x13ba131c08304c6 0xb1c13b8289196e) (w 0x83c026818104c6 0x2c420c0c0830e0a 0x16fc0c0882308d2 0x60605686070b86))) (q (q (w 0x247c664894d10f5 0x12c36888ed012e 0x98e0c0840307de 0x1a8424a81ad14f1) (w 0x12c349823708de 0x100c1f7858304c6 0x1b442dd85b909ae 0x604127804d08fa)) (q (w 0x247c664831e8303 0x154c16c8403012e 0x1a8c40985b907fe 0x206436881811032) (w 0xe4447d41818302 0x6f2131c18d0dae 0x181c54641bd922e 0x15ec13186330e06)))) (q (q (q (w 0x60434881810106 0x98c0de86908303 0x7320dec0830af6 0x1a8c5708693075e) (w 0xafc0c0431f8106 0x151c3d687dc8723 0x181c06843ff9046 0xffc02681bd053e)) (q (w 0x2b40c082b1055a 0x18d455987a281a3 0x34404186070b86 0x3441c8831e81a3) (w 0x16fc1ff804d08be 0xa7c04180ad0c0e 0x6f40c082ad0562 0x83c1ff80c281a3))) (q (q (w 0x20c05686070b7e 0x60415682b1053e 0x98c06840ad837a 0x31465e40ad815a) (w 0x113c2e280c3806e 0x20c41b8b731982 0x5ec65e40c5815a 0x20dc06280d1830a)) (q (w 0x2b4041804d1982 0xacc15f80c2818b 0x20dc2278b73018a 0x2b4041804d1982) (w 0x3162a78be48187 0x8841638c590515 0x21a4654417b8562 0x20dc062899702f6)))))) (q (q (q (q (q (w 0x20c0568cc10726 0x606056808316e6 0x20dc0c085c51979 0x31405689970562) (w 0x330441b80d10106 0x346041804d015a 0x30e06881a50185 0x16fc65e83930539)) (q (w 0x30c66082370c0e 0x34604180ad1406 0x22f40718257058d 0x11ac15985b90b76) (w 0x265a071c837086a 0x3420c0c2b1055a 0x2b4061852101c6 0x61406840c38106))) (q (q (w 0x20c05688370186 0x2bdc4fe8718815b 0x261c38f40c38f1a 0x30e06185d50cd6) (w 0x24d2068c16d0fc1 0x33444d582d50186 0x20c21d86ef0aae 0x10ec3778403015a)) (q (w 0x20fa061c083015a 0x30c451840301a2 0x1bbc49a843b1356 0x582041c083015a) (w 0x228c0b680e70816 0x1c7a056c9351356 0x9ca061c7190baa 0x38e2e081af04f6)))) (q (q (q (w 0x2b42ab898719a1 0x20fc49a89ab0186 0xf43638016815b 0xacc2e2403d87de) (w 0x1bc406886348187 0x2b40618263007a 0x160c0ed801e807b 0x16d42698aff08f6)) (q (w 0xab415d84cf1336 0x25c3e084e30562 0x119448182d907de 0x1b5c56b839b075e) (w 0x7e04180ad04c6 0xcdc31382010c99 0x98c061801f007a 0x137c17a401f815a))) (q (q (w 0xb0c47e80b90886 0x232c677847b07f2 0xb45ef85a30a42 0x7e041801f0586) (w 0x29ea016c5c11211 0x12c494403d872a 0x59419b86270c9e 0x1512056c01f031a)) (q (w 0x20c25f85c10b7e 0x120c23f85268173 0x6f611b85c10b7e 0x15e40c880e30171) (w 0x6f411b85a1090a 0xa7404183d7009a 0x8dc2df82a50542 0x21bc04183d7009a))))) (q (q (q (q (w 0x2e604183d7009a 0x2e409281210d35 0x2b40c2818d12fa 0x1a4a05cc01f0096) (w 0x12c05680b90922 0x18a44c389d48173 0x63422c80b90c6a 0xfbc00f80ad030a)) (q (w 0x102c21e89aa8173 0x6340b280b901c7 0x2e6056801f01f6 0x2462e18ab30121) (w 0x5c02588e50b1d 0x2fb418b82d907e6 0x27455d8c8d152e 0xfe404881850b7e))) (q (q (w 0xafc127847b009a 0x3ec05680e30106 0x2e400f8165031a 0x26840da874a815b) (w 0x6142e18c8d07de 0x59407d80b90122 0x7c0c680ad15da 0x245c19686f08123)) (q (w 0x59404886730d22 0x7e00f8185031a 0x1bbc11680d11969 0x2d8465a40919412) (w 0x1bbc2e18219045a 0x212c20d8cb4815b 0x2b45f78383072a 0x1bbc3de8a091052)))) (q (q (q (w 0x1f8441440ad803e 0x2b40b2818d196a 0x2b600f8a090f7a 0xb8450184551995) (w 0x20c1638165030a 0x4b443e8cbc8173 0x280c52f843501ce 0x2e412b8b330b72)) (q (w 0x330205cc2ad0106 0xab404180b916fa 0x38e5be8b728173 0x2df407dc5d90cc9) (w 0x20c07180b90cd2 0x231a05cc2ad003e 0x242c402847b11fa 0x30dc26e88b50b02))) (q (q (w 0x7c33485d90cca 0x6f615680830352 0x806041844d1169 0x1d1c4f9424f815a) (w 0x20f423684cb1452 0x153c2c082a7195a 0x5c0758441009a 0x10b452f886511c2)) (q (w 0xab404181a90862 0x93c00f8a03037a 0x2e8a075c0ad0172 0x247c48185b911c2) (w 0x634156801f01d6 0x2b405c824f17fe 0x1ef40488828815b 0x1ecc4144091803e))))))) (q (q (q (q (q (q (w 0x2e650485c11972 0x1e5c02640eb809a 0x20a420d882e849f 0x28242e9850d0a36) (w 0x7c09b8cb50f7a 0xa862208caa84f7 0x9ea152ca3308d5 0x20bc15240918122)) (q (w 0xbd213dc50d00f6 0x119c00b42a588ee 0xafe504827f12be 0xb56425882f190d) (w 0xb5403d8afb1969 0xb5603a850d003e 0x11ac1ca827b1969 0x9ee00f829705aa))) (q (q (w 0x264402682bf1971 0x9a40b04297927e 0xa5c0b283751052 0x282413f81b50602) (w 0x9ec041801f0f7a 0x244c17742698ba6 0x2fba13dcb0308ee 0x2fa14bc50f0a22)) (q (w 0x9ec07542bf928a 0x6b413f809104d2 0x6d418087bd0106 0x80400f80ad1412) (w 0x257c15080168123 0x6b405c8265057e 0x28240da83010f7a 0x2e600f8201015a)))) (q (q (q (w 0x2e40b2843d1051 0x7c1008a090f7a 0xddc01e8c5a8173 0x2e403a802b0996) (w 0x28240da83010106 0x244100801f015a 0x20a44c38cb8807b 0xf414b81850d0e)) (q (w 0x80404887bd1412 0xc2c581403d803e 0x6b4041803d009a 0x2b450481b50602) (w 0x248a01ec201003e 0xdd4343882904ca 0x2e65048165030a 0x23bc163851508d5))) (q (q (w 0x22fc34382770556 0x8dc00f85c1130e 0x7c3de8a091052 0x129c65c82370172) (w 0x6d418082a5009a 0x7c04181a91412 0xd5416d84988173 0x6d418081ad0b86)) (q (w 0x316c42583671412 0x80405c85170706 0x7c01e8137015a 0x26ec65e403d8122) (w 0x33045b980e70ec2 0x1bbc5018181037a 0x288a01ec01f007a 0x2465b98ca9129a))))) (q (q (q (q (w 0x3304048818d02f5 0x13942dd8a5f086a 0x604041803d132e 0x296c61b4091803e) (w 0xac417040ad8106 0x20c04880ad0446 0x11844144091807a 0x1ef450482c702ca)) (q (w 0x146c1c1884b0516 0xf44ec84e10446 0x7c04886ef0106 0x20a44a68460815b) (w 0x2b415787bd1412 0x4dc28d83831096 0x1bbc4ec822309c2 0x7c041803d0122))) (q (q (w 0x2461ca81d2807b 0x1ef450480d11051 0xf41148091196a 0x38a048c01f0dde) (w 0x20c00f809101a2 0x2e607d8668815b 0x30c01b809712b5 0x6940568ca9031a)) (q (w 0x24460e8a030172 0x2b600f8083007a 0x1d845b9894d0fc1 0x89c5018ca90172) (w 0x24460e801f015a 0x2dca056c083007a 0x2e465481730fc2 0x2b41598cbd1406)))) (q (q (q (w 0xf40488c1d003e 0x264428140d18106 0x3440c680370726 0x2b414f82b3197a) (w 0x7c60e8cc11406 0x24401e81a50106 0x2dcc4c38cc0806f 0x1e0c65e40ad9406)) (q (w 0x2b600f8091015a 0x3465c588e30701 0xdc06880ad0171 0x20c00f803d0122) (w 0x1ec1f883cc803f 0x262c4f983711952 0x116400f86ef18b2 0x138c1b44037995a))) (q (q (w 0xe6c16c84010f82 0xdc450846b1206 0x62c3778c591316 0x2fa201bc083003e) (w 0x62c26e88a9100a 0xf60418037003e 0x7c048c18b18e5 0xfc400b40ad806e)) (q (w 0x11b402689e70173 0x32e450482f5054a 0xf4041801f1956 0xf4111812e807b) (w 0x250201ec037015a 0x20c00f803d09be 0x2efc4a0403d806e 0xf401b801f0122)))))) (q (q (q (q (q (w 0x117200fc01f0806 0x199c370855f1816 0x107c46f834513be 0x75c2db85b50566) (w 0x5c2c181d1095a 0x20c14784e307ee 0x1cc201bc01f0876 0x2d94026803d8882)) (q (w 0x3cc14482eb006e 0xfdc00b857b0e0a 0xb1a01bc01f0876 0x21615885bb010a) (w 0x21401b82ad0941 0x7c21d828f09c6 0xde20282890106 0xb1c11681550421))) (q (q (w 0x9741298341003e 0x21c0d482f51672 0xb0c46882e7118a 0x137c35784a5003e) (w 0x1e9427340858106 0x1abc05f8b23010a 0x231443887b9094a 0xa3c07984df05ce)) (q (w 0xdc16188d114c6 0x7c20283f7002e 0x1c1201bc2890106 0x59400f820f04a2) (w 0x21601b817d030e 0xbf45158a9f043d 0x5f404282c311a2 0x7c01b8165030e)))) (q (q (q (w 0x28ac1c387e2806f 0x21600f8077010e 0x13bc2bd8b710e09 0x28fc01540ad803e) (w 0x13411b80ad092e 0x2ac429d85830a8e 0x20c2e085bf05d6 0xdc2bd820f0876)) (q (w 0x138c46e40ad803e 0x162c2db85b90622 0x34614182ad0aaa 0x11ec0f483290449) (w 0x2b0c27184cf09a6 0x201c18884ad14c2 0x38e46f81a50b16 0x16b4026887705e9))) (q (q (w 0x16fc071853b0a8e 0xdc2bd820f0b82 0x3440568287034a 0x38e041801f0876) (w 0x17042df8a3f05e9 0x15ec10782370106 0x7c01e40eb803e 0x138c5308017009a)) (q (w 0x14ec2a3804d01d6 0x13bc2bd870501ce 0x34405681a5006e 0xf6041801f0876) (w 0x8c411b87f50099 0xb640da83c304ea 0xc4425684e3092e 0x38c01e858b0b6a))))) (q (q (q (q (w 0x39c06880ad050e 0x15ec21d820f0e0a 0xdc27780830b82 0x24243dc403d803e) (w 0x8dc4ba8283177a 0xbf42e0804d0ac2 0xb0c53188d101ce 0x138400f803709de)) (q (w 0x25d2056c083007a 0x346500858b050e 0x143c51488711189 0x25a43dc84cb01a2) (w 0x298400b80ad054e 0x39c04184e109be 0xf41618a6311a2 0x2b600f803709de))) (q (q (w 0x3460b2835102f1 0x29a2071c22d1855 0x6d423685c30b82 0x20c4b484770f72) (w 0x7c01e82c314c6 0x3ee5ac858a81d7 0x1ee402682370059 0x2b407d84a501d6)) (q (w 0x298c46880e705fa 0xdc277803d0586 0x3440b0402d803e 0x146428b82bd010a) (w 0x13bc53188d101ce 0x12643dc4085803e 0x1edc10a81ad036a 0x8641168513060e)))) (q (q (q (w 0x138426f861705b2 0x161c1e58583010a 0xf41618a63005a 0x7c04185c3006e) (w 0xde112899a805b 0x2b0c26989dd1069 0x16ec10c85c30f3e 0x1374170822d142a)) (q (w 0x20c41b8c1d0412 0xf600f802d060a 0x213c41d823f05c1 0x20dc45681db007a) (w 0x20c00f802d060a 0xc1441b80831946 0x24c2042c01f005a 0x170c2e08bcd14d2))) (q (q (w 0x20dc041830509ba 0xb441d884f036a 0xf4042846d003e 0xb842c08b6e815b) (w 0xf4042847b015a 0xb441b830509ba 0x110200fc083003e 0x7c00c402d8096)) (q (w 0x1b6a01ecc35003f 0x10c456c4083803e 0x2b600f8980810b 0x422075c01f1325) (w 0x36c51240fb803e 0x11c3ea894a8213 0xd342a88926808f 0x5ee00f8802826f)))))))) (q (q (q (q (q (q (w 0x1320c0cccf0e79 0x7c6124187904a 0x7461108aec837b 0x18dc39a87cf0cb1) (w 0x89c1f783f70302 0x5bc34b41818452 0x11dc2d941d38cb2 0x8040628aee8403)) (q (w 0x2ef40f7873503a6 0xa0c2a58a0107ee 0x15dc00b81810d72 0x74437a8cc3101a) (w 0xdb44bf845a8303 0x21c352801f010e 0x129466642098302 0x804062420f845a))) (q (q (w 0xc4410784b90412 0x69c0c0807b1402 0x82440e805c8413 0x1a72104c181010e) (w 0x204450081a703de 0x82440f8a01041e 0x7be0c0808700f6 0x7bc576822715fd)) (q (w 0x6060e88181010e 0x604026857100b9 0x74600f8b7a8303 0x30fa0f7c53b1665) (w 0x8ec0264209803e 0x8462a5804c841f 0x13210fc54f0099 0x14c402642318a66)))) (q (q (q (w 0x8fe29a804c8477 0x156a128c4770099 0x148423e42538a42 0x99600f846284bb) (w 0x132134c01f16e9 0x7c2be427b8a8e 0xa5e1d8804c8517 0x16a2150c3b50099)) (q (w 0x7c2d242bf803e 0xbae00f845a85ab 0x19ba120c5210481 0x148423d42fd8a42) (w 0xc164e6804c8603 0x132183c01f128d 0xd34026430b93de 0xc7e29f804c8623))) (q (q (w 0x2132196c7af0099 0x244c026434d803e 0xd5600f884286a3 0x1321b4c3690099) (w 0x14845224371907a 0xdde373804c86eb 0x1321c0c5230099 0x7c49043919322)) (q (w 0xe6e4b4804c8727 0x1321d7c9c30099 0x208c02643b18f9a 0xf362908b0e876b) (w 0x1321ebc9070099 0x14845a643f992c2 0x101653a804c87ff 0x132205c01f0981))))) (q (q (q (q (w 0x8d4026441b97c6 0x7c387804c846b 0x10c6296804c885b 0x13221dc7c70099) (w 0x2a4c026415382a6 0x113600f8958888b 0x132227c5210ab9 0x148435d4451924e)) (q (w 0x116e2908ba488ab 0x292a22ec52118cd 0x1484474445f8a42 0xee629083b888c7) (w 0x300a232c8d30099 0x148444c44678a42 0x11be290880a88d3 0x132112c2250099))) (q (q (w 0x14842b0447796aa 0x11f629089b088f7 0x132241c01f0b2d 0x2ddc02644919792) (w 0x125e581804c892b 0x132223c01f088d 0x7c3df44999402 0x129e00f89548943)) (q (w 0x2492260c5211725 0x148460744c38a42 0x131e2908594898b 0x132200c5210801) (w 0x1f7402644cf99ca 0x139e372804c89cb 0x31c2276c01f1111 0x7c36e44ef803e)))) (q (q (q (w 0x140e29b804c89eb 0x132245c48b0099 0xa9c026435d86ba 0x1436342804c854f) (w 0x1c6a287c01f0bf9 0x22c40264513803e 0x148e371804c8a43 0x13200fc01f0845)) (q (w 0x31402644238b02 0xa96152804c818b 0x13201bc0370099 0x4dc026452d8bee) (w 0x136100804c826f 0x20a100c96b0105 0x1e64041452f8ada 0xafe26b82be8a63))) (q (q (w 0x14ce32f86cd0cd5 0x10a4154840b0535 0x20a092c593024a 0x1314041440b88de) (w 0x14de5ce80828a6b 0x14e6060813502a1 0x21e229fc18b13d5 0x15bc041454580ea)) (q (w 0x1c4c58482688a8f 0x1a040b586a28a97 0x153e42c80828a9b 0x154615985ef143d) (w 0x1bea2a9c2b50815 0xad436f455584d2 0x5d425386f88ab3 0x11bc0de41758df6)))))) (q (q (q (q (q (w 0x1bc415a83ef0ab7 0x156a0bac67302ea 0x1bc40ba865507ee 0x114c37f4175856a) (w 0x15760b586908ab7 0x5a2b0cc590c65 0xad40ba84c50a8e 0x151e15a808282eb)) (q (w 0xb1a2b6c0170ade 0x110437c457980ba 0x100c2bdc0170b0a 0x1a442ac870707de) (w 0x15ee2bd86908ab3 0x15ec21a846914a9 0x11a60ba85590e12 0x1e41b389d10df1))) (q (q (w 0x267426888150e02 0x11a40bf840118b2 0x1a442ac8709086a 0x151a200c175056a) (w 0x13142a944699036 0x107c200855489a3 0x195414485788aa7 0xcc333455582de)) (q (w 0x52415589b5012a 0x5c42aa86550c66 0x1bec0ba855302de 0x102c46f86910802) (w 0x156a0a4c4c5056a 0x1be20bac01707fe 0x1f4c1b487011516 0x24ec37a81750106)))) (q (q (q (w 0xd9c19f87c5066a 0x311400b86670e06 0xa3c1fb83fd00d6 0x1024348829f056a) (w 0x26d401982b30e12 0x5ac3398289058e 0x18ca0bac1650d22 0xfc419b838b02da)) (q (w 0x23542dd433591c2 0x19cc32a82b307d6 0xcd437d816b02de 0x5bc34843358d22) (w 0x1f6460b80828717 0x98c15a8b5107fb 0x10d433981730c66 0x5ce32a838b0df6))) (q (q (w 0x5ac0b485610df5 0x154e0b9840b8d22 0x156637d81710d21 0x156e2a98673086a) (w 0x1c0c18e87890dfd 0xc6433386471502 0xa0450f809500d2 0x15545b585790e0e)) (q (w 0xd43488c170566 0x10d437d855b0c66 0x154c33984371332 0xf20b9c16502e6) (w 0x2fdc5ce8667066a 0x2a5403483191382 0x287c04a811501aa 0x15e436a82810aa2))))) (q (q (q (q (w 0x59434882b30aaa 0xf662c86fb02e6 0xf601e840b0ce5 0x195433981670d21) (w 0x30c37d4173807a 0x19540b9869102de 0x2c3201ec165007a 0x1bec2bc89410232)) (q (w 0x5b40b882b30caa 0xf431981650d22 0x19cc0b4869082e7 0xf601e863302e6) (w 0x1bea0b9c7d70105 0x11a218cc6730aba 0x59c32a86f90b22 0x1c2418c86730d22))) (q (q (w 0xf441894319807a 0x36404a431d85ae 0x59402e80b0866b 0x5940a282c687a3) (w 0x2cc437c440b8632 0x1c2437d828f0e0e 0x25041a08367007a 0xaac04a44698682)) (q (w 0xc6446f80a70aa3 0xf4423480a9066a 0x1c02053c31902ca 0xddc37c83a30b36) (w 0x27a426884b707ca 0x9401081d9061e 0x1bec01e87090046 0xb1c18c89b50dea)))) (w 0x2382ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,1753174),(12,46),(13,37783138157505163148353567),(14,515043509127709532471063355532),(15,563014831788482607),(17,22655951772981048449516956803576999308653740081185),(19,1040455773166624936),(20,13826056343),(21,127558852821160),(22,963853890859262039),(27,9335174027361050542194),(29,92369178402950),(30,16978984993),(31,1360489752121910333479434318603987711279972369),(33,1226677109833320969141501487879933566155636742),(35,7600707124545580163086),(37,14362542103),(38,1121525515335147634),(46,1450038),(47,123709823770777),(49,936862535705043083),(54,62871706577759590912499848),(60,927820691699654671),(65,8188248174),(66,76473192207307015183794383),(71,13825605775),(72,132506252443801),(74,98967925956662),(75,16980254908),(78,136904298864847),(83,5645356786575544336417),(86,68727396483131),(91,136128400686889749762659555718424179056646),(92,15100747862),(94,282270278373146871828672757766),(95,132506722214088),(96,8117414157133615882380),(97,139103321718941),(98,1139542662825025650),(104,8892339553210977157153),(110,544757697290793403921059741836),(111,121508719665298),(113,132506990534801),(114,1728663),(116,14430052505),(117,68727396483163),(119,4353823447002319732755),(125,67078129066063),(126,1085491219147202705),(132,4462657536922256616090412386558096),(139,544756487922148345432622899340),(145,10469236763),(146,563008783400787997),(151,16175046832),(152,8117414157133615890578),(153,123709286916303),(155,76171477279255118063509618),(156,111611974123661),(158,1040445326866129038),(160,8154253602084701175944),(161,62871116281940435107168392),(163,9298280541963685781685),(164,121506773229622),(169,113257348980766),(173,132505379938449),(174,17594266632214),(175,17594266632206),(176,17594266599438),(177,17044175241230),(185,138546384846902),(186,75262126214055075978330145),(187,85771571437601),(188,123155504037921),(189,67077927714871),(192,927838838003720207),(195,1062978720179241074),(196,101715027239046),(203,91819019944070),(204,94018043199622),(205,132499137585207),(206,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,99515601338502),(213,1139543212715114672),(216,1139543212648169648),(219,10847144907794660253702),(220,623993417178057513059625566343),(221,11275657350),(222,64878904459323),(223,15436406918),(226,4353927053985890902057),(227,9298280541963685781730),(230,481917598943272974),(232,67078128787503),(233,927825092632231969),(241,1058469621383405766),(242,14905446625006609326090),(244,11544125578),(246,103365905481785),(247,1139543212648005749),(249,8892389113699075989684),(252,1058470170803470504),(253,74962293200720958181728424),(255,1121528813870391469),(256,1080977168454828079),(258,4169428061659701960721),(259,139104060121269),(260,67078330368055),(263,99517816004722),(264,136905640812658),(271,139104664068210),(274,121510464962674),(277,1085494517682217105),(280,134155586650226),(282,9335174000970690699378),(284,123709890822174),(285,134155586912370),(286,12081062034),(287,134154512908402),(288,12013682803),(295,8707921675711766184050),(296,129208120270962),(297,1135043461982617715),(300,936862535235272838),(302,15705333875),(304,1085494517279621265),(305,139104932864145),(306,6510215200),(307,35969601673966852600356906),(308,6510313504),(309,122406174417886809864421391),(310,4243021385370123362333),(317,139104933027954),(318,3357663238224448061471),(325,545000433883349048),(326,1121528814138876129),(327,16711778457),(331,118211795902578),(336,118211661160562),(338,1062978720179257458),(339,129208120082546),(346,909366),(351,1067421839351578684),(353,16980582641),(354,132505043869801),(360,851274898848587915),(362,563017031416119356),(366,117655663566870),(368,1139543212648005808),(369,936862535436583047),(370,14462706768234112671750),(371,9187564045424532250829),(373,6510313552),(374,50031403204622),(375,8892398125847945208020),(377,139104396075234),(378,129758144512172),(380,109409326522390),(382,1062974317032202355),(384,15436898419),(385,8892389107651829088409),(386,9298276030116244635762),(387,67077591982135),(389,1139540463198052466),(392,76171477279255118197964914),(393,66800678634040638034854036),(396,10469425185),(398,8154420248466060157078),(399,1139534964968824946),(400,12175328519691929477130),(404,1062978718636040331),(405,121509860958346),(406,1058473471284658290),(410,6530854551357318373430),(411,123709487775768),(412,995345550931353631),(413,1139539913509404845),(422,544999332425162777),(424,124259646742642),(425,495439944778072078),(426,563009333156601885),(427,495439394686681102),(430,1040453024387563634),(434,113813212414094),(436,1062978720179503218),(440,1099002568255373426),(441,98968060395688),(442,1139547061006073971),(443,74962256311735308865028210),(446,4612203964823819771933),(448,15168348274),(453,53329938096153),(456,129208120156274),(457,53332488708128),(459,8855486617253091852491),(460,8265136755452319170704),(461,1121530463406276722),(462,1080987069898670224),(463,932325396946477086),(464,72543814313632103021019278),(466,563016481593065532),(469,117269494288334069109948482),(470,12470404365078758055954),(471,76171182131349938308202610),(472,129208120057970),(473,614088989947994790009343574168),(474,1139547610090455154),(476,968387729405567091),(477,563012083009683516),(480,9187564045425672847533),(483,5756032701782938738719),(486,9297807598024261525520),(491,9298276030114096889970),(492,64877025181718),(493,64877025083414),(494,531472590289027094),(508,71032952232058840738758770),(509,1085491219147391136),(510,136353804042294),(511,1135044010798555251),(512,15100436534),(514,124258907996274),(516,2039931),(517,6789194534582611263521),(518,355810211233259546),(519,436899195593678865),(520,4169446089253156413457),(521,563016481593196636),(523,517963990765592607),(524,124258908258418),(525,1139547609687883890),(526,4501415426636164587551),(528,62569475050789542951002254),(529,1139540460714762354),(534,53801811172330366824841242),(535,76171219020334487509377181),(536,9187564045425673101426),(537,8301958157414907936913),(541,1058472919582457970),(542,247715573772001294),(543,648561780943216655),(544,63228026216470),(546,131956629979247),(547,53332153073696),(548,549504033309335631),(549,3579078210303417303057),(550,67078330368103),(551,1139547060938580083),(552,1099007517198532722),(553,463918595744325646),(554,16912441459),(555,8744815161659289624774),(557,139104395567219),(558,123153557643360),(559,9335169526511544582259),(560,2914833287466285522969),(561,118207097659507),(562,8302003222002040750194),(563,8255332382),(564,941336444222750753),(567,16643973235),(568,194620672491619),(569,194621209395299),(570,1085491220019650705),(571,9335174026808475754610),(572,15705358563),(573,136905372278899),(574,9335169526510873321587),(577,63229301317719),(579,139104395845833),(581,1139527816330846322),(582,4353895526037841174575),(584,963869287847886962),(585,1085494518957547689),(586,1139547610090717298),(587,1058473471284396146),(588,136904768397426),(592,544999333566021687),(593,8523364152535823220878),(595,53332421115933),(597,436899197137412125),(599,15436013623),(600,1085496716705767562),(602,927767363909312534),(606,136355549880457),(608,138555110105203),(609,14161166451),(610,1007731),(611,15704481907),(612,36876296263881447094837295),(615,1139547609687761010),(616,16643940406),(621,1007736),(626,9335173996571838972018),(627,139102986346610),(630,72845455270016133740003384),(631,67078129016879),(633,4058747614811778531342),(634,1117015861078376544),(635,103915124400158),(636,131957100494959),(641,9335174021863828021362),(646,9150580471538992169074),(647,67078129066031),(649,131956831371382),(656,1139547610023641202),(657,75264229494198740293148786),(658,1117024664621220021),(662,1080988718964031599),(663,67077927714919),(664,1080990368231538806),(665,9298167903035135885336),(666,7919788142),(667,1053955570690605103),(668,8117414157133615825034),(671,1013398430535639063),(673,517967289569173526),(674,113812741693455),(675,8188248118),(676,117570471175457090184601610),(677,123155771768864),(678,1053928081825996833),(679,131957099806838),(680,851277646889361462),(682,75262568967411651234242591),(683,136904298438801),(684,123148926459921),(687,1080987069696835665),(689,138555110105268),(692,1035907082286850064),(694,117655932395574),(700,103366442352694),(703,4464643554371925631001),(710,9150148073741116391454),(721,9187564039927443488925),(742,136355146293354),(743,62870046267198069988769932),(751,14351864145614343323654),(753,14499438098204019736582),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,13825335350),(760,136354475204704),(762,8375353290849712988198),(764,1135043453593067613),(765,80273610948638),(767,918818446757740678),(768,517946396499173398),(770,409860003831472142),(775,127008761258150),(778,810742502202245148),(779,76171514199765411257778348),(781,1116991675178483832),(782,927803652155326496),(783,123709823770769),(784,1053922586415644778),(785,391843406298734618),(791,414381198463688735),(792,8375353294700285845542),(796,131957100691567),(808,810742502202212376),(809,1117015862554853409),(813,131948911779867),(819,7674638252319962136712),(824,9150287690829002579996),(844,846776247560437913),(854,103915124400275),(855,1121528814205984976),(857,80273610948662),(859,80273610948731),(860,927840490828922958),(862,68725986738208),(864,80273610948698),(866,1008886590141939808),(869,132506654998697),(870,68725987041312),(871,47833453879327),(873,1135006073687965820),(879,68727597850734),(884,9298212941231439978587),(885,355825057190502431),(891,85764054704142),(927,1035951069798907937),(930,117653784223767),(936,1062978718434410635),(938,128102769434758),(951,138553498247198),(961,16980385949),(964,67078330392679),(967,563016481458937915),(968,15033393248),(970,1008885488952279089),(973,14228791500),(974,126457662529583),(975,139104396075209),(976,16108011631),(979,7600707109152417374230),(980,1058459725644046478),(981,1008859099196284955),(984,14430077081),(986,126450682552347),(989,7600761203478323535903),(993,116562125701262),(994,116562259992721),(996,463901001410535466),(997,968387729405624455),(1000,1917051),(1002,391843406298734606),(1003,16912441398),(1004,16644751479),(1005,16644882551),(1010,9298240005718076661856),(1012,114363102445707),(1013,436879402505281550),(1014,12416606354),(1015,247607957310063223079140941863),(1016,1139543212648366288),(1017,1040449725315334286),(1019,103914385932346),(1020,103914385932318),(1021,1135035762783256668),(1022,2064507),(1023,1134987379708313724),(1024,1040449725382910154),(1026,139103322218696),(1030,136353267245134),(1031,123709890470041),(1032,14362271774),(1034,8301755493230639169590),(1035,126458870554720),(1037,15100747895),(1038,136347428249630),(1040,131955220668446),(1045,968388282987126926),(1046,72544182802608279392100431),(1048,914291202865094670),(1049,626464157735231702525732356240),(1052,1139543210634641553),(1056,68009899709672679297040544),(1058,131957099716638),(1059,126457662529566),(1060,113253321924623),(1064,138548129783824),(1065,132505111175335),(1066,131957099716711),(1068,16108044399),(1069,7600621573200325386318),(1070,128657893744736),(1071,138553498763357),(1072,129206173802669),(1073,9298280541963685331113),(1075,4501487472134567878682),(1077,136351858401432),(1079,517946946456313882),(1081,126449877377063),(1082,68727396507755),(1085,85764054704150),(1087,4353949547791886106646),(1088,35667554893671714754256918),(1090,2028404386284037923462673126735878),(1091,138544975101984),(1093,1135043453391888414),(1094,1139539913106628796),(1095,455612715245090992391564951686),(1096,1135030261869674529),(1098,123615100291544634567647238),(1099,114363102060679),(1102,544983387358937113),(1103,1121528813870309583),(1106,132505379938511),(1108,15101141145),(1111,1135035762783256687),(1114,1139543212648267957),(1115,132503232192542),(1116,36876591447815424003498039),(1120,4464643520833666670617),(1121,139104060407989),(1123,1085497268072218825),(1124,136354475983053),(1127,644064778452729887),(1131,1013428127551553686),(1132,1040449725315760270),(1133,114363102093451),(1135,1810641),(1136,15101255884),(1139,128657693171867),(1142,16711950540),(1143,123709890822301),(1146,98967590600827),(1147,481935193277063182),(1148,1135043461982617789),(1152,4169459582458443063313),(1159,409860003764289550),(1160,6789194545029046280331),(1162,118211594494102),(1164,851247403742085146),(1165,4612231017210728341529),(1166,1085496716772876464),(1167,123709823754385),(1169,265729972281516054),(1175,66528239034471),(1176,132506990739625),(1180,1121528813870252208),(1182,414381199000559647),(1184,15101165721),(1185,9187564043223227007144),(1188,355801964828901393),(1189,3624132635),(1190,85772108693537),(1191,1040449725517127830),(1192,563003285842771994),(1193,463901001410535438),(1195,262466865186225991416331452422),(1197,123709354016928),(1198,1139539913509298381),(1199,1085491220020125856),(1201,101716369547399),(1203,355810211166109718),(1205,131955220668463),(1206,1013430876867518624),(1207,16107036726),(1208,950310105017442335),(1209,909419),(1211,76473745668179320563540140),(1212,1134986277444886544),(1217,55616491349509745386070151),(1218,515045623493308057539496787994),(1220,562982392370028573),(1221,139103322103961),(1226,4612235490020875804698),(1228,139103053611165),(1231,1013430876330262673),(1233,1053921484755820576),(1234,9150666051479267508390),(1235,648544187012341782),(1236,123705595469969),(1238,114363102478471),(1239,12685041810),(1241,9298244509318174605513),(1242,103915124400182),(1243,70427603630808318149271692),(1246,74962293209726507833467080),(1247,1062978719843991756),(1252,1008905284121591904),(1253,3357699267022003896351),(1255,14363025563),(1257,62128917282895),(1258,88517128732688),(1259,62679277158430),(1261,1085496717980852429),(1263,8671005660219488985293),(1266,6936804533563976482933),(1269,1013393482733314071),(1270,8855491120847081283680),(1274,5838848023),(1275,117570471193471488694116358),(1276,1085491219280551951),(1277,409860003831472150),(1278,4612167936026263920666),(1279,4353895525489226407958),(1282,8892371099301170503857),(1283,4501442453732627988506),(1285,136901614207006),(1286,132506990543009),(1287,1121514518742687889),(1288,132506990731433),(1289,3579078225698190778397),(1293,15771557918),(1294,995409880751382670),(1295,101716369547318),(1296,1121528814273126615),(1298,544755279439118145865691332752),(1299,436875004458745873),(1300,1035945575999725770),(1304,136349911801884),(1306,1053956675907190982),(1308,1139543211977072800),(1309,810742502202146832),(1310,1080949682677350433),(1312,123709823779005),(1315,4612231017210325721117),(1319,123709487816849),(1320,1269895),(1321,123709890945181),(1323,968388282986668167),(1325,124806650757288),(1328,16711868620),(1331,68611041764138978644549679),(1336,98416425255046),(1337,129208119345182),(1339,127008761233542),(1341,132506722107537),(1344,11275657359),(1351,1117024664487215302),(1352,1139543211641249949),(1355,129207784521866),(1356,1058462474557808840),(1358,127007486189734),(1360,139104396075212),(1361,129200602669086),(1362,1121514518540304408),(1363,1040455773166624934),(1364,1040449725651321031),(1365,1040455773166624902),(1366,4243165518152532975647),(1369,1080943079298834479),(1370,1139531665762771132),(1371,1044962121573064870),(1372,563014832191496251),(1373,1058470171206344843),(1374,1058460275534078091),(1375,481918149437308975),(1376,127008760782983),(1377,14832722120),(1379,9187564043225576104141),(1380,1035951066040360999),(1383,132506722099345),(1384,1013423726350540953),(1385,1058460275534569670),(1387,1139547610023583904),(1389,126458200121478),(1390,517946396499173414),(1391,1085481873164337325),(1392,1080943078694838302),(1393,9335137985368885264541),(1394,129207784546474),(1395,563014832191553595),(1397,9150148073741452017694),(1398,113259361722383),(1399,1135020362305224736),(1400,355810211233259542),(1401,76171219020334487643259057),(1402,62871706577752443885592712),(1404,1085496717980573866),(1405,132506251952273),(1406,98967590600762),(1407,98967590600734),(1410,136355080093864),(1411,1085495068646342832),(1413,132506251927705),(1417,435806883542358030672054009992),(1420,5301854223),(1422,1080992561818869790),(1423,123709286916241),(1426,1085496716369961130),(1427,16912441374),(1428,3948067134974747607087),(1430,9298244509318174744777),(1437,535987736466440234),(1438,74054565611136138632970388),(1439,127001244287006),(1440,136355549880488),(1441,55617266144289887205113992),(1442,702640710599696416),(1443,9150666051479267770541),(1445,7896161342680993431751),(1447,128653330440220),(1449,1053941280395296874),(1451,1035941169227751463),(1459,128658296397871),(1461,103365435662481),(1462,414381198463688733),(1471,7711459685072970612876),(1472,66526963794000),(1473,15436791927),(1474,70730425021172784260440081),(1475,3579078210304491118609),(1476,463901001343385614),(1478,563017031550353505),(1479,1080943082922696719),(1480,1008919572671488015),(1483,9298244509318241558704),(1484,78617161973782),(1485,1135035756072149085),(1486,128656685785135),(1487,121509928083591),(1488,98968060395691),(1491,914299450343251994),(1494,15436013683),(1495,914281307998478367),(1496,702614872076328991),(1497,114363102445583),(1498,1044962122311016615),(1499,113259898847264),(1501,66799977621737040052887692),(1506,1085496716705767594),(1507,3813551096499689358700330731315340),(1509,138544975134752),(1510,139103456174248),(1512,16643973210),(1513,9335137998015349260457),(1516,463901001544753174),(1517,15704481822),(1518,113253590360079),(1519,1121528813467697312),(1523,9150666051479267508358),(1526,1058470171139219594),(1527,1085491219214500000),(1529,648571676547883039),(1530,211686776753045521),(1533,138555109113975),(1536,8855491110952751194142),(1539,1007646),(1540,16643973178),(1541,123155772473377),(1544,10201554968),(1545,136355548946544),(1547,1007670),(1548,98967590600794),(1549,85772108308513),(1550,1139543212648358057),(1551,136347495161883),(1552,98967925956720),(1553,1062978719844016334),(1555,9335137998015013953709),(1556,101166680875153),(1557,1085497266461343889),(1559,103915124400218),(1560,7600409871577010921494),(1561,8633553658086498230294),(1563,1139543212648317100),(1564,138553499295945),(1565,9187559540726467059880),(1566,78617229123610),(1568,72846414748457629229113520),(1569,8892384612848831684753),(1570,72845344589573134576918664),(1571,128657222721642),(1572,103915124400267),(1573,9150666051479267893455),(1576,13825433678),(1577,1040449725651345550),(1578,15436406927),(1579,1135039612953878697),(1582,9664684048),(1583,1008859095236861974),(1584,74961702814824861019668632),(1586,83572548124705),(1588,1134992876326101017),(1589,15704481859),(1590,8264992619920727711840),(1595,1139543212648267964),(1596,1080987065535692849),(1597,1008892088638775327),(1598,9150233644879191466009),(1599,995409880751382726),(1602,8264573723023847448590),(1603,121509995208846),(1604,15436046438),(1605,128657893843040),(1606,10469466139),(1608,968390482009923719),(1609,1040455773166665935),(1611,55616380669045303061651592),(1612,56825306493165181198278796),(1616,1085495068377850032),(1619,1085484072322023622),(1624,15705161839),(1629,702611022107893777),(1634,128658296463466),(1635,70428083376767420421308561),(1636,136904298856605),(1637,247715573772009497),(1641,138553498493024),(1645,83568923762711),(1646,13825064987),(1647,10403070095),(1649,15436013626),(1651,64986551913254707258335368),(1653,138548935090204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac380843b0fb5 0x1be421283bb074a 0x8c359805100a6 0xb1c0ba829f0e0e) (w 0x56c37a870309fa 0x1c2406d80d50f8a 0x1bec053809f007a 0x8e0b283191352)) (q (w 0x13c06380210d65 0x11a40118b7f023a 0x8e053831902ca 0x3262012c4331281) (w 0xc640b280b30aa2 0x1c24268801a80a3 0x1be40ba8691007a 0x264163829f0de2))) (q (q (w 0x31c01286fb00a2 0x8401183190d66 0x960538165023a 0x3fc0a681490449) (w 0x240308089009e 0x59408e8021004a 0x2ca012c0a70632 0x9401181650816)) (q (w 0x8c19a83188047 0x5040aa4023804a 0xa041428095136a 0x9608c831902ca) (w 0x92028c0cd047d 0x8c18c8a1f00d2 0x9608d82c68047 0xcc18c8165136a)))) (q (q (q (w 0xc6204fc0230136 0x26d418c40a79352 0x15e20a0c0230066 0x8c0a08165021e) (w 0x5260b28148821f 0xf3c11f80cd0fd9 0x884057833d05b2 0x101a0bac165143e)) (q (w 0x52c4e78175063a 0x28720bac1650632 0x8941f582d90f8a 0x155404f814902ea) (w 0x5040b286fb0d22 0x43c0118035014e 0x1a450f8312813f 0xc640b2809f00d6))) (q (q (w 0x254163409f821e 0xc640b280d9022a 0x28450f82c6812b 0x25404f815500d2) (w 0xc640b280230282 0x206c07d86f48047 0x1bec585805f0e06 0xf43eb869102e2)) (q (w 0x25601186330632 0xc6404a880f0ab1 0x5ca011c0230c66 0x155c3ec82b5007a) (w 0x1a4204ac319149e 0x195404a863302da 0xe2c37d40958046 0x8e0118655012a))))) (q (q (q (q (w 0x20a04ac7d90a8d 0x2b9c384409f9706 0x29e3788703056a 0x2c7c05382b30915) (w 0x293c2ab87d9072a 0x12c4fd40a78802 0x252087c0230d22 0x1be421a87090b22)) (q (w 0x293c2ab80a708d6 0x43c37840958306 0x6144b640a78df2 0x29e053810f94a6) (w 0x1b520a0c02305d9 0x50437c407b80f6 0x18cc05386f500f6 0x274664407b812a))) (q (q (w 0x506159841a813b 0x29c0a4c17f15a1 0x1ee1f8807a814f 0x25403c8023008d) (w 0x5a023c691014e 0x582023c04700f6 0x2e0a03cc6910046 0x302203dc7db07de)) (q (w 0x88c0d540958336 0x5ce2048082814f 0x29e15884eb014d 0x1a4a0bac36f1701) (w 0x19d438887131426 0x25cc041417f802e 0x6ae262817a8307 0x2c2176c367088d)))) (q (q (q (w 0x12cc18a81fb0126 0x2b8c0ad826114f6 0x24002822d05c2 0x32049c2b30586) (w 0x7ee1898281050a 0x1c406a814b018e 0xacc053809302f2 0x240b284370872)) (q (w 0xb6401a86668127 0x8fa01ac22d02b6 0x19e433a8261955a 0x1453880f50196) (w 0x35c0fd430f8012 0xd41e7867b061e 0xc3e004841f00e6 0x5fa18ac22d1071))) (q (q (w 0x29c407a801704c2 0xf141e7875703f6 0xc3c01a816b01ae 0x1cc002841f18f6) (w 0x240b28c0b062a 0x5fe049803d014e 0x3d400b8441047d 0x7ec34d80e114e2)) (q (w 0xd406b83c5079e 0x1cc0bf869d1836 0x24c60580a7062a 0xd60b280050012) (w 0x1ce14082850015 0x302c049c22d025d 0x258c277862081af 0xb8416380190fa2)))))) (q (q (q (q (q (w 0x5fe1618095045a 0x3e3628171001d 0x258c0038229058d 0x1c40a580d9001e) (w 0xd40b2813502fe 0x29c06b82b30872 0x17fc1894135807a 0x4bc114800b01b2)) (q (w 0x59409a800300e6 0x29c06b8439006a 0xd40498178806b 0x24e07b86c4806b) (w 0x18ac24381750d2d 0xb0c354812f045a 0x107c01a869d05b2 0xd606b8439086e))) (q (q (w 0x5ea06bcc070105 0x1db400c812f89fe 0x11043af413588ba 0x5fe27f868e82eb) (w 0x620fdcc1b0d39 0x5ac3ab42618402 0x20043b4430f8cf6 0xc5627e84fb0e6a)) (q (w 0x4d601e816b0269 0x6418cc599025d 0xf409a86750d06 0x4d629786fe807b) (w 0x5a18ec36704c9 0x20c2b7846f14c2 0x15b219ac4c5056a 0x2eb42a3436f898a)))) (q (q (q (w 0xdb438184e90d5e 0xcd426284010df6 0x324c5d6438b86ce 0xb5c191825d0a8e) (w 0x4d219ac4c5066a 0xe2c37a83351002 0x134415a84c506ce 0x8c132870906de)) (q (w 0x1af209ac4010df6 0x4d420086fb0046 0xcd629e834c826b 0x21ba018c0310239) (w 0x1f141af436f825a 0x13ec3ad40898112 0x243c559438b8ebe 0x5c431d439595c2))) (q (q (w 0xf463fe8082878b 0x18ec3af88731201 0x101e0be814c8803 0x195a205c00f0bf5) (w 0x1972219c69302de 0x1da221bc69b02de 0x18ea223c641144e 0x225a22ec635127a)) (q (w 0xfac3e14469914a 0x112c320448787c6 0x1a843b4875b0e2a 0x12ce5f987128897) (w 0x8c0da8275046e 0x111e5d68447134e 0x1a8434888810d25 0x1434223cbad088e))))) (q (q (q (q (w 0x52c2038b7f1002 0xc9400c810f02fa 0x13c24344e980ce 0xfac192808909d2) (w 0xf8c08683f70f62 0x3e407f80e101ca 0x23e411f40898006 0x89409882b3135e)) (q (w 0x89c1688130864b 0x30a405580a9067a 0x13c2055c04f00ce 0x4c41a482b3055e) (w 0x27b4209877085a3 0x107c4cc87fb05d6 0xe7418084d505a2 0x97454742d18abe))) (q (q (w 0xd2602a83430ea2 0x2bb443781630d25 0xd24098829f0032 0x19c19284d105a2) (w 0x2ac02a8057023e 0xfac1f883f702fa 0x1d5a055c7b107ea 0x76c10982eb072a)) (q (w 0x23c4b58aed00b6 0x107c1f8855f0032 0x19c20383f51586 0x89c333405b8f62) (w 0xaac157800b00b6 0x19c055814b16fe 0x43408981110f62 0x3fc070802907c2)))) (q (q (q (w 0x22400180f902fa 0x4c429a822480b7 0x25ac00c408f8216 0x2c25284988157) (w 0x88c2b884af012a 0x31240be82c70af2 0x1941128154821b 0x42c144807308de)) (q (w 0x4360be8c49021a 0x11bc1eb825118ad 0xacc1fb81a70fb6 0xa14114823d058e) (w 0x4360be810d034e 0x24c45cb84df0f61 0xa1411482c70566 0x2e24225411182fa))) (q (q (w 0xc9c26981db00f2 0x111c1eb407989be 0x3114576807908f2 0x44425481d70f62) (w 0x8f416382b307ee 0x5f40d382850452 0x89203ccb0b0032 0x29dc0a5815505fa)) (q (w 0x1ec41fa84bb00ce 0xc288802907ee 0x19c0aa402981b2 0xfd406c87b1017e) (w 0x2444111800b0052 0x23a014cc4902fa 0x15c02a8b25173a 0x42c03980650296))))))) (q (q (q (q (q (q (w 0x43403c8c490052 0x5f4044805b0032 0x38400180ff01f2 0x1564ed81f28053) (w 0x1bea02bc22315bd 0x2e6c1c9405b910e 0x66c04140658eba 0x41405b810680cf)) (q (w 0x14244eb40738666 0xb7203cc01912e6 0x1322044c72301e6 0xb3c165801912e6) (w 0x23e38584bf18d6 0x2de12889db054d 0xb3416784c51171 0xb2c20e872481f3))) (q (q (w 0xbcc3974105859a 0x1ca412881050b26 0x4160cd80f9011e 0x42e16582c90dd5) (w 0x2da082c1050e15 0xd64429410d898a 0x12a424982fb092e 0x2e841b98a770876)) (q (w 0x137412883d70372 0xdd2088c4e109be 0x44e26e8aa1158e 0x1c2a082c1050d29) (w 0x123436c40f981f2 0x1c9c2ba82cf0592 0xb242464105820a 0x1ca20dcc727059e)))) (q (q (q (w 0x42c34a41d78992 0x9440eb410b8db2 0x1cb439183e91926 0x12bc2b8856b0aee) (w 0x13fc16782cb0b8e 0x1c2c082872b0db2 0x324a082c10b0e42 0x6e40ebc2510702)) (q (w 0x23c07c87290112 0x42c3908695020a 0x78c47040898db2 0x22604486f2811f) (w 0x1f0a07cc8df1001 0x1012082c2f107ce 0x2832085c251000a 0xddc1c4895f05de))) (q (q (w 0x41411283b105b2 0xcb40858391076e 0x42e00282511582 0x42c0dcc5830735) (w 0xa9a085c32d04a2 0x94453b41db95ca 0x9440ed410b8216 0x78e1288a8e83b7)) (q (w 0x308a0f9c4e3054d 0xf7c5a541338266 0xb2e1748a988593 0xb2c1278a410b75) (w 0x7cc18583690266 0xfe2099c10b04a2 0x8ec18883ef0b06 0x4cc08582510592))))) (q (q (q (q (w 0xb2c4df82d303e7 0xe041b4810b04a2 0x69c015423b84a2 0x7ca127c23d04a2) (w 0x2ed458341f38722 0xb4c3078309075e 0x1334099810b04a2 0x42e1c881db0476)) (q (w 0xb6419f8abb17d9 0x8ec08581f304a2 0x4ac0af410b8722 0x332c34e407f80fe) (w 0x2f740af41338cbe 0x7ce3d8866a83b7 0x23211dc3f10cd5 0x23644008463070e))) (q (q (w 0xb2e1c38a568593 0xb6c17886cf002d 0xb3e48f88e0859b 0x5b43b98a4f0c95) (w 0xb463558c6902de 0x308c26f80570549 0x6e4128837709be 0xe441538c53065a)) (q (w 0x94417b8ac10762 0xb4c6138b4680af 0xda4191803705ea 0xde12882a709c6) (w 0x94415083810621 0x8f4292824e8373 0xf5c0d38be6849f 0x94415382d3049e)))) (q (q (q (w 0xa9c26f80570372 0x6e40cc805906d2 0x9441538ae500ae 0x29dc1ef840480b3) (w 0x6e612880570012 0x83c0dd81a51741 0xa842918419092e 0x15c02c81b90332)) (q (w 0xdc12882a715ca 0x16629e82d4806f 0x4de09b821f08a1 0xeaa0ccc5730911) (w 0x9a41b5807f0a92 0xb9203fc08904ca 0xd4c1ab85e306d6 0x6e6044816101e2))) (q (q (w 0x255a127c7c51579 0x42c3d042dd8662 0xfdc40e42e590b2 0xbde42a808285d3) (w 0x179a000c0890001 0x2242f442fb8112 0xc2e04485de85fb 0x10a188c0891129)) (q (w 0x22413540438112 0xc96044854884d7 0x27da193c0891109 0x2243f7432d8112) (w 0x2f604480bc8663 0xa2039c08900e5 0x31ec0fd40298012 0x3be2bb80ee8113)))))) (q (q (q (q (q (w 0x9d20fdc5010a5d 0x2bcc23c43338aee 0xd262b389fe867f 0x2f7a0a3c2c3028d) (w 0x15c427743578b46 0xda60b584a686b3 0x21fa1b5c4c3129d 0x237c1af437581e6)) (q (w 0xdf4340435f95b6 0x1e1c38087170d46 0x5c4669437792e6 0x20a1bec851164e) (w 0xd3c1ed438197b6 0x258c5a1434f82c2 0x2a411382210da6 0x5c4325802f00d6))) (q (q (w 0x1aac0b287731122 0x3a416c83f10713 0xb4433583eb0ffe 0x101c47c80508723) (w 0x321a028c0d502aa 0x1ac0288225067a 0x1dcc44881710c96 0x245416c83f107ee)) (q (w 0x1aac0b283910542 0xe46168866b07d6 0x640da85f50609 0x2fec112894f0efe) (w 0x192c03580510e12 0xfdc3b9889102e2 0xf9416c82db07e2 0x1aac0b282a1122a)))) (q (q (q (w 0x146168866b07d6 0x1d0c5fd87fd03a1 0x5c4325808b0032 0x1ffc1f883f70ee6) (w 0xb44335839100a2 0x8b448e40518d56 0xb4411d41d1871a 0xcc35680c08477)) (q (w 0x5941c480a90ffe 0x192c035816f0cd6 0x2244355877302e2 0x74407d878c860b) (w 0x1aac3b981710c96 0x1e4c2b284c50476 0xcf418240fb80a2 0x192c0358165015e))) (q (q (w 0x2244355877302e2 0x3ec4578082815f 0x1e4c2b284c50e86 0xc6438f40fb80a2) (w 0x1c24116878d0032 0x1ffc356802483a3 0x2bc059808b0066 0x1440b287c503a2)) (q (w 0x19ac448806b05ae 0x1dcc0b8864b02de 0x3ea012c6ab0476 0x5bc335802507ee) (w 0x96355823b0ee6 0x9601282d103e5 0xde426f83290961 0x2be423808280a3))))) (q (q (q (q (w 0x994008812b00e5 0x41c0ae87eb04d2 0x62008c0e702de 0x9fc27640738a16) (w 0x6c449c888b0d52 0x1cfc1c3822d0046 0x5e435186970d4a 0x25cc08085cb00f2)) (q (w 0x6428484ff0a16 0x1a9207dc45902de 0x94a080c64502e2 0x4dc12f80c7167a) (w 0xa40728a71001e 0xaac06c8281111e 0x28ea007c17902ca 0xa2a072c281050a))) (q (q (w 0x13844458519093a 0x2bfc35482e1020f 0x9dc14082890582 0x25cc35181790b96) (w 0x52a095c4f700f2 0x17ec5e280c700e2 0x364447802903d2 0x4ac1638223116e)) (q (w 0x142c34b817902ca 0x13dc4b986a30032 0xf3c234831280e3 0x36412f8bc5144a) (w 0xb1c11188b703d2 0x116c083412b8006 0xa244b182c10d52 0x14120812b04ee)))) (q (q (q (w 0x172c0b284f700e2 0x1a8c285869702f2 0x1c603c801912e6 0x135c163829f05a9) (w 0xa1423d86ab1116 0x1c41148bd31422 0x59403c86a30d42 0x14240bc89730b92)) (q (w 0x172402c40718032 0x75c08840598c96 0xb1c329829f00b2 0x2844142861709ae) (w 0x69411484a917a6 0x190c0bc8165034e 0x18dc284864112e6 0x28ea02cc0190a16))) (q (q (w 0x2892083c2af0556 0x96456988970626 0x145428882f5091e 0xdfc05f8a248223) (w 0x3a095c0d906f2 0x137c265828f135a 0xac09587f10a2e 0x88c51d80d90222)) (q (w 0x41c0bc8165058e 0x8dc1e68526801f 0x172c2e4846d04a2 0x14e45568350826f) (w 0x7dc31d8979002e 0x4dc57c802703ce 0xb84270851b114a 0xa2416080e50ca6)))))))) (q (q (q (q (q (q (q (w 0x18d402c8107001e 0x5c432186410c6e 0x13fc284810100e2 0x644b981790a16) (w 0x5dc011845902ca 0x1a415b8154801f 0x1c628384f280b3 0x39620f85bb0edd)) (q (w 0x195a083c2371181 0x24a09bc71d0afe 0x2ec4349409381ea 0xa7c1b7865682ef) (w 0x301c07d8082834b 0x746011816f103a 0x2ca0f3cb270105 0xee5078a570076))) (q (q (w 0xa1c50580690442 0x2b4a0f9c16502f2 0x126c530825d06f6 0x6b40da873f05e2) (w 0x40c13a41ad82f2 0x6b411b857115ba 0x6b625780828207 0x7de1078211047d)) (q (w 0x26dc0e58ab70359 0x7dc57f82270166 0x1ac210839f0542 0x1a3c0818a6106f6) (w 0x102421981f31852 0x8c0b281791836 0x7440b780fb08b2 0x2cfc0c081cc8207)))) (q (q (q (w 0x126416984b90a1e 0x1a9410c8aff14c2 0xb1c06886a5025e 0x1024081802309ee) (w 0x116460d868f0866 0x7440b78a0b02ca 0x162c29d82d4825f 0x66c58e8181895a)) (q (w 0x1fe40418a1b095e 0x4bc11382c7053e 0x102407d80231416 0x11640bc8c1b0866) (w 0x4be0b7816503a2 0x5be1f4822501b9 0x1a40b785710379 0x10cc09781a9055e))) (q (q (w 0x74408181791836 0x1164011816501f6 0x4be18c80228207 0xc046158c230a35) (w 0x4bc33283c109c2 0x6432b83590cc6 0x74626280230442 0x194414182ab01a1)) (q (w 0xa1c16341f388f6 0x4bc32b41f7844e 0x7440f986650032 0x11b401341d182f2) (w 0x7844e98b3b03a6 0x13433184ef09b2 0x19ac33284b9084a 0x195c11a80d107e6))))) (q (q (q (q (w 0xa0c15584990812 0x306c0e8865d034e 0x74e00c84590206 0xacc32b801b0cd5) (w 0x74c32881f7053e 0x193c0bc865d02ca 0x11640818c1b03a2 0x32440c480b28037)) (q (w 0x30a41f4816f0f8a 0x6a415780690442 0x5e40b281d10036 0x6e0818c1b08b2) (w 0x19820c4c86b1851 0x25cc284866303ae 0x40c60841d18032 0x1cc0e8865883a7))) (q (q (w 0x92c11f41d78106 0x15ac0eb41f384ae 0x74c011801b0cd2 0x1cc0d541d38206) (w 0x7de097801883af 0x199400c812f0865 0x193c0d2845901a2 0x7dc0e940d18046)) (q (w 0x13b41c38658841f 0xb84335853d03ae 0x8b400c83590cc6 0x15ac0bc820f0cca) (w 0x9dc011864f034a 0x19a40e984c501a2 0x40c22c865d0036 0x6ac011401b8866)))) (q (q (q (w 0x40e19b865e81a3 0x2c120d2c81d0105 0x2fc56182291002 0x257c5f783ed07de) (w 0x77c19340bf8706 0x74e14c829b03ba 0x9ca0ebca470ce1 0xce4098420f9592)) (q (w 0x7cc1d182a10eae 0x1c4c34e885d0356 0x94410741f384aa 0x2aaa11dc1ab0462) (w 0x30ac178838708ae 0x1cd43b687690596 0x6428584ff0a12 0x92c0f9823b04a7))) (q (q (w 0x272415582c704ae 0x17c43b8818904fe 0x40c34e80e70032 0x1f1461c801c8313) (w 0x1a423b816f01ba 0xaec0d589c907d2 0x7612981890506 0x3761638c2918d9)) (q (w 0x1a40d5803b02dd 0xaec00e89c910ba 0x5940c480dd0506 0x13d200ec0230036) (w 0xee143885d1916 0x1f942778181102d 0x594163829f10c6 0xacc27a87730ed6)))))) (q (q (q (q (q (w 0x217401d82c71916 0x7400c801b02ca 0x20c01b88168077 0x2b2413a416f846e) (w 0xffc01b4181902e 0x6427a816f0302 0x6c081869d01ce 0x59416382b30046)) (q (w 0x1c4c1598cd304a6 0x7400d8165058e 0x2adc3b4416f8076 0x62628585090e6a) (w 0x6240d58497041d 0x7540e482870be2 0x7401d816f04ee 0x40c011869d01ce))) (q (q (w 0x7652780190036 0xee2f8820f0031 0x5be3b58c8b09dd 0x1dac0f0826709dd) (w 0x30ea0e4c76d09fe 0x4bc0eac499009a 0x9fc3b884090392 0x643b681030046)) (q (w 0x2e420e4c01b0e26 0x2cec2368213004e 0x1dac3f281e109de 0x75411a83f30972) (w 0x13fc20482830932 0x1c4c15580190eda 0xec01b816e804f 0x7240d580270be2)))) (q (q (q (w 0x1db44e480e709fe 0x89c1108a4f0d3a 0x8c00e8219045a 0x7600c801b0206) (w 0x19fa013c2510055 0x4bc13981b50216 0x39c33a8a310046 0x6c081802302ce)) (q (w 0xae00c801d0112 0xfb44708239123d 0x74044802b0077 0x5be3e880828057) (w 0x59c518801909fe 0x6c08180890076 0x1a1c13f801d0056 0xec0b3802307de))) (q (q (w 0x6c081801d0112 0x23846638ca08057 0xb3c0158a3d045a 0x760b2801d0112) (w 0x740bc8a531299 0xee63e86a88057 0x3192044c56b0401 0x2243c182d10b22)) (q (w 0xac4af83ef0076 0x744a68179021e 0x59400d81030032 0x761f8801b8046) (w 0xae07b80290341 0x3114059837b04c1 0x131401987b100d6 0x17e4175403b8ae2))))) (q (q (q (q (w 0xc940b140898ee2 0x14b4104808882cf 0xec2b187fd0462 0x1ec41b3837b02b6) (w 0x37c0a2811707ee 0xac08e813f01b6 0xa141598ce7047a 0x69c1138b6b0066)) (q (w 0x594011801b003a 0x2c4035879a8077 0x4c406d81150152 0x1640064089858e) (w 0x464098405981aa 0xacc163828100b2 0xa0403486d280b3 0x1b4a06fc2c702a2))) (q (q (w 0x9208bc2ab055e 0x4fe66f804f01ea 0x4fc03480c10111 0xb1c06f82810da6) (w 0x6c01d8059022e 0x13c044405982ca 0x1a40a885390182 0xb1c1408c19009f)) (q (w 0xabc0274089985e 0x109406e82811392 0x6c00e80590112 0x13e20f803b02ca) (w 0x340348bbb0a71 0x237c57a40598012 0x46409887b10236 0x6c163828100b2)))) (q (q (q (w 0x10b202cc03b02ca 0x22657e812d06de 0x45a06ec93d15f9 0x1ab461789af0112) (w 0xacc15582af09ee 0x8c0278059053e 0x3dc4c1404f8076 0x1304643822480b3)) (q (w 0x52c21c80cd04be 0x2941fb87b10182 0x364673809b0142 0x237c46d82248113) (w 0x904260825e814b 0xfdc1fa8999014a 0x68c030814b02aa 0xa0406c80590112))) (q (q (w 0x10944b8841880b3 0x2261b98a5b0da6 0x22427282090c35 0x13fc60c86b7025e) (w 0x2c003800d1392 0x16457e8c2115fe 0x594011801b003a 0x13c00c82210076)) (q (w 0x3741d1841880b3 0x272460c8425025e 0x45c57e8c2114b6 0xaac27b86ad135e) (w 0x88400c80590566 0xee00e803b009e 0x185457f816b1391 0x46c04b806c809f))))))) (q (q (q (q (q (q (w 0xb1c00d80598f62 0x2172036c1650442 0x3ac3ab408984a6 0x17c403688910112) (w 0x884163828902d6 0x7401d8b6b009e 0x2b2036c01b02ca 0x88416382891462)) (q (w 0x2dac02781650cea 0x1b401d801d0036 0x22402c86888113 0x13c0b28221058e) (w 0xec00e801b16d6 0x1384615408980da 0x1a0c2a68677012f 0x22427f85050a16))) (q (q (w 0x884036867d0032 0xec00d8b6b009e 0x25c34b406d803a 0x13fc28586a30d4a) (w 0x226110801912e6 0x1a82052c4c51719 0xaa41dd8b3f0f1e 0x2242052c42b014a)) (q (w 0x207433680a500b2 0xb1c14486a90046 0x5940bb82210112 0xec00d8b6b009e) (w 0x16600e806d0d3a 0x16435280a703cd 0xa24036881d0112 0x2dac0278221058e)))) (q (q (q (w 0x7400d802302ca 0xfdc57540598076 0x1e4174808280db 0x2244593842b00da) (w 0xa7c00d80230562 0x19b400e869d00b2 0x207406b406d8076 0x6c011807907ee)) (q (w 0x1a9427f81bc8113 0x74347869d02ee 0x8c04485710076 0x30dc60e8300814b) (w 0x2afc35180a5015b 0x5dc3478089046e 0x1a740368aff0572 0xa7c01d801d0046))) (q (q (w 0xf415c406d80b2 0x7401d805900da 0x2962a6876a8113 0xae405687d106b2) (w 0x8c02780890032 0x22602c801d0076 0x15c40bb801f0031 0x9b4389401f8046)) (q (w 0x29400f80d78cfa 0x20c4430401f8046 0x19dc039886f02ae 0xd9c06b816b02ee) (w 0xa7c615801f0a36 0x80c110802300da 0xac401d801d1122 0x1a0a044c0590112))))) (q (q (q (q (w 0xec0b5817703ee 0x8c06b808900da 0x16414f803b003a 0xc589408980da) (w 0x12dc0ec8c55037e 0x37627182a481af 0x37464588670149 0xfdc1fa87b101ae)) (q (w 0xa7c02782b90066 0x1b433e87130242 0x6c01d80890032 0x7415e82bb02ca) (w 0x27f405240df80b2 0x2b9a08bc8910cfa 0x224408b8187102e 0x37c15881f50406))) (q (q (w 0x1c4c090801909fe 0x7401d867d0eda 0x37e044806d00b2 0x61c25787a115cd) (w 0x45e0b586830046 0x29443a83f71461 0x7d41018891022e 0x5dc00e801b0562)) (q (w 0x219a08bc16b0d06 0x3745a780a50246 0x641fa87b101ae 0x89c019828507ee) (w 0x5dc08b804f0572 0x6c0b280df02d6 0x16414f801d0076 0x56a027c08900da)))) (q (q (q (w 0x164101851b07d6 0x1b600d804f045a 0x1b415c88390f61 0x6c02c804f045a) (w 0xafc28d404f8076 0xa5c42f87fd02b6 0x10ac2094059847e 0x7c34e866d0d52)) (q (w 0x147426b8b0505de 0xfdc02c815b0a36 0xa7c12d824d1122 0xab400e803b034e) (w 0x6c140822d058e 0x6c1f5804f02ca 0x1a940b58682803f 0x28c404140598eda))) (q (q (w 0x13fc00d816b07ee 0x7401d801f00b2 0xfdc27a406d8032 0x1b400c84ff0036) (w 0x7401d801f00b2 0xfdc27f81a480db 0x64036801b0046 0x7401d801f00b2)) (q (w 0x334c0b58b2680b3 0xd0c3d8406d99d6 0x7c01e84e70846 0x1b400d804f055a) (w 0x301c00e803b00b2 0xcb40b3401f80b2 0x7740d781b30bca 0xee109821503be)))))) (q (q (q (q (q (w 0x4443d8812b15a5 0x142c42e873505e2 0x1dc4a987690076 0x1d9c34e87130c7a) (w 0x36412180230d86 0x69c11780190432 0xa0415582c70352 0x7400f8c0b02ca)) (q (w 0xec31a403d8036 0x13e0b8863f0c5a 0x2d4293824113c9 0x179430c830b08e2) (w 0x6bc0d983310bd6 0x8540ef81dd167e 0x1a840cd8213039a 0x13c34f868b0d26))) (q (q (w 0x13e121802312a6 0x223a02cc4870fe5 0x1d457684870f96 0xa040d3801901b2) (w 0x21440b88b2680db 0x22401a88328113 0xf4007806d009e 0x6a40d38019045e)) (q (w 0xaac163821901b2 0xa0400e801f1816 0x1a01ec1650036 0xc607b89630062) (w 0x6c07a80290815 0x13e00e801f1816 0xa1408e81cf058d 0x3403787b080db)))) (q (q (q (w 0x2944027840b00da 0x5940a781550092 0x7400f8c0b0036 0xd8429b400d807a) (w 0x4e41a0834709a6 0x21bc259876e8093 0x3c0c4406d874a 0x334036823e80df)) (q (w 0x1240a6811f019e 0x1ec42b186530ad6 0x940f4808d07ee 0xa7c00c80230012) (w 0xc402782b30ffa 0x7c605800d055e 0x59400d803d003a 0x1b603780828093))) (q (q (w 0xfdc037c6530ad6 0x1242058c490396 0x1ff400c80230eaa 0x3415780310566) (w 0xf400e801f1816 0x472024c1650036 0xc402780490576 0x6c0b2800d055e)) (q (w 0xf400e801f1816 0x643fe806e801b 0xe44cc81cb07ee 0x6c011875507ea) (w 0x3400e801f1816 0xe8446d808c8073 0x52c1fa8ac311be 0x302c00687b1068a))))) (q (q (q (q (w 0x13c01c811d0576 0x59400d801d003e 0x640dd806c8093 0x147c0248225098a) (w 0x15ac1a188df050a 0x1ec401182890ca6 0x13c01c811d001a 0x6c00e801f02ca)) (q (w 0x12428d8b408093 0x237c08e8289050a 0x59401c87b10686 0xb04006801b009e) (w 0x5940278039023a 0x29440a540398036 0xf401882af03fa 0x7400f8c0b02ca))) (q (q (w 0x1b7a024c01b0072 0xe74112832b062a 0x1ec2027c76d0006 0x112442d406d973e) (w 0x15ac027800f0202 0x1b411284c50046 0x341fa8999004a 0xa2432980f70006)) (q (w 0xc41578049058e 0x594605803d0072 0x13e00e801f0036 0x14f4027839909d9) (w 0x194c2b5806d044a 0x12416382770512 0xfd41578999004a 0xe400180f70062)))) (q (q (q (w 0x6c0118165001a 0xf400e801f1816 0x3608c82c68007 0x22dc51d81711391) (w 0x102a012c2290446 0x20a003c0070016 0xc62b5800b801e 0xbc43f440398046)) (q (w 0x142439a8769114a 0x8a024c0190a16 0xee4205404f8412 0x12439a8769006e) (w 0x13c285850910ba 0x35400c80070056 0x302c00d800301b6 0xae01e801d003e))) (q (q (w 0xe401582af0019 0xf4012800302ca 0x6c00e801f1816 0x7400f85a106fa) (w 0xb1c1428006801b 0x302c0b282b3014e 0x5c43554007804a 0x194a012c7730c96)) (q (w 0x1c012800d07ee 0x6c00180d5007a 0x1e00e801f1816 0x1172006c3f70035) (w 0x922015c17112f2 0x9e411985410546 0x1db438984ff0076 0x1dc36187670d3a))))))))) (q (q (q (q (q (q (q (q (w 0x15ac005869d0c7a 0xe62d0837d0046 0x8c2d0837d0061 0x7400f800d0ca6) (w 0x64329803918f2 0xc0698007001a 0x62001c01d003e 0xc64389403189fe)) (q (w 0x1c3b68023006e 0x2e1201cc01d0032 0xee31e80190f2a 0xe43b482050c79) (w 0x7c011869d0076 0x6400e80070eda 0x1f4444687b0800f 0x34329856b0106))) (q (q (w 0xacc0038023001e 0x7c00180251816 0x2662003c01b003a 0xc012800701d2) (w 0x6c00e801f1816 0x1d44a980188007 0x361ac8662800f 0x35464b80c716fd)) (q (w 0x7601080fe8037 0x1f140ad882d0e75 0x7408e80db003f 0x1f4405480b30036) (w 0x89c0198003188e 0xabc1558b53050a 0x11043ae401b82ca 0xb641e18021847e)))) (q (q (q (w 0x26bc00e8143061a 0x2d4c1138003002e 0xe607082af0556 0xe406480cb0041) (w 0x47414780e10ac6 0xcc00d814500d6 0xaac1578b53050a 0xc00b81650566)) (q (w 0x1ddc54e873a8037 0xf2c49782d90892 0x3240dd825f0a76 0xc62387d1000a) (w 0x36408e822d0f02 0xb1c050828f0f0a 0x1a45a981650502 0x16035801b16d6))) (q (q (w 0x112416c82e30e75 0xc62387d10792 0x259c1b1873a8043 0x1a8c010814f023e) (w 0xf6c16d80050c42 0x643c0811d01c2 0x28c11680990142 0x2d4c14080d9058e)) (q (w 0x594030806b00d2 0x2dac0018c47002e 0x742e740058036 0xd7c1668362803b) (w 0x474017809b0d46 0x764738701003a 0x237c00e84490e75 0x3643c08c9902aa))))) (q (q (q (q (w 0x30a41638b53045a 0xc62387d102ca 0x76002801b16d6 0x8646f811b0ccd) (w 0x8840028165178d 0x2dac00e828116a6 0x7c05940338036 0x88401980db022a)) (q (w 0x59400e828116a6 0x2dac0018c470fa2 0x8200ec0050036 0x2dac1408b530442) (w 0x97c2208210803f 0x30a41898b531192 0x1a8c3ae80f3003e 0x30464c80cd018e))) (q (q (w 0x2dac002801d01aa 0x5c0b284590036 0x20a002c7010006 0x1f4407d801b988e) (w 0x2c00286630006 0x15340018c470fa2 0x311c1fb85cc800b 0x765b380188017)) (q (w 0x131c00fc00b0105 0x182c190401d803a 0x4a40dc80f10002 0x21c578807f024e) (w 0x324c39d8b9d081a 0x143ba86c90032 0x9741e986a30e02 0x12143d8832f07d6)))) (q (q (q (w 0x192000c01d0e2e 0xacc340401d800a 0x268c3ae8b6b084e 0x9a420f84e716a6) (w 0x1400e80a70032 0xbdc3bb40018002 0x6000800b0fa2 0x2e05384e716a5)) (q (w 0x1427c88cf00b1 0x190a00ec0010d46 0x1d743518c43081e 0x1d7400e8cb10002) (w 0x63e88717003e 0x1d3407980051865 0x1d7435187010002 0x5600a82748003))) (q (q (w 0xd9403a843d0d45 0x1c0400282f114c2 0x5ba00ec0010cc6 0x74662801916ce) (w 0x24e200dc01b003b 0x71c0a3833f05da 0x6c42c8b670586 0x1d3400c80050812)) (q (w 0x14578401b803a 0x39c00d873b0032 0x1a8c00086630e02 0x1b2400886a28037) (w 0x1e14380827f0eea 0x1d7400086630036 0x4640880828003 0x1c4200ec34f04c9)))))) (q (q (q (q (q (w 0x1b34355401f8a86 0x6e00d876a8043 0xce0db82fb0be5 0x20a01cc7ab0ead) (w 0x63c10b403b88ce 0x120c00b403d8322 0x1c0c27d86fe8093 0x1bec1b48672809f)) (q (w 0x5c0ae80f30e8a 0x13c22640618246 0x14c2027c6ff0e0e 0xbf430c40659706) (w 0xc1c00b406988e6 0x19cc1b486f880d7 0x2a444618a5a80db 0x11ac21a842e80df))) (q (q (w 0x22623e8aa080ff 0xde0798037002d 0x44c3cf8ac301f1 0x26e181866a8133) (w 0x5a050c4a70ced 0x65c55340a39396 0x2a663f8a34814b 0x1be26e806f08bd)) (q (w 0x23a059cbb302c5 0xc024408f85e2 0x16661e80588093 0x18e1bd806317d9) (w 0xfc44f540b5854e 0x31e14882748183 0x4b419687590bc9 0x32e18e80388193)))) (q (q (q (w 0xb62066c1db0031 0xfac067c7c51056 0xd8419188d681a7 0xf5405940d588ca) (w 0x10541ee40b385b6 0xa9a038c2df00e2 0x136026825100aa 0x18cc37a894b1291)) (q (w 0x35e510851a80ab 0x1e9a06dcce30105 0x118400c40df949e 0x3a61f88337176e) (w 0x3e607984b50031 0x3fe07480fb802e 0x1bc4080c27d0031 0x3fc088c6f90dea))) (q (q (w 0x7040c7803281ff 0x1cec09286768067 0x45657880188227 0x133c4bb41179862) (w 0x46613d85030836 0x3fc38982251796 0xfdc2998cda8237 0x46408d811701ce)) (q (w 0x102403580ff044a 0xc6c58c83528237 0xdb40ae80370f0a 0x20345e88c13183e) (w 0x3fc2f880950ad6 0x37455440958236 0x94418f8a770676 0x20c3e887fd00ae))))) (q (q (q (q (w 0x1cca02bc225012a 0x3764fd8757003a 0x374389801d0e19 0x25402b801701e6) (w 0x4440d5811101fe 0x15e0008c8a803b 0x1804093803304e9 0x5a019c571046e)) (q (w 0x25607980e7154a 0xd8a052c19d0149 0x32e17881050196 0xb340b0854504c9) (w 0x195a07fc01d01bb 0xfdc03a8cdb0c0a 0x3cc07380170fe6 0xfa4251411b81c2))) (q (q (w 0x47e0d58134823b 0xff43f988cf0df1 0x486378801d01c2 0x484092c94b02b9) (w 0x1c2415985788243 0x1be403686cd02fa 0xa2420186fb00db 0x30f2090c1210096)) (q (w 0x38409087f31296 0x3fa090c125003a 0x49609080ff81e6 0x4943ab810b02dd) (w 0x3cc3ec811f13f6 0x5a092c121002e 0xc1a07fc12101fe 0x3fc389810b0fa2)))) (q (q (q (w 0x48408f8017024a 0x2b04533801881ff 0xc5c02986050d82 0x440080750542) (w 0xdc1b387f3129e 0x47c06e826501c2 0x14e00e80ff0242 0xbc43e8810d03c5)) (q (w 0x1d41f88c84821b 0x38407387f30206 0x57403a80ca8207 0x484029810302c2) (w 0x7408f80ff021a 0x200455a8a3480a7 0x107c1b3871f0fee 0x994366854b006e))) (q (q (w 0x48422c80dd04d2 0x7408f80ff05e2 0x1bda065c0530e22 0x1c4c082810f00ea) (w 0x7407f80530196 0x27406e803880a7 0x5c079815d0246 0x32e0298121003a)) (q (w 0x74029811b0241 0x29841b2807502c2 0x7406582f100a6 0x1f541068274803b) (w 0x188c094803280a7 0x110200ac7d5002a 0x1c0c37c84ff13ea 0x32e20b875e8067))))))) (q (q (q (q (q (q (w 0x13fc11b80f30029 0x172c00b80330196 0x41c02c8664802b 0x292019c65b0f16) (w 0xca02cc0f501ee 0x121400a82b50062 0x1c6200ac01d0b96 0x5600e80150062)) (q (w 0x188a018c96f0039 0x5c00c84ff0cb6 0x29646482a68067 0xc600e80330061) (w 0x7401884451895 0xacc0844031802a 0x22941bc838708b6 0x19cc4c2870902fa))) (q (q (w 0x12ac03a841f084a 0xe9c302804b140e 0x1bc437c894b0882 0x172c0294033802e) (w 0xcc00c823701e6 0x5c00e85c90062 0x5c01980f3003e 0x7e018801d0b92)) (q (w 0x974502831d1881 0x329c26580e28067 0xf0c0048aab011a 0x1fcc4a7836b0772) (w 0x246c3b2400985e2 0x26a029c7630cba 0x9c42fc842504fe 0x16418b80530c5e)))) (q (q (q (w 0x38443d80290592 0x26417885cb0012 0x7415a82370066 0x162019c01f0062) (w 0x14f443d81370052 0x264004871f01c2 0xc42e589730002 0x1c7400e801f056a)) (q (w 0x2dc018401f8066 0x7c00e89730002 0x36421c8312803f 0x307435c806f040e) (w 0x38457780a709ba 0x41c32c817d173a 0x1c342e587410dea 0x7400c850b12d6))) (q (q (w 0x12d439980a1003e 0x7c00e80190a16 0x1bd401b84b48063 0xc400c850b173a) (w 0xdda00fc01d003e 0x2304006898b1616 0x217438b8785046e 0x25cc00c85cb0b92)) (q (w 0x18ec643899e801b 0x19ec03a8077030a 0x1d5c491838302c2 0xad400c80f31396) (w 0xc600e801f002a 0x197c33e80290125 0x1dc43b98107148e 0x264004808f0eae))))) (q (q (q (q (w 0x342e58031002e 0x7400f8015056a 0x2c2c07e8b448013 0xa638f83350cae) (w 0x2bf446388051169 0x5c01480a709ba 0x1c4c1c1808f0d96 0xad400680090e3a)) (q (w 0x6400f801d002a 0x13fc172876c8013 0x42c380400d8032 0x6141d940158df6) (w 0x2a014c3831616 0x2e1c186cb010a 0xc63ae80a30e2d 0x43c40086e9175d))) (q (q (w 0x1d741c1800b0062 0x54006885d0e2e 0x7c00e89730012 0x42c01b8c5e8017) (w 0x25cc00480150016 0x1cd2004c01f003a 0x2400f801d00e6 0x242f6801c8017)) (q (w 0x5400480f8802b 0x7c0748016803f 0x26004800b002a 0x5c1f98c3d0239) (w 0x196c3af87191396 0x2400c84ff0e06 0x2e00e80ab003a 0xb0c00ac25d038d)))) (q (q (q (w 0xa3c02589a6803f 0x6444f8acf05ce 0x2400584a5003e 0x1bd404a84b4803f) (w 0x7400f80190a16 0x7fc5a9401f8012 0x25cc218801b18ae 0x7425284990586)) (q (w 0x6e004800b003e 0x6c00c804d1739 0x74004801f0016 0x8c001806a8013) (w 0x15dc0de400b8012 0x7606880088037 0x3cc00e84ff02e9 0x2400180170046))) (q (q (w 0x834199401d8032 0x8a00fc0f302c6 0x6e00180170036 0x8c0018417002d) (w 0x195c0a486748063 0xce31a816d02d2 0x217201bc5770891 0xb1a029c973000a)) (q (w 0xdd413b820b1232 0x1a6421b40598c02 0x4b401c8c19185e 0x59402c406b82ca) (w 0xc00b80f30aee 0x48a02cc0230b32 0x30ac270805900d6 0x14c00c822b045a)))))) (q (q (q (q (q (w 0x1ae004801d0036 0x5c0078039003d 0x6c01182370006 0x16200fc0190012) (w 0x7c116806b19ba 0x7400d80190a16 0x1104388401f8012 0x5c02cc02301e6)) (q (w 0x7e0048003003e 0x31944c481490cf5 0xfec11684410eca 0x5c07981651472) (w 0x1ae01182370006 0x15dc1ba820b0539 0x1cca037c2370b32 0x6c039806b0062))) (q (q (w 0x16400f801d0012 0x760048003002e 0x594019822d07f5 0x16002876a803f) (w 0x13ba02bc59d00ad 0xd6c53b40598aee 0xb6454b813d0116 0x18e2458063049e)) (q (w 0x1ff418782510566 0x24005859f0fa2 0x1640024085803a 0x5c01187d1000b) (w 0x16600480190006 0xe609683c50071 0xc5c4ab832f075d 0x9401589510752)))) (q (q (q (w 0x9625f8003002e 0x18f4012895d054d 0x1f403b863b0c5a 0x8c07981630102) (w 0x641a58003002e 0xe400e82510012 0x96004808500b2 0x216400680b5001d)) (q (w 0x9400e8009088a 0xc0028016801b 0x2401180570032 0x12f454080b0800b) (w 0x9c4d283970442 0x87c5b581f90922 0x5c421b837118ba 0x1e4418782b30916))) (q (q (w 0x2c204859f0ffa 0xc0b2800504a2 0x2ac006801d0012 0xbcc1e8400d801a) (w 0x14006801d04a2 0x8c00180170aee 0x13405240058012 0x74004800300a6)) (q (w 0x18a002c005001a 0x2c2c887fd0fee 0x1c4c0bb81710c6a 0x7402c82510012) (w 0x1c4400c871909fe 0x1024052400b800a 0x1c64005870d006e 0x1c4c00180170046))))) (q (q (q (q (w 0x7402c8009000a 0x1c3428583068017 0x2c17987fd016e 0x5c00c805904a2) (w 0x2400e80230006 0x1f442a74005800a 0x8c00180170aee 0x259c3dd400b8012)) (q (w 0x42c005400d8246 0x2102005c005003a 0x28e44ad89b3059a 0x9601181650706) (w 0x1fec4b381130e65 0x2c2c20f88050246 0x6407988a90122 0x2c0128023002e))) (q (q (w 0x9e0048003000a 0x11d44fc890f18c9 0x5c07988ef18c2 0xae0b283570006) (w 0x3401580c31659 0x59400c8025004e 0xc00b802301e6 0x42c002800b0012)) (q (w 0x1fa006c005003a 0x259c47b812306ce 0x1c5c386871117ba 0x2c00f810b0032) (w 0x3cc00e8005001a 0x59400180170046 0x43b540058012 0x265d681bc8003)))) (q (q (q (w 0xd6400281fb0dfd 0xc9a005c00100ae 0x9ca006c21d0436 0x2ca40da821903da) (w 0xed4150823c803b 0x13bc3ed8b83092a 0x1423c805b018a 0x64005800100ae)) (q (w 0x15c0028639035a 0xc5c184ee8017 0x15c00280190016 0xefc1d6400b8002) (w 0x27a012c52b0a4e 0x1e840d640278006 0x343e4402b800a 0xfdc60f40378522))) (q (q (w 0x87413780c904f2 0x2e244a9829103ba 0x564078874519b6 0x1443987b5095e) (w 0xda01cc12d0d7e 0xe40b082750102 0x1ed432d88730eb2 0x14257812d0252)) (q (w 0xe60ca8068806f 0x22026c7a9019d 0x1812004c0050f42 0x13202cc6f91092) (w 0x2fd40af863300ea 0x20c3ed83e900b2 0x143d080191296 0x13a02cc02b0016)))))))) (q (q (q (q (q (w 0x1b3420f87090282 0x1be402c806104d2 0x1401586fb0012 0x56443982168013) (w 0x13e5ec8c888057 0x167c14982950056 0x16620687328057 0x1d403b804d18b9)) (q (w 0x336c1f5805902be 0xac2cf80f3002e 0x2c00c87a10012 0x64015815d000a) (w 0x305c00480050f42 0x1401380098012 0x9e00280268017 0x55c0da80c71711))) (q (q (w 0xae001801701e6 0x2a026c1f10085 0x62005c0050f42 0x5c0798005009e) (w 0xa4c00480230006 0x14200404f8016 0x2c2cf80190b92 0x16e002875a80b3)) (q (w 0x122c3e282f906c5 0x31443fe830f0566 0x1640b18075010e 0x5c07980051706) (w 0x6402780230006 0x2400585990b3e 0x1425784ee8013 0x140d6400b8032)))) (q (q (q (w 0x166005894a809f 0x18600c8b870c65 0x21241c38ba706c1 0x1c24030860500ea) (w 0x13bc3ed82c30df2 0x400c800b00b2 0x1ed2005c009000a 0x18600c80598a12)) (q (w 0x14a41d683bd04d1 0x7740e1819f048e 0x6d45c4895315ba 0x1844012847f08e2) (w 0xf418882fb0c32 0x4b411b80f102b2 0x9d2012c1270252 0xf6257801910e6))) (q (q (w 0x18401e80f30049 0x12bc00c84bf025a 0x1ec43304025846e 0x5ec3ce850913b6) (w 0x6407980e7002e 0x1400580090602 0x14005802502ba 0x1443d881d0804b)) (q (w 0x39c00b804f0f3a 0xf600c800501e6 0x21cc31d82c50911 0x1dc01c87b519ba) (w 0x12fc00281610102 0x4a4093805915e2 0x142578019025a 0x240058025007a))))) (q (q (q (q (w 0x2c012803d02ba 0xacc63b40258012 0x13e012894a807b 0x35c452815b00a9) (w 0x20c3ed805d07d2 0x9400c86ff0a12 0x17600580050012 0x18cc50f822d012d)) (q (w 0x1bd40258bf500da 0x13c02e840d02ba 0x240058019004a 0x205c03080828017) (w 0x2012c00b000a 0x2c40b804f8306 0x1d4069405d800a 0x2fd40af80170c7a))) (q (q (w 0x57439a80f300a2 0x17400c840d0266 0x2400586fb004a 0x14030801a8017) (w 0x64037817a8037 0x8c00180170036 0x2e0c027401b8016 0x960058003000a)) (q (w 0x6402c80270015 0xa7c0e94027800a 0xe413b81c5058e 0x2d5c11680ef04e6) (w 0x13e57687390e6e 0x2c4184802f05fd 0x8b41c38acf06c6 0xc0b2873f0c82)))) (q (q (q (w 0x67c02681d2805f 0x7140cc826b0902 0x9cc01c81930466 0xbc0da80ef04ea) (w 0x21c040807d009e 0x2e0c0b2816300ea 0x8c001801701e6 0x14245cc802e809b)) (q (w 0x64013804d0f3a 0x5c400d8025097e 0x5c0798009000a 0x6e00580230006) (w 0x78401589190039 0x2e0c0b280010032 0x8c001801701e6 0x1dc026401d8ed2))) (q (q (w 0x14240c08163046e 0x7425f80270032 0x8c079801b0ed2 0x140058003002e) (w 0x89401e400b8012 0x1d1400dc7fd0246 0x14455087fc803b 0x305a00ec01d004b)) (w 0x640028c8917b2 0x167c2cc8293003a 0x3b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15705309290),(1,1761313),(2,1892383),(3,78621994049584),(4,131956428202015),(5,123153490075679),(6,2292159891054181044835429782732806),(7,79172287078433),(8,117655932354590),(10,9298280541963685781619),(11,1753174),(12,46),(13,596758131260483412811353153563),(14,8892389057064360730651),(15,8892344067247508299807),(16,1134960438518480926),(17,442401),(18,132506923425915),(20,74962293200716559061475485),(21,292184981288168346095412568091),(22,963853890859262039),(24,63228025774111),(25,8301967157460893704223),(26,1139543211910078497),(27,72537726140402268385828891),(28,4206335084793312657414),(29,64878904459294),(31,1360489752121910333479434318603987711279972369),(33,149740858032515981467977709750960246636550),(35,15100780598),(36,63229301317665),(37,14362542103),(40,132506923425997),(41,128657893744673),(42,927820691699662879),(43,128657893843003),(45,6845841439),(47,123709823770777),(50,1080990368769097850),(51,1085434587788042295),(53,72846082598922925818257439),(56,292184982468904099592683044878),(57,909391),(60,7651319838),(61,15436882039),(65,8188248174),(68,9335169526511544574067),(71,1058472921126330575),(78,136904298848413),(83,16980517037),(84,1053963822799904966),(86,9335137998011389780083),(87,1035941172181123102),(89,62871779963866034917859354),(92,15100747862),(94,34456525915544701768908806),(95,1085491219684516000),(96,1013428117349589015),(102,927773411223265306),(106,71032693905580362717839474),(109,126452025376826),(111,557138005041991065970319548438),(113,132506990534801),(114,1062972669978976286),(117,68727396483163),(119,391845606865551379),(125,963883573646196767),(128,409871000759697439),(133,129208120254578),(135,123709488226461),(136,113253321801759),(138,43432857034774),(139,927773960979079190),(140,9335174024612607090802),(145,10469236763),(164,123708950945945),(169,113257348980766),(174,17594266632214),(176,17594266599438),(177,17044175241230),(183,15704440942),(185,16711073902),(187,85768417001505),(189,67077927714871),(191,7584210974),(210,1116959785179602974),(213,7718420535),(216,1139543212648169648),(226,4353927053985890902057),(233,2474701577789425125520500542619654),(235,614065412204744604099581534267),(242,14905446625006609326090),(243,138546384846878),(247,1139543212648005749),(255,1121528813870391469),(260,67078330368055),(271,139104664068210),(284,123709890822174),(305,139104932864145),(308,6510313504),(326,1121528814138876129),(353,16980582641),(366,262466865149147846887761592326),(377,139104396075234),(381,1823976541990764550),(384,15436898419),(420,4464575989931483717654),(422,544999332425162777),(426,563009333156601885),(427,1121528813467205789),(430,1040453024387563634),(440,1099002568255373426),(448,128650780196894),(453,131956831281242),(457,53332488708128),(483,5756032701782938738719),(492,64877025181718),(493,64877025083414),(509,1085491219147391136),(516,2039931),(518,355810211233259546),(520,4169446089253156413457),(537,83569393745953),(543,648561780943216655),(551,1139547060938580083),(553,463918595744325646),(554,16912441459),(559,9335169526511544582259),(563,8255332382),(577,63229301317719),(581,1139527816330846322),(588,136904768397426),(592,544999333566021687),(599,15436013623),(610,1007731),(621,1007736),(631,67078129016879),(649,131956831371382),(656,1139547610023641202),(671,1013398430535639063),(683,136904298438801),(692,1035907082286850064),(710,9150148073741116391454),(770,409860003831472142),(782,927803652155326496),(783,123709823770769),(791,414381198463688735),(792,8375353294700285845542),(796,131957100691567),(879,68727597850734),(930,117653784223767),(951,138553498247198),(961,16980385949),(964,67078330392679),(968,15033393248),(974,126457662529583),(975,139104396075209),(976,16108011631),(979,7600707109152417374230),(984,14430077081),(986,126450682552347),(994,116562259992721),(1000,1917051),(1022,2064507),(1034,8301755493230639169590),(1038,136347428249630),(1040,131955220668446),(1058,131957099716638),(1059,126457662529566),(1085,85764054704150),(1093,1135043453391888414),(1102,544983387358937113),(1108,15101141145),(1121,139104060407989),(1127,644064778452729887),(1136,15101255884),(1142,16711950540),(1146,98967590600827),(1184,15101165721),(1185,9187564043223227007144),(1189,3624132635),(1193,463901001410535438),(1197,123709354016928),(1198,1139539913509298381),(1199,1085491220020125856),(1203,355810211166109718),(1209,909419),(1221,139103322103961),(1226,4612235490020875804698),(1246,74962293209726507833467080),(1258,88517128732688),(1263,8671005660219488985293),(1269,1013393482733314071),(1300,1035945575999725770),(1308,1139543211977072800),(1315,4612231017210325721117),(1328,16711868620),(1337,129208119345182),(1360,139104396075212),(1361,129200602669086),(1372,563014832191496251),(1383,132506722099345),(1387,1139547610023583904),(1398,113259361722383),(1405,132506251952273),(1407,98967590600734),(1413,132506251927705),(1422,1080992561818869790),(1427,16912441374),(1461,103365435662481),(1462,414381198463688733),(1473,15436791927),(1476,463901001343385614),(1479,1080943082922696719),(1494,15436013683),(1499,113259898847264),(1510,139103456174248),(1516,463901001544753174),(1517,15704481822),(1527,1085491219214500000),(1536,8855491110952751194142),(1539,1007646),(1544,10201554968),(1550,1139543212648358057),(1556,101166680875153),(1563,1139543212648317100),(1576,13825433678),(1579,1135039612953878697),(1582,9664684048),(1586,83572548124705),(1603,121509995208846),(1604,15436046438),(1606,10469466139),(1629,702611022107893777),(1645,83568923762711),(1646,13825064987),(1649,15436013626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2261233 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9e012840d18a1 0x9a017c96718a1 0x2c02b8019003a 0x1e44005401d8012) (w 0xa4c5ec805a804f 0x5c079800b0b3e 0x6400e80230006 0x5c079802e807b)) (q (w 0x6400e80230006 0x38a01ec03d0016 0xf43fe8c5d09ba 0x15c013801d02e2) (w 0x2f2004c0090016 0x1e2438e400b848a 0x9d40058272803b 0x2e02081b50102))) (q (q (w 0x1140f582fb03c9 0x3c40ac8b8912a6 0x1406d402781da 0x9c206403d8012) (w 0x142400c40278032 0x240028715007a 0x1ec4318895c807b 0x127c2e48ce30ffa)) (q (w 0xf4204871d0e32 0x1438a8019036a 0x3cc00b80e70cae 0x1c4c30e80090de2) (w 0x582020c0090e32 0x64262815d0016 0x338c02087150017 0x1400486f1007a)))) (q (q (q (w 0x30a2020c03d0fa2 0x87c25088f504ee 0x1163fe84c50a76 0xdc42db84cb1451) (w 0x122c5b587c5008a 0x1c6424f87fd0566 0x10cc38e80050e2a 0x18d437880030812)) (q (w 0x1040bb84c502e2 0x11601e80090e26 0x114026c3490e19 0x102438e80050e2a) (w 0x1bc4001801701e6 0xf400487130082 0x94020c03d0fa2 0x117c22a4025807a))) (q (q (w 0x332022c4090602 0x3cc00b80450036 0x10401e86f1000a 0x1c3408a8009004a) (w 0x1ff200dc009004a 0x13411683870362 0x5c0b880f30c6a 0x1438a801b0006)) (q (w 0x102438e87130de2 0x1f440208009007a 0x2e44f54009807a 0x96004801b81e6) (w 0x27400e403d8de2 0x1c54004803d10f6 0x12fc013401d800a 0x1bc400287150d6a))))) (q (q (q (q (w 0x74013c70d022a 0x1bc4671800a803b 0x1c6400e803d0e2a 0x2eb4289400b800a) (w 0xdc0ae401d800a 0xb7201bc0190016 0x2ec09d801300fa 0x2654154860516da)) (q (w 0x62c02f8815083e 0x11c33986b10696 0x12c46780d48027 0x9437c894b0026) (w 0x2c25f800901c2 0x21ea009c019003a 0x240098037008e 0x1be408086f48027))) (q (q (w 0x45c009800b004a 0x336a009c00b0026 0x76004874507e2 0x743fe878310f5) (w 0x2400580130b3e 0x4e470804a8017 0x11ac10c8007190d 0x1e1c1818517de)) (q (w 0x14091894b0f6a 0x2504009815d0012 0x2e004800b00a2 0x37c43d4013804e) (w 0x4c00580090182 0x442009c00b01f6 0xe2a005c0130016 0x8c002817b0062)))) (q (q (q (w 0x1ac00f40138016 0x6200ec00b0012 0x4c00e80830f3a 0x2c00180051706) (w 0x195c44e871c8027 0x277c4a088ed036a 0x1c5401983850032 0xc01180170012)) (q (w 0x32ea00ec0050016 0x96632863b0292 0x18bc059802b0eb5 0x107c18b83db07b2) (w 0x2e0c1c2861f1452 0x8c001801701e6 0x71402181d2804f 0x9d401c8245001a))) (q (q (w 0x18b42b480ef04e6 0x1dc5c786410c7e 0x4b40b1807d0102 0x12fc00c8027004a) (w 0x8c00b80f31706 0x4c00e87a10006 0x3600280090016 0x107c18b862f18c9)) (q (w 0x11ac5148941045a 0xe0c02883fb003e 0x5940048005001a 0x192006c00b0006) (w 0x2c00680050006 0x1c401587108027 0x2bb40b187b519ba 0x340098afb0032)))))) (q (q (q (q (q (w 0x145c181650012 0x8c001801701e6 0x262c017400d8016 0x640da889d1822) (w 0x1ff426d87830246 0x3cc00480051912 0x2c0118003002e 0x1ec0b7800b801a)) (q (w 0x2c00286390012 0x4e00d815c801b 0x6e004853f02b9 0xa200ec18515f5) (w 0x7e0c28357021e 0x2edc0b087a7087d 0x1ed40388cdc804b 0x9e001801702ae))) (q (q (w 0x58c014caed0031 0x7c0128c65004e 0x2c2c25789eb003a 0x240058005008e) (w 0x2bec004401d801a 0xd6c514401f801a 0x2fc23580a9190e 0x48c00940258706)) (q (w 0x7c02a8009003a 0x2c004800d004a 0x2bec0144013800a 0x5c01180f302c6) (w 0x1401280130006 0x48c00680090016 0xf1c3784005803a 0x7409180190036)))) (q (q (q (w 0x24002818d02ca 0xd72004cc07000b 0x1a6a005c119067a 0x2c002869d0042) (w 0x15dc2b8801714c2 0x2e00284af103a 0x36002817f0d49 0x1a3a000c9730001)) (q (w 0x6e35080138a12 0x30745e680e50725 0x1a6c34e8c370602 0x29c03c800509ba) (w 0x9a200ec005001a 0x2c041801d0ede 0x4002869d0012 0x1a44004800b0106))) (q (q (w 0x7bc2934001800a 0x3074179846d179a 0x140d240098ae2 0x7642280828017) (w 0x2f6c25784ef0d1d 0x301c3c4401f800a 0x1435486a50d42 0x5c24185208043)) (q (w 0x1a8427d869b07de 0x401080050d4a 0x1a8455c86aa804b 0x12bc00286930d4a) (w 0x1a6a012c025004f 0x26f4550402981d6 0x1a8a015c4dd0f3e 0xac00fc005003e))))) (q (q (q (q (w 0x110a017c001004a 0x256c23589df000e 0xfa003c383017e 0x10a415482090a12) (w 0x6144ea866d191a 0x11641a5869b000e 0x1a4c25f80250002 0x2c9c35486ab0d42)) (q (w 0x5a018c005005e 0xe3c229823912be 0x254c10c8bef06ce 0x1a8457d801915da) (w 0x2ba019c0050d2e 0x12bc0028b270062 0xa200fc01f005e 0x1aac35084af0026))) (q (q (w 0x7c009c0050586 0xb400b401f804a 0x14539898b011e 0x944108208804b) (w 0x29cc23386a90d36 0xd3400b4025800a 0x20840a4810f0c9e 0x222c34d86df03ae)) (q (w 0x1a9434980250d56 0x960028a730d52 0x72014c01f0002 0x1440e80290fa2) (w 0xe0018016803b 0x1aa400d8c070411 0x12434d4029800a 0x1400d8082805b)))) (q (q (q (w 0x102400080030aee 0x13fc016401b8052 0x1400d8a730032 0x230c57f40298002) (w 0x1a9426e80ad006a 0x29cc000844f0052 0x1aaa014c0050036 0x400180290b1a)) (q (w 0x6c5398693046e 0xec5394029800a 0xc2bb80050036 0x1294567402d8002) (w 0x142c00786a50d2e 0x4014802d09fe 0x1434e80190036 0x3c0298380801f))) (q (q (w 0x40018577000a 0x3c0118000801f 0x7c0d5810a8003 0xfbc008400f8002) (w 0x400787d1003a 0x143498067000a 0x82007c00f0fa2 0x456b8a39004a)) (q (w 0x140f3800f02ca 0x5bc00780030aee 0xe00780030aee 0x3e000802b0041) (w 0x8dc00480250001 0x1a4c0078a7308ce 0x5940194009800a 0x46000801f004e))))))) (q (q (q (q (w 0x1aac00886df14e5 0x1400186a90012 0x2455181728013 0x1f440054009800a) (w 0x24600400b8012 0x98c00c8003000a 0x62008c0010016 0x19b42ab862b0822)) (q (w 0x1a94351869b06aa 0x1a4c34b86ab163a 0x440048003000a 0x250a001c00b0002) (w 0x5425281ff0932 0x4c161801198ae 0x2c00080090006 0x2004c00d0007))) (q (q (w 0x1a005c0090112 0x211c350800782ca 0xc0008005003e 0x22a4327400d8012) (w 0x5c235834d0472 0x4002808f0706 0x1cc34b40158012 0x560028003002a)) (q (w 0x6143368a470d35 0x1aac445800d002a 0x1aa434980010016 0x25cc351400b800a) (w 0x1a006c003000a 0x54c00f86a1001e 0x14006800b14e6 0xe00480030002)))) (q (w 0x4c161828d0021 0x1a4400080090006 0xa 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h95 h96 h97 h108 h109 h114 h184
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1119 82),(R u108 Z2267 108),Z3637⟩,⟨Z317,(R u96 Z1432 96),(R u34 (R u18 Z2557 18) 34),Z3956⟩,⟨Z565,Z1799,(R u63 Z2817 63),(R Z4045 u91 91)⟩,⟨(R u96 Z817 96),Z2044,(R (R Z3096 u44 44) u188 188),Z4158⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1222 96),Z2330,Z3854⟩,⟨Z391,Z1506,Z2656,(R Z3975 u79 79)⟩,⟨Z621,Z1877,Z2912,Z4079⟩,⟨(R u82 Z901 82),Z2063,Z3177,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1287 u91 91) u93 93),(R Z2379 u109 109),Z3912⟩,⟨(R u65 Z437 65),(R u96 (R u95 Z1637 95) 96),Z2710,(R Z3998 u109 109)⟩,⟨Z705,(R u98 Z1944 98),Z2978,Z4112⟩,⟨(R u18 Z972 18),(R u34 Z2135 34),(R u63 Z3233 63),(R u18 Z972 18)⟩⟩,⟨⟨Z275,Z1343,(R Z2459 u176 176),Z3934⟩,⟨Z512,Z1764,Z2783,(R Z4025 u87 87)⟩,⟨(R (R Z749 u31 31) u143 143),(R (R Z2008 u111 111) u119 119),(R Z3016 u114 114),(R Z4130 u109 109)⟩,⟨Z1038,(R u108 Z2200 108),Z3318,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1136,(R u108 Z2271 108),Z3644⟩,⟨Z330,(R u96 Z1439 96),(R Z2616 u179 179),Z3960⟩,⟨Z593,(R u98 Z1828 98),(R u63 Z2824 63),(R Z4049 u91 91)⟩,⟨Z821,Z2051,(R u108 Z3117 108),Z4162⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1226 96),Z2339,Z3896⟩,⟨Z400,Z1510,Z2680,(R Z3979 u79 79)⟩,⟨Z632,Z1894,(R Z2935 u185 185),Z4093⟩,⟨(R u82 Z910 82),Z2077,(R Z3201 u190 190),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1311 u154 154),(R u63 Z2390 63),Z3916⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1663 1) 34),(R Z2726 u181 181),Z4007⟩,⟨Z717,Z1955,Z2994,Z4116⟩,⟨(R u82 Z998 82),(R u108 (R u98 Z2154 98) 108),(R u63 Z3238 63),(R u82 Z998 82)⟩⟩,⟨⟨Z287,Z1355,Z2476,Z3938⟩,⟨Z519,Z1778,Z2793,(R Z4030 u87 87)⟩,⟨Z779,Z2013,(R u63 Z3024 63),Z4135⟩,⟨(R (R Z1070 u87 87) u93 93),(R u108 Z2252 108),Z3327,(R (R Z1070 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1151 u31 31) u151 151),Z2283,Z3706⟩,⟨(R (R Z351 u79 79) u87 87),Z1464,Z2630,(R (R Z3964 u79 79) u91 91)⟩,⟨(R u108 Z600 108),(R u108 (R u98 Z1839 98) 108),Z2898,(R (R Z4055 u93 93) u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2055,(R u63 Z3127 63),Z4166⟩⟩,⟨⟨Z175,Z1235,Z2369,(R Z3900 u87 87)⟩,⟨Z404,(R u96 Z1541 96),Z2691,(R Z3983 u91 91)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u34 Z1912 34),(R (R Z2959 u123 123) u125 125),Z4103⟩,⟨Z926,Z2093,Z3222,Z926⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R u63 Z2398 63),Z3921⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z4014⟩,⟨Z721,(R Z1979 u167 167),Z3001,Z4121⟩,⟨(R u82 Z1009 82),(R u98 Z2161 98),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1364 u31 31) u155 155),Z2511,(R Z3943 u87 87)⟩,⟨Z529,Z1789,(R Z2801 u114 114),(R (R Z4034 u91 91) u93 93)⟩,⟨Z786,Z2021,(R u63 Z3031 63),Z4139⟩,⟨(R u18 Z1087 18),(R u108 Z2256 108),Z3496,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R Z2299 u173 173),Z3774⟩,⟨Z382,(R (R Z1470 u31 31) u157 157),(R (R Z2645 u119 119) u123 123),(R Z3970 u79 79)⟩,⟨(R u108 Z607 108),Z1854,(R (R Z2907 u119 119) u128 128),(R Z4061 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2059,(R u63 Z3137 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1260,Z2375,Z3907⟩,⟨(R u1 Z417 1),(R Z1551 u93 93),(R Z2696 u114 114),Z3994⟩,⟨(R Z694 u142 142),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z4108⟩,⟨Z953,(R (R Z2115 u97 97) u109 109),(R (R Z3226 u125 125) u128 128),Z953⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1331 82),Z2435,Z3928⟩,⟨Z497,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2755,(R Z4020 u87 87)⟩,⟨Z735,Z1985,Z3010,(R Z4125 u109 109)⟩,⟨Z1021,(R (R Z2193 u44 44) u171 171),(R u63 Z3269 63),Z1021⟩⟩,⟨⟨Z309,Z1398,(R (R Z2537 u97 97) u114 114),Z3950⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1793 u97 97),(R u63 Z2808 63),(R (R Z4040 u91 91) u109 109)⟩,⟨Z795,Z2040,Z3071,Z4154⟩,⟨(R u82 Z1109 82),(R u108 Z2261 108),Z3560,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),(R u108 Z2268 108),Z3639⟩,⟨Z318,(R u96 Z1433 96),(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨Z571,(R u34 Z1812 34),(R u63 Z2820 63),(R Z4046 u91 91)⟩,⟨Z818,Z2045,(R u108 Z3111 108),Z4159⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1223 96),Z2331,Z3866⟩,⟨Z395,Z1507,Z2664,(R Z3976 u79 79)⟩,⟨Z622,Z1881,Z2920,Z4081⟩,⟨(R u82 Z903 82),Z2064,(R Z3198 u190 190),(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1288,(R Z2380 u109 109),Z3913⟩,⟨(R u65 Z440 65),(R u96 (R u95 Z1638 95) 96),(R Z2721 u181 181),Z3999⟩,⟨Z711,(R u98 Z1948 98),Z2990,Z4113⟩,⟨(R u18 Z981 18),(R u108 (R u98 Z2145 98) 108),(R u63 Z3234 63),(R u18 Z981 18)⟩⟩,⟨⟨Z277,Z1344,(R (R Z2460 u44 44) u176 176),Z3935⟩,⟨Z513,Z1769,Z2787,(R Z4026 u87 87)⟩,⟨(R (R Z750 u31 31) u143 143),(R (R Z2009 u111 111) u119 119),(R Z3017 u114 114),(R Z4131 u109 109)⟩,⟨Z1046,(R u108 Z2205 108),Z3319,Z1046⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1142,(R u108 Z2273 108),Z3665⟩,⟨Z333,(R Z1444 u91 91),(R Z2619 u179 179),(R Z3961 u79 79)⟩,⟨Z594,(R u98 Z1829 98),(R u63 Z2826 63),(R Z4051 u93 93)⟩,⟨(R u96 Z822 96),Z2052,(R (R Z3119 u123 123) u128 128),Z4163⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2345,(R Z3897 u79 79)⟩,⟨Z401,(R u96 Z1538 96),Z2681,(R Z3980 u79 79)⟩,⟨Z633,(R (R Z1900 u97 97) u109 109),(R Z2938 u185 185),Z4095⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2083,(R Z3202 u190 190),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1316 82),(R u63 Z2392 63),Z3917⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1666 1) 34),Z2732,Z4008⟩,⟨Z718,Z1958,Z2995,Z4118⟩,⟨(R u82 Z999 82),(R u108 (R u98 Z2157 98) 108),(R u63 Z3241 63),(R u82 Z999 82)⟩⟩,⟨⟨Z288,Z1356,(R (R Z2485 u111 111) u128 128),Z3939⟩,⟨Z522,Z1779,Z2794,(R Z4031 u87 87)⟩,⟨Z781,Z2016,(R u63 Z3025 63),Z4136⟩,⟨(R u18 Z1077 18),(R u108 Z2253 108),Z3328,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1153 u31 31) u151 151),Z2285,Z3756⟩,⟨(R (R Z352 u79 79) u87 87),Z1466,(R (R Z2641 u119 119) u123 123),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u108 Z601 108),(R u108 (R u98 Z1840 98) 108),Z2901,(R Z4056 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,(R u63 Z3128 63),Z4167⟩⟩,⟨⟨Z184,Z1236,Z2370,(R Z3901 u91 91)⟩,⟨Z405,(R u96 Z1542 96),Z2692,(R Z3984 u91 91)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),(R Z4104 u109 109)⟩,⟨Z934,Z2100,Z3223,Z934⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),(R u63 Z2399 63),(R Z3922 u87 87)⟩,⟨Z459,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z4016⟩,⟨Z722,(R Z1982 u167 167),Z3003,Z4122⟩,⟨(R u82 Z1010 82),Z2170,(R u63 Z3265 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1366 u31 31) u155 155),Z2512,(R Z3944 u91 91)⟩,⟨Z531,Z1790,(R Z2802 u114 114),(R Z4036 u91 91)⟩,⟨Z788,Z2028,(R u63 Z3035 63),Z4140⟩,⟨(R u82 Z1103 82),(R u108 Z2257 108),Z3505,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1186,(R Z2300 u173 173),Z3823⟩,⟨Z385,(R (R Z1471 u31 31) u157 157),(R (R Z2646 u119 119) u123 123),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u108 Z611 108),Z1866,(R (R Z2909 u119 119) u128 128),(R Z4062 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2060,(R u63 Z3138 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1271,(R Z2376 u109 109),(R Z3908 u109 109)⟩,⟨(R u1 Z420 1),(R u96 (R u95 Z1633 95) 96),(R Z2697 u114 114),Z3995⟩,⟨(R Z695 u142 142),(R u98 Z1938 98),Z2965,Z4109⟩,⟨(R (R Z964 u87 87) u91 91),Z2117,(R (R Z3227 u125 125) u128 128),(R (R Z964 u87 87) u91 91)⟩⟩,⟨⟨Z244,(R u82 Z1332 82),(R (R Z2456 u44 44) u176 176),Z3929⟩,⟨Z498,Z1746,Z2757,(R Z4022 u87 87)⟩,⟨(R (R Z745 u31 31) u143 143),Z1997,(R Z3012 u114 114),(R Z4127 u109 109)⟩,⟨Z1023,(R (R Z2195 u44 44) u171 171),(R u63 Z3270 63),Z1023⟩⟩,⟨⟨Z310,Z1402,(R (R Z2538 u97 97) u114 114),(R Z3951 u109 109)⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1794 u97 97),(R u63 Z2811 63),(R Z4041 u91 91)⟩,⟨Z814,Z2041,(R (R Z3092 u44 44) u188 188),Z4155⟩,⟨(R u82 Z1113 82),(R u108 Z2262 108),Z3613,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1121 82),(R u108 Z2269 108),Z3641⟩,⟨Z319,(R u96 Z1437 96),Z2594,Z3958⟩,⟨(R (R Z588 u44 44) u140 140),(R u98 Z1826 98),(R u63 Z2821 63),(R Z4047 u91 91)⟩,⟨(R u96 Z819 96),Z2046,Z3112,Z4160⟩⟩,⟨⟨(R u65 Z127 65),Z1224,Z2332,Z3868⟩,⟨Z398,Z1508,Z2678,(R Z3977 u79 79)⟩,⟨Z628,Z1882,(R Z2933 u185 185),(R Z4083 u109 109)⟩,⟨(R u82 Z906 82),Z2065,(R Z3199 u190 190),(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1290 18),(R u63 Z2385 63),Z3914⟩,⟨(R u65 Z441 65),(R u96 (R u95 Z1640 95) 96),(R Z2722 u181 181),Z4000⟩,⟨Z714,(R u98 Z1949 98),Z2991,(R Z4114 u109 109)⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),(R u63 Z3235 63),(R u18 Z985 18)⟩⟩,⟨⟨Z281,Z1349,(R u108 Z2472 108),Z3936⟩,⟨Z517,Z1770,Z2788,(R Z4028 u87 87)⟩,⟨Z777,(R (R Z2010 u111 111) u119 119),(R u63 Z3019 63),(R Z4132 u109 109)⟩,⟨Z1048,(R (R Z2222 u111 111) u123 123),Z3321,Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1148,(R u108 Z2275 108),Z3670⟩,⟨(R (R Z347 u79 79) u87 87),Z1452,(R Z2620 u179 179),(R Z3962 u79 79)⟩,⟨(R u108 Z595 108),(R u108 (R u98 Z1836 98) 108),Z2859,(R Z4053 u93 93)⟩,⟨(R u96 Z823 96),Z2053,(R u63 Z3125 63),Z4164⟩⟩,⟨⟨Z139,(R u96 Z1228 96),Z2367,Z3898⟩,⟨Z402,(R u96 Z1539 96),Z2682,(R Z3981 u87 87)⟩,⟨Z634,(R (R Z1903 u97 97) u109 109),Z2946,Z4099⟩,⟨Z917,Z2086,Z3220,Z917⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),(R u63 Z2394 63),Z3918⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),Z2736,Z4010⟩,⟨Z719,Z1959,Z2997,Z4119⟩,⟨(R u82 Z1000 82),(R u108 (R u98 Z2158 98) 108),(R u63 Z3242 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z289,(R (R Z1362 u31 31) u155 155),Z2488,(R Z3940 u79 79)⟩,⟨Z524,Z1780,Z2795,(R Z4032 u87 87)⟩,⟨Z782,Z2019,(R u63 Z3029 63),Z4137⟩,⟨(R u18 Z1081 18),(R u108 Z2254 108),Z3488,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1154 u31 31) u151 151),Z2294,Z3765⟩,⟨(R Z377 u136 136),Z1467,(R (R Z2642 u119 119) u123 123),(R Z3967 u79 79)⟩,⟨Z605,(R u98 Z1841 98),Z2904,(R Z4059 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2057,(R u63 Z3135 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z185,Z1247,Z2371,(R Z3902 u93 93)⟩,⟨Z406,Z1545,Z2693,(R Z3985 u93 93)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z4105⟩,⟨Z935,Z2106,(R (R Z3224 u125 125) u128 128),Z935⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1328 82),(R u63 Z2401 63),(R Z3923 u91 91)⟩,⟨Z486,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),(R (R Z4017 u87 87) u91 91)⟩,⟨Z723,(R Z1983 u167 167),Z3004,Z4123⟩,⟨(R u82 Z1011 82),Z2185,(R u63 Z3266 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u155 155),Z2513,(R Z3945 u93 93)⟩,⟨Z542,Z1791,(R Z2804 u114 114),(R Z4038 u91 91)⟩,⟨Z790,Z2031,(R u63 Z3036 63),Z4143⟩,⟨(R u82 Z1107 82),(R u108 Z2258 108),Z3524,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1189,(R Z2302 u173 173),Z3847⟩,⟨Z387,(R (R Z1473 u31 31) u157 157),Z2647,(R Z3972 u79 79)⟩,⟨Z612,Z1867,(R (R Z2910 u119 119) u128 128),(R Z4063 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2061,(R u63 Z3139 63),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1282 u91 91) u93 93),(R Z2377 u109 109),Z3909⟩,⟨(R u1 Z423 1),(R u96 (R u95 Z1634 95) 96),(R Z2699 u114 114),Z3996⟩,⟨Z702,(R u98 Z1942 98),Z2966,Z4110⟩,⟨(R (R Z965 u87 87) u91 91),(R u34 Z2122 34),(R Z3229 u128 128),(R (R Z965 u87 87) u91 91)⟩⟩,⟨⟨Z247,(R u82 Z1334 82),(R (R Z2457 u44 44) u176 176),(R Z3930 u109 109)⟩,⟨(R Z509 u66 66),Z1751,Z2781,(R Z4023 u87 87)⟩,⟨(R (R Z747 u31 31) u143 143),(R (R Z2005 u111 111) u119 119),(R Z3013 u114 114),(R Z4128 u109 109)⟩,⟨Z1025,(R Z2196 u171 171),(R u63 Z3272 63),Z1025⟩⟩,⟨⟨Z314,Z1403,(R (R Z2539 u97 97) u114 114),Z3952⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1795 u97 97),(R u63 Z2814 63),(R Z4042 u91 91)⟩,⟨(R u96 Z815 96),Z2042,(R Z3093 u188 188),Z4156⟩,⟨(R u82 Z1114 82),(R u108 Z2265 108),Z3632,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1133,(R u108 Z2270 108),Z3642⟩,⟨Z320,(R u96 Z1438 96),(R Z2615 u179 179),Z3959⟩,⟨(R (R Z590 u44 44) u140 140),(R u108 (R u98 Z1827 98) 108),(R u63 Z2823 63),(R Z4048 u91 91)⟩,⟨(R u96 Z820 96),Z2047,(R u108 Z3113 108),Z4161⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1225 96),Z2333,Z3895⟩,⟨Z399,Z1509,Z2679,(R Z3978 u79 79)⟩,⟨Z630,Z1888,(R Z2934 u185 185),Z4091⟩,⟨(R u82 Z907 82),Z2076,(R Z3200 u190 190),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1303 18),(R u63 Z2388 63),Z3915⟩,⟨(R u65 Z443 65),(R (R u96 Z1658 96) u128 128),(R Z2724 u181 181),Z4006⟩,⟨Z716,(R u98 Z1950 98),Z2992,Z4115⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),(R u63 Z3237 63),(R u82 Z997 82)⟩⟩,⟨⟨Z282,Z1350,(R u108 Z2474 108),Z3937⟩,⟨Z518,Z1777,Z2789,(R Z4029 u87 87)⟩,⟨Z778,Z2011,(R u63 Z3023 63),Z4133⟩,⟨Z1059,(R u108 Z2250 108),Z3325,Z1059⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1150 u31 31) u151 151),Z2281,Z3703⟩,⟨(R (R Z350 u79 79) u87 87),Z1453,Z2623,(R (R Z3963 u79 79) u87 87)⟩,⟨Z599,(R u98 Z1837 98),Z2897,(R Z4054 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2054,(R u63 Z3126 63),Z4165⟩⟩,⟨⟨Z172,(R Z1231 u87 87),Z2368,Z3899⟩,⟨Z403,(R u96 Z1540 96),Z2690,(R Z3982 u87 87)⟩,⟨Z638,Z1905,Z2947,Z4101⟩,⟨Z922,Z2088,Z3221,Z922⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),(R u63 Z2396 63),(R Z3919 u79 79)⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z4012⟩,⟨Z720,Z1965,Z2998,Z4120⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),(R u63 Z3244 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z293,(R (R Z1363 u31 31) u155 155),Z2499,Z3942⟩,⟨Z528,Z1782,Z2799,(R Z4033 u87 87)⟩,⟨Z784,Z2020,(R u63 Z3030 63),Z4138⟩,⟨(R u18 Z1082 18),(R u108 Z2255 108),Z3495,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1155 u31 31) u151 151),(R Z2297 u173 173),Z3773⟩,⟨Z380,(R (R Z1469 u31 31) u157 157),(R Z2643 u119 119),(R Z3969 u79 79)⟩,⟨(R u108 Z606 108),Z1852,(R (R Z2906 u119 119) u128 128),(R Z4060 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2058,(R u63 Z3136 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z186,Z1248,Z2374,Z3906⟩,⟨(R u1 Z411 1),Z1546,(R Z2694 u114 114),(R Z3986 u93 93)⟩,⟨Z671,(R u98 Z1936 98),(R Z2962 u123 123),Z4106⟩,⟨Z940,(R (R Z2112 u97 97) u109 109),(R (R Z3225 u125 125) u128 128),Z940⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1329 82),(R u63 Z2402 63),(R Z3924 u93 93)⟩,⟨Z489,(R u98 Z1739 98),Z2753,(R (R Z4018 u87 87) u93 93)⟩,⟨Z726,(R Z1984 u167 167),Z3007,(R Z4124 u109 109)⟩,⟨(R u82 Z1012 82),(R (R Z2191 u44 44) u171 171),(R u63 Z3267 63),(R u82 Z1012 82)⟩⟩,⟨⟨Z308,Z1394,Z2525,Z3949⟩,⟨Z547,Z1792,(R Z2805 u114 114),(R Z4039 u91 91)⟩,⟨Z792,Z2039,(R u63 Z3037 63),Z4153⟩,⟨(R u82 Z1108 82),(R u108 Z2259 108),Z3525,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1192,Z2329,Z3849⟩,⟨Z389,Z1500,Z2652,(R Z3973 u79 79)⟩,⟨Z618,Z1875,(R Z2911 u128 128),(R Z4064 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2062,(R u63 Z3140 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1283 u91 91) u93 93),(R Z2378 u109 109),Z3910⟩,⟨(R u1 Z424 1),(R u96 (R u95 Z1635 95) 96),Z2700,(R Z3997 u109 109)⟩,⟨Z703,(R u98 Z1943 98),Z2977,Z4111⟩,⟨(R (R Z969 u87 87) u91 91),(R u34 Z2125 34),(R u63 Z3232 63),(R (R Z969 u87 87) u91 91)⟩⟩,⟨⟨Z262,Z1337,(R (R Z2458 u44 44) u176 176),Z3931⟩,⟨(R Z510 u66 66),Z1763,Z2782,(R (R Z4024 u87 87) u109 109)⟩,⟨(R (R Z748 u31 31) u143 143),(R Z2006 u111 111),(R Z3015 u114 114),(R Z4129 u109 109)⟩,⟨Z1037,(R u108 Z2198 108),Z3317,Z1037⟩⟩,⟨⟨Z315,Z1404,(R u34 (R u18 Z2551 18) 34),Z3955⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1796 u97 97),(R u63 Z2815 63),(R Z4044 u91 91)⟩,⟨Z816,Z2043,(R (R Z3094 u44 44) u188 188),Z4157⟩,⟨(R u82 Z1115 82),(R u108 Z2266 108),Z3633,(R u82 Z1115 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
