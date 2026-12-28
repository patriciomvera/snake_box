import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2404526 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 66526963769431) (lf 1139548161054572732)) (node (lf 82209907429036952849072136) (lf 1107986125593821334) (lf 123709823844512) (lf 3375457)) (node (lf 10537361547) (lf 175925618933792) (lf 1126029664987136170) (lf 10201096216)) (node (lf 1384611) (lf 114912858267791) (lf 112434528969722038816768052) (lf 133052584837166))) (node (node (node (lf 10134610055) (lf 16242221170) (lf 10134610055) (lf 10134610055)) (lf 7583703087) (lf 136903762043033) (lf 3326229)) (node (lf 5570453523) (lf 136901614297257) (lf 2007269) (lf 3342701)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 9298226494919463764140) (lf 10469531676)) (node (lf 100617059360903) (lf 62128917192721) (lf 9298276040562678857908) (lf 138550679928886))) (node (node (node (lf 11476770955) (lf 136355683172466) (lf 11476770955) (lf 11476770955)) (lf 92484965266054652776169490) (lf 2048154) (lf 3391797)) (node (lf 10268893319) (lf 138001260044443) (lf 1108013067185963206) (lf 3187075)) (node (lf 18143888220177) (lf 8486430125394151096454) (lf 7584194609) (lf 1335363)) (node (lf 12416589993) (lf 8855378520966094717072) (lf 1693419987324829752) (lf 14362894422))) (node (node (lf 96216999387275) (lf 12685090997) (lf 139103322218709) (lf 3506497)) (node (lf 84628054252200188107210772) (lf 8389107741) (lf 136905372803273) (lf 13087408144)) (node (lf 88521223381137) (lf 15638143177) (lf 1666395641519816786) (lf 16643981347)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 16846315707) (lf 117661569302606)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 97318524510375) (lf 66526963769429) (lf 2048246)) (node (lf 97317584773263) (lf 3825655849) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 10537361555) (lf 680003) (lf 68726792478765) (lf 123155503644696)) (node (lf 1482921) (lf 114363102445710) (lf 136905641320661) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 128658296356966) (lf 13355901063) (lf 13355901063)) (lf 97318524526737) (lf 136904298930377) (lf 3178789)) (node (lf 12013756563) (lf 833265998702641304) (lf 7047274535) (lf 3391859)) (node (lf 8117288054694580748428) (lf 1026937276964864194) (lf 925775) (lf 123155772080156)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 16712130743) (lf 117660227125306))) (node (node (lf 765696608578928779) (lf 6863008549520194945170) (lf 68725987057693) (lf 3506487)) (node (lf 118207768879239) (lf 9224218816401005428890) (lf 1108012517094375590) (lf 3416479)) (node (lf 53328528777233) (lf 7047028807) (lf 132507057856721) (lf 14362001443)) (node (lf 58827831894059) (lf 63227757764691) (lf 136905641238745) (lf 15435874371))) (node (node (lf 11745239183) (lf 16443220149) (lf 139103322218653) (lf 3195205)) (node (lf 88520954929289) (lf 139100906021021) (lf 9150666052578913616040) (lf 15369109520)) (node (lf 1008894837687255184) (lf 6241787981) (lf 135806129692899) (lf 100067235512366)) (node (lf 7315234859) (lf 1540279456911474710) (lf 2072701) (lf 126457662455886)))) (node (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (lf 96768768688294) (lf 123709622509781) (lf 3350935)) (node (lf 114910844690577) (lf 66524279136281) (lf 8929278099347788546210) (lf 3342691)) (node (lf 12550627475) (lf 630857) (lf 132507057873101) (lf 131951596797976)) (node (lf 1876149) (lf 44535523155985) (lf 139104933028053) (lf 123157516910646))) (node (node (node (lf 22541666230281) (lf 138553901154406) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849681) (lf 9150593986187843240136) (lf 3326245)) (node (lf 954862087250813074) (lf 1531963) (lf 128108608643239) (lf 3342709)) (node (lf 10805797007) (lf 118211393167559) (lf 876591) (lf 131951865233436)) (node (lf 3288670247) (lf 132506252353741) (lf 16577781975) (lf 128655343566906))) (node (node (lf 774704907479523466) (lf 4094074931) (lf 15101305037) (lf 3440955)) (node (lf 118209782145171) (lf 4094124077) (lf 66527500754985) (lf 3383707)) (node (lf 6509830169) (lf 7047028745) (lf 132506990739664) (lf 1876131)) (node (lf 129204361732267) (lf 1744981) (lf 1121531562716496056) (lf 16107044931))) (node (node (lf 13892706443) (lf 1396146674501828646) (lf 53332555800657) (lf 3457353)) (node (lf 119309428072601) (lf 1135011022429913260) (lf 7181459499) (lf 133050571571216)) (node (lf 811043) (lf 14027432077) (lf 1126035163149394098) (lf 113261375242286)) (node (lf 12684992683) (lf 119311441649815) (lf 1711436585662906428) (lf 136353267253326)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 136904298930391) (lf 3383707)) (node (lf 1812127763) (lf 8120639513) (lf 958565) (lf 3309929)) (node (lf 1532059) (lf 1679555) (lf 139104396091597) (lf 10940022812)) (node (lf 88859811084653856798556166) (lf 53331750412305) (lf 9298276040563618513108) (lf 128655075131446))) (node (node (node (lf 2885787659) (lf 138554169589866) (lf 2885787659) (lf 2885787659)) (lf 1080961228892078224) (lf 2048220) (lf 3244331)) (node (lf 47832446984199) (lf 1414163272303001626) (lf 135805190037703) (lf 3424633)) (node (lf 10738679950) (lf 118211393151111) (lf 13503521123394619293742) (lf 11677319203)) (node (lf 7046897705) (lf 123709085524113) (lf 2039929) (lf 138550948364346))) (node (node (lf 1171471) (lf 12416622771) (lf 14832803997) (lf 3375425)) (node (lf 118209782145159) (lf 68723570860085) (lf 132506789404873) (lf 95667175669776)) (node (lf 15100813469) (lf 15638012103) (lf 132506722107568) (lf 15704809578)) (node (lf 129205167022219) (lf 6241820693) (lf 2072827) (lf 16643981379))) (node (node (lf 113811198697607) (lf 828762948696850582) (lf 1585320401054597152) (lf 3408215)) (node (lf 1269787) (lf 1441184869865881632) (lf 137454793089250) (lf 10939990040)) (node (lf 1859747) (lf 1695823) (lf 68727597867123) (lf 15369355310)) (node (lf 15906250925) (lf 135254360244374) (lf 139104664395965) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 3288719403) (lf 53332287348761) (lf 1139548160517701820)) (node (lf 82209907429036952849055752) (lf 1515577) (lf 123709823778976) (lf 3408225)) (node (lf 12550643867) (lf 1597507) (lf 137454725906602) (lf 13087473688)) (node (lf 1417379) (lf 13960339654) (lf 112434676543674628493180980) (lf 136351119769646))) (node (node (node (lf 11208351879) (lf 16643981413) (lf 11208351879) (lf 11208351879)) (lf 3288702993) (lf 136904298930389) (lf 3424537)) (node (lf 10134659219) (lf 136901614297241) (lf 1892455) (lf 3342703)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 9298240007367613317292) (lf 13087506460)) (node (lf 127005875364007) (lf 123709085573325) (lf 16712130803) (lf 12482797626))) (node (node (node (lf 10403045515) (lf 138554706460786) (lf 10403045515) (lf 10403045515)) (lf 92487031301390908245950482) (lf 1810525) (lf 3359031)) (node (lf 12282175639) (lf 1126003273486450858) (lf 1108013067185963174) (lf 3219847)) (node (lf 2214830105) (lf 8486466154191170060422) (lf 7584161873) (lf 1597603)) (node (lf 15637815465) (lf 8855446076609906966672) (lf 136905775554777) (lf 15033172035))) (node (node (lf 113809185431691) (lf 12416622741) (lf 123709890928797) (lf 3522881)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 136905372803241) (lf 113259361976336)) (node (lf 123705863938201) (lf 14564270217) (lf 1666395641519816754) (lf 16644333688)) (node (lf 8633913991695749628042) (lf 1761367) (lf 2056427) (lf 123159127523406)))) (node (node (node (node (lf 1204363) (lf 128657893703776) (lf 1204363) (lf 1204363)) (lf 97318524510351) (lf 66526963769417) (lf 3162371)) (node (lf 114910844559503) (lf 3825655833) (lf 133606435250403) (lf 3539297)) (node (lf 102814874558603) (lf 811075) (lf 68726792233005) (lf 15369175064)) (node (lf 1876137) (lf 13893157006) (lf 136905641320629) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 123709622395033) (lf 3195173)) (node (lf 1220629) (lf 1116994424628740248) (lf 6913024039) (lf 3506547)) (node (lf 8117414157133615939732) (lf 1630279) (lf 925743) (lf 15369207836)) (node (lf 8486285992611741450374) (lf 132506252353743) (lf 16577880295) (lf 123157785346106))) (node (node (lf 24740957921293) (lf 8929061900174174208146) (lf 68725718556701) (lf 3522871)) (node (lf 118209782161559) (lf 1126002723126591642) (lf 1908841) (lf 3441021)) (node (lf 6509830173) (lf 4899528713) (lf 132507057856689) (lf 14362632278)) (node (lf 90068884478223274941366282) (lf 63227757748243) (lf 1121531563521933528) (lf 15436636262))) (node (node (lf 13892722831) (lf 9002857885867424759956) (lf 139103053717661) (lf 3227973)) (node (lf 101715631349911) (lf 139100905971869) (lf 1925227) (lf 126453501706256)) (node (lf 319523) (lf 7315628109) (lf 135805995344051) (lf 102266258800686)) (node (lf 4094042157) (lf 1540279456911376406) (lf 68727329235005) (lf 128656685744206)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 96768768688270) (lf 136903762043093) (lf 3449251)) (node (lf 7674638256168252850316) (lf 8120639541) (lf 827491) (lf 3178857)) (node (lf 1269907) (lf 696393) (lf 132507057873069) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 139104933028021) (lf 12214640694))) (node (node (node (lf 40133852274697) (lf 131957099724906) (lf 40133852274697) (lf 40133852274697)) (lf 132503030833297) (lf 8265118743802991411352) (lf 3162407)) (node (lf 1237015) (lf 33539064422427) (lf 135805324288199) (lf 3252619)) (node (lf 87971266216078) (lf 127007486189767) (lf 843855) (lf 133051376877596)) (node (lf 7046766631) (lf 123709085556881) (lf 16577781943) (lf 131953878499386))) (node (node (lf 918828891648401546) (lf 4094107701) (lf 16980386013) (lf 3506491)) (node (lf 12282159239) (lf 4094124061) (lf 66527500509225) (lf 83572547584016)) (node (lf 6509830161) (lf 99135754527527676485877768) (lf 132506990739632) (lf 15435874339)) (node (lf 102816082649227) (lf 6241820755) (lf 1121530463204868280) (lf 16107724912))) (node (node (lf 113811198697611) (lf 1396146674501828630) (lf 1585320401323098192) (lf 3539279)) (node (lf 7969714099905612644488) (lf 1135011022429913244) (lf 138004616012003) (lf 136349106503696)) (node (lf 1368227) (lf 15906611405) (lf 1126034063570518194) (lf 117659421818926)) (node (lf 15906218155) (lf 135254427492550) (lf 1711436585126035516) (lf 138552290541646)))) (node (node (node (node (lf 4765048839) (lf 15705350250) (lf 4765048839) (lf 4765048839)) (lf 3288719405) (lf 123709622509721) (lf 3457297)) (node (lf 5570224147) (lf 66524279021593) (lf 1876195) (lf 3342697)) (node (lf 12550627475) (lf 1745091) (lf 139104396091565) (lf 95667980976156)) (node (lf 100617059377319) (lf 62127843434513) (lf 9298276040563618513076) (lf 131953610063926))) (node (node (node (lf 2885902347) (lf 133057014022256) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 1802394) (lf 3309867)) (node (lf 10268893331) (lf 1414163272302936090) (lf 135805190037671) (lf 3449251)) (node (lf 10738647182) (lf 127007486173319) (lf 1974385) (lf 11678277678)) (node (lf 11879653543) (lf 132505178546321) (lf 1693419988130267224) (lf 13825065027))) (node (node (lf 43431850270731) (lf 12685058227) (lf 16980353229) (lf 3408193)) (node (lf 7896026202252887867526) (lf 68723570860061) (lf 132506789404841) (lf 100065222246416)) (node (lf 10805780625) (lf 13490512009) (lf 1085497268139327664) (lf 16107462768)) (node (lf 6862972516324592599178) (lf 14832836821) (lf 16980598971) (lf 16644595832))) (node (node (lf 13892968591) (lf 1107986675685277862) (lf 123709890896033) (lf 3490135)) (node (lf 32437539397651) (lf 175925887434800) (lf 1126029664987136170) (lf 95667712540696)) (node (lf 368681) (lf 5436465223) (lf 66528306159701) (lf 126455514972206)) (node (lf 12684992653) (lf 1777753) (lf 139104127525053) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 66526426882121) (lf 1139544861982818492)) (node (lf 114908697059469) (lf 3825655861) (lf 123709555343520) (lf 3440993)) (node (lf 1286299) (lf 581699) (lf 1941613) (lf 113259898847256)) (node (lf 1482915) (lf 114363102445710) (lf 112434676557187076642734132) (lf 138550143057966))) (node (node (node (lf 13355835527) (lf 16644874360) (lf 13355835527) (lf 13355835527)) (lf 3288670225) (lf 123709622493337) (lf 3391773)) (node (lf 10403111059) (lf 136901614280857) (lf 57731273482279) (lf 3482023)) (node (lf 88521223397517) (lf 1876173) (lf 925803) (lf 113260167282716)) (node (lf 127005338427527) (lf 132505178595533) (lf 16712130791) (lf 13087752250))) (node (node (node (lf 11476787339) (lf 138555109113976) (lf 11476787339) (lf 11476787339)) (lf 100617462112403) (lf 68725987057749) (lf 3408183)) (node (lf 14429659287) (lf 1126003273486450842) (lf 1044962122311188646) (lf 3375485)) (node (lf 53328528777241) (lf 1646665) (lf 7584161841) (lf 13825064995)) (node (lf 15637881001) (lf 8855446076609906933904) (lf 136905775554745) (lf 15033983072))) (node (node (lf 9731956871) (lf 16443187381) (lf 139103322218701) (lf 3547567)) (node (lf 84628054252200188107194376) (lf 139100906021045) (lf 8855486620552901755048) (lf 117657408552976)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 1666395641519685682) (lf 16912449571)) (node (lf 3288703019) (lf 48934106587159) (lf 16846250171) (lf 13825253454)))) (node (node (node (node (lf 1335435) (lf 131956428636256) (lf 1335435) (lf 1335435)) (lf 97318524477583) (lf 66526963769369) (lf 3293443)) (node (lf 97317584773261) (lf 8120639543) (lf 8634112179769926238370) (lf 3162467)) (node (lf 10537361547) (lf 1630403) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 1482925) (lf 1712209) (lf 139104664576213) (lf 113261912113206))) (node (node (node (lf 7305658333200028598407) (lf 133056342933606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 136904298930329) (lf 3227941)) (node (lf 29139004497941) (lf 1116994424628641944) (lf 135805324288227) (lf 3539315)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 876647) (lf 126454307012636)) (node (lf 8486322021408760414342) (lf 123709085573265) (lf 16577880279) (lf 15369453626))) (node (node (lf 42333143965709) (lf 1482805) (lf 68725718491165) (lf 3359035)) (node (lf 12282159251) (lf 1548349) (lf 66528037642343) (lf 3506557)) (node (lf 2214797329) (lf 7047094345) (lf 132507057660081) (lf 15033172003)) (node (lf 102816082665643) (lf 12470386349580669698066) (lf 1121531563521933496) (lf 15704342595))) (node (node (lf 113811198713999) (lf 1499191) (lf 139103053652125) (lf 3293509)) (node (lf 119307817394327) (lf 139100905906333) (lf 7315742819) (lf 128652524994576)) (node (lf 352291) (lf 14832771277) (lf 1126035163149394146) (lf 11677491246)) (node (lf 7315365933) (lf 1540278906820018198) (lf 1711436585663037532) (lf 131955220676686)))) (node (node (node (node (lf 873787397950750854) (lf 15435874405) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768655502) (lf 119311441764505) (lf 3514795)) (node (lf 1204243) (lf 3825541145) (lf 860261) (lf 3211625)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 139104127639757) (lf 136349643374616)) (node (lf 1368103) (lf 44535523123217) (lf 136905641074869) (lf 15369420854))) (node (node (node (lf 110511187370119) (lf 133056611369066) (lf 110511187370119) (lf 110511187370119)) (lf 132503030800529) (lf 9150562459341049888920) (lf 3211559)) (node (lf 47832447000599) (lf 32439015923739) (lf 135805324288167) (lf 3375481)) (node (lf 87971266216078) (lf 127008023060679) (lf 843823) (lf 136349911810076)) (node (lf 3825606697) (lf 132505178579089) (lf 16577650871) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 15101304989) (lf 3522875)) (node (lf 14429642887) (lf 8389107771) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 10805813401) (lf 14027399367) (lf 1085497268139327664) (lf 15436374118)) (node (lf 129205167055019) (lf 7852433491) (lf 16980599027) (lf 16241279043))) (node (node (lf 11745222791) (lf 1396146674501730326) (lf 1585320401323098144) (lf 3162451)) (node (lf 7969822186296669536392) (lf 1135011022429847708) (lf 130307900334251) (lf 138548129792016)) (node (lf 1400995) (lf 14832738445) (lf 1126035163082145970) (lf 123156980039726)) (node (lf 12685025453) (lf 135254427492502) (lf 139105067245805) (lf 123159664394326)))) (node (node (node (node (lf 9597689991) (lf 16108003440) (lf 9597689991) (lf 9597689991)) (lf 3288719401) (lf 136903762043081) (lf 3522833)) (node (lf 3422773267) (lf 101717107974297) (lf 1908965) (lf 3244397)) (node (lf 12550627467) (lf 1679561) (lf 132507057627309) (lf 100066027552796)) (node (lf 127005338443943) (lf 53331750395921) (lf 9150688575524852891828) (lf 133053121708086))) (node (node (node (lf 9597722763) (lf 136355548954736) (lf 9597722763) (lf 9597722763)) (lf 32439284441139) (lf 16779018394) (lf 3326251)) (node (lf 100615582834835) (lf 1414162721943142426) (lf 127008828350631) (lf 3506553)) (node (lf 10335993998) (lf 127008023044231) (lf 7584194665) (lf 12215148598)) (node (lf 12416524455) (lf 132506252353681) (lf 1693419988130267192) (lf 13826023502))) (node (node (lf 43431850270727) (lf 12148170901) (lf 14832738461) (lf 3440961)) (node (lf 1253401) (lf 8389107765) (lf 136904835915977) (lf 102264245534736)) (node (lf 15100813465) (lf 14564335817) (lf 1990771) (lf 16241279011)) (node (lf 8633913991695816810658) (lf 16443449557) (lf 16846315755) (lf 16912449603))) (node (node (lf 44533509398541) (lf 1107986675685277846) (lf 123709622460577) (lf 3539287)) (node (lf 32437539397643) (lf 175925887434784) (lf 129758144512170) (lf 100065759117336)) (node (lf 434217) (lf 5302181903) (lf 68727597867093) (lf 128654538260526)) (node (lf 15906349229) (lf 53332287348821) (lf 1139548161054703836) (lf 128657222615126))))) (node (node (node (node (node (lf 1335431) (lf 15369764960) (lf 1335431) (lf 1335431)) (lf 3154468903) (lf 66526426882073) (lf 2056439)) (node (lf 88520417992841) (lf 31339772813337) (lf 1859683) (lf 3490145)) (node (lf 102814874558611) (lf 614467) (lf 68726792478797) (lf 117657945423896)) (node (lf 1417385) (lf 13960339598) (lf 139104933028083) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 16913309820) (lf 11208417415) (lf 11208417415)) (lf 7583703057) (lf 136903762026649) (lf 3490077)) (node (lf 12013723795) (lf 136901614182553) (lf 7047274567) (lf 3359091)) (node (lf 121508719763613) (lf 1876181) (lf 925799) (lf 117658213859356)) (node (lf 127005875298439) (lf 123709085573321) (lf 16712130775) (lf 113262180548666))) (node (node (lf 11476885643) (lf 133602945163411) (lf 68725987057741) (lf 3424567)) (node (lf 100615582834823) (lf 1126003273486385306) (lf 1108013067185733798) (lf 3391869)) (node (lf 2214830097) (lf 5436416071) (lf 7583965233) (lf 13825761358)) (node (lf 1400875) (lf 8855446076609772716176) (lf 136905775456473) (lf 1876163))) (node (node (lf 96216999387271) (lf 12685058197) (lf 123709890863261) (lf 3178821)) (node (lf 119307280507029) (lf 139100906021037) (lf 9150634525732254580904) (lf 123154966773776)) (node (lf 123705863905425) (lf 1679437) (lf 1666395090623021106) (lf 16912769148)) (node (lf 3020251149) (lf 1540279456911474758) (lf 2056379) (lf 15369617486)))) (node (node (node (node (lf 1597579) (lf 133055940280416) (lf 1597579) (lf 1597579)) (lf 96218744414351) (lf 66526426767385) (lf 3326211)) (node (lf 114910844559501) (lf 66524279136297) (lf 8929260084949279064226) (lf 3309923)) (node (lf 12550643867) (lf 1859779) (lf 139104396091627) (lf 128653061865496)) (node (lf 1876141) (lf 53331750412365) (lf 139104664576181) (lf 117659958689846))) (node (node (node (lf 13745036271623) (lf 136354877866086) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849705) (lf 136903761928345) (lf 3309861)) (node (lf 10182981059645553156114) (lf 1116994424494424216) (lf 128108608643271) (lf 3309941)) (node (lf 8117414157133615890572) (lf 47834057990151) (lf 876623) (lf 128653330300956)) (node (lf 1384489) (lf 132505178595473) (lf 16577880247) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 3825639475) (lf 15101305045) (lf 3391803)) (node (lf 14429642899) (lf 4094124085) (lf 66527500755017) (lf 3539325)) (node (lf 53328528744465) (lf 7047159881) (lf 132506789224625) (lf 15033720928)) (node (lf 96218878664843) (lf 12470512450370236071954) (lf 1121531563521802424) (lf 15705071722))) (node (node (lf 11745222795) (lf 31339772796951) (lf 1843297) (lf 3342661)) (node (lf 101715631349897) (lf 851282596235411612) (lf 7315742763) (lf 131951059927056)) (node (lf 417827) (lf 15906513101) (lf 9224480056519836844210) (lf 13087653934)) (node (lf 11879686315) (lf 135804250415303) (lf 1711436585663037500) (lf 133054732320846)))) (node (node (node (node (lf 1105927) (lf 15436914790) (lf 1105927) (lf 1105927)) (lf 96218677297294) (lf 123709622509769) (lf 3547567)) (node (lf 1543675923) (lf 8120639529) (lf 893029) (lf 3228009)) (node (lf 1269899) (lf 1646787) (lf 139104127639725) (lf 138548666662936)) (node (lf 30239724216359) (lf 62128917192783) (lf 139104664330421) (lf 126456051843126))) (node (node (node (lf 756688309946753158) (lf 136355146301546) (lf 756688309946753158) (lf 756688309946753158)) (lf 797232803100295312) (lf 9150593986187708924056) (lf 3309863)) (node (lf 47832446984211) (lf 1414163272303001642) (lf 128108608413863) (lf 3408249)) (node (lf 10738679958) (lf 127008023109831) (lf 647215) (lf 138548935098396)) (node (lf 7046832169) (lf 132506252353737) (lf 9150697582724241866934) (lf 136351925076026))) (node (node (lf 918828892453732493) (lf 93091568025198314593337364) (lf 16980353237) (lf 3350935)) (node (lf 14429905047) (lf 33539064504349) (lf 136905372803303) (lf 10939924496)) (node (lf 10805813393) (lf 14564270279) (lf 132506990543024) (lf 15704342563)) (node (lf 129204361715851) (lf 7852499029) (lf 16980599019) (lf 16241942642))) (node (node (lf 13892706439) (lf 1396146124410372118) (lf 1585320401323032608) (lf 3359063)) (node (lf 7969822190145161576584) (lf 4094107697) (lf 138004481728683) (lf 85772107743256)) (node (lf 1466531) (lf 1062970472298815628) (lf 2007157) (lf 11677769774)) (node (lf 11879686285) (lf 1108004270018969750) (lf 139104664527069) (lf 14362124374)))) (node (node (node (node (lf 11208302727) (lf 16241279077) (lf 11208302727) (lf 11208302727)) (lf 3288719377) (lf 119311441666201) (lf 3195157)) (node (lf 5570256915) (lf 136901614297269) (lf 1941733) (lf 3309933)) (node (lf 1286173) (lf 1745097) (lf 8855504637150434525356) (lf 102265050841116)) (node (lf 127005875314855) (lf 53331750363153) (lf 9298262528114529304756) (lf 136351656640566))) (node (node (node (lf 10403029131) (lf 138554572243056) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 16779018394) (lf 3162419)) (node (lf 118207768879251) (lf 102816351084699) (lf 135805189808295) (lf 3539321)) (node (lf 1318945) (lf 7896134315035445444742) (lf 7584194641) (lf 12483584058)) (node (lf 15637749927) (lf 8265082710607389065360) (lf 1693419988130136120) (lf 14362001475))) (node (node (lf 9731956875) (lf 16443154611) (lf 16980353181) (lf 3473729)) (node (lf 48929945346057) (lf 8389107757) (lf 136904835915945) (lf 9664225296)) (node (lf 15100813457) (lf 15638077641) (lf 64329148424243) (lf 16241680498)) (node (lf 8633859947400709554314) (lf 14564368533) (lf 2056435) (lf 16913031292))) (node (node (lf 82209907429036952849072140) (lf 1107986675685179542) (lf 123709823844560) (lf 3318163)) (node (lf 10537361555) (lf 175925887369248) (lf 137454793089194) (lf 102264782405656)) (node (lf 10773348927599370633250) (lf 12322785372643846045710) (lf 68727597867061) (lf 131953073193006)) (node (lf 1433647) (lf 53332287348809) (lf 1139548161054703804) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211e29385290fd1 0x14ac3bd806d0dd5 0xd7419448498a4e 0xe2c1aa83869097) (w 0x20ac295877a909b 0x149c29a877e909f 0x185c331484f909e 0x1ae2428c3010cc7)) (q (w 0x215632e88538d76 0x130242bc3010b7a 0x107c19448598916 0x1ae435d8684883f) (w 0x16fc42ec47910b7 0x218636886b490bf 0x1ae630986b90b7d 0x1a04326c6d10c99))) (q (q (w 0x16fc42a830090c7 0x2186430864290cb 0x13a2433c30f09f1 0x75410b4869837e) (w 0x21b6169873090d7 0x21be09d80a50271 0xfd2438c0c10275 0x3241fb4873818a)) (q (w 0x1494296882a90eb 0x21e6089843c90ef 0x18fa43dc15f0275 0x90c314863f8d82) (w 0x35c09e424382fe 0x21fe146827090fb 0x139a440c3dd0ad9 0xbea441c359096e)))) (q (q (q (w 0x193432c488585aa 0x1542444c2b7110f 0xeac2a8488b8a1e 0x223e0d184c2911b) (w 0x13e2448c4210ba1 0x10ac24248938a1e 0x1b1c3648682912b 0x22661d58484912f)) (q (w 0x4da44dc5b10c11 0x227e3b9889d818a 0x4dc06180c50f1d 0x228e03d81389143) (w 0x22963e0874b0029 0x1ec3c648a780de 0x1bc00a48a98ed2 0x22ae3b4878b0e7a))) (q (q (w 0x1a1a456c6190d89 0x22c633088af8d12 0xedc24248b388ee 0x184e3098646916b) (w 0x191e36386c90cb5 0x22de084810d0029 0x22da327c6c90c9d 0xbfa45bc7a50e7e)) (q (w 0x1f7c00a48b39166 0x1f1400a48b98ece 0x1cfc00a474f8e9e 0x1844337473f8f4a) (w 0xca245dc631062a 0x119423088bd874e 0xe0a45fc481090a 0x114445e48c1866e))))) (q (q (q (q (w 0x11941d18482917b 0x22fc21584250652 0x11942308328917f 0x230e22d843e88c3) (w 0xfca20fc415083d 0x1ec3ba48c58b5a 0xe8c19448c78fc6 0x1d463a880149193)) (q (w 0x45c00a48cb8652 0x1b4432148cd8226 0x233e42a85be8c87 0x9d4468c6430cb1) (w 0x23562da827c91a7 0x192246bc23b0571 0x12842fe46158c2a 0x114c21c48d9893e))) (q (q (w 0x19da46ec5d911b7 0x237e35a86778da2 0x1cf63c5873d0029 0x23863c7828d1005) (w 0xca2471c1a30501 0x10043cf48e588b6 0x1a02473c7910f1e 0x1b2436348e98cee)) (q (w 0x23ae21085ce8d8f 0x4e2476c44f0651 0x1ec10948ef80e2 0x1fe43a5819291e3) (w 0x23ce33383148e97 0x23d624f84a10bfd 0x1d9e41387670325 0x23de295853509a9)))) (q (q (q (w 0x18460bf86110c61 0x4e2318c5af0c11 0x2ec09b48f980de 0xb1a47ec11111f7) (w 0x22c417f48ff823a 0x5cc0bb82809203 0x2416037813c9207 0x13fa483c30d07f1)) (q (w 0x4f2484c5e503aa 0x193c322490b80f6 0x243e13b82b9121b 0x4da488c5d90c11) (w 0x44c00a49138226 0x187e361861e922b 0x245e3f983ab107d 0x24662d185870b95))) (q (q (w 0x246e3ff84d70ff5 0xd0a48ec5190aad 0x149c3e9491f861a 0x1cc1c349218f96) (w 0xb5416987369247 0x1ebc169872c924b 0x1ccc16987b4924f 0x1c6c17087849253)) (q (w 0x1cbc17088389257 0xc3418784c8925b 0x1cec3b78014925f 0x241c48180149263) (w 0x14cc3fd49038b6a 0x1d1c00a49338fc2 0x5cc0d547478f7a 0x154c1af84e68357)))))) (q (q (q (q (q (w 0x149c41949358aae 0x12842e649378a5a 0xd842ac4939893a 0x14c43bf493b86ba) (w 0x14943be493d9066 0x124249ec93d0a56 0x1e0a49fc00f09fe 0x202a4a0c7730802)) (q (w 0x25163ba89438a62 0x251e24f836f0a45 0xe2a4a4c33b0711 0x624155494b8056) (w 0xa41c542ab855a 0x253610f8300855b 0x44c4a7c6070881 0x1b4636886a692a3))) (q (q (w 0x3144a9c155026d 0x255e0e0823692ab 0x1a9a4acc64705f9 0xce41c548ad915a) (w 0x2576089844092b7 0x524afc1190881 0x14824b0c0d5019e 0x16b44164963893e)) (q (w 0x16ac40049658b62 0x1ada4b2c9650ff6 0x1b0430549678d8e 0x25a62bd85be8c17) (w 0x257a4b5c40d0b7d 0x1b24354496d8c0e 0x15e42d288028d53 0x25be4b288050ff6)))) (q (q (q (w 0x186630c86a70ac5 0x1a9e41785b11005 0x1a9c2d285a70ff5 0x25c614688368d4f) (w 0x25ce2d185a71001 0x25cc42085ad1005 0x25de1aa891e92eb 0xe2235cc6b90d95)) (q (w 0x181c43c49798052 0x25ee2bc856490f3 0x17024bec1130e9d 0xe1a4bfc27510c2) (w 0x8524bbc38b12ee 0x7bc0f049819296 0x261610b82151307 0x26140b98175042d))) (q (q (w 0xa2c1468714930b 0x262644382ba930f 0x7263db81c90f05 0xca24c5c28d0ed1) (w 0x185c32a498d8752 0x1956148896a8c2f 0x256a4b5c0b30279 0x126c247498f80f6)) (q (w 0x1934362499182f2 0x265602385029327 0x141427d49978c0e 0x266e22184389333) (w 0x154c2ab835f077d 0x267e1468300933b 0x85a4d0c50f09f5 0x17f24d1c195038e))))) (q (q (q (q (w 0x169c3c749a58a1e 0xa343ed49a78b52 0x26ae11f85669353 0x26b62d285a3091d) (w 0x26be2d785b3091d 0x23924d8c1310881 0x26ce21c88e588ae 0x11024dac8cd0881)) (q (w 0x243415b49b78236 0x7cc0fc8212921b 0x7c40fa82129373 0x181c4dc86031377) (w 0x26f60dd82129373 0xae24dfc047042d 0x115c21c49c1847e 0x116c21c49c38c0e))) (q (q (w 0x147e2a6851e938b 0x10fa4e3c4d90aa1 0x14142a849c991ca 0x27361f086029397) (w 0x199c33ac6c10ce9 0x24563ed8914939f 0x11fa45ec44f1179 0x1ec49849d18756)) (q (w 0x1d43a349d380ee 0x10c08989d30ee2 0x21c24eac13b026e 0x87c377487180ee) (w 0x275e0ff82210efe 0x10e24ecc19504e9 0x177c22049db91da 0x277e19b838a93bb)))) (q (q (q (w 0xca24f0c4510651 0x1ec1c349e387b6 0x279e198838293cb 0x139a4f4c18d0471) (w 0x139e2a885570386 0x27ae20884170651 0x120a4f6c33907f1 0x10a419449ef82b2)) (q (w 0x27ce1ab832893e3 0x10e24fac187055d 0x9942cf49f78c0e 0x27824fcc5cb0ba2) (w 0x101c2df49fb889e 0x27fe19883f293fb 0x85a500c5df0871 0x11c2204a0383ae))) (q (q (w 0x23261d388c8940b 0xe0a503c07b0715 0x1be400a4a098756 0x182c33346f98e06) (w 0x1682305c3150002 0x52505c5f904d2 0xedc19441818302 0x283e02f8138941b)) (q (w 0x2846242836d0901 0x284e18e8323086a 0x120245dc8bb02fd 0x17f250ac48306ba) (w 0x57c09c4a1787ba 0x126c2464a1980be 0x24064808474891b 0x21d250dc3a108f1))))))) (q (q (q (q (q (q (w 0xf842b64875883e 0x57447e4a1d887a 0x288622a843c943f 0x2642511c2db0575) (w 0x91413e4a25897a 0xc414d80e2944f 0x16b42d8848e8537 0x28a60fe85fc891f)) (q (w 0xbf2515c2e105f9 0xdcc29048cf919e 0x28b626b85588a43 0x28be1f588e908f1) (w 0xca2518c5a50b99 0x1562519c42b084a 0x28de10c8a358996 0xa641808a398b82))) (q (q (w 0x27c621189f09477 0x1482506c3b11419 0x14862ac855103f2 0xfe251ec5d50bf9) (w 0x26f410b4a3f866e 0x29060218386937b 0xe22521c51509f1 0x56c09d4a4580d6)) (q (w 0x29260358386948f 0x4ca525c1050271 0x19ea099c05f02b6 0x136c26146158c2a) (w 0x19bc18a4a4d833e 0x293e32385f28cdf 0x19ea528c5490b95 0x574240467b8d12)))) (q (q (q (w 0x1cec3b788cc94a7 0x1dbc39d89b4919b 0x28aa52ac5dd136b 0x4e252bc68b0cc6) (w 0x19943254a59827e 0xfcc01483f48c97 0xe1c012838294b7 0x297e2ee860894bb)) (q (w 0x1774530c3e10871 0x29961d58a5c94c7 0x15ac28182bf03b5 0xb0c3b542bf8bba) (w 0x17ca2b5c2cd05b6 0x299e34386890d9a 0x110c52e838d08e6 0x14cc3b84a698872))) (q (q (w 0x15cc27a856b14d2 0x25044278513057e 0x113c3c2871b0eea 0x110421c89c308b2) (w 0x1dec28285dd0e76 0x298c2d185ad0006 0x15b215fca5514be 0xafc24585ab14c2)) (q (w 0xd041f942bf8bba 0x1ac36c456b94b6 0xe0c52e83428ae7 0xdcc2ee84388687) (w 0x1de43b782bf0652 0x1a343608666857f 0x6f42e84667862a 0x130a4e1c4df0986))))) (q (q (q (q (w 0x296e26f8a55833e 0xcfa335c66b0629 0x298626084c30056 0x1322531c33b0991) (w 0x172a434c4c110d2 0x161c51e4a6989ae 0x29b6228843894d7 0x29be1f588e908e5)) (q (w 0xfcc1fc80cb086d 0x19b63368314886f 0x15b42ba825f0b41 0xa640a182fc8b43) (w 0x11cc42d85ba94e3 0x180c2ff84430aee 0x15ce0a9857294e7 0x4ec07f80650029))) (q (q (w 0x1c6c36c810112c2 0x4fc0a58153113e 0x1cee1f1876f0e76 0x10e244fc9cf0629) (w 0x474220496187b6 0x29d62278438939f 0x28f253bc5330ef5 0x295c23a4a3d88ae)) (q (w 0x29e62ee8a7494af 0x29ee24183db0909 0x194c4af8a230ed5 0x71c07c86870d12) (w 0x13fc22084730e36 0x1e1421c844308b2 0x213c273838d147a 0x1de453c87751282)))) (q (q (q (w 0x16b42d182bf0bba 0x29dc3b8468794be 0x1dbc21c836d0686 0x1dbc3bc86870652) (w 0x1a1e52f85ad0bba 0xafc343856909f1 0x16ea343c5dd14be 0x1dbc53089410996)) (q (w 0xcdc1f94a238f06 0x29f626b855094f3 0x1a1c53fc48b09f1 0x233a15fc2bf0bba) (w 0xc3c4c846878532 0x28961868a249323 0x92a246c1790919 0x5cc0d4424b82ee))) (q (q (w 0x166625085988353 0x167a2cec4a10b39 0x5e4248459f8942 0xcfe186833e8923) (w 0x7720edc17503b5 0x5d40f041dd82ea 0x77e0ba81de83c3 0x220a0d6c1730359)) (q (w 0xc341a04883893a 0x166e250859a8683 0x78a124c1770491 0x212442341e382ea) (w 0x139624e84e49093 0x148a274c49d09d1 0x1c44e94523893e 0x26b60bc89ac93a7)))))) (q (q (q (q (q (w 0x26ba4c1c1751305 0xf8450549af82f2 0x123e0bc848e9417 0x28fa534c5a514d1) (w 0x5b40e54a3f8b62 0x135624a84d48397 0x16122c1c4990b05 0x12642c045858932)) (q (w 0x9060b782408b03 0xf3a286c4970a19 0xc241e643cf8612 0x6660b58198879b) (w 0x23da0b8c1710911 0x127c28f4489892a 0x230e2eb88c28a3f 0x296a47bc06f1405))) (q (q (w 0x1d8c48a4a038b52 0x28762ef8a1c922b 0x90a4e1c5a51385 0x5e449f416f82de) (w 0x24fe2f2895e8487 0x2306c60d0001 0x18a40bf40018c1e 0x18a6315817e8c1f)) (q (w 0x5fa315c62d02fd 0x190412b417f8c5e 0xc56334831484af 0x14e21a9c67106a5) (w 0x1b2431245398d46 0x95e36482568c4b 0x186a311c6bb0c45 0x1a941a9461b8d4a)))) (q (q (q (w 0x189e344862686a7 0x1a3230ec6650c39 0x1b04319462d8d82 0x18a636186288c5f) (w 0x1a5a18ac6c30629 0x1acc31546338d66 0x1906359866a8c57 0x19b2306c67f0c19)) (q (w 0x195c31046658cfe 0x18f632b863c8c43 0x52000c6570001 0x61400a417382e6) (w 0x5e60bc8014830b 0x520bac1750029 0x60c00a417782ee 0x195e3a080148307))) (q (q (w 0x52334c7550029 0x1d6c00a466b8ebe 0x19c638c80148cdb 0x5233fc7630029) (w 0x1b5c00a46898eb2 0x1e0038192802b 0x64a006c00d0325 0x1d0c0c940118022)) (q (w 0x124c18581708327 0x1a363e3875082e3 0x1242246c30f0919 0x6fc44144918936) (w 0x1a8e18789ac8d2f 0x282a352c30f135d 0xc3c24746b38942 0x5e61878178891f))))) (q (q (q (q (w 0x64a32bc3030cad 0xdbc28f41938f8e 0x1aee2f184388a3f 0x19aa334c7cb0cd1) (w 0x1f4c336466b8fae 0x19c639186708cdb 0x1a2233fc7db0cfd 0x1b8400a46898f9e)) (q (w 0x90e0238242802b 0x1de419485df14e9 0xb4c17e46c18ede 0x133c26888ba8d87) (w 0x1b262288a0089a3 0x1b0236bc15d0869 0x1de44ed46c18d92 0x7e44b146c98ede))) (q (q (w 0x184238cc5510ab2 0x162453442df85be 0x4e401e81288e83 0x3340bc403d8202) (w 0x101c51d474381a6 0x293c17f47518df6 0x28c13380b08eab 0x28e09b8129025a)) (q (w 0x119c1d981650905 0x4b602281de8163 0x59618088550b81 0x155c2a882190996) (w 0x44003893084cf 0x6542634759801a 0x9f23adc32b0996 0x1482123c247019a)))) (q (q (q (w 0x8643aa475f89ae 0x135c2a885590a0a 0xb54087876a8ec7 0x1f1e51582fd0e36) (w 0xfe2441c5770ad9 0x108c3a0495f867a 0x26b628285ec8e83 0x23b63b7877911d9)) (q (w 0x4e24d7c50509f1 0x7cc29149db93a6 0x282e27c85030a47 0x5ca52dc0b507d1) (w 0x199434c4a818046 0x2a162d986089507 0x1a7e28686650d3d 0x2a1e314869509a9))) (q (q (w 0x4ea544c0650275 0x274449e4a8b81a6 0x178c3be852f0ee2 0x4ea546c6c911da) (w 0x14bc3b84a8f8166 0x2336466843a9523 0xeac42788690676 0x178c3be84911522)) (q (w 0x181c36088ed0906 0x2a463b787790d92 0x233a549c6c70bdd 0x1e142bc829905aa) (w 0x4fc2f385d90ed6 0xfec21286fb1522 0x1dbc3bc8329151a 0x1b2436087810f06)))))))) (q (q (q (q (q (q (q (w 0x2a462c885fc8d93 0x178c54ac52f0ef9 0x1b242118a8c952f 0x2a363b787790652) (w 0x167254cc2690c05 0x132c2a84a9b84d2 0x17f454d8602953b 0x1d663bc87589537)) (q (w 0x135254fc14b1201 0x11b41944aa18372 0xf6c50b446d88d6 0xbf2551ca9b142f) (w 0x7b42864aa582a2 0x272a553c5ed0be2 0x272e2dd85ed0996 0x6a2554c1551255))) (q (q (w 0xc445534aab8196 0x184434d86a109aa 0x16fc0f681b904a6 0x214c2f685f10b76) (w 0x11cc34186850d8e 0xd641aa85508623 0x155c1af8552955b 0x16ac24585a0955f)) (q (w 0x163c2b745a18bba 0x2ace2ec84389563 0xf9c1f5809b079d 0xf3e082843e8137) (w 0x2acc3c24ab58886 0x2ae62878a7e956f 0x227c04d4abb8bc6 0x2ada55ec37b0726)))) (q (q (q (w 0x2a842df4abf8886 0xb541204aa18b76 0x266a120c25104de 0x2a143b442518bc6) (w 0x1c6c2f18ab49583 0x2afc297877d0892 0xc5434a8aa0956b 0x2afe294877e862b)) (q (w 0x9bc3b485b304f9 0xa0c05985650476 0x158405083cc9587 0x144427c43cd8ac6) (w 0x1adc3638aa6958b 0x15e432083150d3a 0x2a84319869c8c83 0x19dc36386b5154e))) (q (q (w 0x19041e483e70cf2 0x14cc1bd8393071e 0x15e418885790a5e 0x2adc188c52f0a66) (w 0x1e0c39c876d0eee 0xf2655a85290ee6 0x18ce10c82cd1201 0x2320cac307d1)) (q (w 0xf2c03f805d00b6 0x1a6c30886410096 0x16fc550824d0372 0x29cc2ff85770b3a) (w 0x19dc36888530c66 0x1a0434281490c3a 0xeec23986d90d16 0x1c6c4458219071a))))) (q (q (q (q (w 0x117c1a284d9155e 0x178c287845711ca 0xc443bd877d0f0a 0x1de43b785330a5e) (w 0x1e0c39c876d0eee 0x2ad4294877f0ee6 0x2af202dc3c90aba 0xe4c299831511be)) (q (w 0xf442d04311871e 0x1ddc3bc88830622 0x177c3b987830eda 0x1df455d848b0b56) (w 0x1e04294877f0a5e 0xc46299877b00b6 0x94c0dc8345150d 0x16ec2df8a2303da))) (q (q (w 0x1ce43bb85ed0be2 0x214c441877b0f06 0x11cc34186850d8e 0xde455d83110f0a) (w 0x1df424585ab0bbe 0x1e04299877b0a5e 0x2ad4294877f00b6 0x178c44d877a80b7)) (q (w 0xc46299852f0efa 0x16c41e4c5e30c11 0x16e188805a88af 0xc462f8889708e9) (w 0x187617e88b108e9 0x103437d83fb10e5 0x227c1e646338b62 0x25043198a76879b)))) (q (q (q (w 0x2aaa02dc78300b6 0x21d41fb84c70376 0x116c19a84d9155e 0x1dbc2d886bb11ca) (w 0x13e2319c50f0ef2 0x176428786331322 0x190605d89308c67 0x1a7626483590985)) (q (w 0x222a43ac2d3153d 0x24c2441c35d06c2 0x9f205fc0c9017e 0x225e05280c98152) (w 0x183405c898b04e5 0xf2c0b8803b0d1e 0x15942b182b70572 0x1dec5428769047e))) (q (q (w 0x192c30b86d10a66 0xb6c2f886cf0d8a 0x1db422184550e36 0x1e0c2bc87730e72) (w 0x1e0421c805b0eea 0x120a2b2c4eb0f0a 0x159454a468f941a 0x227e1b087188acb)) (q (w 0x15963b58a970ac9 0x10f42b880f911ad 0x16ac30445718bbe 0x29dc46fc5df11af) (w 0x179453645658aca 0x2a5402d8775151a 0x1bec1488ac09447 0x29ce1fd842b0b7e)))))) (q (q (q (q (q (w 0x4fc542898b1455 0x198c4298a73090a 0x14142f686cf0d96 0x17941db84d90aa2) (w 0x26be4d785ec94e7 0x115438d8a7314ed 0x16c3ba84390886 0x288c3c187810af2)) (q (w 0x2a542b285e50f0a 0x178446b8a769447 0x159655f8a230aca 0x178638d892b14e1) (w 0x120242cc5ab10b1 0x142511c68f0822 0x90c092808d03de 0xddc27f855709f2))) (q (q (w 0x178c1d88511087e 0x27ac1db847e80a3 0x1dbc51180510d92 0x178c53640518ef2) (w 0x15940288abe811b 0x14654a805b0eea 0xfdc1b280e90909 0x16c426c8335141a)) (q (w 0x14a437d877b0efe 0x1b3c33185e10a66 0x11544f5892b0be2 0x110c227845111da) (w 0x15943bc876f00a2 0x1e042bc805b0eea 0x29da028c7830f0a 0x105c2d683f3066a)))) (q (q (q (w 0x1dd42b280510d82 0x136438c405180b6 0x214c4e540e9863a 0x2acc02841258d8e) (w 0x16c3ba805108a6 0x16e2d2860880a3 0x1462f1805114ee 0xca2121c5e300b5)) (q (w 0x148a22cc45d08b2 0x117627c850306e6 0x17c414185771461 0x1a0c33186c705fa) (w 0x1d8c1c684770d16 0x18ac31c81ca8a47 0x148e26b85228acb 0x224a2f0c5a70791))) (q (q (w 0x299c23b462b8bc6 0x1b0622482db0c73 0x112438d81050875 0x1d8e01581a88d93) (w 0x1302476c5d90879 0x92a3b1c4c30ec6 0x272e140827f04b2 0x2a52533c0d3034e)) (q (w 0x178c562405180a2 0x29ce270832894e3 0x104e20e84130651 0x298253bc4dd0981) (w 0xca254ac4c106ae 0x27e2217c42f084e 0x135c2d28a6907c2 0xf6c1b6884a952f))))) (q (q (q (q (w 0xc7c27089f89097 0x2a86288855093f3 0xbf2553c1c10eb1 0xb5417f4ab585aa) (w 0x164c14f85cc956f 0x2afe1728600957b 0x9a42cf4ac18b26 0x154c0e085d09587)) (q (w 0x8da563c50f09c6 0xc8c5464ac983de 0xa7c3ac4acb863e 0x2a865068aa08eb3) (w 0x1d8a4acc9590be1 0x168c3044acd9386 0x2b4616a8522959f 0x15442ac8513154d))) (q (q (w 0x2b4e28d85fe954f 0x2b5603581570271 0x10e256bc84b0d75 0x135c3bd445d88ba) (w 0x2b663be852d127a 0x2b6256dc573070d 0x14441944add8792 0x2b8619b84c095bf)) (q (w 0x1b64082806b0271 0x4fc0a2814f0e36 0x1de429088cc828b 0x2b8c42588cc95c7) (w 0x1dc419d87790ede 0x24f43bd84c100a2 0xf243be84910a5a 0xd0a466c76f15ba)))) (q (q (q (w 0x2b5c56ec38306ae 0x169c3bd852d0efa 0x1de43b788cd0b4a 0x10e2466c0510ee2) (w 0x24444664ae39096 0x222c42589a495cb 0x1dbc296884f0efa 0x170c2e3877b0ef2)) (q (w 0x233457286070b4a 0x233652e89b48b87 0xe224dac1f303b5 0xf8435d4ae58ae6) (w 0x296e2018a5a95cf 0x174456681f90eb1 0x24f456c85510ab2 0x2b443b547599386))) (q (q (w 0x1b6430481530bce 0x1e1449e8759075e 0x1dbc1e484911222 0x170c3ba80510ee2) (w 0x239454883288eb3 0x14b43be4a918bb2 0x1d643bd83c915b3 0x14446687708eb3)) (q (w 0x1d56495875495d3 0x76a575c5770ba5 0x29740228931136e 0x140c27c81f3070e) (w 0x2bb62d2884e9263 0x1f1c4958459087d 0x11dc345866305fa 0x2b9c2e9828302a6))))))) (q (q (q (q (q (q (w 0x152436c83290f0a 0x2bb41d783a90a1e 0x13e4498838d06de 0x181c02887710ede) (w 0x170c3ac87790d46 0x117c1e745c38eea 0x24ae0a5871b0f8f 0x16943bd85c315b1)) (q (w 0x14f42f645c38eb2 0x2a6a29ec5790b76 0x1d662eb83290a2a 0x49634181250d09) (w 0x1aea576c045070d 0xccc1c14aef87b6 0x1b1c429853c95e3 0x14f623986830d0a))) (q (q (w 0x10341fb80bf0df5 0x151418040bf87f6 0xc5554af38b82 0x103405f83f70df6) (w 0x176450b40bf87f6 0x16ec2bc8a790f0a 0x15241d288530652 0xd7c23988690d0a)) (q (w 0x6fc05f88c1071a 0xcdc57084c90996 0x170c3c187750ef2 0x1dbc1e484910f02) (w 0x11d205fc0510ee2 0x1e142bc81250ae6 0xe1c49e86090bb2 0x2aae3c080510ee2)))) (q (q (q (w 0x18fc1e5824114dd 0x183c2b085630656 0x142427682d90982 0x17c42df84cb0372) (w 0x1e142bc85bb0bda 0x1ddc2f385d90ed6 0x15e42f842418e72 0x214c120860885b3)) (q (w 0x1a0c34286d10d8e 0x2aac1c684730d02 0x1dd405f87731282 0x1dbc24885c30f06) (w 0x2fe3c083c90efa 0x1dea120c85b08e9 0xf2405f877d0a5a 0xf2e1c68930817f))) (q (q (w 0x181c3bc848f1261 0x15e444987848a13 0x1dae4d687848c7f 0x1bec20f863309f2) (w 0x1b1c429863f0caa 0xe3423986830d0a 0x16d43b4876f0a12 0x1e0c2d8884f158a)) (q (w 0x123c3ba87810b86 0x1dc405f86070ef2 0xf2c23b441f80a2 0x16c442743cb8e76) (w 0x1e0c2bc89ae8a13 0x1b3445783ca8c7f 0x1443b887850c7e 0x18cc3bc848f0c0e))))) (q (q (q (q (w 0x142420686fb07f6 0x1e042e18783083e 0x1dec56c80bf0eea 0x16ea1e5c0bf0b62) (w 0x14fc2a185ed12ce 0x16fa20fc5790a7a 0x16cc34288531316 0x14262af8272891f)) (q (w 0x192c05a829114b6 0x14f634086770d16 0x157e2d9898b0f05 0x17042a2892b0601) (w 0x1a1433188530abe 0x250430387830d16 0x1dfc3ba85c30796 0x19022a2c0bf109e))) (q (q (w 0x4ec09c88710202 0x1bec0a585730e36 0x51623a813f028a 0x1dfc20f87850a8a) (w 0x1e043c180510ee2 0x1dd42e183cb1282 0x222c3b585508a8b 0x11cc2dd838d0996)) (q (w 0x157e34086b50d8a 0x18444c884a30a71 0x14140f6825309f2 0x1ce43bb85ed0be2) (w 0x1a0c363853b09d6 0x214c2df85bb0372 0x2b9c4d241b98d0a 0xea4194860711ca)))) (q (q (q (w 0x6e43c2888b074a 0x1a1442985bb0996 0x181c3b887790ede 0xfac05989d48373) (w 0x4fc3b883830656 0x6e423a8473071a 0x6e6028855f0cee 0x1dbc47283a91199)) (q (w 0x269430387710ef2 0x6e42bb85790f0a 0x1e043c180510a8a 0x25043b980bf0c0e) (w 0x6e63ba85c30796 0x1da4137834914dd 0xf442d98563062a 0xca43bd84ed0a0e))) (q (q (w 0x14b42f685bb0b7e 0x214c1c683a50752 0x1a1409286d10d8e 0x1de43b786810d06) (w 0x1443b8876d0eee 0x2b92129c5790a76 0x17b428285510966 0x132c290843884df)) (q (w 0x9bc36588530b76 0x1e142bc86070ef2 0xe34296877b0f02 0x1e14129847508e6) (w 0x24f43be80510ee2 0x1dea129c7810ee6 0x9be3be852d091e 0xbf21e8c5b31315)))))) (q (q (q (q (q (w 0x2394300848f859a 0x1dbc1e88ae90752 0x181c02887710ef2 0xf463be852d0ef6) (w 0x275408280bb13b5 0x4fc3b8814b0e36 0x15dc29e86fb07a2 0x1dec2d9876904de)) (q (w 0x14434586630a5a 0x94c0a2893d0efa 0x1e0402887710372 0x25043b980bf0f06) (w 0x2fe3ba85c30796 0x16020a2c24f02dd 0x18220dcc6650d5e 0x4fc547424f8baa))) (q (q (w 0x9be06883f484a7 0x2fc1e5c5df0c11 0x13b61d2898c87a3 0xca41d484e10e31) (w 0x14862ee805a8a0f 0xca229cc31d0685 0x14f62878883142e 0x10c22a2c1c10ab1)) (q (w 0xe0a2afc31d0646 0xea44f3457386ae 0x170e1d483828b03 0x2b62319c98b0b81) (w 0x18fe2d5877b057e 0x213c02887710b86 0x190605f83d10b56 0x3dc0798263154d)))) (q (q (q (w 0x3cc554890081e7 0x2cc05a82190df6 0xd6c1ab83eb0ab2 0x19dc320832b06b2) (w 0xea43b484750d02 0x213c02887710c7e 0x16b43b985a31282 0x2fc1e885af0b56)) (q (w 0x18fc1d48adb0eea 0x16ac42780510ee2 0x2b643ba80bf07a2 0x2fc1e885ab0ef6) (w 0x94c19583ea81e7 0x22bc23a806b0712 0x170435a86bd0cee 0xe341d086d91316))) (q (q (w 0x1dcc2d780510ee2 0x1dfc26685ad1282 0x168c3c185ab0ef6 0x1a14429863281ef) (w 0x1dfc26680f708e6 0x25042d5877b0b5e 0x3de2d187830b5a 0x143c15f8aad0b85)) (q (w 0x1443b880f715b2 0xf4407985ab0ef6 0x15ba05fc775017e 0x100423c40f38476) (w 0x94e19d838a81ef 0x1e1405f84430d91 0xcec26342638eea 0x29e21adc1a7057f))))) (q (q (q (q (w 0xd8443443d18b62 0x146454d456f8982 0xa9c2e846338646 0x29da153c5a509be) (w 0x2acc131463f8666 0x274a05fc0bf0886 0x6ec0d442638226 0x1af61d783868c83)) (q (w 0x233a364c0ff0269 0x23244f746d98af2 0x1443b880bf1596 0x4da38cc76f0ef2) (w 0x115438c471b819a 0xa644324719817e 0x98c21d4739829a 0x23244f58451070e))) (q (q (w 0x1443b880bf1596 0x2a3239dc76f0ef2 0x23449e476b8ae6 0x2b2c464876b017e) (w 0x1de40288771017e 0x23243b547758ede 0x1dae3b787791596 0x147404481bb046d)) (q (w 0x135c2a885590986 0x1b5c1c384510906 0x120c21c84910c0e 0xc742288343011a) (w 0x232439d87750ed6 0x1443b880bf1596 0x1b5e2ae876f0ef2 0x1dc456588c913cd)))) (q (q (q (w 0x2a343b7877900a2 0x117239dc0bf08a2 0x2bc4427445d8bc6 0x1b5c23f8451151a) (w 0x1dbc3bc8acb1192 0x1dae05f80510ee2 0x156428282190ea9 0x1d563c284e10aa2)) (q (w 0x57433188530ea1 0x14142f686cf0d96 0x2b2c4648383155a 0x15e409f876f0ef2) (w 0x1cec3b987550f06 0x110c2288a8d0ed6 0x1b5c242847f027e 0x1dc405f8acb1192))) (q (q (w 0x1c643b7877900a2 0x98c22046d78f0a 0x1de456588c9070e 0x1dc405f85df0ede) (w 0x14636b878100a2 0x142131c4610eb1 0xca2028c0bf11ba 0x212c2e540bf87c2)) (q (w 0xdcc2a846d78bfa 0x135c26047198652 0x1d4608b81388e77 0xf742cf475580be) (w 0x9fc066824a8eb3 0x524188476b84f6 0x30c09d47758892 0x1de62ee88d68eef))))))))) (q (q (q (q (q (q (q (q (w 0xfda35cc6b90be1 0x2440b443398672 0x1dee08b844087ef 0x1df63cc852f0f19) (w 0x295a3bfc1d709fd 0x112448047838892 0x14ac454478585c2 0xa643cf485b8a52)) (q (w 0x22a60ea82ca90cb 0x140a466c04702e9 0xe243c6492b8916 0x250616d85f29263) (w 0x18724c5ca4f156d 0x2ada30ec40d0532 0xca24c6c2d51312 0x1cf24d6c46708c6))) (q (q (w 0x26be3ca8011001a 0x216e294885b1261 0x1b3a2b0c5790ac1 0x17b414c814d10a2) (w 0x86411885050db6 0x1bf449d85510af2 0x1e2c4f8842b0f3e 0x14dc3b4831d0f2a)) (q (w 0x14cc3cb88590f3a 0x1e6c44587a106ae 0xd7429787990a52 0xe6436d493186c2) (w 0x24ec092823108e6 0x1e4429b876907f6 0x222c3d085791262 0x1e741ae85290f36)))) (q (q (q (w 0x1e5c297879910b2 0x4961b083570a66 0x1c74239c10f058d 0x2b4416682e10f0e) (w 0x13cc10481510a46 0x131c37e893b0aa2 0x1e7c2d2842f0982 0x1e2c4988791024a)) (q (w 0x1e5c1ab831d0f2a 0x1e8429b87690a66 0x1e64294879b1116 0x4961b0835d0a5e) (w 0x178c299805b0f2d 0xc52498c52f0f32 0x11140a9839910ba 0xc562948533088e))) (q (q (w 0x1e4421587390df9 0x86411886db062a 0xd141fd87930f12 0x15e409285370ed2) (w 0x222c3d089310f3e 0x1e741ae85290f36 0x1e5c297879910b2 0x15641b083570a66)) (q (w 0xd741b085290f36 0xc561ae8572824b 0x1902092c1250f1a 0x1e322b9c023041a) (w 0x1e6429786418706 0x217600389ae8f27 0xaea498c5330f19 0xb5421e89af81f2))))) (q (q (q (q (w 0x754194878707b6 0x12b427d8a71038e 0x4943ca878b0c12 0x1da429987970bc6) (w 0x12d410844ad8a6e 0x14144cd85ec93a7 0x1adc30b86c7095a 0xfec2bc85bb0d7e)) (q (w 0x18ca256c4cb0bc6 0x17b62f1853d11ca 0x154428889610651 0x1e842f1879d095a) (w 0x4943c985b90bda 0x16c3cf878b0f2a 0xe0c3c685330f2e 0xca2256c7930bc6))) (q (q (w 0x16ac2458a711102 0x14cc32045ed8bba 0x1e543c585ed0f2e 0x12b62568793024a) (w 0x1e6a2f6caef0651 0x852256c4ad10b6 0x1e5456b406780ce 0x12b625686418f16)) (q (w 0x17b23c9c1d5058d 0x122c440485b874a 0x258611582129103 0x275608980bb0279) (w 0x1e342988a070ed1 0x12b625687990a5e 0x21d24edc0730715 0x1e1c3d082190892)))) (q (q (q (w 0x4742ec82130e3a 0x10ec21c8047021a 0x212c1fd83ab0f22 0x1e2c3ca8073070e) (w 0x149435d87988873 0xe1c42584390f36 0x10e603987950f16 0x21d64de81ad042d)) (q (w 0x22024f3c071070d 0x216c4f348818b56 0x14c429587990f36 0x1e543c584390ed2) (w 0xe944f24439824a 0x14d43cd876910b7 0x154250bc7970a4e 0x2b141d28511095e))) (q (q (w 0x295e4f28768949f 0x285c527879b0a56 0x1e2c57184ad0bc6 0x85a50bc5e30f2a) (w 0x285c2f64a4f8056 0x17b609287950f16 0x1e6c1d5853114ad 0x285e2f687990a4a)) (q (w 0x10ea4f0c3db13c1 0x1e5c19d873d0226 0x12b42f687990a5a 0x1d7c21844398872) (w 0x10e41ed884b11ca 0x4943ca878b142e 0x1e5c19b85250f36 0x12b42f687990a5a)))))) (q (q (q (q (q (w 0x108c55089f08863 0x1e842eb86028873 0x198c17f8ab7059a 0x1e1c0a984790d16) (w 0xed410c89090db6 0x29f42a9838d1096 0x14dc3b483fb0a22 0x1e5c26b84390f22)) (q (w 0x1e64294879b0a66 0x1e54218878d0a5e 0x8c410a45ed8f16 0x85a50bc3bf1213) (w 0xac50b8a7d09ea 0x104c19f8a61004a 0x169426b84390bda 0x12b409287950f16))) (q (q (w 0x14cc3cb852f0f32 0x14dc3b485290f36 0x11ca27ac4310f1a 0x1e1c38e85e503aa) (w 0xbfc55b82cd05c2 0x54c23c868b0cc6 0x86411886db0732 0x222c3d0855908e7)) (q (w 0x1e6c297879907f6 0x1e3429b87690a52 0x175c4d245ed8862 0x295e0ce84c2942f) (w 0x1e3429785e30f31 0x12fc3044a5b8862 0x8c452d8069042a 0x12b409285ed077e)))) (q (q (q (w 0x14a43cd85330f2e 0x10c43c685370ed2 0xf243cc45ed88de 0x10c4537c78d0a5e) (w 0x1e5c2f684ad0966 0x12ce218878d0a66 0x1e5c2aa84af14e1 0x14a43cd85110a66)) (q (w 0x18222aac52f0f32 0x11cc3d085ed8bae 0x1e6c29b87690aaa 0x190429787990a52) (w 0x12b4237855f07de 0x14bc3cc84f50966 0xfbe1fd84310f1a 0x13e4239c4b90c11))) (q (q (w 0x1e5c2978799095a 0x12ce218878d0a66 0x86411887390db5 0x940158579042a) (w 0x220419f86fd0f3a 0xca44f58a330f42 0x296c25985110a1e 0x13d43cf83ef0f22)) (q (w 0x1e643cb879b0ed2 0x14bc29985290a6e 0x49425684310f1a 0x4961fd87950f16) (w 0x40c1f7c1590271 0x12b603d83888863 0x12ce08a81110e79 0x120a25cc79510b9))))) (q (q (q (q (w 0x16c447344f5875a 0x269c3cf45558b4a 0x6b2320c40d0806 0x6fc0d64739897e) (w 0x22060ce821090bb 0x269e16380a90585 0x14a52dc1f50aad 0x7ee094812b03f6)) (q (w 0x27224d9c5d91365 0x8fc2b149c98bb2 0x132c0ca897e94ef 0x5da4bfc4c10992) (w 0x24d253cc0a70042 0x273a546c1870456 0x262417f49cf8bce 0x234e4698300951f))) (q (q (w 0x78254dc0a702ed 0x261443a81ad030e 0x15b412f8248835b 0x11c0d642498aea) (w 0x11c4c241ad90ea 0x2aa60678912954f 0xfe41fa83570681 0x2aae2f384408683)) (q (w 0x117c21f4ab38232 0x2b5e0d1827e9597 0x85a56cc5d90881 0x281a56dc17502e6) (w 0x3544f64ae3861a 0x2b96078816893db 0x234a574c337140d 0x1c41c548d38516)))) (q (q (q (w 0x13240df81a895eb 0x51c17f41a98982 0x45c4be4af785a6 0x2a2e03b8a8a92fb) (w 0x26d628189b509f1 0x1be257cc0cf026d 0x132257dc707019e 0x10844394afd866e)) (q (w 0x2c0619a832895ff 0x45c08982ad1149 0x6a2581c1390276 0x177c1244b05866e) (w 0x6f4125827c960f 0x6ae4e581ab0312 0x10ea280c5e30a01 0xdb41e34b098886))) (q (q (w 0x2c3611f82709617 0x126c24e8ae1102d 0x2c461d78236961f 0x2c4e32c864304e1) (w 0x272a2fcc5f91585 0xb1a0d5c1ab0046 0x178c4d84ac38bce 0x2c5610f8ab69363)) (q (w 0x1f1a58bc5870ad9 0x33445247c78bb2 0x2c06d4b1981a6 0x178c2204b1b8006) (w 0x2c7e3e38804963b 0x9fc13d80d31535 0x259e4b385ee9643 0x247a591c4d70985))))))) (q (q (q (q (q (q (w 0x1ac35e4b258752 0x28d61c68a34964f 0x2b340de83dd0b99 0x2522594c4c30ec6) (w 0x24ec56f494980ee 0x2cae0d1821695bf 0x1822596c4e10aa1 0x168c58b4b2f8b52)) (q (w 0x2cc62248474962f 0x19aa599c51309f5 0x2cd6410800d000e 0x1eb400680070e7d) (w 0x2ce603a813a966f 0x44c47d4b3b8182 0x5d40b98210967b 0x2cfe0c9800d000e))) (q (q (w 0x84c10880431501 0x2cde0088b369503 0x2cfa4d3c9a71501 0x269c1634b3f8022) (w 0x259e4b385bc934f 0x154c2ac836f12c5 0x2ec088813c92c7 0x1bc03a81849683)) (q (w 0x73c03a81749687 0x2d161158211042a 0xcfa120c2410b7d 0x2a438d4b478d3a) (w 0x122c2614b498502 0x7040de82109697 0x2d3e0ad8a88969b 0x1672553caa7042d)))) (q (q (q (w 0x7444c2459d939a 0x145c27d49cd842e 0x4f228bc5d703a2 0x179c21f4b5180ea) (w 0x166e2ce859a96a7 0x16761cc83a10fd9 0x1cfa5aac15d0275 0x44c4814b57822e)) (q (w 0x15625acc11701ae 0x16d41fa4b5b941a 0x2d7e287855296bb 0x2be2127c5ad049d) (w 0x1bc00a4af981fe 0x2d425b0c07500d2 0x1944814b6381aa 0x2b0a5b2c0d700be))) (q (q (w 0xe643794ac38232 0x4e402282c696cf 0x29e416242c7822a 0x161c2ff42c58272) (w 0x1a4e317869294f3 0xb124dbc5e7136d 0xb0410b42c5858e 0x6f410a42c18c12)) (q (w 0x2da60ea8502858f 0x2dae09d802710d5 0xbea5b6c0ab04d5 0xee41944b139626) (w 0x9c10a4b6f8766 0x17744c84b718042 0x2cca5b9c4ff09fa 0xc741e24b3383a2))))) (q (q (q (q (w 0xe5c23b43c38786 0x85402281e0878b 0xc5c50680e896eb 0x2a644d240e9863e) (w 0x239430149a58a1e 0x2dde26b85529533 0x17fa5bcca0d08fd 0x15242fe4b7b8a1e)) (q (w 0x2df61dd83288a93 0x2d4a428c21910a1 0xc445d4b53821e 0x1b41c348bb8066) (w 0xbd25bfc3ad00db 0x1bfa179c2f3031a 0x1bf217ac7b7080e 0x13a25c0c79f080e))) (q (q (w 0x44c38d4b8386be 0x2e1e0b98b20970b 0x2e2620084070e11 0x2e2438a84031021) (w 0x1fd420687069717 0x2d260668b48971b 0x2844240835f017d 0x45c09e4a11890a)) (q (w 0x13942a78212971f 0x45c0b9435f86be 0x2e3440144e58226 0x100c3f04b8b9716) (w 0x97c13d4b918e0a 0x240e48188a49727 0x10ea456c8ad0bdd 0x100c3874b9588a2)))) (q (q (q (w 0x100c4074b979016 0x1141084b998e26 0x28cc45a4045842a 0xf7456f4b9b863a) (w 0x2b7e2e889630b9a 0x2e760e181bf0429 0x258a5cfc0cf15b5 0x16b42ba4ba189c6)) (q (w 0x29e62ea8a789747 0xc9c24e84330b95 0x1d1a193c3210942 0x9aa5d2c17315c6) (w 0x9ae055823b0aee 0x22ca5d3c5970651 0x27825d4c2d30296 0xbbc3014bab882e))) (q (q (w 0x2ebe0388750975b 0x1a8a248c30f0921 0x126c35246a38936 0x147e0fc851e8d4b) (w 0x29fa2fcc3e10bf1 0x16c45704a7f8bba 0x2af62d48abc95c3 0x18fa560c5db1581)) (q (w 0x35c58c463f8b4a 0x1ce601587389633 0x2e322aac5b30aa9 0x177c5d14b899712) (w 0x2e8e2ed8608971b 0x9ba2c6c58d1479 0x178c521426f8b6a 0x290e2ea8b16947b)))))) (q (q (q (q (q (w 0x2d3a58bc3a91659 0x175c4d24b2d8182 0x29d62f18a74934b 0x27fa4fcc32113f1) (w 0x16b458349ff8b5a 0x282e2f18a0a960f 0x299a29ec5d70a79 0x12640dc4a67800a)) (q (w 0x284624e8a108373 0x2e823c2c14b0f09 0x16d421b4b4f830e 0x2b362d28acc886f) (w 0x91a268c49509a1 0x16c457e42478b5e 0x299e2d98a6695fb 0x2c12546c18f1519))) (q (q (w 0x54430e4b058b62 0x2cde3d68b368c3b 0x244a5d0c1a11395 0x178c2484bb18166) (w 0x2ed6013813a9767 0x21725dbc32b140d 0x1bd225bc02b096e 0x1c925dcc7f30732)) (q (w 0x7825ddc6d50732 0x2ef6108804503e6 0x2efe2d4829f04f9 0x281a513c0cd144d) (w 0xd02592c9e5164a 0x127c2a94bc18b6a 0x181c2814bc3893a 0x2f1e07f871a978b)))) (q (q (q (w 0x2cba5e4c5e3165d 0x11c5404bcb8bb2 0x13de27b8490979b 0x1a76261869d09d1) (w 0x1c6a513ca270021 0x4e2064c0cd0192 0x242a5e7c06f0202 0x21f448f4bd18226)) (q (w 0x2f0248fc38b109a 0x30c09b4bc1819a 0x2025eac10517a7 0x6ec3b5405d80ba) (w 0x2c840d0817297af 0x3340698ada97b3 0x2f76037875097b7 0x1f8a2e6c2690b99))) (q (q (w 0x21ea1cdc6e70736 0x1e44bc487b80d2 0x2b5e2d98ad697bf 0x19fa5f0c01115b5) (w 0x2094003800d0022 0x2d1e5a384c897c7 0x242a5f2c00312ed 0x1ec5ec8bdb112e)) (q (w 0xdd402b489795c6 0x2e3a1bac0490876 0x15e44024be780de 0x153c4f24be99002) (w 0x2ac25f5c4c3168e 0x16bc1e54ab18baa 0x2fbe2a684f897db 0x8425f8c1130cd9))))) (q (q (q (q (w 0x1a5c1c44bf383a2 0x166c5694697842a 0x119c4f5459b8a36 0x7360e689a697eb) (w 0x20944108579104d 0x22e42bc8b34904f 0x1c00680110cfe 0x440bc4827904e)) (q (w 0x2fde24d8007001a 0x20ea5fcc01102e5 0x26025fdc83f0af2 0x2e043c7498180f2) (w 0x2ff618683829703 0x1e41294add95ba 0x251c25e838497ff 0x12f62d6856c870b))) (q (q (w 0x9fa600c2310425 0xd5c4f14c038052 0xfe61fa83f9120e 0x278e011802104fd) (w 0xb0c16580431375 0x34606888d48597 0x182246ac1a304f5 0x1d642e84c058b5a)) (q (w 0x302606b8ad6980f 0x2d1c03d8beb0429 0x12443038a670346 0x1cee303873a97d7) (w 0x158a605c23f04e5 0xa845fb48ad915a 0x2ca44f94c0d853e 0xb624f9c4d7159a)))) (q (q (q (w 0x2bea323c2ff0c8e 0x18c2566c3e301aa 0x1ec34b46318bba 0x3400886f88d2f) (w 0x2bee38580070e16 0x28a4594c5d90c01 0x3400386889453 0x5d2607c81b0022)) (q (w 0x1d1a608c011000e 0x1f9c008800d000e 0x916122827a9827 0x305629a85311051) (w 0x1d8a4d0c5d71341 0x11842404c1789ae 0x6540e382109833 0x44003874e9837))) (q (q (w 0xfc0294c1d801a 0x84a01fc12f0256 0x14e001802303c2 0x3072095c00d0029) (w 0x1c3344c1d900e 0x307e40b800d0022 0x231259ac0111669 0x23121b0c35906c2)) (q (w 0x10fa610c35506ba 0x8409b4c23822e 0x88417f4c258272 0xae401d81ca984f) (w 0xf742cc4c29856e 0x1664276888a9857 0x173c50885d08b33 0x181c0ae8a11885a)))))))) (q (q (q (q (q (q (q (w 0x128424e85ca985b 0x14dc29887ea985f 0x119c3e08a329863 0x30ce20d87f90e4e) (w 0x300261ac0451641 0x57444a4c3780d2 0x27d60c689f4912b 0x198c2368ab71009)) (q (w 0x11dc5d4868b0e4e 0x30e63e087f90886 0x115439382db1315 0x110c10c8aad0a0a) (w 0xd5c242813f16f2 0x282419483590ab2 0xd663fc87c1141a 0x11da61dc063070d))) (q (q (w 0x5fc4578665073a 0x25642f882930d9a 0x5fe0a9840b0812 0x2292149c2dd05bd) (w 0x30f659d82df8202 0x4da16fc2df0271 0x30fe08182c5858a 0x19ba620c1c117b1)) (q (w 0x3ca621c447088a 0x15743b540f38aee 0x298e0d28a62988b 0x662218c0690861) (w 0x2c3400c8c2902f6 0x19343218c0b047e 0x312600c8198988f 0x312e2618b9d0d39)))) (q (q (q (w 0x2292165c1d30595 0x3fc47d4107820e 0x20045f48a76989b 0x7660ec88fe94ef) (w 0x4e247fc0c315ad 0x1a410a4c4f80d2 0x183c317819898a3 0x31560eb821298a7)) (q (w 0x84a62bc07b10dd 0x31343934c5980e6 0x3176224872698b7 0x2292549ca930cb5) (w 0x2b544378101165a 0x1b94393870700d6 0x4fc0a9814b02a2 0x1e40d0821490df))) (q (q (w 0x31860808a0e98bf 0x102c22386d10799 0x1b644ac86590812 0x135c51843cd85fa) (w 0x2ddc0f989629463 0x128c3ff891b18c7 0x319410484c298cb 0xd62632c7fb1236)) (q (w 0xeac3e08343063e 0x18dc31d8c4686b3 0x1212623c03b0c1a 0x118c5b74c67875a) (w 0x28cc634c4850902 0x110c4e84c6b8162 0x2fa436c895907f6 0x1aea636c8010bd2))))) (q (q (q (q (w 0x26043fa82191872 0x2c94426838d0756 0x149c3ff807b070e 0x1fd261cc9330ff6) (w 0x21c41d5870702a2 0x4e405288a517be 0x2f9461c813f0276 0x24cc293807b0ffe)) (q (w 0x242a5efc7790ff6 0x302c15c80b301f2 0x30e611f86430c9a 0x8545b880a51749) (w 0x4fc10c813b0272 0x30e432c82fd110a 0x2602637c07b05aa 0xe1c59284f90a9a))) (q (q (w 0x5742424c7180f6 0x31c43ff4c738756 0x1fec4c889330a4e 0x26400c8c4698e3) (w 0x302c58682b9056e 0xbf432c86430c9a 0x16c4704c47847e 0x1d243df8c4718eb)) (q (w 0x31de25182d50f1e 0x4e447b84bb132d 0x265e1bc807b18de 0x1a4e0cc869309a9) (w 0x2c340d8834f0032 0x22142de85bf1816 0xd3e32d86b70c8a 0x17bc0e384871331)))) (q (q (q (w 0x1aa436382b714ee 0x1f84294834f0c9e 0x1824353896f132e 0x8fc16a85e903fe) (w 0x31d409f84a31002 0x2f7c4008c7118ee 0x1ade0ff878f0ffa 0x1aa415b84f114ed)) (q (w 0x8fc146834f0c9e 0x235c4b286a712de 0x149429687fb0c12 0x17a40ff878f0d6e) (w 0x3e409e434f85aa 0x316c38344f18166 0x1b94452814d028e 0x4fc034807500de))) (q (q (w 0x25be02388a48d6f 0x1b224cbcb3b0e0d 0xd3c3d446c98176 0x84c5b8896e869f) (w 0x30f4393496f814a 0x2940a681470e0e 0x1adc09f813b0272 0x29de2ef834e9333)) (q (w 0x1f842978533188d 0x1efc17e86591872 0xb545efc1ff0e92 0x13941ba4c399002) (w 0xcec5d281550456 0x130c58189d50426 0x1fec03d8c010e76 0x31943f087ff1236)))))) (q (q (q (q (q (w 0x124429785250a5a 0x181c2f485e30ffa 0x238414587070f82 0x22921bac78f1872) (w 0x302c023828b132e 0x19440ca8613042e 0x3e405282b9121e 0x1adc09d81390166)) (q (w 0x200411f8375027e 0x1e3c16a834f14ee 0x1d04506434f8f52 0x1ff43bc87fa86eb) (w 0x243a309c5250a4e 0x24ca39dc1950166 0x28ca487c07b11ae 0x1a452549978746))) (q (q (w 0x1fec4b28b4a94ef 0x1ffc29285270ffa 0x157411781c30376 0x2d2e26d8b5e9607) (w 0x2ef4296819d0ff5 0x2392600c50f0ffa 0x8c42e4c39955e 0x311e29687fc987b)) (q (w 0x1fec29387ff16be 0x161262dc19d037e 0xea42ac458587aa 0xca43f087fb09b2) (w 0x1ff42cb852f0a5a 0x300428c850f0e96 0x24ca600c7c10ff2 0x18242d287390716)))) (q (q (q (w 0xd3c402821518b6 0x2ddc2fa8a3098b7 0x149429687ff0ff6 0x2c7a2fac5d70ffa) (w 0x2ec4534b1f869e 0x1202453c1370272 0xb7a632c68f0846 0x1ec16fc6c91676)) (q (w 0x3fc4524c6f82aa 0x2cec16f88a700de 0x7e43a542df82aa 0x16942f687fc98e3) (w 0x31d63f089330a5e 0x25be09d896f0271 0x2dbc04783df025d 0x235a097c4810906))) (q (q (w 0x2f7c4008c778baa 0x14b43fd8a3111c2 0x8e450b87fd0f1e 0xbbc0c4826904c2) (w 0xb4c1a7880503ea 0x9a63d48b1f0e4e 0x1804301858f18e1 0x23b22c7c5d51606)) (q (w 0x200411f82b901f2 0xb4c3c788ed8b1e 0x1b9457b86590c9a 0x9a4393821902b6) (w 0x1ea40ad834f100a 0x184c3ff4b03963e 0x8fc638c2311002 0x19343c782b904d2))))) (q (q (q (q (w 0x1c9c16982ff0cb2 0x163c10c87a9163e 0x229c07c89c11002 0xd3c402878f1676) (w 0xbfc32c864d1606 0x1ea458f872705a6 0x10945b7458f8432 0x1fd4453c4810906)) (q (w 0x26640a586e51607 0x1f043fc858f027e 0x9a22c7cb1f0e4e 0x1ea41698bdf18e2) (w 0x1c1c0a1878f0516 0x23b458f87270b1e 0x1964326834f100a 0x50c3c7828b05f2))) (q (q (w 0x1c9c169858f0e0e 0x9a610c87a9163e 0x1ffc3fe89a505dd 0x184c487852d1376) (w 0x175446b87fb0baa 0xbe658f834f100a 0x31d42fa807b18b5 0x20145ef828311c2)) (q (w 0x2c7c39382d3069e 0x163e400878f04d2 0x300217cc2f90f52 0x16f426687ff0a36) (w 0x238417e865d10a6 0x1fec2bb85871006 0x175446b86010c06 0x1c9c169834f100a)))) (q (q (q (w 0xbe413487a9163e 0x1802134c7a90b1e 0x1c1a17cc5d50b0e 0x50c0a586e51606) (w 0x1fe4134813f1332 0x9a658f87270f82 0x13363e087f91871 0x1b9403d815b12dd)) (q (w 0x11dc1e283a10fc2 0xbf43838661115e 0xf1640188e10c3a 0x16e430485270d4d) (w 0xe644f287e08b1f 0x2ea41c682310dca 0x1c9c3fa82690886 0x17d610c87a9163e))) (q (q (w 0xe5c372806d0fc1 0xe342fa87ff0742 0x9a422187f51752 0x8643d48b1f0e4e) (w 0x9a41a7880508a6 0x14c25a885c80db 0x143c28d8bbd0ab2 0x11dc2668609071a)) (q (w 0x1ffc33088af0bb2 0x1fd40a583c505fa 0x9a4221834f100a 0x1ea458f872705a6) (w 0x201422988e100da 0x311a029c269069e 0x1ffc35384cd0a1e 0xd3c402858f0c12))))))) (q (q (q (q (q (q (w 0x14c2dc806d04d2 0x14e1a788050bb2 0xe1a036c5f70b95 0x2702134c84d1616) (w 0x1a9c1e4434f8c9e 0x16e429885350ffa 0x5c422386668743 0xf344ac840b0812)) (q (w 0x20045f4886f0db2 0x20143fb87bf0ef2 0x26d21e2c7fb0ffa 0xf143f043cd8ef6) (w 0x1dcc29885350a6e 0x1ea440282d50fea 0x14c40188e1078b 0x216456289f28813))) (q (q (w 0xe843b944cd8916 0x1ae2204c0530812 0x121424183fb0886 0x23845f48c6d027e) (w 0x163e1d588051006 0x246c21c8a9708fd 0x1f841d587790b1e 0x14dc3ff87fd0ff6)) (q (w 0x1fe429585310a6a 0xca22c7c7730f82 0x17d62ab893b06e6 0x1022309c44f1419) (w 0x201402982d50b1e 0x243413844098f52 0x199e2ee892a8b1f 0x13362d285dd0999)))) (q (q (q (w 0x65e147819704e1 0xa3e29a88df0ff5 0x22d235cc1050e4d 0x119c4f8485993e2) (w 0x5c2233c483090a 0x1dca316c60f0c5a 0x1ff242ec0530a6a 0x14ac29887ff1572)) (q (w 0x10242ea80530ee6 0x2c4c101858e91db 0x1ea44768801047e 0x163e02987730f1e) (w 0xbea476c8ed0ff5 0x814103890d9112 0x163c4768801047e 0x14c3b9878f0f52))) (q (q (w 0x163e42e88e10ff6 0x1b5c3c7c59109d9 0x246c3f0850f14fa 0x1fe429585370ffe) (w 0x175c3fd85a50f82 0x158c2c2856691c3 0x1ff20b8c6b102e2 0x1dcc2c2c53111c2)) (q (w 0x21742c7840900a6 0x1dcc29a88ec8b1f 0x13642cc46b180a6 0x180c2ff846b08da) (w 0x1ff43f0850f0bae 0x14ac29885370ffe 0x1fec35887c10ff2 0x102402987730a6a))))) (q (q (q (q (w 0x163c1698727059a 0x14d42c2446b8f52 0x14c3b9846b0b0b 0x1a440b840538812) (w 0x1026287855682e3 0x11ae0af83bd0905 0x11fa2c7c3db0be9 0xeac2ac459987f6)) (q (w 0x8640e3898c8beb 0x1ac65f680528d23 0x1c1c09f86b70eed 0xa3e14787728d6f) (w 0x1fd430e86b712b1 0x1ade02987a905aa 0x1c1c5c581510db1 0x317242ec8030fea))) (q (q (w 0xf143fa86b705be 0x1ac44008be910ba 0x200c3d4880505aa 0xf16348821485bf) (w 0x30c3e08be717b1 0x554450469180a6 0x1ade2248727020a 0x16bc1238691051d)) (q (w 0xa64383828300a6 0x5fa147c80305be 0x191c37287750446 0x4ec39386b702b6) (w 0x1efc03d8c6f10de 0x1fd413687490fee 0x14c06187a905aa 0x14c0618ad71266)))) (q (q (q (w 0x8ec10182b682ff 0x16cc437827d0c8e 0x14d429b87fb0fc2 0x1b3c30b817f0ee6) (w 0x2fa406186b705b2 0xa5c383828f1002 0x200c16f82830532 0xb543fa805304da)) (q (w 0xf2a0bfc7a9100a 0x80e029817f0b52 0xa3e14f82a10e95 0x155c2ac851d14e5) (w 0xed61da8b7c85bf 0x8cc3a542df85be 0x2740a24235846a 0x24ca04ec2bb056e))) (q (q (w 0xc47b81a3164a 0x8bc1478a2717b2 0x16a43e087f90456 0x2dca0a2c05302fe) (w 0x14760e8851316ee 0x289c5a18c5517b1 0xa3c61a819b0e96 0x1f043fc81450a3a)) (q (w 0x516029817f0b52 0x2cbc5f5852d0ff5 0x1ff4101817f00a6 0x5fa0a2c773028a) (w 0x1ff2101c0531792 0x1ffc101828f8a4a 0x2dc454d4145828a 0x68c56b827b008a)))))) (q (q (q (q (q (w 0x5fc1d081448407 0x99413085fe828b 0x18242ea8bea82ff 0x1ff4029852d0ff6) (w 0x181c44943a18bda 0x1fec62380530d4a 0x51402983a10b66 0x149c3fd43a18ffe)) (q (w 0x147602985ed0b66 0xa3a05ec0bd1149 0x1dcc1d081450a3a 0xe862d485ec851f) (w 0x166a28ec5350ff5 0x29fc323c74b03ea 0x175c287817f0382 0x15dc2218a168d23))) (q (q (w 0x214c45785bd08ee 0xb3417e865d0cc2 0x2abc1c684cb1532 0x1474348840916be) (w 0x200c3e087f90a1e 0x2952348c2830bae 0x1ffa0e2c5b3038a 0x1fd434886a58a56)) (q (w 0x1ade28e828e8d23 0x1d263e087f911c9 0x8dc3a483bb138d 0x6344d28c390a1e) (w 0x7fc3e087f90312 0x1d260a2850f051e 0x14c2d9869117ad 0x2aec2eb86471576)))) (q (q (q (w 0x2684258876a8c8f 0x2abc3a58a9903e2 0x2aec3238b5f1696 0x143c35b85b30e92) (w 0x175c02987c10ff2 0x1a940a2828f0d22 0x14c43fe4647851e 0x13641dd85588d23)) (q (w 0x1a962d98a4c8777 0x161414786470d21 0x22920a2c145051e 0x228409d8b2d0086) (w 0x1b94061826d178e 0x5440a987270e0e 0x14c0a2813f0296 0x98413d41458fea))) (q (q (w 0x14e41ac425b84b6 0x1ea40a287c10756 0x1ffa13dc8051266 0x9ee3fd827b0a4e) (w 0x14c147c5e31509 0x248c03d898486b3 0x14bc3ff87e10756 0x14c0d181450a4a)) (q (w 0x9ec1ac85858ffa 0xd662f184f884f7 0xb6213dc27b0ee5 0x200432d86c704a2) (w 0xca40b38a7a8c8f 0xa641de83bb0e0e 0x2c5417e82190dca 0x1fe40468647156e))))) (q (q (q (q (w 0x1ffc34882d50f82 0x51428e86b10a56 0x9ec40187a9100a 0x1fea13dc0531792) (w 0x9ec3fe852d0b0a 0x9ec348451d8ee6 0x23740a2427b8a3a 0x66c3b5427b84f6)) (q (w 0xecc4f884808a3b 0x59c45343b38906 0x191e0a687068b0b 0x1fe41d9842d0dca) (w 0xece09f84810f82 0x1c1c3728b6f1129 0x1c9c1948143028e 0x1fe422a844f08a2))) (q (q (w 0xee444a46918f82 0x1b940a386b88d63 0x1f043fc85851142 0x41409b46b7827e) (w 0xf7c393803d1632 0x1adc38384350286 0x9b450a84810766 0x5140298691027e)) (q (w 0x2b7c2a9414584f6 0x21dc49b882884f7 0x20d429787ee8767 0xbf42f585be8d23) (w 0xe643f845eb8d6a 0x1ade23a84770802 0xfb235cc0790429 0xc021f6c3050612)))) (q (q (q (w 0x1dd61448749844a 0x2dda3f0c0731379 0x85a3fbc1fd03ea 0x1004379480380f2) (w 0x1fb235bc6b708ea 0x3da42ec52f0a4a 0x3da437c7351776 0x21bc22488451772)) (q (w 0xe5c37746b78d6e 0x1fa22cec59d0dc6 0x84a437c5370a6a 0x219437e42298452) (w 0x14bc3874865930e 0x66c10a48778e0a 0x133244ac22d0337 0x3460844cd89ae))) (q (q (w 0x6ec3b148a18326 0x229e4108b348ec7 0x238629b852b0fd9 0x17420cfc19f0ed5) (w 0xc3426048ed89ae 0x42c083490f861e 0x1c008812a820f 0x4ae22189a48217)) (q (w 0x6a20e4c1c9106d 0x246e1878009061a 0x24ae0a581530da9 0x162e152858b0b9d) (w 0x24ce14684010b81 0x2f8a49bc84b0251 0x18424b7c4b9051a 0x4040994999850a)))))))))) (q (q (q (w 0x26ee0a587248267 0x22824f9c51914f9 0x10343f841ef83de 0x10343db4a278e0a) (w 0x42e374810a949b 0x199e33381f314fd 0x295638b840d1089 0x1cd2526ca4d0dfd)) (q (w 0x11243f94a738892 0x29cc4224a7f8e4a 0x1dae12d876a94e7 0x167a54dc10d0875) (w 0xe6437843e187c2 0x12c427e459f8fde 0x15bc1e844b18aa6 0x15be2518337161e))) (q (q (w 0x67e0c485b3033d 0x340c9800717f1 0x2aee0ba85029573 0x2b1638884030ffd) (w 0x23ba56fcb970ff9 0x278c5c348ef8202 0x278e09b813b0202 0x16bc4f180d3170d)) (w 0x247848e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(30,990879889489035403),(31,544755279439118145865691332752),(34,96768768655499),(40,1425454),(41,117660227911766),(45,16779256039),(46,673463562802440916150167601159),(51,792729752825897095),(54,76473745677189818688970968),(70,15772426445),(77,103375628089503363965288518),(78,52174511276858908223245567086349860904),(81,66498742218954119836795020),(88,123708816728209),(94,64684283546847403920375894),(95,9039931538342447481026),(100,1107986675685130387),(104,968375087236792467),(116,76171219020334487710736585),(121,9224480055968939286579),(123,12987052816778589241376),(131,7896048723000072126550),(133,810742502202146832),(146,14564114486),(149,1139543212647948381),(150,1053937981860438159),(151,4624946529148337540062929277395089),(153,707149264204210315),(162,14362820694),(178,4464580488581228134432),(183,282280554095039643588122443794),(184,8276139231400080858977336694308914),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(191,1139548160517415093),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,107214464712872),(203,11437526291494759424041),(204,10847144907794660253702),(205,824255500577480846),(207,8929264565456276480169),(212,74357461319984127709397126),(213,4990071994997422689235071879233679),(214,579425458483194356600140841094),(220,297140974714950986839901093940),(226,1040455771153162409),(228,9150639005139001606187),(229,10994736874783114616842),(230,75565021909394468820607149),(236,1126029112076886155),(237,837765199746654346),(238,1053944579064430763),(239,1053937981860438154),(240,1053944578930204810),(241,1053944579064422538),(247,1026919682966642856),(253,544755278406032920444406988938),(257,74357461175861243119272111),(276,788225053955334286),(282,8892294512816187121750),(288,36574286124867380446691360),(289,16712032487),(290,9076626847213997572243),(291,73449401707052269158244490),(292,75566940618497555267240082),(293,1089973376486105234),(295,16980533463),(296,1925213),(297,127007485706375),(299,126034796609696959604080660),(301,1107989424464371878),(305,5132063721132041249219137427275970),(307,72846488431799447536992288),(308,8855446083207043350670),(309,6936804533559882047509),(311,118761685704851),(317,41875732796355504931760539503796027564),(327,15772475575),(329,15089999657227509891106),(333,693282995252667918627511648273),(339,1121523315305160857),(341,136351858475160),(342,113809588076679),(351,9076843046386135253127),(352,9076640353613826449550),(354,9224245838549129363610),(355,833262699832221838),(357,9224214307853374431371),(364,14020088512500852293692),(367,616566985757421325704538464401),(377,138551150198940),(378,9150422813659485626426),(380,1139547611231649980),(392,37783211944482009621430304),(394,14564319433),(403,9187586560124805365912),(412,9076770979996004171911),(415,963883583378350214),(416,9076834030390720249990),(417,8486466158589753491650),(423,15385102504420222361626),(425,128452205653182433972502536),(428,15839617250),(429,9076843046386135392391),(431,70428415436174596618125454),(432,133606300901577),(442,616567590700032066023480500418),(450,5111761502976456159726417728561294),(461,8265069165717538734161),(464,139104932946103),(473,16108044518),(474,8892357580805304238225),(477,1085494517279621265),(481,1080987069898670224),(482,433330701453630233954006335514),(484,2015467),(485,2015475),(486,1126029114627014830),(487,16779018397),(488,127008090284239),(496,1135041812513923252),(502,188022327369750),(503,123705595478158),(507,8265082694661584421016),(508,9076825026490604814486),(516,1139543212648169648),(521,9187505488733838868674),(527,37783396492999085485949016),(535,9187505488733100589209),(536,1013412732240896145),(539,74961665925842512251502775),(540,616566986015765833424005963970),(555,15772475607),(556,1026942224498704541),(558,138554573152482),(560,9335079445721964413122),(563,75264044999732556069077149),(565,132506252443793),(566,9335079443521531822237),(569,137454457479367),(580,1621353595046060072),(582,15705358563),(583,175934544478240),(584,16242262243),(598,114363102445743),(600,72846488553457116522037415),(601,842273196279382070),(603,128106460790951),(604,819754099772031030),(606,1126034063570518231),(614,5050921703014810272329389078659246),(616,2454431560583041301546289728946210),(618,13282160193960348811304),(626,106663836344454),(627,74962293209726508034818248),(628,1117024664621220008),(630,8892357580805304344770),(632,9529679895),(634,1013430876330262673),(635,138004951490731),(640,129758144512170),(643,5111783787106199801156788100366530),(644,93696068076206599713513494),(646,13429734148749316948012),(651,1139539913509036205),(654,609139646203511338684223185065),(655,130307833077937),(656,136905507037415),(657,616566985867709923647262523424),(668,8486466158589753532610),(670,76473450479740094625972418),(674,1085495067505270953),(676,76473782561672965943689425),(682,1112516116586635318),(687,1117015867454570701),(688,13651153631026661310546),(690,2150183021712667094620374800023562),(693,74357424381469331476250818),(695,74962477695182193261469903),(696,94909753736844569819447355),(697,100067437764751),(704,132505581248713),(705,13724936101522781667380),(706,8412728728487013326993),(709,9187586567820849619097),(710,139104530301141),(711,72846193342493847952310448),(716,123709823778905),(717,626473226892803397595906343085),(718,1080977169931051089),(719,8929151952371149709393),(720,76171477315286115515400404),(737,132505044328646),(742,9187586561771723751605),(752,16712032471),(757,1020159311048953521966351319072),(758,16980558059),(762,1085495068646301872),(764,134706416558269),(773,2028448957264014187361744988487686),(774,14942159955973048975366),(775,14315123789751604543522),(776,15089887040847405711394),(777,8892357587952935248066),(778,2810167),(779,3547451),(780,1860050425496748082),(781,3481873),(782,544988887400284185),(783,3219733),(784,3350805),(785,3449113),(786,3416349),(787,3514653),(788,14499591230488700059682),(789,139104396075234),(790,262474119626695491017844785186),(791,3186983),(792,16309379255),(793,76473782579687914745856205),(796,37782916796576829731733536),(798,3350827),(799,1121523315976560841),(800,9113511280876987007001),(801,3383607),(803,963853888912629777),(805,3547447),(806,3383611),(807,3416379),(810,13872496542762679066649),(811,80273610948675),(817,3547457),(818,14942313105852063088706),(819,133606435250349),(820,1035908187906162790),(821,1089951383434608754),(822,1080944184179867760),(823,15052993570294320398402),(824,702641815480746012),(826,3187027),(827,3383639),(829,3514711),(831,1116972981198831736),(835,4464634531777024884761),(836,1053922586415644778),(838,125903880405126),(839,72846193360509895997669536),(840,133056612122738),(841,277330306866150141094611181574),(843,9150634513636217192623),(846,74962477695182193261084838),(847,2271899778577775247328590166507564),(849,16712130787),(850,1085494518957400233),(851,135797739929686),(852,3416435),(856,123708548259985),(857,136355885326525),(859,7140032177226189398194071995605024),(860,932341891634348167),(861,1925340),(862,132505043869838),(864,37782916796570231252451357),(865,1441184320109936669),(867,3416445),(868,720662262310920334),(872,3383667),(875,42041906585667374903288646729167675586),(876,37783396492985339107278880),(892,684627416971264024),(908,596757225045801650684908077250),(909,100616052621459),(924,1112498521582665895),(925,50478224155869445255217178),(926,819735405792378934),(927,837749804301860922),(928,9187573055923462873301),(929,124806851911818),(931,927821796849270862),(932,1441182669835862033),(933,963869287847886934),(935,1008886590141939808),(936,10738581643),(938,10738606219),(940,1135041812513890484),(941,1108012508973162535),(943,623997044324487282064988283088),(945,609136625549358419379538477223),(947,1135006073687965820),(949,74357866981713966171349158),(954,1441182120080048145),(955,100616052613262),(956,16309379303),(957,2048139),(958,128656686366774),(959,1126029664986718347),(961,4612122915973512822813),(962,563003285641232413),(967,626472924550663518751311913154),(969,9224430486133851676826),(995,2072733),(1008,932341341543014539),(1019,1121528813870096557),(1025,932341341542989959),(1043,76171477310752275358351477),(1059,15436726385),(1060,126453434687504),(1061,1026942225639678146),(1062,13893181582),(1063,16108011694),(1064,238056146141216),(1065,3449209),(1066,3088705),(1067,4464634540572849602592),(1068,616566985757479877998930313376),(1069,132505044361391),(1070,16107815019),(1071,36574286124865180886564896),(1072,3088695),(1073,2892091),(1074,136351656902713),(1075,137454793089219),(1076,614092617278932528298211213510),(1077,1058448728514674830),(1078,1080949679992578107),(1079,15436726319),(1080,113810192146567),(1081,135254427492505),(1082,8486322025257252274310),(1083,128656686120984),(1084,16577691795),(1085,123706803404945),(1086,118209782169742),(1087,1396182408629731366),(1088,1040428282691272873),(1089,1139543212648243401),(1090,1441220604195176496),(1091,2629947),(1092,1445688469694595114),(1093,1139543212648366288),(1094,1085497268139466959),(1095,9076843046387410460847),(1096,9187586561773468582041),(1097,1139548160853369058),(1098,824254950418817166),(1099,9076730430555317198986),(1100,1085491219751624864),(1101,16779108567),(1102,118208238665881),(1103,76171219020326789786992841),(1104,1026919682631098536),(1105,113811198836890),(1106,963850593868234838),(1107,1089970077414260850),(1108,9224430485583491883162),(1109,6715272446999947296814),(1110,37783212025555599678210098),(1111,3514721),(1112,2892097),(1113,3579082725449863135264),(1114,1085491219751575712),(1115,837755852756664378),(1116,1134987379708313724),(1117,16617053857904990317674203731435069449),(1118,8412728729037776216258),(1119,76472970819346635487969433),(1120,127008023118031),(1121,139103993176218),(1122,133605160050886),(1123,1008884938055467054),(1124,8412728724089973891266),(1125,64080595611984007657504902),(1126,873792346357121158),(1127,4464634531777025081376),(1128,2629943),(1129,2029358041783033077782),(1130,9076838516946374115503),(1131,16779206887),(1132,139105000005852),(1133,16980590817),(1134,2072801),(1135,1990887),(1136,16107814959),(1137,9076838516396282732694),(1138,1139536064882999490),(1139,9150593984536427307062),(1140,2892119),(1141,9187586568370538348697),(1142,9187586566722344911032),(1143,113810192179339),(1144,113811266068650),(1145,14315123807345938333762),(1146,139105000005820),(1147,129204361674891),(1148,96218006110347),(1149,87971266240659),(1150,102815075868819),(1151,1040432681274695833),(1152,3579082729847909646368),(1153,6752183951195412414550),(1154,96217603424395),(1155,135254360219798),(1156,1085463728604979342),(1157,113811198787734),(1158,2213875032012842467370),(1159,135255501365443),(1160,2072822),(1161,10738647187),(1162,1116977929001156728),(1163,9298172437973059895374),(1164,1139547611231748312),(1165,1108012515013869742),(1166,1139543210836205744),(1167,8486434619644909305990),(1168,16108011715),(1169,114363102257291),(1170,138548934582331),(1171,1035930179346415677),(1172,1089973374874959933),(1173,85771571437601),(1174,1135035759427665981),(1175,135255433961638),(1176,113261912318006),(1177,13872496536165609562167),(1178,74962293209726508034556072),(1179,4624926718783162843926515575586956),(1180,136905708314808),(1181,132505715417264),(1182,16108044462),(1183,1925307),(1184,14020088505352482938909),(1185,128657893621807),(1186,128657894260832),(1187,1135039063399211180),(1188,127007553347719),(1189,113810661818503),(1190,1441182670238515217),(1191,2023578),(1192,2023571),(1193,86321998798998),(1194,118208037339289),(1195,833263249520951440),(1196,4612208486565724749856),(1197,118211392684167),(1198,2048147),(1199,1108012516355784839),(1200,1085463729074946190),(1201,9298244509318241452204),(1202,135797337276502),(1203,37783396497499936803749944),(1204,13872496542212319518776),(1205,10335928343),(1206,2023611),(1207,9150404814659709632569),(1208,1117021357562339383),(1209,136905774481494),(1210,135797740027990),(1211,1035945575932084358),(1212,936862532081139847),(1213,13651153631026661179442),(1214,123155705282656),(1215,4990044759108075033841701747089430),(1216,113811266068615),(1217,1053944579265749130),(1218,8633913992245169733770),(1219,136349642858551),(1220,1445688469694529562),(1221,37782916774041237999452192),(1222,4611951757196500664346),(1223,118211392954503),(1224,16242229475),(1225,3121467),(1226,1126029114626760843),(1227,68917073730263064254103705),(1228,123616354661145993307029538),(1229,2048093),(1230,72846488503903778604712080),(1231,1441218404903419936),(1232,1139543212648317098),(1233,96216797241383),(1234,1139543212648267957),(1235,75565021909394468820607146),(1236,136352528539703),(1237,13651108582383788974135),(1238,8412728729037172129949),(1239,1414215499172503594),(1240,15771902095),(1241,139103523373250),(1242,9224430507024505487498),(1243,1532051),(1244,9335165011363018154126),(1245,927827291655487521),(1246,96218677321870),(1247,788221204657979531),(1248,11585073225236054728730),(1249,1121523315976634537),(1250,16980590797),(1251,1085497268072218825),(1252,1139536063473664154),(1253,74357866968201516813566098),(1254,6862977020473640075402),(1255,1532043),(1256,1085491220020134095),(1257,9113741038131101425834),(1258,10268860558),(1259,131951059410991),(1260,1396207697464320022),(1261,113812742463627),(1262,1990810),(1263,127008023109774),(1264,8412728729038313029826),(1266,13960339631),(1267,13960339595),(1268,1080963428250878096),(1269,8412728726839155589314),(1270,135254360318087),(1271,123709823778973),(1272,9187505493132019597506),(1273,9335174030110903369933),(1274,136351858401432),(1275,2023644),(1276,76171514222288910778302665),(1277,1026944424931295426),(1278,13872496542762007986201),(1279,1094493471136932041),(1280,1990876),(1281,1121523315976364201),(1282,16778616971),(1283,13893157039),(1284,132506252337350),(1285,1135039063265132748),(1286,8892357587952331268290),(1287,87971266175115),(1288,75264709082511512360452249),(1289,9150598488137598763160),(1290,123709823721632),(1291,1139544862318485724),(1292,123705394077835),(1293,12987016787981636993041),(1294,1108019114164265114),(1295,123707608735891),(1296,137454054252698),(1297,72846193360509896198996128),(1298,133056142303399),(1299,9150512885652569923662),(1300,1139548161054572717),(1301,1441220603993653277),(1302,1121528813870252208),(1303,29319698144468883111936022),(1304,1121530463808970936),(1305,8412728726838417309849),(1306,132502963167313),(1307,132505110650929),(1308,113647919311233919278841905),(1309,931027632500442595834974175257),(1310,139103993348301),(1311,127008023109782),(1312,114363102093451),(1313,139104933011682),(1314,114363102445713),(1315,84122707042446),(1316,13960339601),(1317,10738704526),(1318,9150422813660022513722),(1319,896312544523829383),(1320,75264709168105747360973009),(1321,123709823844505),(1322,9298275989428407902297),(1323,9076843046387410395305),(1324,10335928353),(1325,1085497266528559277),(1326,13960339591),(1327,16510771435),(1328,609136625549358436973670891714),(1329,9076838540037728886919),(1330,132506252337287),(1331,1089998115900416135),(1332,1121530463808970968),(1333,1139547611231781084),(1334,16779059405),(1335,135253756133430),(1336,132506923581645),(1337,9298275991627162722397),(1338,15772426453),(1339,96218006134929),(1340,1139547611231781052),(1341,123709354016928),(1342,1121528814205984976),(1343,9298086840441269624910),(1344,7158129430352400441490),(1345,13318999627365622546498),(1346,16779108535),(1347,2271889873848535090615370251567138),(1348,87970997739655),(1349,113811735707783),(1350,9150670557827942441133),(1351,2213875027614258954266),(1352,76473745632148872733720770),(1353,1445724207648178236),(1354,609136625549358438623475253442),(1355,623997044361412295409798979800),(1356,76473782525637019884339388),(1357,14765236363),(1358,132506990542953),(1359,3579082729847909646365),(1360,596758131887771846590951170242),(1361,76473782579687914410311897),(1362,1441205211099496473),(1363,8633913992245169840270),(1364,14429716627),(1365,1532058),(1366,132506990485703),(1367,132506990485680),(1368,9335160520411197120690),(1369,187),(1370,1441220604195176480),(1371,1441220604195110944),(1372,1026919682631073959),(1373,75566534713549145121046662),(1374,1139547610493149365),(1375,9335178535359059812533),(1376,1139547609687875765),(1377,12617998506),(1378,8855401009271242760281),(1379,76473745677192017913512105),(1380,797232803033186448),(1381,139104999415962),(1382,968357492902936600),(1383,16779256051),(1384,616566985867709923647262515232),(1385,9335178535360469106861),(1386,113809990828177),(1387,1040432681274695830),(1388,2072730),(1389,7158124910807975280774),(1390,1035947225669828815),(1391,8634085150470546735193),(1392,1044962122311327951),(1393,13893132463),(1394,8265118727856649896080),(1395,16443597013),(1396,127008023109807),(1397,1121523865061097589),(1398,114363102224523),(1399,15772360917),(1400,127007553347785),(1401,113650833504979999760252960),(1402,13893157003),(1403,1441184319573041169),(1404,118208238690451),(1405,810742502202212376),(1406,1040455773166624934),(1407,136905708200089),(1408,69823878766432928203858114),(1410,69823804979453883109982342),(1411,8966135551548611543186),(1412,1261661),(1414,11437499272096421175334),(1415,1108011416844623974),(1416,72845492303146659691724968),(1418,11806479189566281744401),(1419,1121528814205788361),(1421,963870386017198219),(1422,1925274),(1424,9076671883760161308810),(1425,9187586566722344992934),(1426,8892366589103936233606),(1427,16174932113),(1428,139104597278908),(1429,1040432130981970062),(1430,10268844167),(1432,12987070831177165439005),(1433,9224457533572756398253),(1435,837768498281513018),(1436,96218006077575),(1437,96218006102151),(1438,10738671763),(1439,8412526042313250930856),(1440,102814606057614),(1442,8892204438074592379026),(1443,74357461319992925412966534),(1444,1107986124788465811),(1445,9335137998015349260457),(1446,101716571013289),(1447,9298280541963685331113),(1448,96217603424391),(1449,14765482141),(1450,123705327009934),(1451,837754752641056826),(1452,118209782177926),(1453,72846340947976033335263408),(1454,118761685704854),(1455,1139543212648366256),(1456,96217066496016),(1457,118209245298823),(1458,968374534997680271),(1459,9150233644883486842959),(1460,1126029114627023023),(1461,8670811983991813554311),(1462,9002857885867424759829),(1463,8412728724089973784721),(1464,96768768532615),(1465,129758144544938),(1466,70729023428980979902275750),(1467,1121528814205984944),(1468,72846193360509896266252482),(1469,9335178535360469491900),(1471,123708951093393),(1472,9150548930945954291766),(1473,1117024664621293736),(1474,12282232979),(1475,74356096071763240099594374),(1476,1008923974476701785),(1478,133605831139506),(1479,10067493003),(1480,7896134288640320413774),(1481,9076901567341157327014),(1482,15101173914),(1484,8929233021562488823895),(1485,72846193360499449428967577),(1486,128104850071694),(1487,64986920929199874894807174),(1488,609139646203506830684535799943),(1489,16980558011),(1490,6457112607209724887118),(1491,76473598022154291630325941),(1492,3579082725449796026397),(1493,8412728729038313152706),(1494,626473226449982430397968253084),(1495,13892845707),(1496,10738622487),(1497,16846307555),(1498,91819959500935),(1499,13892968519),(1502,8744810635517526139046),(1503,1121496924677357718),(1504,8486470661088258187398),(1505,16175112368),(1506,135805458464938),(1507,100616052646035),(1508,16712032439),(1509,16980582583),(1510,7158129430351393734795),(1511,96218006134923),(1512,113811198754963),(1513,100616052621465),(1514,100616052646041),(1516,74356096071763242045816970),(1517,7158160955548516860042),(1518,11745362059),(1520,4624869764775942602002249773301894),(1521,1116991675178483832),(1522,1035945575932084363),(1525,5091484046341998148920889245622447),(1526,1990839),(1527,9224457533572756676785),(1528,1080949131982192752),(1529,1058442681200779430),(1530,68917073748281861346967709),(1531,124806650757288),(1533,9298249016208954138736),(1534,13960339651),(1535,127007485976711),(1537,9076694401758298161287),(1538,16779206871),(1539,623997044509004268445566959796),(1540,1040449723772100783),(1541,11437499272096421175318),(1542,1121521114201645228),(1543,1053941280395296874),(1545,927840490828922958),(1546,15705358383),(1547,616568497394396775892963934376),(1548,76472970819351583693226144),(1549,96768767647783),(1550,1008905284121591904),(1551,1035926881885814886),(1552,133605092892873),(1553,16779018379),(1554,10738679943),(1555,1441214007192444960),(1556,777516413555760094553181634604),(1557,1135043461982863577),(1558,9261387045017488916633),(1559,136905708314840),(1560,15705161775),(1561,8302030247994227081244),(1563,132502896590993),(1564,76473450484243694521696432),(1565,114363102011531),(1566,1049465169229701263),(1567,9224245838549129363613),(1568,609125138982963969095692861578),(1569,123315045737123898500644930),(1570,74355800923858063028699251),(1572,10847144907794660253719),(1573,614092617278932527195276755086),(1574,87971467567251),(1575,96218006110353),(1576,96768768655505),(1577,2069053383298060412922936460328966),(1578,1058442681200525451),(1579,113811198836883),(1580,932341891634380939),(1583,932345739992227975),(1584,87971467501707),(1585,623997044324487282614945054891),(1586,75264524628598618993475744),(1587,1013428677307007121),(1588,68917073725751215135105169),(1589,68917073626653331433922705),(1593,1085491219751624857),(1595,16980533479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404526,get4 s2404526 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404526 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278e5c381a71641 0x4ea581c0d31511 0x1dea585cb6501ae 0x1c409e4b138bbe) (w 0x12f62ef84bc9633 0x3132566c0c51599 0xc840744b1f82aa 0x22462d3889081d3)) (q (w 0x3182364c1550d91 0xc6429c4b2f82ae 0x2a861928aa08a73 0x24d259ac3171735) (w 0x6342cd49359786 0x1a7e24b869e8b37 0x31aa5a1c5a5182d 0x63c16f416182c2))) (q (q (w 0x9ee5e1827a85bf 0x2a82447c5b3111d 0xc8459a4aa18632 0x80e2d98202966b) (w 0xb7a2c7cbc30b1d 0x52c3c142df8466 0x15be2d8856e8f07 0x24425b2c1f31141)) (q (w 0x3244f14b7d8b66 0x29ec21a49e38b66 0xbd43d44435890a 0x1204212868e85eb) (w 0x2e2e1f687be94f7 0x1ff63fe84070e1d 0x23625cbc4530905 0x68c34e4b9b88a6)))) (q (q (q (w 0x10043d54bb98b66 0x14cc3f647a98f52 0x1c32415c8471056 0x2da2423c7fb080e) (w 0x24bc1014b698bca 0x14b44164bbb8346 0x14b44184bd7906a 0x14cc3f14bdf9072)) (q (w 0x14cc3f94be79012 0x2fe60398be497d3 0xeca600c45d0765 0x10044024c118c62) (w 0x14b43d748059026 0x14b43974c178f62 0x11542404c358e5a 0xc3418d8436988f))) (q (q (w 0x84c0e382ba8637 0x14760c4851c886f 0x113c22880e90651 0x14bc3f44c5b8bc6) (w 0x2fa65f4883098bb 0x1eba630c4610c05 0x2022635c7b30a4e 0x842636c80d0a4e)) (q (w 0x100460e4b7596ea 0x20323a5c74b17c6 0x1ffe41e87ff0802 0xc6a60ec7a90f6d) (w 0x139409c431b862e 0x31c64bb882a98df 0x31d641e8527105d 0x2d8262ac06118a9))))) (q (q (q (q (w 0x26446004c7982a6 0x31ee0a886fe9803 0x300263ec1570e35 0x7e44a34c019822) (w 0x1cc1098b73070e 0x149c3344c1183ae 0x31e409d4c7f8cda 0x23f2640c13f0186)) (q (w 0x32c4814c8382b6 0x291e0348a469207 0x2b6a642c06b0eed 0x1a40b44c8795c6) (w 0x2f606580bc9913 0x110c22f89271201 0x322e5e986f8924f 0xfec2008b5d0289))) (q (q (w 0x29405e86f896bb 0x2f6200840d16ba 0x323608080c30ded 0x213c037887d18e1) (w 0x145404783c698e3 0x84c1c3884d0092 0x20ac0eb8b7300e6 0x45c63845158766)) (q (w 0x240e48186f898e3 0x20ac647c0cd1215 0x198c4298af29923 0x592579c68b0d0a) (w 0x2bcc23c85470a86 0x213c6488c7e82cb 0x3741574af398e2 0x240c5c38181030a)))) (q (q (q (w 0xc6e1f185b50636 0x2bcc638811b18fd 0x249c11388489207 0xecc41586bb12ee) (w 0x2bcc63f80a516ba 0x240c6008c710a4e 0x34414181649093 0x2944818b5d1092)) (q (w 0x2bcc6388c7f0152 0x212609f88f881a3 0x2124481c1511915 0x4fc427871b027e) (w 0x54437b484981a2 0x2c64081010296 0x2bce2eb8502924f 0x19a40a58bc70e59))) (q (q (w 0x2124493813f0a4e 0x1452068c84f01a2 0x3244336451588de 0x3444278c010a2a) (w 0x10de30b84368a2b 0x34428a811717e1 0x14562ec8aca81a3 0x21f2068c0d118e9)) (q (w 0x5545e9484980de 0x15e1d28056924f 0x2b2e334852d0d11 0x2a3214bc2970e91) (w 0x15e418847498a26 0x2fc65eb8bdf151b 0x9be13788490635 0x3052424c5fb1871)))))) (q (q (q (q (q (w 0x300602884410bc6 0x30e63d785330f4d 0x305c16a8b0917e1 0x2f7c55584410bc6) (w 0x512584c4410bc6 0xfec555840104de 0x2b64600846f1612 0x3174414426f93ba)) (q (w 0x2fc627683829613 0x9bc08b81131595 0x11242008a8c9803 0x19ac45c88a505c2) (w 0x43c08d86710636 0x9bc23785e5132a 0xc4208dcc011322 0x22e416a85791336))) (q (q (w 0x44c2f1873f0cd6 0x2f44c885e3132a 0x300408d85e3132a 0x1faa05ec99104de) (w 0x2c2408dc52d0a66 0xc46428868a84df 0x300218dc04312ed 0x3444c880bd0c56)) (q (w 0x214660a8050817b 0x2f2054c0a90ae9 0x54436940bd97da 0x30c507857582a6) (w 0x1c6c09b8903027e 0x544646471b827e 0x4fc021813b0296 0x266e0a586709207)))) (q (q (q (w 0x2e1438d8903020a 0x30ea05ec0bd027e 0x262457b471b875e 0x26d419d89909207) (w 0x283e00185e30716 0x2c260d080791309 0x2c625f6c5d90c65 0x1ec6434b19822e)) (q (w 0x30ee18683f29803 0x2e1c14080c3055d 0x6140c0817302ee 0x317603889768503) (w 0x31c624e849f0aa1 0xa0418b830d10d1 0x31fe0bc868d0b66 0x67a640c47d07e9))) (q (q (w 0x2344f5419f838a 0x321e07c89c0838b 0x139c186851113d5 0x274420b88c11412) (w 0x20943ed83289917 0x182a20bc419082e 0x46416240338066 0x1b4e0a386d2858b)) (q (w 0x1c12544c0d51511 0x53436a4c8d880e 0x33c1fa46d58286 0x1b4e36986f69923) (w 0x1bbe377814d0e21 0x1a760b981810d39 0x324e4a481791292 0x3256170857912b1))))) (q (q (q (q (w 0x2c0255dc1791575 0x22ea462c8c51876 0x22ee07080e3015a 0x141a54ac4d71529) (w 0x61c39c450798e2 0x2d3a580c98503c2 0x2d0c26b84c30376 0xd0e5fe8342969f)) (q (w 0x135c2ca82a90ba1 0x21d264bca691386 0x179c16241d383a6 0x32660828a20858b) (w 0x326e18780130491 0x2b6056823d04ad 0x26d208ac1151431 0x178c3bd423d95c6))) (q (q (w 0x236e2eb88da84af 0x20ca369c6d50da5 0x155a50cc85d0a52 0x54c3714c9d977a) (w 0x54c3764c9f8fc6 0x328e0a8870e9943 0x32964d681591169 0x1b9a650cca11015)) (q (w 0x15d62ba8709029a 0xdb61b6837309cd 0x3ce15c80f30be1 0x1fae42e8a190fd5) (w 0x202a1a2c3451359 0x14bc405485d9946 0x8c41dd4a198fc6 0x328e2878aae8777)))) (q (q (q (w 0x13a2033c1a500cd 0x69426444e9973a 0xb344d3433d867a 0x12124d3c2fd0432) (w 0x19721dcc3b902be 0x269c1804b9d8c46 0x26ee4dd87e2934f 0x329e398814b1019)) (q (w 0x4f2654c21911a5 0x20da644c1371912 0x20e2655c7f10a5e 0x301a656c7f30a5e) (w 0x2ddc51884d70a36 0x15b6187856c980f 0x2b7620c83ab15b9 0x11fa601c02b1805))) (q (q (w 0x10e42e94caf93f6 0x84461e82129963 0xaa613282a8987b 0x1202659c5d91135) (w 0x22c423c4cb593f6 0xec61d889f2996f 0xa0c10c820300a1 0x80e17f8c2705fa)) (q (w 0x27ce14f8b930b9d 0x1212613c41b07e9 0x36419c4cb98b1e 0x8e404881388673) (w 0x23e04782389977 0x28c265ec1c10a39 0x182a5c9c29f1726 0x296a04fc3d3013e))))))) (q (q (q (q (q (q (w 0x164453443d38a36 0x29f40fc8a2c8c17 0x32de65b894c94b7 0x19aa65fc5231081) (w 0x330e09b8cc181fe 0x54c3788133165a 0x544389814b0e66 0x17c3354133827e)) (q (w 0x2cbc335405f80ca 0x1bc409980bb0182 0x52c0a987130e66 0x2ec335413382a2) (w 0x14ac41d4cc58182 0x332655987b4998f 0x1cca665c06f12c1 0x203c0a38ccd88aa))) (q (q (w 0x1d54667c6f10266 0x244c3354cd1827e 0x2cb46688913998a 0x1702667c13f199e) (w 0x2a7632e8853153a 0x1f5c4108ccf0b09 0x1e72668c133101e 0x2c5e64cd3851a)) (q (w 0x4a40738136979b 0x1bc40a3873306e2 0x1f5c4108a3319a2 0x203c667813f0902) (w 0x203c09f84830266 0x1ccc0828ccf0266 0x333e66886f1028e 0x313c0528b710cd5)))) (q (q (q (w 0x4cc407813f10f6 0x333c389814d0de2 0x163c6524cd18432 0x88441d83bd08d6) (w 0x208410c8cd10f02 0x1bc4099880f0fae 0x1c4c0a18733029a 0x29143f74221999e)) (q (w 0x2dbc1dc83570a6e 0x1f5c4108463135a 0x5343788133101e 0x333c38981430e66) (w 0x118c2358cc688c7 0x5343788133101e 0x4ba231cccf0e26 0x2212097c46905d6))) (q (q (w 0x4bc42182d51312 0x273411681c7114e 0x9c5b8828b042e 0x1ed407c866b0f3a) (w 0x10c462780a517b6 0x118c028806910f6 0x4fc3eb88210442 0x53437881430e66)) (q (w 0x4cc4078ccf0e26 0x1c4c0a18ccc8443 0x118e099880f199e 0x88402781010251) (w 0x118c2418b6f07be 0x50c378873318d2 0x203c6678713029a 0x1f5c410813f0266))))) (q (q (q (q (w 0x4a64608800809f 0x122099c5b30991 0x22a202bc38700ae 0x68c09942218bca) (w 0xb06160813c8267 0x27f2231c3ab14b5 0x328c63048a98af2 0x10e453449898a1e)) (q (w 0x6243ac4c6189ae 0x7041f08cb08eb3 0x82c56443e18312 0x31a61c385030112) (w 0x2f86006800717c1 0x25865f081d112c1 0x7760ee8bf903c1 0x4b60ef812d17c9))) (q (q (w 0x1b20efc4e30a89 0x30bc4728b1709c2 0x2bb4039804880db 0x169454a45459482) (w 0x169426b890e952b 0x7b40f482ba994b 0x18ce232863283db 0x32c60af8b6f0905)) (q (w 0x333623481590901 0x219a60cc8b51831 0x2832667c7cf0bae 0x1182668ca7d0942) (w 0x17de23f85f7138e 0x29825bcc45316f1 0x33562d284d7121e 0x1562163c2c7167d)))) (q (q (q (w 0x2b1c2484b3f89c2 0x138c48c85a51386 0x29a43058cd09233 0x18043038a509387) (w 0x181c2a44ac78c0a 0x175c61845498ba6 0x22bc23b84430c06 0x8ac3b8894d0cc2)) (q (w 0xe3437187e3193e 0xb7c3fb89c316ee 0x182c609851b14b6 0x164c48c84d7121e) (w 0x1694476828314d2 0x146431f88ca85bf 0x2fdc008800d000e 0xb7c2768a5b14fa))) (q (q (w 0x243c48c84a10b26 0x29a430585a509ae 0x340038aca85bf 0x77c2c985d38022) (w 0x15442e885cb0a36 0x174a0efcc711116 0x138c638851b0a1e 0x268456545d383be)) (q (w 0x4400680071142 0x77c2718c7117ee 0x17640368602801b 0x362e9800d07a6) (w 0x984008c8e51651 0x138400685930b9e 0x2142006cc7103be 0x14d4334406d80f6)))))) (q (q (q (q (q (w 0xb7c036838683bf 0x2c5c548406d8a1e 0x342d3853900da 0x365fe8c7105be) (w 0x1b63d586c30e51 0x173a2e9c4a10f1d 0x86445945498a92 0x2f0c22182cd02a6)) (q (w 0x236440388f50dd2 0x1f2c2968cce8c17 0xeac30583a911ca 0x17ee2fd838d075e) (w 0x77a3b8c52d1015 0x1e3e004800f0026 0x182c1d4805111ca 0x21461c683af0756))) (q (q (w 0x2b8c478854d1531 0xeac30588510752 0x21462fd838d075e 0x22ce28788671531) (w 0x232e1d48ae311c9 0x2b4c52885a70259 0x1443c785d31532 0x17ec42888b31196)) (q (w 0xebc1d5860b0752 0x1e3c3b7412d871a 0x17ee56385d315c6 0x17f428d854d058d) (w 0x152413086090b8a 0xb1e571807b0ba6 0x143c43385d3142d 0x17ec1638051182a)))) (q (q (q (w 0xebc1d5860b025a 0x272a096c5d9071a 0x32163c00501a6 0x2392006c2df025a) (w 0x4b62e585fd09c2 0x4b20e6c22b0399 0x1ef435189910b0e 0x9bc28785d90fce)) (q (w 0x9bc449800d05be 0x3616f800d0bb2 0x4b653083550981 0x30fa114c1d10451) (w 0x11aa16fc13f0f82 0x5443fa83bd1972 0x22922a4c13f0f82 0x17165968b2f1906))) (q (q (w 0x287c59681151149 0x4560a2814b0fea 0x1c1c08a85c50e4d 0x227a2a4c1450a92) (w 0x4bc16f84350bca 0x58424284670162 0x4fc3fc87c1077a 0x5142a4823505c6)) (q (w 0x5442e287068163 0x514058812f8fea 0x50c08a87068163 0x2c60588727022b) (w 0x10c456a88e10ee5 0x45439381450162 0x45439381450206 0x51408a8727025e))))) (q (q (q (q (w 0x1b940a987f48163 0x40c0a241158162 0x40e09f80c1026e 0x1b9408181470e4d) (w 0x2c437286470162 0x14e55980528207 0x4be59a89ad14f5 0x311c61980e70079)) (q (w 0x41c47e8137114a 0x5340a387070e4e 0x1b9408a8103028a 0x24da01ec13f0162) (w 0x136c2ac4085810a 0x39e13085cc8163 0x1742081c025067d 0x2b0a083c5cb0552))) (q (q (w 0x57445f411583de 0x8d6578832882c3 0x9862c286b108c1 0x1202154c1d5134d) (w 0x69440142df88d2 0x15641c084c485c7 0x6dc543433f842a 0x13141aa8102836f)) (q (w 0x136c0ce80b1042a 0xd562b983868207 0x4ba1c0c4b50c11 0x132c42b412f82c6) (w 0x10c62ab85510432 0xe22230cae7142d 0x112454644678ae6 0x1e843cf879111ce)))) (q (q (q (w 0x2dca2a4c71d0f3a 0xaec282848b038e 0x177416d894101e6 0xff41ff866e81e7) (w 0xffe297879887fb 0x15ce32c86b51475 0x86436d81531201 0xb3442487910776)) (q (w 0x17fc221845311ca 0x1da43cc850f142e 0x14dc297879b0f2e 0x1e2c3ca85290a66) (w 0x12cc4a745c58bb2 0x1ec156890a8967 0xab603d82ac8b97 0x1e544c689b30f41))) (q (q (w 0x8643c3884d0f16 0x200c10a886b038e 0x4ec09f85cb01f2 0x1ec4a5807b055a) (w 0xc4a58984855b 0x172c08c82ad00f6 0x21d425f8216855b 0x281458045cb80f6)) (q (w 0x12cc03d86070b96 0x12ce03d838b055a 0xab403d85cb0715 0x173616989028b97) (w 0x172c0eb81130e79 0x181c22082ad0966 0x1cf408b894e855b 0xb4c54744b392a2)))))))) (q (q (q (q (q (q (q (w 0x46407c871d0f0e 0x30437e894f0286 0x85c0e38b710432 0x172e38e84b3004e) (w 0x1e6c28789a51759 0x181c22989b90a52 0xf161e282168ba7 0x6942fdc5330f2d)) (q (w 0xffc2e987a1078a 0x12cc156878d0f0e 0x4ec09f894f01f2 0xf164a781190b96) (w 0x1d403789510e79 0x181c51043c5878a 0xf1408283c507ff 0x1e342aa85fa878b))) (q (q (w 0x1522259c3c5055a 0x10f409385f90b8a 0x181c08c8793059a 0x14bc3cc813f078a) (w 0xb62093c2ad0f1a 0x2ea22aac79f05aa 0x1c7465185cb8432 0x15543d085151392)) (q (w 0x1e2c3ca843d0886 0x11e434186c70c0e 0x1e6c2978799087b 0x169409387870a52) (w 0xe6409f85330f2e 0xab43c683c50f22 0x15562ae83e30966 0x69410a821915ed)))) (q (q (q (w 0x414089871d0e7a 0x1e1c2aa81170262 0x14cc3cb85a5024e 0xe6423c868b0cc6) (w 0xf143c882ad0f1a 0x12cc09f83e30aba 0x233c2bb85c4824f 0x1c742ae82d30a92)) (q (w 0x17ea2a4c8650f3e 0x25b43c385490b4a 0x49c36d815b02ae 0xab43c6813f0966) (w 0x1e6a093c3e3078a 0x1cf45b882310a52 0x313c3aa813b014a 0x12ce156878d00d2))) (q (q (w 0x1e5c2d283e30a91 0xab43c683c50a66 0x1cf463788f68a93 0x1e2c59e8b3b1156) (w 0x41421e455583fe 0x1e6c2d285550a92 0x14bc29487970f32 0x12cc36d83990a66)) (q (w 0x1e44156878d024e 0x22ac525443d878a 0x1bf438e8b3d1676 0x1e440ff814f0292) (w 0x1d4439e4149878a 0x1bf459e8b3b1156 0x1b6c0a4843d0c82 0xf143c881ff0966))))) (q (q (q (q (w 0x25b43c34127824e 0x16c42fd4127824e 0xab43c6812700a6 0x1e5c1568930824f) (w 0x49e093879d0b56 0x21c00e80ef006d 0xd942638389037a 0x137419984850ba2)) (q (w 0x238a00ec5a50852 0x1d410b40378b66 0x85c0308238810f 0xa343db4061808a) (w 0x161435889e081df 0x1bc4ef414998ce 0xab62d288ec829f 0xd960c3851b1269))) (q (q (w 0x302a1e2c22f1101 0x3221ec3eb0c2a 0x234455a44b38a7a 0x11c1af44c79816) (w 0x2fe21afc07b1482 0xa7c44b835f10fa 0xe1a1afc18900f6 0x12dc1c545498a9e)) (q (w 0x1ec4f2854f042a 0xf1a1afc4d706be 0x10bc156435d86ba 0xa2c14687131082) (w 0x15563eb88210506 0x11822e2c1d70a05 0x11861d484ed11ca 0x20ea2e9c5251069)))) (q (q (q (w 0x26445eb85271342 0xd407a45f9905a 0x10240e1888a806b 0x182e0ac8a148bfb) (w 0x11da30ac6a309f5 0xb8c3354641915e 0x109421582628c8f 0x1096425858e84c7)) (q (w 0x2b2c296850f199d 0x2032215c6691242 0xe6c406458f958a 0x14ac406439b8b3a) (w 0x24e415183268b3b 0x2ff43de46e58b52 0x63c1ba8a5a8e0f 0x1d4665287d286eb))) (q (q (w 0xf7449d8a0d0865 0x2f0c51882ad145a 0x10ce2d98bba87bb 0x100c3b4c0b507d5) (w 0x1dce0ea8ac28edf 0x2f6c5fc81d71655 0x1e3e03d8ae301ae 0xc6a3e0c3ab13c9)) (q (w 0xc341c5431b8006 0x200e1d583868feb 0x31c2428c3ab172d 0x8c1c548578756) (w 0x47608e866a8047 0x4f2433c40108e9 0x169c475413d80ee 0x224e27185589103)))))) (q (q (q (q (q (w 0x1a2244fc49f16c9 0x229659e8b2d0eaa 0x105a455c3231541 0x16c419e44178822) (w 0xce62da8338867b 0x723c9c5e50f25 0x175c5bd401d874e 0x7662f281d8874f)) (q (w 0x2fb245fc5b311a9 0x3fc63e48cb88b6 0x238e0028bc091ab 0x27ba475c00f1799) (w 0x73c665446988d2 0x10ae004842a91db 0x27121bacca506e9 0x329463048f58bb2))) (q (q (w 0x24862d489f29207 0x52249ac5a91725 0x2f0c212414982ce 0x109663884e682cf) (w 0x316a273cc3b0ad5 0xeac645456b88a6 0x2b616b80ac926f 0x301a16bc31d06d9)) (q (w 0x243c096436d8b4a 0x64e0c98be0825b 0x6da0b6c16d0ac9 0x10b413141b7892a) (w 0x125665284cc84c7 0x2312266c5a5169d 0xc2404f45658b62 0x40e1178102813f)))) (q (q (q (w 0x17da462c5a5192d 0x179415445f78942 0xf860e183e08553 0x29220a0c1411175) (w 0x12c45b943ad875a 0x8ac0e882110a26 0x10ae007842a9177 0x2b205ec5b90179)) (q (w 0xc9416b40ad850e 0xb5e0c6836c850f 0x22ca1b6cca51529 0x175c4c448b38bae) (w 0x25462f18c689297 0x254a4b6c0c116a1 0x10041204953820a 0xb9c1728bf69313))) (q (q (w 0x269e148824085cb 0x1eaa4dcc5310f9d 0x19543d049c398f6 0x271640988450e2e) (w 0x20f2077c0ef0f0d 0x29aa4e4c79b051a 0x2ad20fec2f903fa 0xb843dc42f9851a)) (q (w 0x20ba4f0c9250e3e 0x262a4f9c7f10a66 0x227c281498b85aa 0xeac5764a0589f2) (w 0x29065db8a2e942f 0x10e400e80bf08fd 0x135c1d588ab1206 0x242c07688a2803b))))) (q (q (q (q (w 0xf6c4258718817f 0xf6e22f82ee81db 0x24ac39481470dcd 0x1b9e0aa8bd48873) (w 0x224a38cc1051639 0x75c0304893845e 0x11e41c98c4280c3 0x7940b6439388ea)) (q (w 0x79615c82b70076 0x11b419485190c05 0x135c0768a969493 0x2986299870494a3) (w 0x29ae3d985250f61 0x267e3cc899f106d 0x1c92543c28d0861 0x101c2b94a9585a6))) (q (q (w 0x2a5e2978c0e8ae7 0x1bca54cc22f1695 0x27e2550c81102a6 0x14241f449f98aba) (w 0x28b2284c6770c86 0x2cfa561cb7706de 0x2a2562c32909da 0x1c22054c48b0bba)) (q (w 0x1ca237bc6f70296 0xc5419447098286 0x150c2e04ac795de 0x26b44f7454388f2) (w 0x2cec05d88cc93df 0x23365238c4f186e 0x17f620485fd046d 0x27ea565c1131639)))) (q (q (q (w 0x6ec5a146b18d62 0x10e2569cb2316ee 0x254256ac13f1496 0x156456786a307c2) (w 0x141c27085e30792 0x232424289fb08a6 0xf8622889f1089e 0x4d2283c1051849)) (q (w 0x2a2a032c0650182 0x34c09e4135827e 0x254607c8b1c8d47 0xf9a351c1190d45) (w 0x3dc4044acf8802 0x1a3fdc7fb105e 0xc35189cd0dca 0x2462080790342))) (q (q (w 0x85400185a9000a 0xe2a372c0790342 0x16a4372829f1806 0xc59046e580f2) (w 0x2b9e2d482a30012 0x8e573802b0045 0x1ebc2d484d706b5 0xd6e29585350f66)) (q (w 0xcee19d80770715 0x2972573c0051741 0xeca57bca8b08fa 0x2c062d483c90676) (w 0x30bc58083e113a1 0xf862d4800915ee 0xc42010c02112f1 0x2f0c09a84790506))))))) (q (q (q (q (q (q (w 0xfec20988071272 0xf842d480090672 0xc4652e83a5071a 0x1c3219cc5351011) (w 0xce40a284030a6a 0x12cc58a88309273 0xd6c29a8c150dd6 0x1a2c33183af074a)) (q (w 0xc9c49c833908f2 0x14409a80090b52 0x1a8c01183790dca 0xe3419d83e10622) (w 0x256c372402394ba 0x8c42783e100f2 0x16bc12540238676 0x2c22125c27f04f2))) (q (q (w 0x2e24343427f8006 0xc03981d28623 0xc9e32682b683a7 0x27a219cc7550ce1) (w 0xf4439241898312 0x198c2f5433b8e5a 0xcea1adc67d0cee 0x25ea19dc5270a52)) (q (w 0x131c32c83e50da2 0x31e0638ae687c3 0x110c29286bb0e5d 0x100419d87268bd7) (w 0x107c394873507f6 0xcee39a87290bd6 0x29b453a88c90469 0x1c94391872b0bc6)))) (q (q (q (w 0x1cbc293872d0a52 0x120211ac33b0a4a 0x18e219dc483132e 0x277a20fc5410a8e) (w 0x3fc33f454180d6 0x2fdc59145478202 0x153c23345eb9572 0x119e19b8ae115fa)) (q (w 0x2c1a31cc1c70579 0x4ea343c5df12ba 0x1a40ab8b2f173e 0xa41608a668d47) (w 0x68c0998b47004a 0x5645e340258b66 0x1b960ae8bd28583 0x20da02ec02f00b9))) (q (q (w 0x149441e47278a4a 0xbfc46882769273 0x242c0ca813f0166 0x234665582171146) (w 0x20ba4adc07b1955 0x2344296879f1656 0x234610c883712b6 0x71c46888f11955)) (q (w 0xacc15a80f90392 0x2e740a042b38f6e 0x219420380b51456 0x90c54288410f3a) (w 0x1f543ae882d12ca 0x5062f180dd103e 0x50429987c10fdd 0x112c22685e30c12))))) (q (q (q (q (w 0x6620a0c7331086 0x18d413a83eb0036 0x196431486430cee 0x233c05a8a2b0afe) (w 0x21043ce8865080e 0x182402d8a8512ca 0x1c4c027881f0eba 0x7fc299882d05c2)) (q (w 0x178c41a401b9086 0x694043401b8036 0x1d4037866a810f 0xad6121882c8333) (w 0x17c596811d0271 0x14c441a405f91fa 0x2cd44fd8a7a823b 0x114442c89fa889b))) (q (q (w 0x178c1e6462998ca 0x2cf45d7866a879b 0x1004420463590e2 0x2346295878090b3) (w 0xd2447ec09b1001 0x6dc46086750626 0x87412a882d0c1e 0x14d42df85c10436)) (q (w 0x19dc4298301154a 0x1a2c34086850cc6 0x5443c0881f0eba 0x6de468840d0532) (w 0x11d422186bb0239 0x5443c083af036e 0x6de468883b081a 0x6dc10dc5370fdd)))) (q (q (q (w 0x20d20dbc7130f02 0x1e042988535056a 0x2720dbc1b71082 0x2e64094409d85ee) (w 0x1d6411b412988de 0x296c51882ad1116 0xa644208a2d09ae 0x20b429888350506)) (q (w 0xab210ec7810a6a 0x255c11b8a310eb2 0x28b426b8a5b1116 0xf5c541848884ab) (w 0x95442085bf0b82 0x198442988af08ea 0x4a410e894d0cba 0x1f541c6839d073e))) (q (q (w 0x1bc43898151103e 0x20d4468883b036e 0x1e0429a882d0a62 0xa642068cb6856b) (w 0x294435d431382a2 0x9541d483a50966 0x20b415a83131082 0x20842988535106a)) (q (w 0x1bc438987810fae 0x1fbc468883b036e 0xd2629b8780856b 0x1abc05787830b05) (w 0x16fc33786650c42 0x39442083d9012e 0x4a412a847501c6 0x1f541c6839d073e)))))) (q (q (q (q (q (w 0x214c018817d103e 0x1984457865d0c46 0x14d4416894d023a 0xa540a886f10fde) (w 0x234441d8349056a 0x25e3c08713036e 0x47404b825108ed 0xa544a68661115e)) (q (w 0x6dc3788349056a 0x25e389878102a2 0x1e0412a85351059 0x4a62c089fa81cb) (w 0xfec23f84071002 0xeac38987d71042 0x12220bec097101e 0xb8434d8733068a))) (q (q (w 0x1d7422185f30526 0x1e043eb8821103e 0x1e741958768836f 0xe0a12ac6a5098a) (w 0x200412a84f308e6 0x14d441681b7126e 0x1b1c32c86771042 0x143c42185050cb6)) (q (w 0x6ec0d783ab04ce 0x214c2e084cb0bea 0x1c4c0a6894d0cba 0x203c420817d0f02) (w 0x144c2fa8237012e 0x5f42e082670996 0x197442980e51082 0x1bc40a68781129a)))) (q (q (q (w 0x25c40783ab0e26 0x203c38983ab043a 0x86c3c08cc7012e 0xeb43f740e58f02) (w 0x25c40780e50692 0x39665c8482812f 0x25e3c080970239 0x70c2578ac909f9)) (q (w 0x59c1c180ed0a22 0xeac2428b351466 0x14d4416815d0292 0x14dc3f78531106a) (w 0x25c3c0852b1076 0x8da076c8210fae 0x155c1bb84db03ee 0x274451985111156))) (q (q (w 0x1fbc1d5814901da 0x14dc41a883b105a 0x2084298852b0a6a 0x3b604b87810fae) (w 0x10242fe81f50c05 0xf4c2cd417d8a1e 0x216440041b78bfa 0x22bc659824308f2)) (q (w 0x14d43308835105a 0x203c3c082ff0a62 0x330a0ddc0ed009e 0x1d5448941c3998a) (w 0x87604b815b165a 0x1e0404b86350435 0x331409e866a8437 0x24a40ec89b70232))))) (q (q (q (q (w 0x20d43f78097059a 0x55429885370376 0x874378821f0436 0xe3404b87811086) (w 0x17940aa8c3e827b 0xb5417087b50e66 0x6ee04b87d7059a 0x112439981550c69)) (q (w 0xbfc33088af08ee 0xebc378821f0376 0x14dc41a883b0fde 0x25c3c085310a56) (w 0xe34076804f101e 0x554162413d827a 0xb5417087b50e66 0x6ee04b87d7059a))) (q (q (w 0x86e3c087190239 0x18d412ac9b1070d 0x22bc08e84770b3e 0x1bc410f82ff0cc2) (w 0x25c0278781043a 0x1ccc22481bb027a 0x25e076880f0436 0x222c47284e1036d)) (q (w 0x210c66385d902fa 0x25c41087d7027a 0x1e0408e821d0f02 0x2d043648928812f) (w 0x1ec4f389490cd6 0x14a429387ef105a 0x76433540ed812e 0x98c6668929143e)))) (q (q (q (w 0x47616687d71042 0x7545a086470bf1 0xf0c494807b03b2 0xb3404b815d02aa) (w 0x2bd209ec83b01da 0x19ac2e288f7144a 0x2cec08e83c318ae 0x20ec04b80ed027a)) (q (w 0x17c597892881db 0x3b4523815b198a 0x764494405f812e 0x1fba076c2cd165e) (w 0x19ac0148529140e 0x313c09d80a501da 0x3b641d809700d2 0x8e40d7852718a5))) (q (q (w 0x9c3ce89cd11a6 0x5c03a8b7101a6 0x25c0ff881f0eba 0x2cc378883b044e) (w 0x315c29487ee802f 0x20ec04b80170cd6 0x4dc07f8198802f 0xb4416780170276)) (q (w 0x13c04b87b51252 0x6645b5866a802f 0x5c04b87930222 0x17c38980ed059a) (w 0x264425d85ec802f 0x5c47b88f9132a 0xe2c3f74017812e 0x8e428b8529144a))))))))) (q (q (q (q (q (q (q (q (w 0x5c41d892902ae 0x25c4de82170426 0x3b616680970ee6 0x210414c840d02c9) (w 0x203c293882d0486 0x476027892902b2 0x7543c9813101d9 0x20ec1668097023a)) (q (w 0x5e00b805f0e26 0x17e20083d11001 0x70a076c5d7002d 0x25c0aa8b3b179e) (w 0x4460888220823b 0xcfa09ec90902d1 0x5f626d819d045e 0x20ea0ddc20912c5))) (q (q (w 0x153c41d41c38462 0x2f5c2928021098a 0xa441a84910d22 0x76604b8b71004e) (w 0x9d210dc07b012d 0x8ac453421d8522 0x1a44292883b02fa 0x5f604b8491106a)) (q (w 0x87e59984bb0c11 0x1a82110c44908ed 0x13bc0e5850d0c7a 0x17cc0f38039009a) (w 0x200c40740398246 0x1ec39988430892 0x1b1c01c41cb812e 0x86417f865b0c4a)))) (q (q (q (w 0xe60ff81c70426 0x11dc40783ab0aad 0x48c2f9807d0a0a 0x86431388af0d8a) (w 0xaec2e686530c9a 0x20ec04b82db0072 0x25c03d86bc8073 0xa34200878280fb)) (q (w 0x2b4406288411002 0x1ccc09f880f02d2 0x17d426b86968247 0x1c4c65481e78756) (w 0x68c3ce812302ba 0x242c0598b1d17ae 0x1f4378803901f2 0x1ccc09f81950396))) (q (q (w 0x25c03d88430f6a 0x11245d440399076 0x285c576880f071a 0x173407c8b1d130a) (w 0x85c10c86f1038e 0x1ed401c82151212 0x25c03d87331086 0x86417f40399076)) (q (w 0x4fc32d82fe80fb 0x85c17184e48247 0x193c15d81c7163a 0x20d44a887d70246) (w 0x1494416809700f6 0x1ccc16d82190a4e 0x254441a42939086 0x89c4c682958a4a))))) (q (q (q (q (w 0xad609f815f0de2 0xaec20f864f0245 0x203c2248295027e 0xa4c10981c7056a) (w 0xb6c04b807b0072 0xe642187b50e66 0x28c4534823115c9 0x141430e884116ee)) (q (w 0x25c2f885f30aee 0xa4e399880f0892 0x10341188a2d1081 0x11dc598838d0b3e) (w 0x20b414986cd115e 0x4fc04b883b0a66 0x1ccc40784490fde 0xa3404e42938e26))) (q (q (w 0x2743308a2a813b 0x71c56888410c9a 0x1a044578213105a 0x86411182250a66) (w 0x1bc42cf8ba908ee 0x14a441d829302b6 0x25c40f880f0892 0x1fbc39982db027e)) (q (w 0x134c2078352813b 0x20c1be804d0d3e 0x6c11280310102 0x186c29480970faa) (w 0x1c4c14c8a2b0cbe 0xcc04140319086 0x142c02e80fd01f6 0xc411181ed0096)))) (q (q (q (w 0x1934363861b0be6 0x196432d865f0afa 0x1d7414c8a2b12b2 0x1ed416d881f0faa) (w 0x240a018c7131086 0x20b441d85f10aee 0x48c29985290d8e 0x89400d40339042)) (q (w 0x210200dc0970446 0x6c09f80310066 0x13ac0ae815f0de2 0x210c3da82db0d22) (w 0xc639980390fde 0xdf4019c4070ed1 0x210403f88010f3a 0x90c025889b150a))) (q (q (w 0x25c01881410bc6 0x19dc299882d0e26 0xbfc32f861b0cb2 0x1bc400d85291076) (w 0x1a44275815d02be 0x1ed439982db027e 0xc601c87ef1086 0xfec33a889b11f9)) (q (w 0x112c23f88f30bc6 0x210c40f87d50886 0xfec657404b8e66 0x271c420829904ce) (w 0x12c4c5850514fa 0xe341ca839106f6 0x20b441d86770062 0xbfc29985290cb2)))))) (q (q (q (q (q (w 0x57c38986f10036 0x4fc3eb882102ba 0xe434884eb0fde 0x1ccc42187b505b6) (w 0xa340b781e48037 0x7fc40f857f052e 0xbf465f8223012e 0x185c36385f11752)) (q (w 0x1a2c341882d0cc6 0x167c04a84770a66 0x1a40cc883b0de2 0x203c04e84490a52) (w 0x1fbc34884eb0036 0x25c39982db0072 0x6e421813f0f6a 0x1bc2018c1011981))) (q (q (w 0x12e04b822716fe 0x86c02588031075 0xa3456188408097 0x136219879d0aaa) (w 0x14a4299883b105a 0xbf4141804b0fde 0x86415d864d0cb2 0x12e04b898d05aa)) (q (w 0x20b417e82830099 0x14a429986591076 0xb5410c82bb0c9a 0x1763f78097131a) (w 0x107c29282511069 0x334c420407f9076 0x2f5c5bb81a30107 0x25604b81d103e6)))) (q (q (q (w 0x15143ce83a50aa9 0x2f5c0f081a30082 0xac0184041812e 0xc60208b1d0716) (w 0xe1c399838d0441 0x84c03f80950062 0x196410d82fd042a 0xaec329864d115e)) (q (w 0x1744c682d50432 0xac404b804b101e 0x32741c08bd68063 0x176404b84090ab2) (w 0x2ddc21980828083 0x1a44299850f105a 0x17614180970fde 0xe34453812b08ed))) (q (q (w 0x1fe5af8409037e 0x25403f804d17ad 0x17410d82150426 0x22bc04b82fd0506) (w 0x1fe10d8802809b 0x13440782fd00ba 0x194c326865900fa 0x13601888430576)) (q (w 0x252c34881e717ad 0x17604b87d71042 0x22cc420805f17ad 0x20841bc83a9001a) (w 0x328c459408387f6 0x11e40418691012b 0x1744078041071a 0x200202ec821115e))))) (q (q (q (q (w 0x277c3898083816a 0x1e742aa8275023a 0xe9410a81950346 0x2543488bd70436) (w 0x10604b88210082 0xfec006805f1081 0x14bc1d5880f08f2 0x25441a869117ae)) (q (w 0x10202fc821071a 0xb34494805d0c92 0x11b42cb86048083 0x203a02ec3a909da) (w 0xc041db86610c82 0x110c45f879d0aaa 0x20b40bf825f063a 0x175c1d388b3134a))) (q (q (w 0x1743f786910a66 0x1f5c410838d0a9a 0x8bc11588a70432 0x165c524405d812e) (w 0x175c1d3882d138e 0x1fbc34885330a1e 0x1e7204ec7d71042 0x97c45f8841150e)) (q (w 0x2f5c2bb82650b26 0x3ee04b89a50c0a 0x2ab42fc820b0711 0x208407d846d138e) (w 0x8ac453809d0fae 0x1c4a07dc097045e 0x474407832b0ede 0x196433b8469095a)))) (q (q (q (w 0x1e7440085550602 0x12445eb888f15c2 0x3ec2a5850f0a32 0x229c494805d013a) (w 0x10410c822b045e 0xac404b804d059a 0x2a3a020c0311086 0x104018884301da)) (q (w 0x864020883b0ba6 0x20ec293882c809b 0xa94156409d8082 0xfec5cc84011082) (w 0x12c3da40fd88de 0x12e04b81c703aa 0x17b2091c259006d 0x1c4c5cc840d12ea))) (q (q (w 0x25cc1e4412b88de 0x5be26b8c628283 0x5fe0d081a30179 0x6fe10a84b70711) (w 0x25c2cf83970385 0x15344a341c386f2 0x289457984fd03f2 0x85c0f3ca0713ca)) (q (w 0x210a0f6c09700f6 0x2ea42218449134a 0x20ec117822b114e 0x7b43f781c30a52) (w 0x19aa0f9c219012e 0x17644888c2310f2 0x3f454f84430396 0x2cac23388011252))))))) (q (q (q (q (q (q (w 0x1ec0be82e31076 0x20d43488bd70a4a 0x25c08f81f30922 0x234a0e5c2b10432) (w 0x6543ce84670106 0x1ec41d82171656 0x20d43488bd70a4a 0x86402780970922)) (q (w 0x47438981ed0107 0x1340e381cb0e66 0x17407d41ed809e 0x229c027850f05d6) (w 0x17604b822f0456 0x2e6420681411081 0x2adc33088af08f2 0x14a441d805d1086))) (q (q (w 0x20c0f687ef0386 0x72c399811d0e26 0x11bc027804d038e 0xe34520404d8432) (w 0x53c40080fd070e 0x5f403d804f0cd6 0x20d4292883b17ae 0x1a4448581d90166)) (q (w 0x2acc3da804d01f2 0x20c389405d812e 0x17400580bb1306 0x3e404b86911216) (w 0x17655987b5009a 0x2acc3da89510099 0x214c2a1404d80ba 0x194c3288291115e)))) (q (q (q (w 0x90c3ce82bb1082 0x20ec2eb812b002e 0x27402088430346 0x7543da89510062) (w 0x23c40e38713009e 0x13404b807b042a 0xc60df8558802f 0x2ad4166884300be)) (q (w 0x190c457865905fa 0x25ac14582750c92 0x2acc3da804101f2 0x14940d1883b0f3a) (w 0x65400b883517ae 0x23c403d81c7042a 0x1c4c026804f012e 0x17b425a8b5e802f))) (q (q (w 0x5c58e869080bb 0x71c0898a8080bf 0x17c07c80838082 0x13402780970fae) (w 0x5c3f785291076 0x71c02040179992 0x1a4429288f11076 0x1340278097106a)) (q (w 0x2a3a02fcab30f6a 0xe441d80ed044e 0x1ec0e3813b0082 0x1ed408e804f11e2) (w 0x331452386f11566 0x5c04b804d11d6 0x20ea02fc0f900be 0x17c3f785290106))))) (q (q (q (q (w 0x13c04b87d701f2 0x17e55987b5009a 0x17405d801b026d 0x25c10982110332) (w 0x143c4ce405d823a 0x291c09b801b1186 0x20b402e81d7198a 0x1fbc29485331076)) (q (w 0x474026846f012e 0x17602f8ab3002e 0x23c448581d71989 0x5c026809700ba) (w 0x2b6401c404d80be 0x17c02686911146 0x25c00b811d1566 0xe619985c2802f))) (q (q (w 0x119c2a584fd0d21 0x132409984c10412 0x25c40084a312ca 0x136400889b1766) (w 0x13419b85e30d21 0xe0a026c8011136 0x25941e4405d8746 0x20ec2e9805f8946)) (q (w 0x1a42026c04d0107 0x11f42ab85111182 0x1343eb882113d6 0x1364008017101e) (w 0x1344e8805f0d21 0x203c3eb88211446 0x226c2b58801002e 0x5c40787d71042)))) (q (q (q (w 0x85a026c0831002 0x2c7451280f90096 0x203c02780970716 0x210c22e821b002e) (w 0x236c41d85290fde 0x84202fc017101e 0x140a041c22b043e 0x25c30482110976)) (q (w 0x8344b58274813b 0x2692076c097032a 0x56400d80fb88a6 0x1a4a07ec017101e) (w 0x38c2e0802f06a2 0x9d438984070536 0xbe09b80b3198a 0x1bc407688f701fa))) (q (q (w 0x128c0ff809d0462 0x190c559853b009a 0x197431188530cb2 0x16c420828d05fa) (w 0x229c166804f0f3a 0x25c02f83c50106 0x18cc29e8c188107 0x66407f82f3013b)) (q (w 0x25c3eb88210262 0x1392076c017101e 0x3b410b811d834a 0x16c55987d70106) (w 0xbba041c05f012e 0xfbc09c80ed81fa 0x25c0e88017101e 0x13c0e3804101f2)))))) (q (q (q (q (q (w 0x2acc02f80830f6a 0x203c0ac80ec81fb 0x1a4378802f002e 0x75c02080f901fa) (w 0x188c04181c703a2 0x196432e864310a6 0x16c420828d05fa 0x128c027809703fe)) (q (w 0x1ed402f853b009a 0x178c3ce82cd1566 0x4bc3fb89f4805f 0x1dac12d82f305e2) (w 0xbc2d981a316fa 0x17c04b87d71042 0xbe5598017101e 0x190c13a8bb10331))) (q (q (w 0x14442aa82fd0cb2 0x6540d1879d0962 0xb6c02782110426 0x6c39987b51086) (w 0x17c5598821012a 0x22d2020c097005e 0x178c21f89fb02ce 0x6c020804b01f2)) (q (w 0x1f5c41080951086 0x5c407805f009e 0x17da020c02f1566 0x18cc29e83a708f6) (w 0x6c2eb8243134a 0x229c55987d71042 0xbc45d8041045e 0x25c00b880f00be)))) (q (q (q (w 0x175c121809c8037 0x208445a8cb48097 0x20e00b880f0fae 0x9cc070823b16d9) (w 0x28cc38982ab016a 0x30ac2e084cb1156 0x2104146808307f6 0x134542805b0f3a)) (q (w 0x188c42986590c86 0x13c10c82ff0cba 0x22ec11788a71252 0x6c0258041005e) (w 0x25c00b880f00be 0x178c55988210fae 0x59c45a89ac8037 0x144c25882108083))) (q (q (w 0xf7c1de803f03a2 0x1a3c24184810646 0x25c3eb88210082 0xbc00b880f00be) (w 0x9ac139403f8036 0x190c31180e1119e 0x196432e80b5080e 0x1e7415588651082)) (q (w 0x2a1402d82d5156e 0x8bc11585e3114e 0x12c421803f0432 0x1ed4026804f012e) (w 0x4bc389802f1566 0x203c02f88210036 0x6c0ac87d7002e 0x4b200dc017101e))))) (q (q (q (q (w 0x169426b8a2d0bea 0x1a443e0883a805f 0x25c00b880f0a4a 0x2de200dc01b106a) (w 0x1fba01fc31f1106 0x149c41d853300fe 0x6c00b880f105a 0x6e2a58c3c802f)) (q (w 0x143c01f85a90849 0x14a4388403f8bda 0x1c0c0e240418e0a 0x14b4386404b8e16) (w 0x1c1446488c10e1e 0x12c208870b0e06 0x12e025870f0a5e 0x5a026c571002d))) (q (q (w 0x12f400b404f9402 0x1c2c09489d080bf 0x1c34530804b0e06 0x20e52f801680ff) (w 0xfca04bc3ab1181 0xcd44fd409d8b62 0x1fc385847f013a 0x21da04ec7030096)) (q (w 0x27ec35d807f012e 0x2741db870b0e06 0x25e292870e80ff 0x1c1204ec9dd002d) (w 0x149c294870d07a2 0x12c03f80ed8e22 0x1c4459387048097 0x1fe37d852b0a6e)))) (q (q (q (w 0x1c44294838b0e09 0x1be45b880290462 0x313c034813b014a 0x5d2014c07f179e) (w 0x5a03fc10101fe 0x80415b40fd9486 0x15d2094c23f161a 0xa637b813f0052)) (q (w 0x1c32095cb8d002d 0x1694261412d94c2 0x1c4405a879a8283 0x5f62ef801682cf) (w 0x6661868a090f79 0x5020dfcc77002d 0x139a0e1c5a50ec6 0xe1a0e2c5a70832))) (q (q (w 0x1de400b41cb922e 0x7b62a584f883b3 0x5a0f9c569002d 0x168c2c541f98796) (w 0x8fc14281e48403 0x8ac5f941b5836a 0x82e22c8a9a83cb 0x5a106c7550e79)) (q (w 0x16b400b42118b5e 0x87e2d180168437 0x5a110c5dd002d 0x157424842258916) (w 0x9662ea8016844f 0x5a12dc587002d 0x15742db425f8b56 0xa4e2c4801684d7)))))))) (q (q (q (q (q (q (q (w 0x5a14ac55d1321 0x168400b4297943a 0xaae3a080168537 0x5a158c58d002d) (w 0x157453342b58a42 0xb1646b80168577 0x5a175c55d1545 0x15744e542ef93fe)) (q (w 0x6ae2ae81aa85e3 0x2fea179c55d0b35 0x1574413431f8aba 0xcfe53c8016866b) (w 0x5a1a2c55d09ed 0x18c400b43499562 0xd4e2ae8bea86a3 0x5a124c249002d))) (q (q (w 0xd8400b43779842 0xdf624a801686c3 0x5a1c0c667002d 0x2c4c00b4247848e) (w 0xe562ae851c8723 0x283a1cbc55d1195 0x15740cf439f8aba 0xe8e2b28016833f)) (q (w 0xb1a1d4cc9b002d 0x157416b42c78aba 0xeb62ae863285af 0x5a1dbc55d1979) (w 0x3cc00b43c38ada 0xf1646f801681e7 0x5a1e5cc05002d 0x1574131437586ea)))) (q (q (q (w 0x7f60fe801684c7 0x2942127c24f002d 0x1a1c00b43d98aba 0x2a605480168813) (w 0x2b9a0dbc55d036d 0x1574012440d8aba 0x31e2ae80c6804b 0x5a0f3c55d03cd)) (q (w 0x1ac42c240178402 0x103e43687b28403 0x10e2212ca050765 0x4ec09b806b01fe) (w 0xa3464a4433827e 0x1fac26b826e887f 0x1bc0eb88748897 0x40448244678006))) (q (q (w 0x11b602586f688d3 0x11b40a183390da9 0x35406280cf027e 0xfec4bf84168673) (w 0x1a8c18683191876 0x5340a880150e9e 0x2f3c56681790516 0x2cc06780d50672)) (q (w 0x1be219cc13f0b62 0x5343a78239025e 0x1a340c181811502 0x2be403f8b6118f2) (w 0x1d40378069027e 0x1b54613804a8303 0x4ec03481810872 0x4fc19c8907026e))))) (q (q (q (q (w 0xe642e541818b62 0x86421b868a8307 0x5ca19cc90108ea 0x5ce5b18907120a) (w 0x131c3db85790861 0x32b4225854f0a96 0x23dc02284c30fd6 0x1bfc2bc8654882f)) (q (w 0x32b40b78ab50f6e 0xfbc0eb8a190fd6 0xbf410c89e10426 0x190c32c86b50602) (w 0x1bc20b819504ea 0x241405980c513be 0x60403785b11566 0x14bc3d8416f822e))) (q (q (w 0x32cc0b742758f4e 0x19643218c0a82df 0x219415680ec882f 0xa0c13680c507e2) (w 0x5bc260828b171e 0x1c12076c5b100de 0xcf437c814f0a52 0x135c38880c5019e)) (q (w 0xa2c43286f901da 0x35c06280cf067a 0x22e40c084c681db 0x1d1c29786890bda) (w 0x3b40b7873f1802 0x33c059833d0b62 0x14645d340ed9566 0x53e0c886030c02)))) (q (q (q (w 0x5be15b89930bdd 0x130a0c0c86308ed 0x1420ddc6070376 0x14943cd433d8a62) (w 0x176c5ba43f18f32 0x11942af44318bae 0x2cb459e820c886f 0x112e0ae8864841b)) (q (w 0x28e19483710145 0xf7c58d808503f5 0x4dc05183230822 0x1154305848307de) (w 0x3142042c159020a 0x8320fdc19d045a 0x5f44ae420d827e 0x1bf43c58200845b))) (q (q (w 0x1e440a386db0286 0x8063ca871d0296 0xdc63cd85290f19 0x54c3c8812f0676) (w 0x80409f878b0f2a 0x1e421efc20d0db6 0x1b6c100815308aa 0x214106c3df041a)) (q (w 0xf7e10087950f16 0xf7c100813f188d 0x8040a887908403 0x2882100c20d0dfa) (w 0x2da2106c10502fa 0x7cc30443df844a 0x176455781f50bfe 0x7ce0c788e50a36)))))) (q (q (q (q (q (w 0xfbe4a2828d1311 0x15dc1f7833d106d 0x7d421c89a10bfe 0x634119822b03de) (w 0x176428d818f030e 0x2abc229845f0886 0x239428d826d00a6 0x922119c1f3031e)) (q (w 0x29c2ad86b3022a 0xd841bb805f0256 0x7cc119821b07f2 0x61c0c6826d11ca) (w 0x116c2ec851b031e 0xea412f842a80bf 0x9b402f8ab30026 0x156a02fc04f0bb2))) (q (q (w 0x7d454884e10dae 0x96c19f845b0786 0x63c02f821f03fa 0x10aa02fc5d90a36) (w 0x29e29d80130ea2 0x3208ac2831299 0x8ac42580510a6e 0x23942708aaf0aa2)) (q (w 0x29e28d818f014e 0x154c1bc85c90019 0x7c414a89a104de 0x180c51487f703ea) (w 0x176402f851b014e 0xbcc0fa8364814f 0x4ae02f85d9014e 0x724146812905f5)))) (q (q (q (w 0xadc325866300a2 0x10e20c3c23f0c2e 0x18220e4c8dd186e 0x146c2a981f113a6) (w 0x29c179812b03ea 0x16f20f9c05f0bb2 0x21241468a290aee 0xcf44dc86bf106e)) (q (w 0x63c0f98051030e 0x154c26582e7059a 0x29c17981f50a36 0x233a0c3c05f0bb2) (w 0xeac1e88577183a 0x9d451482eb0392 0x3bc3d88849067a 0x9b40c387b70f4a))) (q (q (w 0xbb417382cd031e 0xf4c0fa851b03e2 0x176405382f30256 0xbcc0f884ff00be) (w 0x146c2ec805f014e 0x1c7c0a587aa80bf 0x1c8c0a18702814f 0x1afc2e08caa8257)) (q (w 0x7260e78c58830f 0xa342de885505f9 0x9cc624827083e3 0x315c5e7866883e7) (w 0x2144404814b0e5a 0x13b448e41f5827e 0x1c340068427085e 0x205c146828b105e))))) (q (q (q (q (w 0x21c438641fd8f96 0x7d4428880902a2 0xe942ab41f5827e 0x2f2c41742338a32) (w 0x7f60fe87970532 0x1a2c331848f0021 0x96e3e5881708f2 0x156460f85c706bd)) (q (w 0x17c12d838d1126 0x20240fe8bcb0f2e 0x2b144f8870d0b22 0x205c119893b085e) (w 0x9bc19e81f50f96 0x20a4297800d07f6 0x1ec0d6896a83fb 0x2d402986a713da))) (q (q (w 0x87c1a4423384da 0x8cc1398c0b0476 0x20a419e826f091a 0x2af2119c7af0b72) (w 0x96e3cb85a906be 0x11d42218ac10466 0x19643308643115e 0x14bc00683fb0602)) (q (w 0x307c10c826f03ea 0xcf40fe822b045e 0xa2c12d41f59052 0x8ac1178c1f04de) (w 0x20a419e83b303fa 0x7d456e880883fb 0x9bc297800d03fa 0x14e20fac8290766)))) (q (q (q (w 0x109c217842109da 0x205c00681f50e1a 0x14bc1d9826f0f96 0x54438441f59052) (w 0x117c22981fd8052 0x96e22984388467 0x1d3a084c1090875 0x9c6037807518f2)) (q (w 0xada173c5290f65 0xbb611f8b0d1836 0xbce00a81530e9d 0xbee50c84011955) (w 0x17aa19fcb910fc5 0x8ac1568a6904ca 0x24640834265845e 0xd7e54b8c128693))) (q (q (w 0xbf21b0c7eb045e 0x14942c74365851a 0x196433b83eb15be 0x132c2de437785fe) (w 0x40c1af43a58af2 0xdb44fc41038fd6 0x2d5a1afc5a519aa 0x22343f3436d8226)) (q (w 0x126c29984250787 0x63c60f849f093a 0x206a1e9c1910316 0x282c40d43ef940a) (w 0x40a1fcc81d0a4a 0xef442b8237140a 0x127424d85511786 0x62c0c885b1093e))))))) (q (q (q (q (w 0xfe40c7860707a6 0x181c5cd83250936 0x63c0c883da8207 0x236424f84a10bfe) (w 0x22c443343d38c0e 0x14b460f43db86ca 0x6440c585a507f3 0x16c440b4411831e)) (q (w 0x1e541ed87f90a5a 0x52c46c8443059a 0x12842ff82e90e56 0x40c4038607093e) (w 0xba6208882507a6 0x62c17485b307f1 0x6441f7818f0322 0xba6303818b0936))) (q (q (w 0xf4e24d852d07dd 0x62c0c78c1f0c0e 0xfe62d283ef8322 0x2074292845d1035) (w 0x25bc42f44118936 0x1d2c12f85b3066a 0xe340c5818f0322 0x127c24e84110aa2)) (q (w 0x16c40818807104a 0xcd617483f907de 0x2cb459786c90d19 0x1cac385810b0116) (w 0x8643c2815102a6 0x10443a585511786 0x40c403849f093a 0x63c0c582e90ece)))) (w 0x16942d883350322 0x8b87de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1139547611097399374),(8,9335151504963860447420),(10,657604719695413264),(11,1121515066619011186),(13,72846525437937515333279914),(14,616566986015761329824378511554),(16,114363102060679),(17,136903090692231),(18,69823804974949733793914995),(20,123155503128600),(23,75264524642109967967109296),(24,72845455409661261185933454),(25,12618117929805699014681),(26,65289410679054060817121415),(27,1040432131183337622),(28,132506654990537),(30,14362001441),(31,5132046387855686602128950419800247),(32,131955221004312),(34,96768768655499),(37,123709487775768),(38,94909753736831918322188347),(39,1802354),(40,1425454),(41,14362787926),(43,4888573273646399558665425487249547),(45,16779256039),(46,123708951339206),(47,139104395567159),(48,72544219934816898037104779),(50,720660613043462279),(51,1040428282691068039),(54,96722330548270654896406560),(62,175933739204640),(63,873792346491412614),(65,16510705778),(66,68917073730254816238870680),(67,127005338452103),(69,2023653),(70,15772426445),(71,8855378505021028368525),(74,9335137998015148032176),(75,128653061922840),(77,103375628089503363965288518),(78,1261682),(79,2028471242300489109506482273075206),(81,37887460534932656155899286327877910680),(83,1008908581581832225),(84,9076856557181527548018),(86,126034796605192810220724249),(88,1085494517749383337),(94,1035928528602734689),(95,977394930338185369),(99,74355800919350063542624371),(100,1107986675685130387),(104,9150666050926625734753),(114,8892344067806392090784),(115,1121531562716274869),(116,9298244509318174744777),(118,69823804979436288843079735),(119,1116994974383554617),(121,63144699085536578919952888881005961242),(123,12987052816778589241376),(125,1139543212648308917),(126,139104932872306),(131,75264709114048804245799064),(132,14765236371),(136,1058448728716075155),(138,1441253588738506769),(141,15705161831),(142,1040438178295898267),(145,8523229028602338467990),(146,14564114486),(147,135801901277238),(148,6369444173129812637842476311650351),(149,107212853936161),(150,126457662865432),(151,8892357587951122882713),(153,1040455772025577647),(154,113811735502881),(158,596754805238559823592804253838),(160,1121523866068074662),(162,14362820694),(164,8412728721340187746449),(167,626473226634449878832584818869),(176,9335079445721024839833),(178,4464621025927824343072),(179,8855256894083166822423),(182,262473513392659557448776220682),(183,37783211994004011390222378),(184,8276139231400080858977336694308914),(185,74356870794473143698374802),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,2056306),(191,824254950284402785),(192,1418687215110324256),(193,53498546600672241020805137),(194,873797843311214726),(195,130573139157396080288268344),(196,131953543487632),(201,8412526041763293757582),(203,11437526291494759424041),(204,132506252238926),(205,824255500577480846),(207,8523413677836462268531),(212,74357461319984127709397126),(213,4990042271138185103337520066846835),(214,579425458483194356600140841094),(218,52174531574135881641439197620817240110),(219,5132068674705808512606914292613235),(220,297140974714950986839901093940),(221,41875773348793196222076787438715764907),(223,16980435058),(225,75264192600716638309195950),(226,9187514500331140137160),(228,932341891634405515),(229,76170628602878003818397774),(230,75566755930359545776693421),(233,8486434621845811880075),(236,15772475506),(237,837765199746654346),(238,70730646913613845308473515),(239,1035908187906162735),(240,1053944578930204810),(241,1053944579064422538),(242,1085496714558021798),(243,71032029651639332490240115),(246,9224457533573226578097),(247,1026919682966642856),(248,4464634540573118095392),(249,767611684168065468537604784168),(250,1139547610627752038),(252,2015346),(253,127005338443921),(254,123155772538913),(256,12214255649),(257,96722588838731328396951584),(261,1026930679223656587),(262,15100780658),(264,16577388658),(269,16577650802),(270,11437526291493953937430),(271,16712130674),(272,16846250098),(274,129208120270962),(275,15705333875),(276,1058442131310518414),(278,1204338),(281,139103053217825),(282,9150287690829002579996),(286,75566534713556295235354762),(288,36574286124867380446691360),(289,16712032487),(290,9076626847213997572243),(291,58639691477375343364489330),(292,75566940541914371100655730),(293,56221839838157080735432850),(295,16980303986),(296,1925213),(297,127007485706375),(298,129206576603297),(299,1925259),(300,16980598898),(301,1139532212229767201),(303,16577781874),(304,9335079445720152088721),(305,626468692683033505400716730483),(306,616568497394396776994757288111),(307,72846488431799447536992288),(308,8855446083207043350670),(309,9150697576126098096243),(311,15705358542),(312,1008902533597487137),(314,128656686399546),(317,5111783788617615348096607863570604),(319,8634008573885799587975),(320,74962477487990216754020486),(323,1117025214175879373),(327,15772475575),(329,136905641074802),(330,15436898419),(331,1108009767442530418),(333,76171477279255119271723122),(339,1121523315305160857),(340,96722736412686121257336864),(341,9187564043226247241842),(342,1121528813870317752),(344,139104060350578),(345,9150639005135377096731),(346,136904970133618),(349,1040433780785995891),(351,9076843046386135253127),(352,123707340333203),(354,16779108466),(355,9076635854412245426291),(357,9224214307853374431371),(363,75264524642086874934255731),(364,14020088512500852293692),(367,1139534415279685789),(369,1040445325121503367),(370,1139535512979595432),(371,131953878229050),(373,76473782579684614801662067),(374,6369444191570174390306302847287351),(375,972895730905194610),(376,74355800919345115539062899),(377,8264798949741574537249),(378,9150548933144977547322),(380,11806479223651947700256),(381,9150639026031869763671),(392,554661820739554943553971159065),(393,4464548958985185861649),(394,14564319433),(397,1035945575932190859),(399,9298239943588489093232),(403,1860019635412680746),(412,3549773284930045095102916887576602),(413,68917073743772762751893657),(414,1425515),(415,8265105228602035347534),(416,9076834030390720249990),(417,1035945575999725768),(418,138003944398963),(420,5132066198221267018540898227503256),(423,15385102504420222361626),(424,15772082290),(425,5091481568346188636793709104849011),(426,936862534161801383),(428,15839617250),(429,103670001262959567227519008),(430,8855446081008154804368),(431,623997044324473768516387455091),(432,8634004066987234681004),(434,1441218405239021600),(438,102264984354874),(440,131955221250102),(442,9187564043226246914162),(443,326709956706767269211301571322548383383574),(446,616566986015761329821492559986),(448,129208119828594),(450,5111761502976456159726417728561294),(456,1138802),(457,8276094665860160089353458796740640),(458,74355800923858062693179507),(459,1139547061341495411),(461,1080987069696835665),(463,71032029692171177501450355),(464,139104932946103),(465,69823878770938177635582066),(466,13873000950870357991480),(467,1139544862318485692),(468,9224480029577976397938),(470,76473782579687363916177523),(472,9335174030110903509197),(473,16108044518),(474,8892357580805304238225),(475,74355800919351164530925683),(476,123709555286161),(477,1085494517279613073),(481,8892393620598781911118),(482,1892466),(484,2015467),(485,16778977394),(486,129207784390830),(487,16779018397),(488,127008090284239),(489,1126025813004976231),(492,5111783787106089120697293175537779),(493,36573585126071830688751648),(494,616566985868110797346587410584),(495,1058472918575865970),(496,436943330768375441550184362326044099100704),(502,188022327369750),(504,131957100298294),(507,8265082694661584421016),(510,123314123386405015691821122),(511,135804786811034),(516,1017931725769457778),(518,74355800919350063341297779),(519,1080966175620202557),(520,16913400037),(521,9187505488733838868674),(523,11843327641718031310870),(527,37783101264017565484982304),(535,9187505488733100589209),(536,9335183001572271816870),(537,1008920126051999777),(538,74961702814824861019668632),(539,9335169515515220246733),(540,123155772473377),(542,284752808613717738307371589654),(543,37783396492987537794793501),(549,1117016414861140025),(550,8892357587951122907289),(555,15772475607),(556,1026942224498704541),(558,138554573152482),(560,76473450479740094089126082),(561,9187564043226247192749),(563,1058472368484507787),(564,96217804750987),(565,132506252443793),(580,1621353595046060072),(582,15705358563),(598,114363102445743),(601,626472924403062544563535626318),(603,128106460790951),(604,819754099772031030),(611,37783174879837282938126358),(614,623997044324487282064853745838),(616,2454431560583041301546289728946210),(618,13282160193960348811304),(626,106663836344454),(628,9150666052577034363022),(630,8892357580805304344770),(632,9529679895),(634,1013430876330262673),(640,129758144512170),(643,10738704519),(644,1022573837773095336522956595222),(650,16979828890),(655,130307833077937),(657,616566985867709923647262523424),(670,76473450479740094625972418),(672,127008023109777),(675,1116979029653635192),(676,1085495617193910414),(688,13651153631026661310546),(693,75868987551918382066147522),(695,9150666051479267893455),(697,124528251687765581783891993),(698,123155504037921),(704,132505581248713),(716,123709823778905),(718,131956428505135),(737,132505044328646),(738,1126029114626924683),(752,16712032471),(757,616568497394396776992341328040),(758,16980558059),(762,1085495068646301872),(765,126456051654710),(773,123709823721629),(774,14942159955973048975366),(775,14315123789751604543522),(776,15089887040847405711394),(777,8892357587952935248066),(778,9224493568967516709034),(779,3547451),(780,1860050425496748082),(781,3481873),(783,3219733),(785,3449113),(787,3514653),(788,9187564041576979644576),(789,139104396075234),(790,262474119626695491017844785186),(791,3186983),(796,1414224295198343194),(799,1121523315976560841),(801,3383607),(805,3547447),(806,3383611),(807,3416379),(811,80273610948675),(817,3547457),(818,14942313105852063088706),(820,1035908187906162790),(822,1080944184179867760),(824,702641815480746012),(826,3187027),(827,3383639),(829,3514711),(831,1116972981198831736),(836,1053922586415644778),(841,277330306866150141094611181574),(843,9150634513636217192623),(846,5030646720749015262794151195918470),(850,1085494518957400233),(851,135797739929686),(852,3416435),(859,7140032177226189398194071995605024),(860,932341891634348167),(861,1925340),(862,132505043869838),(864,37782916796570231252451357),(865,1441184320109936669),(867,3416445),(872,3383667),(873,85772108693537),(876,37783396492985339107278880),(882,123707340308633),(883,12282208409),(887,1080947483117223969),(892,684627416971264024),(899,13960241230),(908,1925277),(909,132505043869835),(915,136355146301553),(924,1112498521582665895),(925,50478224155869445255217178),(926,819735405792378934),(927,837749804301860922),(929,124806851911818),(931,927821796849270862),(932,9150670557278186627245),(933,74961665921321318558793817),(935,1008886590141939808),(936,136904701403248),(938,10738606219),(941,1108012508973162535),(943,623997044324487282064988283088),(947,1135006073687965820),(952,128657893679200),(954,1441182120080048145),(955,100616052613262),(957,2048139),(958,128656686366774),(959,1126029664986718347),(961,563003285641297949),(967,1058459724167897239),(980,8265105217604838694970),(995,2072733),(1008,932341341543014539),(1013,16108044494),(1018,13893132430),(1021,871584749544235018415329902624),(1022,8634040080387332194393),(1023,9150666047630171045977),(1025,132506252337294),(1026,9298167937122211668057),(1045,16108011726),(1059,8486466127797655748697),(1061,1026942225639678146),(1062,13893181582),(1063,16108011694),(1064,1139543211977072800),(1065,3449209),(1066,3088705),(1067,132506520920271),(1069,132505044361391),(1070,1053965468308422689),(1071,36574286124865180886564896),(1072,3088695),(1073,2892091),(1074,136351656902713),(1075,12987052816778924843040),(1076,614092617278932528298211213510),(1077,1058448728514674830),(1078,1080949679992578107),(1079,15436726319),(1080,113810192146567),(1081,135254427492505),(1082,8486322025257252274310),(1083,128656686120984),(1085,123706803404945),(1086,118209782169742),(1087,1396182408629731366),(1088,1121530462063755417),(1090,1441220604195176496),(1091,2629947),(1092,1445688469694595114),(1095,1044962122311065775),(1096,1121523864993988761),(1098,824254950418817166),(1099,9076730430555317198986),(1100,1085491219751624864),(1101,16779108567),(1102,118208238665881),(1103,130304208887976),(1104,1026919682631098536),(1105,113811198836890),(1106,1053930284003762282),(1108,113643639274792352479641625),(1110,37783212025555599678210098),(1111,3514721),(1112,2892097),(1114,1085491219751575712),(1115,837755852756664378),(1116,1134987379708313724),(1118,8412728729037776216258),(1120,127008023118031),(1122,616566985868164852638689968280),(1123,1008884938055467054),(1126,8892204438073719857297),(1127,4464634531777025081376),(1130,100615851237521),(1133,16980467937),(1134,2072801),(1136,16107814959),(1137,1035946125621125267),(1138,1139536064882999490),(1139,9150593984536427307062),(1140,2892119),(1141,96768768565387),(1142,132502896615563),(1143,113810192179339),(1144,113811266068650),(1145,14315123807345938333762),(1146,2072781),(1147,129204361674891),(1148,96218006110347),(1149,87971266240659),(1151,1040432681274695833),(1155,135254360219798),(1157,113811198787734),(1158,2213875032012842467370),(1159,135255501365443),(1160,2072822),(1162,1116977929001156728),(1164,9335174030110903435433),(1165,1108012515013869742),(1167,8486434619644909305990),(1168,1121515066753458342),(1169,114363102257291),(1170,138548934582331),(1171,100615851294873),(1173,85771571437601),(1174,1135035759427665981),(1175,135255433961638),(1176,113261912318006),(1177,13872496536165609562167),(1178,9187564043223428407462),(1180,136355548954731),(1182,16108044462),(1183,1925307),(1184,14020088505352482938909),(1185,128657893621807),(1186,128657894260832),(1191,2023578),(1193,10537345174),(1194,118208037339289),(1195,833263249520951440),(1196,4612208486565724749856),(1198,2048147),(1199,1108012516355784839),(1200,596758131740044746872449204366),(1201,9298244509318241452204),(1202,135797337276502),(1203,37783396497499936803749944),(1204,13872496542212319518776),(1205,10335928343),(1206,96217603448967),(1208,1117021357562339383),(1211,1035945575932084358),(1213,13651153631026661179442),(1214,123155705282656),(1216,113811266068615),(1218,8633913992245169733770),(1219,136349642858551),(1220,36574286124867380379582496),(1221,4612172457768638611488),(1223,118211392954503),(1228,123616354661145993307029538),(1229,5756041752418271895585),(1230,72846488503903778604712080),(1231,96723216208173269390852128),(1232,1139543212648317098),(1233,96216797241383),(1234,1139543212648267957),(1235,299616551934913580619228512281),(1236,136352528539703),(1237,13651108582383788974135),(1238,8412728729037172129949),(1239,1414215499172503594),(1241,139103523373250),(1242,9224430507024505487498),(1245,1008919576698273825),(1246,96218677321870),(1247,788221204657979531),(1248,11585073225236054728730),(1249,1008908581313396769),(1250,931007081019835655304376189044),(1252,1117024661197946937),(1254,6862977020473640075402),(1255,1532043),(1256,1085491220020134095),(1258,10268860558),(1259,131951059410991),(1260,1396207697464320022),(1261,113812742463627),(1263,127008023109774),(1264,138550948626493),(1265,8523269561548874711178),(1266,13960339631),(1267,13960339595),(1269,8412728726839155589314),(1270,135254360318087),(1271,8412728721890346549405),(1272,9187505493132019597506),(1273,136354878570616),(1275,2023644),(1276,76171514222288359344644211),(1277,1026944424931295426),(1278,13872496542762007986201),(1281,1121523315976364201),(1285,1135039063265132748),(1286,8892357587952331268290),(1288,75264709082511512360452249),(1289,9150598488137598763160),(1290,123709823721632),(1292,128657894522976),(1293,12987016787981636993041),(1297,72846193360509896198996128),(1299,9150512885652569923662),(1302,1121528813870252208),(1303,29319698144468883111936022),(1304,1121530463808970936),(1305,8412728726838417309849),(1306,132502963167313),(1307,132505110650929),(1308,113647919311233919278841905),(1309,931027632500442595834974175257),(1310,139103993348301),(1311,127008023109782),(1314,114363102445713),(1315,96217536315537),(1317,10738704526),(1318,9150422813660022513722),(1319,896312544523829383),(1321,123709823844505),(1322,9298275989428407902297),(1323,9076843046387410395305),(1324,10335928353),(1329,9076838540037728886919),(1330,132506252337287),(1332,1121530463808970968),(1333,131957100331066),(1335,135253756133430),(1336,132506923581645),(1337,9298275991627162722397),(1339,96218006134929),(1342,1121528814205984976),(1343,9298086840441269624910),(1346,16779108535),(1348,118208238592135),(1349,113811735707783),(1350,309521584070576447957808676896),(1352,76473745632148872733720770),(1353,1445724207648178236),(1354,927827290380279867),(1356,9335137998015349252265),(1358,97025189417681388663668792),(1360,1117015862554853409),(1363,8633913992245169840270),(1364,14429716627),(1365,1532058),(1366,132506990485703),(1369,187),(1370,1441220604195176480),(1371,1441220604195110944),(1373,9224430489429634793606),(1375,9335178535359059812533),(1377,1121528813870227632),(1379,8670996654669434552514),(1381,1925267),(1382,118207634554904),(1383,12618117935304398225478),(1384,616566985867709923647262515232),(1385,616568497394419296642832711854),(1386,123154967150625),(1387,1040432681274695830),(1389,7158124910807975280774),(1390,9187564042676491460815),(1391,8634085150470546735193),(1392,1044962122311327951),(1393,13893132463),(1396,127008023109807),(1397,1121523865061097589),(1398,114363102224523),(1399,15772360917),(1400,127007553347785),(1404,118208238690451),(1405,810742502202212376),(1406,1040455773166624934),(1407,136905708200089),(1409,100616052547719),(1410,69823804979453883109982342),(1413,968374535937212561),(1414,11437499272096421175334),(1415,1108011416844623974),(1416,72845492303146659691724968),(1418,11806479189566281744401),(1420,13892763787),(1421,963870386017198219),(1422,1925274),(1423,10537345171),(1424,9076671883760161308810),(1425,9187586566722344992934),(1426,8892366589103936233606),(1427,16174932113),(1429,1040432130981970062),(1431,10537279627),(1435,837768498281513018),(1436,96218006077575),(1437,96218006102151),(1438,10738671763),(1441,75264524642109965081100456),(1442,8892204438074592379026),(1443,74357461319992925412966534),(1444,1107986124788465811),(1446,101716571013289),(1449,14765482141),(1450,123705327009934),(1452,118209782177926),(1453,72846340947976033335263408),(1454,6863013036623255052377),(1456,96217066496016),(1459,9150233644883486842959),(1460,129207784399023),(1463,8412728724089973784721),(1466,8633913992795529773222),(1467,1121528814205984944),(1471,123708951093393),(1472,9150548930945954291766),(1473,1117024664621293736),(1474,12282232979),(1475,74356096071763240099594374),(1477,188030850195478),(1482,15101173914),(1485,139105000005857),(1489,16980558011),(1490,6457112607209724887118),(1492,3579082725449796026397),(1493,8412728729038313152706),(1498,91819959500935),(1500,74962256293718160435437736),(1502,8744810635517526139046),(1503,1121496924677357718),(1505,16175112368),(1506,135805458464938),(1507,100616052646035),(1508,16712032439),(1509,16980582583),(1511,96218006134923),(1512,113811198754963),(1513,100616052621465),(1516,74356096071763242045816970),(1517,7158160955548516860042),(1518,11745362059),(1519,138554170458236),(1521,1116991675178483832),(1522,1035945575932084363),(1523,126458871267424),(1524,138553901826172),(1527,9224457533572756676785),(1528,8892357580805170053314),(1530,68917073748281861346967709),(1531,124806650757288),(1535,127007485976711),(1536,932341339932147846),(1540,1040449723772100783),(1541,11437499272096421175318),(1542,1121521114201645228),(1543,1053941280395296874),(1544,76171182131349388753494155),(1546,15705358383),(1547,128658297012282),(1548,76473450448213247899746464),(1550,9150593984536695742522),(1556,777516413555760094553181634604),(1558,9261387045017488916633),(1559,136905708314840),(1560,15705161775),(1562,128658296766492),(1563,132502896590993),(1564,126457663143994),(1565,135254427492547),(1569,123315045737123898500644930),(1570,74355800923858063028699251),(1573,614092617278932527195276755086),(1574,87971467567251),(1575,96218006110353),(1578,1058442681200550027),(1579,113811198836883),(1580,932341891634380939),(1582,1035945575932059782),(1583,932345739992227975),(1586,75264524628598618993475744),(1587,1013428677307007121),(1589,131956831895610),(1590,131956832206944),(1593,1085491219751624857),(1594,136355549855864),(1599,74962256293694518452109446),(1600,9076811512392784814230),(1602,932345738918305937),(1603,11585253399457786454071),(1604,8264929560728911937686),(1606,7600743172038122463310),(1607,932345739924947091),(1608,135254427492499),(1609,5030646720749015181736507950121098),(1612,16779059357),(1616,1053965467771551777),(1617,1139543212648112304),(1618,136905372786883),(1619,1080987066341130273),(1620,6530395120965555265558),(1621,136355147006072),(1622,138554170261628),(1624,8412728728488221622417),(1625,16980435159),(1629,72543260713132264395063438),(1638,139103322177693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404526 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149c29983c31039 0x8da081c49f093a 0x62c2a88bc3077a 0x42e24f849d031e) (w 0x126c08184c3102d 0x21ca081c08b093a 0xfec2dd42378836 0xcd62ec8b9a85d3)) (q (w 0x144085852b1039 0x82428083608217 0x42c2088bc310ae 0x63c24d81910206) (w 0xf4a081c335093e 0x206a085c1910316 0x2c3c296810b0bc6 0x11e41fd8c2f0e96))) (q (q (w 0x54c55b8661115e 0x86411886e9077e 0xc842a88bc3071a 0x22c24f849d064a) (w 0x62c3b38103100e 0x2acc3d68191031e 0x2f0c58887e68207 0x63c0c585370aa2)) (q (w 0x40c028849f093a 0x40c04589108207 0xa3420081648117 0x36606c840c8207) (w 0x42e24d849f06b1 0x207408585251035 0x42e5f8808b8116 0x21120c5c7711011)))) (q (q (q (w 0x198c55a418f900a 0xc860aa8bce8323 0x2392192c08b0651 0x22c4f543298116) (w 0xd660458868866b 0x27c21dfc08b1419 0x22c51943c38116 0xa6e045829a87a7)) (q (w 0x1a1f7c08b0ebd 0x22c54840078116 0x1036045841287f3 0x288a208c08b0a79) (w 0x22c42544138116 0x109604584588843 0x26ca213c08b085d 0x22c5b7442b8116))) (q (q (w 0x116604588bc885f 0x2d6a22dc08b09d9 0x22c1be44658116 0x11b604588a086fb) (w 0xe8a239c08b0ad5 0x22c4fd43a38116 0x11f60458bf488f7 0x2582245c08b1359)) (q (w 0x22c1da448f8116 0x460458010876b 0x32c20c9c08b0325 0x22c60c44918116) (w 0x4be045812e892b 0x5820a4c08b0291 0x22c13041618116 0x7be04581ee84c3))))) (q (q (q (q (w 0x184a230c08b08c1 0x22c259449b8116 0x98e0458262893b 0xf6200ec08b0039) (w 0x22c2f543d98116 0x128604589ee893f 0x113219dc08b0675 0x22c314444d8116)) (q (w 0x12c60458ac6895f 0xfa259c08b18c9 0x22c04a403f8116 0x82e045820a812b) (w 0x212051c08b0145 0x22c5d540858116 0x22e0458264896b 0x7e210ec0b50439))) (q (q (w 0xc2c2b04265843e 0x2ba43df44bb8612 0x134e29787ba897b 0x1c8226dc1b30d25) (w 0x3e40aa89c105a6 0x1c0403d890b0276 0x19ec1f680b3016a 0x159c35686ab0c2e)) (q (w 0x139e184830b047e 0x242c08ec11d154d 0x1ec27583030166 0x13b62698ab3067a) (w 0x1c8208ec3030239 0x1f640aa828d0d86 0x1e8c05f80eb055a 0xcf4451813f1216)))) (q (q (q (w 0xa2c4ec44ef89a6 0x13bc58d8701130a 0x198c325811d1216 0x1ec27683ed0cfa) (w 0x2acc19e84eb04da 0xcf425e83e309a6 0x2ad43d1411d89a6 0x252154c3030552)) (q (w 0xc041b28219059a 0x2bbc0854095851a 0xc2418589aa897b 0xf4419b84bc89a7) (w 0x4740ec87cc897b 0x11360ae844c89db 0x16c3ec44ef8606 0x1c0427787c30802))) (q (q (w 0xc141f383ed016a 0x134c355867b0612 0x226c3df43ed89da 0x4743e685e307da) (w 0x104421b82ea823b 0x1aa425d87dd0a1e 0xc141fd83e70cf2 0x1efc3ec83090606)) (q (w 0x47455987a285d7 0x1aec2c08424823b 0xebc1d5857487db 0x4ec32b88710042) (w 0x10de03d813f18ae 0xeac2038a2f0f85 0x21c40108701071a 0x315c09d86570166)))))) (q (q (q (q (q (w 0x8621b807b060a 0x132c2ac82190601 0x1ad423c85c1071a 0x19f433b86630d02) (w 0xc24182840107ce 0xcc33b857289db 0x1f0c0ae83ab0e02 0x1f6421b802109da)) (q (w 0xc142338609043e 0x1efc110811d04da 0x8429987ba8043 0x8841e5811d0f92) (w 0x10de14a8b688043 0x110428180f90c71 0x1ab430b85e309df 0x10dc3d1823f09a6))) (q (q (w 0x8608e8021052a 0x8421bc5350ed9 0x1c02010c11d0f92 0x139c3df44f38516) (w 0x1744448821f09cf 0x13f600d861489ef 0x8fc27d85051159 0x173c2bb8293052a)) (q (w 0x139a149c26d09fa 0x11b42ca80171102 0x1384192829303a2 0x47418582d509ee) (w 0x24fc3d180210506 0x5e2f18303084e 0x746010828d0fb1 0x1f7427b84e3002d)))) (q (q (q (w 0xc0c0e8849d084e 0x24fc3d180210506 0x216c01084f30f76 0x4743e485330f76) (w 0x5e08e87c9086e 0x5c010c52d0f99 0x1db200bc11d0f92 0x5c08ec7d10a56)) (q (w 0xa4e11283cc83a3 0x10de1848305159d 0xbba24ec84d0855 0x1f22177c42b062a) (w 0xc5600b87d10a4e 0x1f4429287cd03b2 0x10ae35584d3002e 0xf7c2b3823b0221))) (q (q (w 0xc2418586ab062a 0x5c3e885250f9a 0x4460e8842b0f46 0x1f8443582e50709) (w 0x1cc165877f0b8a 0x8ec16181110cae 0xf7c2f282e30ace 0x1eec21587a303aa)) (q (w 0x1aac29285290f9a 0x5c3e883090616 0x1f32088c1d1062a 0x79c10b41d58a4a) (w 0x7440eb807318b2 0x14943e68bff0cae 0xc540e880170fa2 0x2e2c0598bd08587))))) (q (q (q (q (w 0x446088867b03a2 0xcd2165c31513be 0x1ec165405d80ba 0x2ba408842cb83a2) (w 0x4460e883150586 0x444161c5290f75 0x195a088c0170fa2 0x74416585c514c6)) (q (w 0x444112822104be 0x5c3e882c3062a 0x5e00b87d103aa 0x7e2088c5250fa1) (w 0x5c3c481d18422 0x84629a87c883ab 0xb0e21b88e910cd 0x1f22165c22f0429))) (q (q (w 0x14d43e687d1097a 0x1ec3b6833d0a56 0x6443d142e38606 0x2acc33987dd0506) (w 0x1db41bf85ed1812 0x14dc1cc87c90f9a 0xb8c3dd85330a5e 0x16409f81570dbe)) (q (w 0x35c082887d026e 0x1e2418383050b6a 0x4fc2764191802e 0xa0c17887d91692) (w 0x2c845598c0d0e86 0x68c01281e511ee 0x1f243e6876d0b66 0x14cc29785370fa2)))) (q (q (q (w 0x75418183790a52 0xb963df80170f12 0x2f1c36f8b2f0cad 0x1f0c09f8153026a) (w 0x195a09ac0170f12 0x1e245e388ef1516 0x4543b64307802e 0x3fc066890b04fa)) (q (w 0x55c36f80170f12 0x279c32b4115860e 0x1f642d48023022a 0x8ec1c687d11476) (w 0x1ad42b384791436 0x19dc33186a90d02 0x100c1f3867d0cf2 0x55c0aa86df0e02))) (q (q (w 0xb943dd8135060e 0x1e24184830b060a 0x1f0c0c887bf002e 0x55c627411583aa) (w 0x64617189de826b 0xdc3b685370f76 0x9f600b878901ae 0x112429182c30fb1)) (q (w 0x1f343e885ed0fba 0x52c3b6833d0a56 0xb0e00b87890b66 0x11c47c83f715d9) (w 0x2cac5ed80c3008a 0xb0c03d80370346 0x9f43df82e50f76 0x1e2408a87210606))))))) (q (q (q (q (q (q (w 0x4f2023c7c3002e 0x1f6209ec279053a 0x1f0c09e817f177e 0x4ec29387d1022a) (w 0x14b43e6878f00f6 0x5c3c485350eda 0x66a09ec5330f76 0x1ec09e848f045e)) (q (w 0x1f443e687bb0eda 0x149c29685330a6a 0x4f600b87890606 0xb4c3ee8ba30f45) (w 0x1f242d9804705c2 0x1e2408a8721027a 0xab408e4047802e 0x1f6438082a315ae))) (q (q (w 0x10dc05983fb0806 0xc143df8b8b07ce 0x47600b87890612 0x2b5c3ee82830551) (w 0x14dc3e6876d0bda 0x35c0c887bb0a5e 0x5c3c485b3023a 0x178c27787a2823b)) (q (w 0x1db43c7890b0232 0x14cc29a87cd0f76 0x4743e482950a5a 0x1aac33186170cf6) (w 0x11c11d85670d5a 0xc2c08a87210296 0x75400b87890612 0x11ec4e840478f86)))) (q (q (q (w 0xe0c1758333022b 0x741d581d50bc6 0x761f180470606 0xeac00e88c10f7d) (w 0x14dc3e887cd0f76 0x1db4023852b0a62 0xf2200ec76d0422 0x46600b87890b6a)) (q (w 0x5c3c48303007d 0x1eec1d5852d0f9a 0x1f2429387d10a66 0xb84390403f808e) (w 0x1c04221812f0be2 0xf9c1fd840713a2 0x1aac368867b0d8a 0xfc3ee85790976))) (q (q (w 0x1f343dd81190f7e 0x149c29685330fa2 0x11c1848303060a 0xfe3e481d50fb2) (w 0x1f4426582e913a1 0x14bc292888f0f76 0x110c2f187cd044e 0x1b4435a86c50be2)) (q (w 0x11c2bc84bb05aa 0x5c3c4801d03aa 0x11c2ec87dc808f 0x16cc55987a30c12) (w 0x5c3c487d9007e 0x89c5918110807f 0x68c2d481d50f9a 0x90c00b8789003a))))) (q (q (q (q (w 0xf24010401d807e 0x5c3c4803f0b52 0xb2a00bc01d0f92 0xed42ab401d833a) (w 0x35406788b88043 0x55c57c8b0a807f 0x1f140a986e0808f 0x20e41be8830819f)) (q (w 0x4460ff833d0a6a 0x1e6c41e82f90f65 0x7fc4274119907e 0x4f62f18c98823b) (w 0x11e20c8c47b0875 0xb6c546419b8806 0x914622419d8892 0x18c19a835c83ab))) (q (q (w 0x18e1c5838307e6 0x24f2054c25f0151 0x84a108c113163a 0x4fc15b81c700fa) (w 0x145416a883e80fb 0x193c32c807d081e 0x65413b86450c86 0x242c03d80b3130a)) (q (w 0x44c58e800b1146 0x8b43d9823f0422 0x1f4647879a80fb 0x44c55581130422) (w 0x1f456587ea80fb 0x84620b86c280fb 0x5c306422d8516 0x600b8000848b)))) (q (q (q (w 0x23ca13ec0170cc9 0x5c0dc42a9802e 0xb0e00b84d08373 0xff2165c0171885) (w 0x5c1c942db802e 0xb862d28b22802f 0x22a171c5a5093d 0x1694569408b8b4a)) (q (w 0x6de2eb81b685cb 0x69e2d981a705e1 0x1cc44785490089 0xcf43d842e98346) (w 0xbae1c8822705d2 0xab2181c2e90679 0x100456f88370546 0x1984457847907f6))) (q (q (w 0x202c1c68145162a 0x200c1c389df1942 0x1c6c181883900e2 0xe4411382e900a2) (w 0xcf437642eb85d6 0x89c174871b05d6 0x3172174c9cf0722 0x21f2175c00307c6)) (q (w 0x11245d4821911d6 0x2f7c61a80510316 0xe341058c17182a 0x16040078803070e) (w 0x1c417482eb028a 0x2962174c257139e 0x8e402242eb80e2 0x68c6258a03039e)))))) (q (q (q (q (q (w 0xedc11c43039656 0x181c181891e8473 0x2c7411380030882 0x2c74174893d0722) (w 0x24f2181c11700e2 0xc1608b8b1d05d2 0xdda183c87d17c9 0x24840598219017e)) (q (w 0x11b40a282f1008a 0x277c0d18bb9039e 0xcac30383071656 0x276c44a8b7f0882) (w 0x2c741138303060a 0x278408b82eb00e2 0x2e17483910016 0x82c18e833100c5))) (q (q (w 0x2f92031c5b5001e 0x1302031c06300e2 0xccc31f83831706 0x178c113819f0416) (w 0x4341c8800f0882 0xba400580630b66 0x17643bd400b939e 0x2ea40c5400b8016)) (q (w 0x10ec2218c17186a 0xe1c1c6884d0416 0x3c08b81d3163a 0x86403989df0016) (w 0x2134007819080c7 0xeca086c073017f 0x276c02284b712c6 0xc43a81cf0bb2)))) (q (q (q (w 0x2c7408680630882 0x2c03989df022e 0x12fc4df844080c7 0x18c4bb89db0c0e) (w 0x2562086c00300e6 0x21340c841d38892 0x6460078073022e 0x1cc134c2690875)) (q (w 0x149439742e9822e 0x11425b896285d7 0x6ec10580568607 0x2c4ed83030a9e) (w 0x2c740be82270bb2 0x21340318977070e 0x45c220871b0006 0x72202bc00f00e6))) (q (q (w 0x12202bc0570456 0x23a0ddc1cf03ee 0x1cc0dd8049137a 0x23e210843a8093) (w 0x130c62584df1975 0xe1c0dd80490412 0x18c086800312ee 0x2c74220817d044e)) (q (w 0x12602b8073022e 0xfc432c823f064d 0x23e2031c2fd14d6 0xa0c2e8886502b6) (w 0x296459789e100c6 0x2c740868387011e 0x15c0be85e70bb2 0x1144ed800b096e))))) (q (q (q (q (w 0x11040248213038e 0x1260078073022e 0x15c024819105d1 0x15e05f82688093) (w 0x1e6441b843f0e5d 0x2f94156833d1072 0x4e40b480c501d6 0x2c74024800b1632)) (q (w 0x23c0be80bf15aa 0x21342128443070e 0x3c02b84410bb2 0x1ec417c88368017) (w 0x10ea02bc8390f32 0x1c6c49e400b8016 0x1c458e80490016 0xf3460a400b822e))) (q (q (w 0x68c49a404980a2 0x1ce1bc81ca80c7 0x64a05fc5c30685 0x43610a824b0382) (w 0x43410a887b0311 0x1d44358003139a 0xb20c8c0050342 0x121421a836306ae)) (q (w 0x30e44c58be8805b 0x144fb82f08377 0xd440d0807510d6 0x9e412e80348393) (w 0x684004829d07a6 0x13e428281ba806b 0x11ec01a802d027e 0x3ec0e484430936)))) (q (q (q (w 0x16a42da8a65011a 0x69c17882950c0e 0x14086819106a2 0xc43589cd0012) (w 0x68403a82150432 0xec15c400581a6 0xa44382402d856e 0x1ec37140358fe2)) (q (w 0x2ed4600403b80d2 0x1d1c294866c8323 0x21c462b8c00834f 0x2cf400a41c991de) (w 0x10e409f83211676 0x5405d84328397 0x10e409f88ef10e2 0x72c02885370dc6))) (q (q (w 0x54c23781510052 0x7de05d8a468397 0x14429b8b1f0e49 0x29dc02841f783ee) (w 0x82633887470a6e 0x14429b8b2f0e49 0x824007813f119a 0x7de014813f03ee)) (q (w 0x14429b81050e49 0x7dc00488cd00ca 0x11bc0a880290296 0x26ea032c13f0396) (w 0x9220a5cca70a52 0x292c0a541f7844a 0x194470805100d2 0x19623781cb027e)))))))) (q (q (q (q (q (q (q (w 0x1f400582530cd9 0x1ac0e480510a56 0x79c62a414b827e 0x64c0c288f703ae) (w 0x8a40fd8b3b03b2 0x329c295805118ae 0x544014813f0296 0x72c03587f508de)) (q (w 0x19403586bd00ca 0x169427440658396 0xea2035c4c9098a 0x52e0ba825f02fa) (w 0x5e4264852f1749 0x78c3448175061a 0x3e458e87ce830b 0x191432782bd0a5e))) (q (q (w 0x1ada0ecc747047e 0x1f3c3a8862b115e 0x194c09f81550e9e 0x291c2978529034e) (w 0x1c0c15e813b16aa 0x2cc4b580b501f2 0x71c0ca81d904ee 0x1fd43a3823f02f2)) (q (w 0x181c0f641d982ea 0x24bc2628985042a 0x764186831700d6 0x1cf40a5817502f2) (w 0xb544b3406b8e7e 0x18ac45c85791352 0x13e428287db0996 0x14a43a341d982f2)))) (q (q (q (w 0x1d1a0f6c66d00f6 0x764344807b0a5e 0x131430385a503da 0x5e4035820f125e) (w 0x9b40ba873f061a 0x26d430381a880d7 0x21842dd41a983c6 0x30ec05983fb04ee)) (q (w 0x1f6c45c8579120e 0x277c0d38ca50c56 0x6142658195041e 0x5142d8890f0992) (w 0x9b411f81a900d6 0x5d439f830d02f2 0x78c2f189b480d7 0x5e4035878b0266))) (q (q (w 0x76a035c175061a 0x52c09981e30702 0x5d4186817900d6 0x52e0cc87d280d7) (w 0x52a035cab300d5 0x78a0a5c5250a5e 0x6160bc8ab3136a 0x6142f385e303c5)) (q (w 0x5d457187bc830b 0x19a42998175830a 0x616009806b80d6 0x9ea0d4c4a50ac5) (w 0x76665284d705ae 0x76e41f85290fe5 0xaf2091c12315ad 0xd920f1c87f1346))))) (q (q (q (q (w 0x1bfa0f6c9c1110e 0x7ee3db8a4d134e 0x82639b82350e61 0x65e0cb862d0ac5) (w 0x82e06a85b112bd 0x1d4028807710dd 0x35409f813b0416 0x82e4c2805081ab)) (q (w 0x85410b81c103dd 0x83e22a843a8383 0x1214227842f0da5 0x8ae095813f0902) (w 0x4ac1158b950669 0x4fc09b80c5041e 0x16c4633886e8257 0x291c11b841b00a2))) (q (q (w 0x50c00a804b159a 0x45c0828671028e 0x4fc55480d50256 0x5445668136802b) (w 0x4fc55480d50e9e 0x4fc44e404b802a 0x4fc3aa85748257 0x12e00a804b0256)) (q (w 0x45c082899b12f9 0x4fc55480150096 0x30dc028401581aa 0x1ac29b81a70097) (w 0x8840fb40d58e8e 0x4ae1188050822f 0x7de294807d034d 0x300458281df00a1)))) (q (q (q (w 0x2cbc06a8a8902f2 0x11c0ab8a8915f2 0x21744528ca0808f 0x14206ac13f08de) (w 0xcac21e41df98ae 0x83e1c684710712 0xb6c1f5834708f1 0xd92115c4470596)) (q (w 0x15dc3318601059a 0x8d623c885f0d16 0x196435a8a39133d 0x14211bc5b901aa) (w 0x6be0d7822f0912 0x1352124c5db157d 0x1ec458681b30952 0x15640d78c0f0492))) (q (q (w 0x20e413e805f0d32 0x132c1a6838d06d2 0x25a423c85770af2 0x214c45785bf0b82) (w 0x196432e86610c86 0x59441984431032 0x2ef402841af81aa 0x92610c8195040a)) (q (w 0x22bc11b838d08f1 0x92e06a86490c86 0x15dc2558619046d 0x8d430081f3071a) (w 0x14430784310c5e 0x2c340ca82050362 0x86440c8757047e 0x3540b288330496)))))) (q (q (q (q (q (w 0x6c6126818d04da 0x3054137869700a1 0xe342ac84d9040b 0x1ec42ed8235029e) (w 0x20cc2dc87cf0362 0x53e10c80d502ca 0x53c4968b5300ad 0xd940f582cd0886)) (q (w 0x16e413681af133e 0x8ec164414f81aa 0x99c29a8197113e 0x1ad41c680510da2) (w 0x179c2df885f039a 0x15c2bc82dd021e 0x303c02f8839125a 0xb343e788190eae))) (q (q (w 0x6bc4cf836503d6 0x594419824b0b72 0x43e0a7826d01aa 0x8642ac80b10409) (w 0x3542dc826d133e 0x92458687b08163 0x20e411a86050bb6 0xe3442f85770af2)) (q (w 0x110c125810f0162 0x9b44cf81651066 0x6bc1b282cd0b72 0x274408d40b181aa) (w 0xe34133410f88a6 0x53e16a86d88237 0x65e04d86750551 0x302c0d7c2f70369)))) (q (q (q (w 0x67e0cf8bb88363 0x192c30b81b1156d 0x218458641b18cc6 0x1e5a0dac4cb0b82) (w 0x1ac28141cd9262 0x14b441b406b8026 0x14b43cc41eb905e 0x1e0038b46840b)) (q (w 0x2b5a11ac2eb0e61 0x149441c41c18382 0xa8c47f4237907e 0x8611880208477) (w 0x702109c21300a1 0x27020e0c1a30246 0x8c63cf884505aa 0x7b2065c0cb16b9))) (q (q (w 0xbe43f9424985aa 0x92e3d387f10f1a 0x32e3f880cb144d 0x1f7c38b84150215) (w 0x2adc42a85ba8217 0x155c2a882190996 0x28dc2dd42538af2 0x1b2c3318853156e)) (q (w 0x94c28285ef0d9e 0x6d2129c57905aa 0x2bf457083fb032a 0xf4460e41b587a2) (w 0xf440a2425d87f6 0x172133c3fb0802 0x1faa02ec3d1066e 0x239c0b2426986a2))))) (q (q (q (q (w 0x111c23b42778f22 0x31c3824279871e 0xa0c14c81d5170e 0x10040658144818f) (w 0x63403040cb8fe2 0xa0c0638c45072a 0x1fb40d180cb02ca 0x142030c5b30fe2)) (q (w 0xca435d40c7833e 0xa5c05481168197 0x452054c22504be 0x116457841158072) (w 0x14208bc6bb08f6 0xb6c00b41338266 0x49414681b482cb 0x7545c3418d87a2))) (q (q (w 0x26120cfc5b30346 0x20da03cc079034a 0x12d41d141b59272 0x1c9a0eac44f08a2) (w 0x13a112c9c9051a 0x18bc15441d583aa 0x816102879684f7 0x2f406cc5b501b1)) (q (w 0x190c32681e2817b 0x9f606c80d083c7 0x51405e85fb0495 0x1b3c14684010cc6) (w 0x14416c8959151a 0xb544f9857910de 0x1c3205ecc3917d2 0xa5e3e5872d025e)))) (q (q (q (w 0x58e131816305bd 0x141414eca9305f9 0x94e2cc82528573 0x4bc14b85330331) (w 0xe2214bc0dd023e 0x9fc02842bd88b6 0x86010805084ff 0x142164c25110cd)) (q (w 0x125c2f742cb98be 0x2ab405f42d78932 0xbbc28780cb08c2 0xb6e2998724817f) (w 0x223a16ec5910649 0x64a16fc5ed044e 0xfd20c9c229112a 0x27e2114cac3081a))) (q (q (w 0x59441842e9883a 0xa841ca4165902a 0x146c25c42a18b52 0x22c08382a516ee) (w 0x16940928919055a 0xae45bb42eb89ae 0x22c16a82830aee 0x4943d082ad14d2)) (q (w 0x1f8c294880c8573 0xbde64687f085df 0xd62173c2e70f4d 0xc0e1878317061a) (w 0x329401c83d90d75 0x120c50a83c08073 0x20f429487f0860b 0xcf406a8944860f))))))) (q (q (q (q (q (q (w 0x35606a880a8613 0xc2e1c58a4f10e9 0xca18ac2950799 0xd417b85c1094e) (w 0xd64f987e90e0a 0x1ae004800f00d5 0x2a9a17bc07b0939 0x228c03d8c570322)) (q (w 0x315c2338c008323 0x143c5568382862f 0x672065c4610196 0x2504392431d8802) (w 0xf1a193c7f314fe 0xca603d89e5109a 0x13e4505836f13c9 0x142198c5e3079a))) (q (q (w 0x1e4336433393ca 0x2a6054829a866b 0x5d20c0c38d0301 0xf345e2898f0226) (w 0xde400583c9129e 0x17042548b0c82eb 0x1c5c41888450522 0x1a14429868b0c96)) (q (w 0xa6e16d872c8523 0x16f2041c21f0105 0x8fc2bc8b0d0352 0xc3c007823c8353) (w 0x20dc019870e843f 0x2cf459d8aba847b 0x122a16dcbdd0bc6 0xcf6209847d116a)))) (q (q (q (w 0x1421a1c1790d39 0x68402841d783ae 0x6960d280508343 0x14203ac07500a1) (w 0x8bc0284215842a 0x85e10b8050845f 0x1420d1c1a300a1 0x1a4028406f80de)) (q (w 0x1ee03d805080d3 0x24f20e7c1cf00a1 0x248c028434783fe 0xd760ff895686b3) (w 0x1421b1c8f700a1 0x2b6c028436f937a 0x6b60d6805086ef 0x1420d5c1ff0355))) (q (q (w 0x2cec028437d95c6 0xe064e6805086ff 0x1421c1cb4d00a1 0x2d840284385968a) (w 0xe3e5bf80508713 0x142022c04500a1 0x242c0284391974a 0xe565ec80508727)) (q (w 0x1421d1cbdb00a1 0x260402843a9912e 0xede2568050876b 0x1421e0cb2500a1) (w 0xd4c02843c79656 0xf7e447805086a7 0x2d0a1f1cc0900a1 0x7fc1e643e783fe))))) (q (q (q (q (w 0xfce6088050879b 0xe7a1fac8f900a1 0x1d24028439f83fe 0xff60ff84cc87ef) (w 0x142201cc8900a1 0xeec028406780ce 0x103e62780508777 0x14220ac8ed00a1)) (q (w 0x228c028441791e2 0x49e09380508837 0x14201bc03700a1 0x3164028441d94ae) (w 0x10964b680508843 0xb92215c78f00a1 0x7fc0db42e583fe 0x960128050836f))) (q (q (w 0x142217c8cd00a1 0x1ae40284431979e 0x6e00d80508867 0x1420e1c1ff0385) (w 0xc402841e783ce 0x7960f280508063 0x1420bfc17f00a1 0x5cc02843218642)) (q (w 0xbb6176805082e7 0x14219cc33900a1 0x2ba4028408b8116 0x3b60768050886f) (w 0x1421b0c36100a1 0x21c028443d88ce 0x11466008050810f 0x142229c46900a1)))) (q (q (q (w 0x2a9c028427184e2 0x116e5ba805088b3 0x14200ec01d00a1 0x8e40284135826a) (w 0x1260ff80488473 0x142031c06300a1 0x434028423b8476 0x118659c8050821b)) (q (w 0x142091c12300a1 0x7240284005800a 0xee01d80508393 0x14213ec27d00a1) (w 0xbdc02842df85be 0x119e54c805085ef 0xc22149c1ff0525 0x7fc18a430983fe))) (q (q (w 0x7fe0ff891a862b 0x1420c9c19300a1 0x70402842a18542 0x67e0cf80508383) (w 0x1420c8c19100a1 0x1e40284335866a 0xc5e18b805080f3 0x142234cbff00a1)) (q (w 0x184028430b8616 0x36606c805080c3 0x142175c2eb00a1 0x2f7402842b98572) (w 0xca6194805088db 0x1420f1c1e300a1 0x3c0c2405185b6 0x5401e41858012)))))) (q (q (q (q (q (w 0x1ae187806a807b 0x173a16dc00b0321 0x1a16ec4dd05ba 0x1d6c10e400797ee) (w 0x11c62f1806a88df 0x182223ec2db0fd5 0x14140b74485824e 0x178c28184f9038e)) (q (w 0x10ce015843282df 0x175c10f83cd05ed 0x5540e44489852a 0x1226244882a8393) (w 0x122e05980f90725 0x18aa247cc0b03c6 0x1272244c489052a 0x87e03d85d7043e))) (q (q (w 0x14a24bc21b13d9 0x1dc24e449b8592 0x20ac08e821e893b 0x127e1388376843f) (w 0x87c05fc06b017d 0x3da252c4890bae 0x2f9c08dc4010236 0xa3404a8661115e)) (q (w 0x86c029850f094a 0x12242eb821f0c12 0x313424f44a984da 0xa4217837f1256) (w 0x9c2255c13f02a2 0x842ba8ad5167a 0x143c254813f0562 0x12242eb821f00d6)))) (q (q (q (w 0x2fe2eb80be8043 0x20bc05f85330fe1 0x8610f84890042 0x8601084a510dd) (w 0x2fe01082950661 0xb2210fc2210795 0x4641e5c661115e 0x2fc10f80530206)) (q (w 0x20ac636826d0042 0xc5c4388028817f 0x4fc08e8c6d02a2 0x31d4415826d017e) (w 0x17041ce82c2817f 0x295437a857b08f2 0x1ad40e48047138a 0x278416882cf0d02))) (q (q (w 0xe4c07c81ed03c6 0x1ec146826d007e 0x11e3dc823f0eca 0x2494108848b03d9) (w 0x219a0f1c28d0e6e 0xa4405a819b041e 0x63c0f181c90e2e 0xa34136804700a6)) (q (w 0x11e41887b900f6 0x125c1c9811308a1 0xf2c361418f807e 0x66e38c828d0e6e) (w 0x1ee4023818f00a6 0x11e136843d0042 0xe2c1b68bef0865 0xa542f18b1d070e))))) (q (q (q (q (w 0x1c6438f418f80f6 0x63c10f87a90f06 0x63e023828d017e 0xa5411f857902dd) (w 0x5bc10f849a82df 0xbe416a8661115e 0x11e1368047031e 0x1eba0c7c5351061)) (q (w 0x110c07942918a6a 0x274027872d01f2 0x14c4b287cb07da 0x22bc29a816f0592) (w 0x196c330864d0d8e 0xa4417c82d50cb2 0x841368047031e 0x845f48047817e))) (q (q (w 0x1d4c00c809e809f 0xb44bd84470816 0x53c26381a9161a 0xa3411f80bd0492) (w 0x1964368864d0c86 0x1b1c16b865d10a6 0x27616a82f90cb6 0x26c253837b0fd1)) (q (w 0x11141a682a90cea 0x219c07b8933088e 0x27410f80530802 0x1b1c42988af05ae) (w 0x196c32e86610cee 0x13c17c82d50cb2 0x840238c3904da 0xf5c33b8196808f)))) (q (q (q (w 0xd941ed88cf0cb2 0x71c4d7404f851a 0x231c04dcb1d0616 0x19345f385350a66) (w 0x204c17c82d50cb2 0x9b402387ab1012 0x12c06740478042 0x10f404ec4ab030a)) (q (w 0x72c593886e817b 0x9b405f8047017a 0x3ce6268438819f 0x4fc1bf842f0e9e) (w 0xac522416f8f8a 0x1f8c10a807f075e 0x12c0958069081e 0x5bc2ba81fd0a66))) (q (q (w 0x1f1409f826d087a 0x33c40485351012 0x26a015c0bf008e 0x19644f9864d00f6) (w 0x11e42282d505fa 0x29cc1c381810135 0x261c4f9807b0392 0x2fc13680bd008e)) (q (w 0x21143db82d51022 0x20bc29a802b0042 0xae46e80218056 0xd9432c864d0135) (w 0x26e0ae8050808f 0x11a05fc1e902d9 0x20ac03d871913c2 0x11e136811d18d6))))))))) (q (q (q (q (q (q (q (q (w 0x30e4067c3ab0665 0x2fa403d80728303 0x2bc30f869480e7 0x15f42bf80a109aa) (w 0xcb413980e10366 0x8744fe85c107d2 0x1c344238033016a 0x9b402980350a66)) (q (w 0x1f2c29987bc8143 0x33c050833d015f 0x190c33b88530c46 0x1cc17c86590cba) (w 0x14ec08f8159052e 0x113401a40a1851a 0x884304821b00a6 0x33c13685330352))) (q (q (w 0x2b40d980be806b 0xb415b829d03e2 0xa3411f8579161a 0xb5c32c864d0c86) (w 0x2b61b2865b0d8e 0x1704196832f09b5 0x25944238033043a 0x2b411086090436)) (q (w 0x1fa4396844d0e1a 0xa3429d84eb006a 0x196436886770c86 0x33c1b2865d10a6) (w 0x14ec03980cf015e 0x60405089e10142 0xd6010802b008e 0x226424182870961)))) (q (q (q (w 0xeac12a80738756 0xd429a886f0f96 0xae010802b008e 0xd62eb806b05ed) (w 0x1b4a023c3311055 0x1444158719071e 0x11c4015813f0042 0x4ac034809280a3)) (q (w 0x8343698055077a 0x11343048a1304d6 0x10f400a813f0bc6 0x51c371405587ee) (w 0x9b402a40938e4a 0x11c4010802b00a2 0x14202ac11d00a3 0x1cc43740a18a6a))) (q (q (w 0xac09f80a10f96 0xae010805500a2 0x33c4f9405198ea 0x86028802b0042) (w 0x82028c44d130d 0x86015882f0a6a 0x158a015c0351055 0xaa01ac4990926)) (q (w 0x321c1c9402b823a 0x131c32c80b30c9a 0x11a02ac2d5156a 0x4d2015c2950056) (w 0x54c1bf86dd116e 0x4fc3d589c3014e 0x840158082808f 0x17bc00d8aea8057))))) (q (q (q (q (w 0x13e42a683b48037 0x178c0ba83870782 0xac14a807380f6 0x8404182950092) (w 0xb342c983a68093 0xadc11781ef0143 0x26841fc81c71946 0x178c0358a710a1e)) (q (w 0x14040f4801a814f 0xb415b81c702da 0x6c421386cf09d6 0x13ac13687e50e0a) (w 0x178c035829514e2 0xa2414182d5047e 0x30e200dc4c7050a 0x56c21740ad8092))) (q (q (w 0x38616683a6817f 0x8bc0f780a105fd 0x193465186590432 0x143c4d080a707f2) (w 0x2862f1806b14e2 0x18ec0dd82231851 0x254c122850514fe 0x71c05980b90a02)) (q (w 0xb415b801b0132 0x178402984eb1382 0x2845f482d504da 0x1d140108295047e) (w 0x1ac05f86e301ba 0x6e024802b0bc6 0x17cc4a980b30455 0x26743088505064e)))) (q (q (q (w 0x1dd410c8223050a 0x19643628ab7156a 0x194c326867b115e 0x29c405f86e30036) (w 0x178402985e300d6 0x2fa416a8be704da 0xac14a823f0142 0x1d143f280ad0042)) (q (w 0x2d4263401b8092 0x6c38240a78516 0x8fc0508be9014e 0x14c0568049052a) (w 0x9b401580210bc2 0x1b044a9872c8037 0x140433485050176 0xadc07c81c7084a))) (q (q (w 0x9b421e82951382 0x88c4cc40bb847e 0x2adc55a877502ca 0x1934457865904f2) (w 0x1bac1cc80bb0ca6 0x1d4c40a870d017e 0xb54053801b0a66 0x8fc5f380a117d2)) (q (w 0x17840358053015a 0xac010826d0bc6 0x19a200dc2950092 0x2b60aa837f189a) (w 0x9b400d80bd17cd 0x8404180490056 0x6e0108083062a 0x2842d382e90389)))))) (q (q (q (q (q (w 0x113205dc295047e 0x29c09685e300d6 0x2845f480bb00a6 0x841368c39047e) (w 0xa5400d80490056 0x1260108083062a 0x4fc2f1806b095d 0x84015801b0092)) (q (w 0x11a456584508037 0x2c6c22940218016 0x86010801a8057 0x59a024c4570035) (w 0x1f4284866d084a 0x3dc081885f0d02 0xbbc183828d0802 0x9b408281350736))) (q (q (w 0x1d427840838042 0x1cc433681ed0422 0xa34081807d10da 0x95c04182ef060e) (w 0x8413682e700a6 0x45c17340218092 0x1c12041c0210036 0x2cc05a813702ba)) (q (w 0x1c940f6821101f2 0x2222050c28d152a 0x21b40438365038e 0xc1c050852903ee) (w 0x14c12b8117027a 0x1142043c23f04da 0x20a050c1df08d2 0x124010801b010e)))) (q (q (q (w 0x4c22881a68043 0x860108009001e 0x8540e382191219 0x79c2104049842e) (w 0x20e05081d706c6 0x4fc041806505dd 0x102043c01b0042 0x236c104809b0286)) (q (w 0x294a020c13f0106 0x20e131826104b6 0x6c043813d0081 0x181c18140218042) (w 0x8600d802100d6 0x10602988b10235 0x18ec0f9817b1851 0x102043c2450c6e))) (q (q (w 0x9b428780951966 0x25541bf88b68083 0x9440fd409b82aa 0x262204dc7ab0136) (w 0x1eac04d805304a2 0x26e13680ef0f6e 0x26c4f081d30e3d 0x3bc02087b90af2)) (q (w 0x6c13687ab0f6e 0xf840a7409b8042 0x2e405b80868143 0x19341698211005a) (w 0x14c3a687290c86 0x25465980410cb2 0x8fc25184eb04da 0x2640434041851a))))) (q (q (q (q (w 0x302c016816b0032 0x1964321864d161a 0x2784043c36503da 0x13ac14687190082) (w 0x8fc010801b0946 0x117c4d240418136 0x29e02f846717c6 0x5c04080df0e29)) (q (w 0x402c839902aa 0x26402486f3026e 0x6410c812b01f2 0xbb40168231032a) (w 0x193430d88af161a 0x197c33080b30c86 0x2ad426387f10cb2 0x1d8411f826d00aa))) (q (q (w 0x5e42282d51046 0xdfc2a388fb0cfd 0x5c4c381550642 0x40b84017814e) (w 0x2dc32686d1005a 0xbf410886590172 0x2672000c2d3047e 0x32c1cb87f10306)) (q (w 0x2fc379850f1022 0x26942218001130e 0x17b45f186a7049a 0x13ac2f4805f08ce) (w 0x639a87610946 0xbb423b812b16cd 0x1984321864d115e 0x15455a87f10cb2)))) (q (q (q (w 0x11dc43181ae8033 0xccc3f840499752 0x1bcc024838d0732 0x29cc00c8987017e) (w 0x1cd41698001108a 0x1044118811002e 0x8400d84eb0136 0x103c033807e8003)) (q (w 0x5bc2ba812b0096 0x5e09f8431013a 0x5c21c80bf03f9 0x6010801b0002) (w 0x3ec59b4017827a 0x8400d805f08ce 0x226c17a40198002 0x110c1fd8a530bc6))) (q (q (w 0x27843dc843f0db2 0x3bc00b871f0032 0x400d826d0f6e 0x2d407d8afa802f) (w 0x25432c86431816 0x14c24a815d0896 0xeb42338cb30822 0x6613685d700be)) (q (w 0x644f0828d010d 0x8fc00d84a309d6 0x840008017027a 0x1c5405a86a68033) (w 0x8442f1844d0c12 0x6409e87350946 0x6c0108001002e 0x5e000802100a2))))))) (q (q (q (q (q (q (w 0x11ac1dd844f0649 0x5409f86d31426 0x400b813d089a 0x259a000c0210036) (w 0x243c2bc82d50996 0x140430387df0a0a 0x1e9403587db0c56 0x418781851352)) (q (w 0x1eca000c01b0042 0x324a00bc0010a56 0x11e41c5838d00e2 0x19841338337115e) (w 0x1f44eb830111c2 0x238200cc5b1101a 0xa3400d80190a82 0x238200cc0010a56))) (q (q (w 0x20fc12b866d093a 0x1f400c87ff029e 0x5c000828d0a56 0x86295883c8033) (w 0x238200cc0010032 0x58c042404180ba 0x5840b3404b999a 0x12c398821111c2)) (q (w 0x12e295828d04da 0x12c41f80a10231 0xa34295804100a6 0x8fc00d800104da) (w 0x40108019002e 0x1060b180828033 0x6c00080650b39 0x8cc27a404b8032)))) (q (q (q (w 0x10609f80410dde 0x192c30b81291109 0xf32028c2d50cc6 0x1443568563090e) (w 0x10441f831f00b3 0x5c11f852b11c2 0x64000828d0096 0x45200bc0010042)) (q (w 0x1e9a00cc08d0962 0x94412040218196 0x97401087b90af2 0x1edc07787ab0f4e) (w 0x15dc07082b68043 0x1b4443f8563040e 0x25432c86430c9a 0x32c3f84041847e))) (q (q (w 0x8431584870082 0x6c00080170a6e 0x81c43f404b84da 0xb54321864d056e) (w 0x9b412587f30cb2 0xfc51f40678a6e 0xfe189838d13ce 0xfc37a83af1489)) (q (w 0xfec0a788130216 0xfe14683d1066e 0x9b4029819b1025 0xf94356897a80e3) (w 0x1c40a784c700a2 0xa34033803f00a6 0x411f801b04da 0x1c603b839e807f))))) (q (q (q (q (w 0x2c03889151639 0x84025803f0fe2 0x14dc00b801b04da 0x57c0db40218002) (w 0x1e9a01fc3ab10a2 0x429b801b0032 0x1c600b80210097 0x10631584870081)) (q (w 0x8fc020801900cd 0x5c000801b00e2 0x643f840418042 0x14dc010804100cf) (w 0x8600b80010036 0x1f8a020c0650f55 0x429b80650196 0x1c600d80170042))) (q (q (w 0x194409857900b1 0x104038823f051a 0x10600d80210002 0x6c02080651021) (w 0x5c02580418042 0xeb420884948097 0x14435f40598bae 0x6438287f31152)) (q (w 0x14dc01e828d089a 0x14dc033813f00b2 0x5c01080410096 0x7fa00bc0010036) (w 0x400b806b0c0e 0x17b2000c01b04da 0x2a4000801b04be 0x6136801b0002)))) (q (q (q (w 0x169421382dd0ba1 0x6c1218000802f 0x6608983928003 0xab415382a505c5) (w 0x2bfa00dcca5084e 0x41d940218b4a 0x1062ec805a807b 0x12e29281031015)) (q (w 0xcd2028c1c90055 0x12c02cc07d0016 0x89c2b78053036a 0x9b401e80010fd6) (w 0x8d40ac8a4a8097 0x14c38780b5045a 0xac11a406584da 0x1c440b38335045a))) (q (q (w 0x584032852500fa 0x14c03d837d0096 0xf4113826d0ade 0x1040008a6b0fd6) (w 0x3cc2ba402b807a 0x106034813f04e2 0x4015813f08f9 0x12429f898a8057)) (q (w 0x72411a8449083e 0x149440c880b0e1e 0x1fac02a828b05aa 0xac3f5823700b2) (w 0x12e000803d14d6 0x16c616809700b1 0xa0c112828b0096 0x8dc535805506fa)))))) (q (q (q (q (q (w 0xf4000826d0fd6 0x1cec22c404b8056 0x1ec20d813b01f2 0x8dc53582d5047e) (w 0xac025813f0fd6 0xae00083470002 0x12e05989d908b1 0xac0be802b0589)) (q (w 0x12c09c402b807a 0x4fc00080410276 0x5642188190807b 0x8f423785c08097) (w 0x9b402987fd0e1e 0x16e0a587ce80b3 0x19637681470e5d 0x19e03d84590725))) (q (q (w 0x2c4ea807908a1 0x1ae000806980f6 0x7840ca8ca90425 0x2c038c0010416) (w 0x1bfc21b8053016a 0x305c13a807b00d6 0xac02f826d008e 0x78203bc8dd0002)) (q (w 0x17c00084170016 0x190c24740798056 0x1fe03d828d047e 0x1964180821900f1) (w 0x7ac137828d00fe 0x1b203cc0770002 0x7841c6805101ee 0xc0410c84170062)))) (q (q (q (w 0x1fc02986590d02 0x17c136818d00f6 0xa3400082270056 0x61c51a80f680db) (w 0x2c34324864b115e 0xac02f845b032a 0x20614680770002 0xd341b4827b03e5)) (q (w 0x25a423a80f70366 0x22bc0c3887f006a 0x198c32186d110a6 0xc0432c865d0cc2) (w 0x8fc17d80810432 0x1b450c828d0946 0x1b6000807700f2 0x9b40368cb300a5))) (q (q (w 0x14439a406d80f2 0x1c5405a821100e2 0x10dc029806910ca 0x1e40368cab00f6) (w 0x4015805f04da 0x2fc21c405180ee 0xe4406d800f0642 0x14bc0528459004e)) (q (w 0x354020813b0272 0x9b4028813f002a 0x9e46e802b0002 0xedc15e851f0561) (w 0x84c1b782170e72 0x9b403d837d03ba 0x1824162805f0002 0x9bc015824f04b2))))) (q (q (q (q (w 0x9c12c8001058a 0x2c412f804c804f 0x193445784750886 0x233c32c86610aee) (w 0x1f1c39782d30d86 0x1ec44b8883704ce 0x30542988c311286 0x418480270002)) (q (w 0xf72013c8dd004e 0x24640de8017081a 0xb941f381c30a32 0x2b200bc4d70282) (w 0x2cc033404d8642 0x45868c0b032a 0xe3410c803080a3 0x22bc32c84790602))) (q (q (w 0x1ec02886490c86 0xfec1378c17182a 0x7d407e8533001a 0xac0138001091a) (w 0x23d4213403184da 0x1f3c018828b0e1e 0x62c299852d001a 0x9c015800103ea)) (q (w 0x29a41ab80108063 0x1074171859301ce 0x9b411380170982 0x1d442d2805f0002) (w 0xac01384d70a76 0x5e0188011837e 0x7d41378add021d 0x5c013802b0002)))) (q (q (q (w 0xf0c00d83488063 0x16943a884d70762 0x14ec13680170062 0x5e013802b00be) (w 0x406a852d03e9 0x4446e8017004e 0x9bc60a80548023 0x460b801117be)) (q (w 0x1241c68332802f 0x1c3c0e48c350892 0x305c00b828b1032 0x9bc60a801117be) (w 0x10540ee401b8002 0x19c1058217018a 0x9e03d802b0002 0x3d431380ab0241))) (q (q (w 0x270400f83fb0ca6 0xe4c07c81ad0672 0x9c03d800104da 0x31406083c0803f) (w 0x13461a8449003e 0xa2c00d852d0e1a 0x9bc16a80170506 0x2f7c0c58c15182e)) (q (w 0x5e00080110056 0x72c3e580bf0e19 0xc240c5852d02a2 0xac000801701aa) (w 0x3054067826e802f 0x5e0158001002e 0x261c4d480bf1541 0x6e015803d051a)))))))) (q (q (q (q (q (q (w 0x7e1de812b01c9 0x111c25384cf009d 0x14c1ed89330802 0x62c00b848d0812) (w 0x214c015807b1006 0x196c36382d70cba 0x305416d813f05f2 0xb540f5826d04de)) (q (w 0x40088bdf182e 0xeda013c0011052 0xd3402780318656 0x24cc200838d088e) (w 0x102402987fb07b6 0x200c0c58017091a 0x1974429802b00f6 0x1b1c16b8661115e))) (q (q (w 0xb6c09f82f90cb6 0x7ac136826f182a 0x445ef8c1705aa 0x994013852d0002) (w 0x3ac1144017802e 0x7642328419118a 0x14ec3a885a5005e 0xc4019402789ae)) (q (w 0x14c37f835b071a 0x1ac2bc824110be 0x1eac298825d086e 0x9d43dc87b701de) (w 0x5c008826d0f62 0x2d4107402f8002 0x1a0407b88670e2e 0xa3403f80530392)))) (q (q (q (w 0x211421b81e300f6 0xc61368813195a 0x65415983a50985 0x214c58689c1056e) (w 0x196432e86430c9a 0x41138017156a 0x32aa019c2d5047e 0x16c4019828d086e)) (q (w 0x27a019c001002e 0x25ec14e836b080a 0xacc2bc82d9029e 0xadc016803502d6) (w 0x1b443638b0d1382 0x196c05c86430c9a 0x455a84c70cb2 0x32aa016c2d5047e))) (q (q (w 0xb4146898700d2 0x9b4018803300a6 0xbc00b80010022 0x25c4133814e8063) (w 0x30c44a18839106e 0x401780310a62 0x32b2017c0170022 0xc2409f801105b6)) (q (w 0x3e41a740318002 0x6c02081390c8a 0xc24023803105aa 0x6e000802f027e) (w 0x6e00d83c5002d 0x6c01580cf04e9 0x12c0f1402f8002 0x440008cad108a))))) (q (q (q (q (w 0x32aa018c02f0036 0x14c016828d019e 0x9b401780310066 0xb601580010036) (w 0xbe01580cf0035 0xb600b802d0789 0x3a402d847b04a5 0x20e43d8802b002e)) (q (w 0x2a72018c0110002 0xcec1fd83d306e6 0x75402c815d18e6 0x19dc429803104be) (w 0xeac32c865d0c86 0x30c402b883712e2 0x16c136802d0a62 0x400880170036))) (q (q (w 0x14bc049402d8056 0x534387403180ca 0x53438240338dda 0x4bc019852f0dc6) (w 0xac00f802f0062 0x4fc000801b00b6 0x524032401f805a 0x30c41d584a1086a)) (q (w 0x4fc00a801f0a62 0x6c02d80e9005a 0xac00b80110002 0x7e0d282be8037) (w 0x41a016c3551459 0x1a4272802d011e 0x1d44136822705c2 0x169426b801f0a76)))) (q (q (q (w 0x403d8017003a 0x18240be802b0036 0x7600b801b0b4a 0x84201810902e5) (w 0xd7c0d284e501da 0x110c0fc822705c2 0x32b450c827515a2 0x16940088001003a)) (q (w 0x5c00d853b0ea2 0x10c404e401f8056 0x14bc00e8a191376 0x400f813f01aa) (w 0xf3c397401f8056 0x89c221844902fa 0xff43d8883915a2 0x7c29889430612))) (q (q (w 0x6c008800104da 0xa7200fc0170056 0x28c416a828b0aee 0xd7408887b10e1e) (w 0x224113801d0a62 0x4fc401842d05c2 0x120c23f802d0a0a 0xeac2fa8a7d07de)) (q (w 0x4008826d08c6 0xac00b801b09ae 0x22c013401d803e 0xf641af84b30832) (w 0x3a429d8751044e 0xf541a581b88043 0xfa42f780e307d6 0x197433b86c70c46)))))) (q (q (q (q (q (w 0xb5455b86590cb6 0x21dc14580b5027e 0x10b4126850500a6 0x120c1b383fb0832) (w 0x22c1b08a7d07de 0x258c1df83250432 0x9d401083750556 0x3a400e8c31195a)) (q (w 0x16e43a884d7003e 0x14ec00880170036 0x613680010056 0xe1c4bb80910595) (w 0x1ec215813b0652 0xa5451e85ed0b6a 0x4600085d7090a 0xb2c1c081890219))) (q (q (w 0x55c07f84510342 0x5e1c9807b0276 0xecc14a801108b9 0x5e22980168023) (w 0x744000812703f1 0x49c1e440118022 0x70200ec0010037 0x1ec00e801f8856)) (q (w 0x1a443240218022 0x15bc3cd879f04ee 0x40108227018e 0x8600883c50022) (w 0xa8c14f819302d1 0x4ec00b83f30752 0x742d4842b0742 0x5e1d9802100f6)))) (q (q (q (w 0x2c1d1801906ed 0x67a00cc37d00f6 0x8540eb81ef053e 0x68c49782a1078e) (w 0x90c1f840278b4a 0xae00b80210002 0x106c57680910471 0x116410a820b039e)) (q (w 0x8c0d183c7004e 0x5c2d2807b0056 0x41f8402b8042 0x5c2d281f8805b) (w 0x4ea00bc02b0042 0x4fc02080218856 0x64418d83f48057 0x106a017c015027e))) (q (q (w 0xac020803188b2 0x4fc10080110346 0x62008c001002e 0x1600e8011000a) (w 0xb2008c07b0041 0x9fc00c4017800a 0x1600280170033 0x31a00bc07b003d)) (q (w 0x4fc008401f844e 0x8603d80308023 0xae000801d0409 0xb6092800d0571) (w 0x1a43d08865029d 0x4941e888e71222 0x1e1c01681270f3e 0xac0008379000a))))) (q (w 0x1403d8803003a 0x1200ec02b078a 0x7400c829500e6 0xac1a880188057) (w 0x19803a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(2,131955288391726),(3,609136322690624144123725414566),(5,1695883),(6,1139547611097399374),(8,1058459724166840353),(10,1761313),(11,1058472919918108718),(12,1035941726231314464),(13,129204830519342),(14,932347389661265952),(15,614090803668842154377303973934),(16,8634008573884658614318),(17,136903090692231),(18,69823804974949733793423406),(19,5050901892950059160069129078988846),(20,123155503128600),(23,8634112168222301470753),(27,1040432131183132718),(28,76171514199767063679590515),(29,78620316254224),(31,626472622171607639257175187503),(34,96768164454446),(46,1040455223410811074),(48,22655951787956629449651299603986806281093027053600),(49,9187564043223428407342),(55,9597706286),(58,9597673518),(61,13892706350),(62,16107331696),(81,4462655062553778140785109888090264),(87,15436726467),(99,614090803558139171936909811758),(100,1107986675685130387),(101,1139543212648161474),(104,9150666050926625734753),(108,7932937721840172687406),(116,9298244509318174744777),(145,1040432131384459310),(146,14564114486),(147,135801900285998),(150,126457662865432),(151,1085491218274820249),(153,1040455772025577518),(162,14362820694),(167,37783396492985339040170016),(185,74356870758437199585361966),(187,873796743799586950),(188,124804368777350),(191,824250549150687278),(200,8634008573884255780910),(204,132506252238926),(206,309521584070576445756839034909),(207,4685716995400618433612464750747694),(208,100616522227758),(209,127005875298350),(211,1080977170065604742),(213,4990042271138184995248929785143343),(224,1040432129304018990),(230,126457663111222),(232,1499250),(237,138554572914812),(242,1085496714423746606),(252,2015346),(254,123155772538913),(256,12214255649),(257,96722588838731328396951584),(261,8633913987295756763182),(275,15705333875),(285,1121523313090437166),(289,16712032487),(291,58639691477375343364489330),(297,4888617853996325480650741540937760),(307,8523328109439380889689),(308,131955221258354),(311,15705358542),(314,128656686399546),(318,5030631862445638813233886274527278),(320,74962477487990216754020486),(327,15772475575),(329,1058472918508257327),(330,15436898419),(333,126457662898204),(336,9187316318854703898670),(346,136904970133618),(348,5111783787106088913442640075538464),(349,1040433780785995891),(352,123707340333203),(355,9076635854412245426291),(367,76473634933671679824388142),(368,1121528813870399654),(371,131955221282874),(373,76473745654668518660423726),(375,131956429406304),(376,74355800919345115539062899),(377,8264798949741574537249),(385,1117027963626119363),(386,72543851202616101191286928),(392,554661820739554943553971159065),(394,1058472368752451631),(398,309521584070576445207083221021),(415,8265105228602035347534),(416,9076834030390720249990),(417,614092617278932509601144324230),(418,138003944398963),(419,16108044335),(424,15772082290),(425,5091481568346188636793709104357422),(428,114363101962286),(433,129203757473838),(440,131955221250102),(443,7157994304219489812526),(449,101716235460654),(450,8892204436974610825262),(452,80273945772048),(458,74356096071763240099594286),(464,139104932946103),(476,123709555286161),(482,1892466),(484,2015467),(486,129207784390703),(492,623997044324473765766668763251),(495,1044962122311065646),(497,1040449723772100654),(511,135804786811034),(521,8892344074404871291040),(536,87971467452462),(540,123155772473377),(549,1117016414861140025),(550,132506252230809),(555,15772475607),(560,87970997657646),(566,10738556974),(569,9261351019521085513922),(573,123709890822338),(584,1013430876666085521),(591,67707003892721253980946465),(626,106663836344454),(643,10738704519),(698,123155504037921),(773,123709823721629),(789,139104396075234),(799,1121523315976560841),(822,1080944184179867760),(824,702641815480746012),(836,1053922586415644778),(850,1085494518957400233),(861,1925340),(873,85772108693537),(876,37783396492985339107278880),(882,123707340308633),(883,12282208409),(892,684627416971264024),(899,13960241230),(929,124806851911818),(935,1008886590141939808),(938,10738606219),(955,100616052613262),(958,128656686366774),(1013,16108044494),(1045,16108011726),(1064,1139543211977072800),(1079,15436726319),(1100,1085491219751624864),(1112,2892097),(1130,100615851237521),(1134,2072801),(1136,16107814959),(1137,1035946125621125267),(1143,113810192179339),(1160,2072822),(1171,100615851294873),(1185,128657893621807),(1193,10537345174),(1198,2048147),(1265,8523269561548874711178),(1273,136354878570616),(1288,75264709082511512360452249),(1293,12987016787981636993041),(1335,135253756133430),(1346,16779108535),(1349,113811735707783),(1350,309521584070576447957808676896),(1369,187),(1381,1925267),(1409,100616052547719),(1431,10537279627),(1444,1107986124788465811),(1452,118209782177926),(1472,9150548930945954291766),(1474,12282232979),(1475,74356096071763240099594374),(1507,100616052646035),(1508,16712032439),(1509,16980582583),(1513,100616052621465),(1523,126458871267424),(1524,138553901826172),(1531,124806650757288),(1546,15705358383),(1560,15705161775),(1564,126457663143994),(1593,1085491219751624857),(1599,74962256293694518452109446),(1600,9076811512392784814230),(1602,932345738918305937),(1608,135254427492499),(1618,136905372786883),(1621,136355147006072),(1622,138554170261628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404526 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x5e00c80170039 0xae022854f06b1 0xf7c015807b0415 0x68c0028017044e) (w 0x641e2801d0032 0x804008802e802f 0x64200cc001002e 0x4411383df0056)) (q (w 0x4fc00280190346 0x1600080170402 0x641a881a30041 0x400b8201027e) (w 0xd4418a8005800a 0x1d3c59787288023 0x14d43cb40178aea 0x4400280010033))) (q (q (w 0x2a32008c005182a 0x14ac002401d85aa 0x19b2010c0010f36 0x14295807d0016) (w 0x8601080110576 0x84015c3c50021 0x1e84221801c8043 0x1e2c3c380cb0d76)) (q (w 0x43cf801104ce 0x1e4400880050526 0xa0200ec0210002 0xf34005830f1596) (w 0x4415d85b3000a 0x76015801d005b 0x43cc85310009 0x12018c01d005f)))) (q (q (q (w 0x254c3874033868e 0x53c0ce82990e5e 0x1ec43448839019a 0x1413389110a62) (w 0x4415d801d0b66 0x20da01ac00b0062 0x1401a803d8a62 0x740028943003a)) (q (w 0x4401885b303f2 0xc62d981f8803b 0x112c3d08b81029d 0x1e6c44c803f18e6) (w 0x1e1c00281250a56 0x1e2c008801d00ba 0x4400282930002 0xd42988798806b))) (q (q (w 0xb401ac0050002 0xfe00880050526 0x14c43d840418066 0x20e2022c03f000a) (w 0x244423982530a62 0xde40cc83ab000a 0x11400885b30c12 0x7401a803f0082)) (q (w 0x7600880350062 0x743cf802d0055 0x1400e803d0002 0x2c5c28178803b) (w 0x4fc5458005079a 0x2e000801d0402 0x4fc21c8c8503f9 0xa041d787068057))))) (q (q (q (q (w 0x2f1c47782f318fe 0x4fc54583790056 0x2c019402b8b66 0x3a423d8482805b) (w 0xb41d5819910a2 0x4fc100802b0016 0xde40008011003a 0xde4092800c8017)) (q (w 0xad2006c0010016 0x1400680190072 0x8401780010016 0x360058bc9000b) (w 0x660058bcb0009 0x18fc27283d90875 0x89c0088ca505c2 0x2c01080050046))) (q (q (w 0x16a40fc8019001a 0x2842002c00b000a 0x41b8400b8546 0x115c00f400d800a) (w 0xc0c030401184fa 0x1441585290b66 0x1d41054019801a 0x9406880030342)) (q (w 0x20aa001c005044e 0x5fc1b1866d0576 0xc00c883d00fa 0xe002800d0022) (w 0xc2d480050681 0x4600680d701b2 0x440d18acb05e1 0x3406b80030b52)))) (q (q (q (w 0x80c4588a1a8023 0x1ef416a833f0076 0x76c15d823b004e 0x44173882b0a52) (w 0x3400180050742 0x238c5ac81728023 0x443f5401981ae 0x68c00c4011800a)) (q (w 0x1406c80d705e2 0x76002882a8033 0x943368363044d 0x6400e81a30576) (w 0x342d4801100fa 0x1417780050006 0x72001c00511c2 0x5da001c003078a))) (q (q (w 0x70401b807500de 0x1400081cc8023 0x662da80188043 0x28a011c00511c6) (w 0x120c37283230632 0x115408283050c16 0x141c140402782b2 0x34c230402b88da)) (q (w 0x564160802a805b 0x1d5458182808057 0x1102017c15f170a 0x4c41578383068a) (w 0x2d240e0812302ba 0xd8c1a1819f0e86 0x68c16380c7003e 0xc006801d0b66)))))) (q (q (q (q (q (w 0xe006800504d2 0xc00282430fd5 0xe00288e1003a 0x57c1dc847b0901) (w 0x10a423d8490801b 0x69a006c00d0846 0x26004800f0026 0xa02001c0050006)) (q (w 0xa02007c8d5165e 0x2f4c3bb8043170a 0x4fc581800f03fa 0xc100801d0b66) (w 0x742d9802f0002 0x3e00080030402 0x80421c86e70ae9 0x4e00780010006))) (q (q (w 0x2d2436980c30021 0x16cc09f81a30056 0x74007801311c2 0x40018201000a) (w 0x3240218b86801f 0x16a41518bd30eee 0x23540a880168023 0x4401481fd023e)) (q (w 0x6aa008c13f1606 0x1ddc1ca824713c6 0x249c08082a30186 0x4421c8575178e) (w 0x410085a9027e 0xc007800d0023 0x2e2d4800a801b 0x3c0088005004d)))) (q (q (q (w 0xc00680010402 0x44006800b0da6 0xc100813f001e 0xe00280090002) (w 0xbaa004c1e517ed 0xc26b800105be 0x24113400b8b4a 0xf7c03181a30542)) (q (w 0x415c87868013 0x135c004800b0006 0x18ac00140098006 0x2fa418e829a8017) (w 0x51461c89f317ce 0x30c002802312a6 0x15e4188400d8042 0x27cc5f4812d05aa))) (q (q (w 0x8401180051872 0x2e14a800b001a 0x2e005800504dd 0x2e005800510dd) (w 0x14000812714dd 0xd8c4ae8280801b 0x68c15d85b30bc6 0x324407882ae801f)) (q (w 0x641f181231692 0x89c352802501ae 0x342d981a3001e 0x36001800b000a) (w 0x1400085370f19 0xa3c0054011801a 0x340028c310022 0x4141ff802a8017))))) (q (q (q (q (w 0x1df429b801a801b 0x4600280010f1a 0xa6420386d917d1 0x4b40a288dd05a6) (w 0x140118c390536 0x440068003089a 0x35c640400d8016 0x32b413a82530826)) (q (w 0x3c488847306a6 0x1400685b3150a 0x2e00880030016 0x2c655800f13e5) (w 0x30c2005c011000a 0x2c006c86f051e 0x1be2005c0050022 0x127c1c4812f029a))) (q (q (w 0xc5e3843106ee 0x4fc0008201005a 0xddc0a38388801f 0xb42368b850ce2) (w 0x2c100800f027e 0x14006400f8002 0x3c000800b0402 0x80400480208017)) (q (w 0xf24137400d8002 0x2c00685a9000a 0x1c5a48384801f 0x68c031813f002a) (w 0x16a4150800f0012 0x2c0018005001a 0x1e002886f0007 0xc00283c91861)))) (q (q (w 0xe003800b0b4a 0xf12003c02103a2 0x2ba001c0070006 0x4ca003c003000a) (w 0x1ef4186830f0a6e 0x1c000878b000a 0xab30006 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h32 h55 h59 h79 h95 h96 h101 h105 h109 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have good : Claims4 f s2404526 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,Z2229,(R Z3226 u128 128)⟩,⟨Z378,(R Z1393 u95 95),(R (R Z2484 u111 111) u128 128),Z3758⟩,⟨(R u79 Z646 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2751 u101 101),Z3926⟩,⟨(R u82 Z901 82),Z1991,Z2989,Z4031⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1191 32),Z2259,Z3420⟩,⟨(R u1 Z426 1),Z1429,(R u98 (R u82 Z2587 82) 98),Z3817⟩,⟨Z694,(R u98 Z1737 98),Z2804,Z3947⟩,⟨Z960,Z2031,Z3017,Z4049⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4165,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1256,(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111),Z3564⟩,⟨(R u79 Z543 79),Z1493,(R Z2641 u119 119),Z3866⟩,⟨Z788,Z1795,(R u55 Z2863 55),Z3991⟩,⟨(R u82 Z1007 82),Z2060,(R (R Z3096 u59 59) u64 64),Z4082⟩⟩,⟨⟨Z329,(R u82 Z1325 82),Z2367,Z3618⟩,⟨Z588,(R u32 Z1516 32),Z2690,Z3905⟩,⟨Z814,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z4013⟩,⟨Z1074,(R u98 Z2160 98),(R u127 Z3163 127),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4135,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1156,Z2235,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨Z387,(R u32 Z1399 32),Z2511,Z3763⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1668 1) 34),Z2762,Z3931⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),Z2994,Z4036⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1211,Z2266,Z3488⟩,⟨(R u65 Z449 65),(R Z1441 u96 96),(R u55 Z2601 55),Z3835⟩,⟨Z719,(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2814 55) 63),Z3952⟩,⟨Z964,Z2043,(R u127 Z3051 127),Z4054⟩⟩,⟨⟨(R Z244 u101 101),Z1282,Z2345,Z3578⟩,⟨Z547,Z1498,(R Z2646 u119 119),Z3875⟩,⟨Z792,(R u34 Z1802 34),Z2897,Z3995⟩,⟨Z1038,Z2067,Z3111,Z4091⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1332 82),Z2371,Z3633⟩,⟨Z596,Z1536,Z2699,Z3911⟩,⟨(R Z829 u96 96),(R u34 Z1916 34),Z2940,Z4017⟩,⟨(R u18 Z1083 18),(R (R Z2193 u47 47) u59 59),Z3177,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1177 u95 95) u119 119),Z2250,Z3328⟩,⟨Z399,Z1404,Z2539,Z3774⟩,⟨(R u79 Z656 79),(R u34 Z1719 34),Z2782,Z3936⟩,⟨(R u82 Z914 82),Z2015,Z3003,Z4041⟩⟩,⟨⟨⟨Z158,Z4157,Z158,Z158⟩,Z1218,Z2270,Z3496⟩,⟨(R Z509 u66 66),Z1447,Z2624,Z3849⟩,⟨(R u79 Z752 79),Z1777,(R u63 (R u55 Z2821 55) 63),Z3957⟩,⟨(R u18 Z971 18),Z2051,(R u127 Z3061 127),Z4060⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1293 18),(R u109 Z2357 109),Z3593⟩,⟨Z554,(R u32 Z1502 32),Z2656,Z3881⟩,⟨(R u32 Z796 32),(R u34 Z1815 34),(R (R Z2906 u119 119) u128 128),Z4004⟩,⟨Z1053,Z2117,(R Z3122 u128 128),Z4095⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1363 u31 31) u59 59),Z2446,Z3656⟩,⟨Z610,(R Z1548 u96 96),(R u55 Z2713 55),Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),(R Z2961 u105 105),Z4022⟩,⟨(R u82 Z1107 82),Z2205,(R (R Z3200 u61 61) u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,Z2255,Z3341⟩,⟨(R u1 Z417 1),(R u32 Z1413 32),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨(R u109 (R u79 Z660 79) 109),(R u98 Z1731 98),Z2793,Z3942⟩,⟨Z940,Z2020,Z3012,Z4045⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4161,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1234 u96 96),(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111),Z3521⟩,⟨Z532,(R (R Z1470 u31 31) u61 61),Z2634,Z3860⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1790,(R u55 Z2829 55),Z3981⟩,⟨(R u18 Z985 18),Z2055,Z3071,Z4064⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R u109 Z2362 109),Z3614⟩,⟨Z558,Z1507,Z2679,Z3900⟩,⟨(R u79 Z807 79),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z4008⟩,⟨Z1069,(R u34 Z2135 34),(R u127 (R u109 Z3153 109) 127),Z4099⟩⟩,⟨⟨Z345,(R Z1388 u95 95),(R (R Z2460 u47 47) u64 64),Z3718⟩,⟨Z618,(R u32 (R Z1627 u31 31) 32),(R (R Z2747 u101 101) u119 119),Z3921⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z2966,Z4027⟩,⟨(R u82 Z1115 82),(R (R Z2222 u105 105) u111 111),Z3222,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u55 Z1133 55),Z2230,(R Z3227 u128 128)⟩,⟨Z379,Z1394,(R (R Z2485 u111 111) u128 128),Z3759⟩,⟨(R u79 Z647 79),Z1659,(R (R Z2752 u101 101) u119 119),Z3927⟩,⟨(R u82 Z902 82),(R (R (R Z2005 u101 101) u111 111) u119 119),Z2990,Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1196 32),Z2261,Z3434⟩,⟨(R u65 Z434 65),Z1430,Z2594,Z3825⟩,⟨Z695,(R u98 Z1739 98),Z2805,Z3948⟩,⟨Z961,Z2039,(R u127 Z3045 127),Z4051⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4166,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1259,Z2329,Z3572⟩,⟨(R u79 Z544 79),(R Z1495 u95 95),(R Z2642 u119 119),Z3868⟩,⟨(R u32 Z789 32),Z1796,(R u55 Z2865 55),Z3992⟩,⟨(R u82 Z1009 82),Z2061,Z3100,Z4085⟩⟩,⟨⟨Z330,(R u82 Z1328 82),Z2368,Z3619⟩,⟨Z590,Z1532,Z2691,Z3906⟩,⟨Z816,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z4014⟩,⟨Z1075,Z2170,(R u127 (R u109 Z3164 109) 127),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1158,Z2240,Z3317⟩,⟨Z389,(R u32 Z1400 32),Z2525,Z3764⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),Z2773,Z3933⟩,⟨(R u82 Z909 82),(R (R (R Z2010 u101 101) u111 111) u119 119),Z2995,Z4037⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4154,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,Z2267,Z3489⟩,⟨Z459,(R Z1443 u96 96),(R u55 Z2607 55),Z3840⟩,⟨Z720,Z1746,(R u63 (R u55 Z2815 55) 63),Z3954⟩,⟨Z966,Z2045,(R u127 Z3055 127),Z4056⟩⟩,⟨⟨Z261,Z1286,Z2348,Z3579⟩,⟨Z548,(R Z1499 u95 95),Z2647,Z3876⟩,⟨(R u32 Z793 32),(R u34 Z1803 34),Z2898,Z3996⟩,⟨Z1046,Z2080,(R Z3118 u128 128),Z4092⟩⟩,⟨⟨(R u79 Z335 79),Z1337,Z2374,Z3635⟩,⟨Z597,Z1545,Z2700,Z3912⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z2953,Z4018⟩,⟨(R u18 Z1087 18),(R (R Z2195 u47 47) u59 59),Z3196,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1179 u95 95) u119 119),Z2252,Z3333⟩,⟨Z403,(R u32 Z1407 32),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨(R u109 (R u79 Z657 79) 109),(R u34 Z1720 34),Z2783,Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,Z3004,Z4042⟩⟩,⟨⟨⟨Z159,Z4158,Z159,Z159⟩,Z1224,Z2271,Z3498⟩,⟨Z512,Z1455,Z2628,Z3854⟩,⟨(R (R u79 Z771 79) u95 95),Z1778,(R u63 (R u55 Z2823 55) 63),Z3958⟩,⟨(R u18 Z974 18),Z2052,(R u127 Z3062 127),Z4061⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1299 18),(R u109 Z2358 109),Z3595⟩,⟨(R u79 Z555 79),(R u32 Z1503 32),Z2667,Z3895⟩,⟨(R u32 Z797 32),Z1824,(R (R Z2907 u119 119) u128 128),Z4005⟩,⟨Z1063,(R u34 Z2122 34),(R Z3123 u128 128),Z4096⟩⟩,⟨⟨Z342,(R (R Z1364 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3688⟩,⟨Z613,(R Z1549 u96 96),Z2731,Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),(R Z2963 u105 105),Z4023⟩,⟨(R u82 Z1109 82),(R (R Z2217 u105 105) u111 111),(R (R Z3201 u61 61) u64 64),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1184 32),Z2256,Z3395⟩,⟨(R u1 Z421 1),Z1414,(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨(R u109 Z663 109),(R u98 Z1732 98),Z2794,Z3943⟩,⟨Z948,Z2021,Z3013,Z4046⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4162,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),Z3524⟩,⟨(R u79 Z539 79),(R (R Z1471 u31 31) u61 61),Z2635,Z3861⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1791,Z2859,Z3982⟩,⟨(R u82 Z997 82),Z2056,(R (R Z3092 u59 59) u64 64),Z4079⟩⟩,⟨⟨Z304,(R u82 Z1319 82),(R u109 Z2363 109),Z3615⟩,⟨Z562,Z1510,Z2680,Z3901⟩,⟨(R u79 Z808 79),(R u98 Z1829 98),(R Z2911 u128 128),Z4010⟩,⟨Z1070,(R u98 Z2154 98),(R u127 Z3154 127),Z4100⟩⟩,⟨⟨(R u79 Z346 79),(R Z1389 u95 95),Z2476,Z3722⟩,⟨Z624,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2748 u119 119),Z3922⟩,⟨(R u18 Z890 18),(R u55 Z1964 55),Z2968,Z4028⟩,⟨(R u82 Z1119 82),Z2223,Z3223,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u55 Z1136 55),Z2231,(R Z3229 u128 128)⟩,⟨Z383,(R u32 Z1395 32),(R (R Z2486 u111 111) u128 128),Z3760⟩,⟨(R u109 (R u79 Z648 79) 109),(R u34 (R u1 Z1663 1) 34),Z2753,Z3928⟩,⟨(R u82 Z903 82),(R (R Z2006 u101 101) u111 111),Z2991,Z4033⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1199 32),Z2262,Z3452⟩,⟨(R u65 Z443 65),Z1436,Z2598,Z3830⟩,⟨Z699,(R u98 Z1740 98),(R u63 (R u55 Z2808 55) 63),Z3949⟩,⟨Z962,Z2040,(R u127 Z3049 127),Z4052⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4167,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1264,Z2341,Z3574⟩,⟨(R u79 Z545 79),(R Z1496 u95 95),(R Z2643 u119 119),Z3873⟩,⟨Z790,Z1799,(R u55 Z2866 55),Z3993⟩,⟨(R u82 Z1011 82),Z2062,Z3101,Z4086⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1329 82),Z2369,Z3620⟩,⟨Z591,Z1533,Z2696,Z3907⟩,⟨Z818,Z1850,(R (R Z2935 u59 59) u61 61),Z4015⟩,⟨(R u18 Z1077 18),Z2174,(R u127 Z3165 127),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4137,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1161,Z2242,Z3325⟩,⟨Z393,(R u32 Z1401 32),Z2537,Z3765⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1689 65) 98),Z2776,Z3934⟩,⟨(R u82 Z910 82),Z2011,Z2997,Z4038⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,Z1214,Z2268,Z3491⟩,⟨Z471,(R Z1445 u96 96),Z2622,Z3841⟩,⟨Z721,Z1751,(R u63 (R u55 Z2817 55) 63),Z3955⟩,⟨Z967,Z2046,(R u127 Z3056 127),Z4058⟩⟩,⟨⟨Z262,Z1288,Z2349,Z3589⟩,⟨(R u79 Z550 79),Z1500,Z2652,Z3878⟩,⟨(R u32 Z794 32),(R u34 Z1811 34),Z2901,Z3999⟩,⟨Z1051,(R Z2086 u45 45),(R Z3119 u128 128),Z4093⟩⟩,⟨⟨Z336,Z1341,Z2375,Z3639⟩,⟨Z598,Z1546,(R u55 Z2701 55),Z3913⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),(R Z2959 u105 105),Z4020⟩,⟨(R u18 Z1094 18),(R (R Z2196 u47 47) u59 59),(R (R Z3198 u61 61) u64 64),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4141,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2253,Z3337⟩,⟨Z406,(R u32 Z1411 32),(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨(R u79 Z658 79),(R u34 (R Z1729 u2 2) 34),Z2787,Z3938⟩,⟨Z917,Z2018,Z3007,Z4043⟩⟩,⟨⟨⟨Z176,Z4159,Z176,Z176⟩,Z1227,Z2273,Z3500⟩,⟨Z522,Z1464,Z2629,Z3858⟩,⟨(R (R u79 Z772 79) u111 111),Z1780,(R u63 (R u55 Z2824 55) 63),Z3959⟩,⟨(R u18 Z981 18),Z2053,(R u127 Z3063 127),Z4062⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),(R u109 Z2359 109),Z3596⟩,⟨(R u79 Z556 79),(R u32 Z1504 32),Z2670,Z3896⟩,⟨(R u79 Z804 79),(R u98 Z1826 98),(R Z2908 u119 119),Z4006⟩,⟨Z1064,(R u34 Z2125 34),(R u127 Z3151 127),Z4097⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1366 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3697⟩,⟨Z615,(R Z1550 u96 96),Z2733,Z3917⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),(R Z2964 u105 105),Z4025⟩,⟨(R u82 Z1113 82),(R (R Z2219 u105 105) u111 111),Z3208,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1187 32),Z2257,Z3399⟩,⟨(R u1 Z423 1),Z1423,(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨(R u109 Z664 109),(R u98 Z1735 98),Z2795,Z3944⟩,⟨Z950,Z2026,Z3015,Z4047⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4163,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1236,(R (R u109 (R Z2325 u105 105) 109) u111 111),Z3525⟩,⟨Z541,(R (R Z1473 u31 31) u61 61),Z2636,Z3863⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1792,(R u55 Z2860 55),Z3984⟩,⟨(R u82 Z998 82),Z2057,(R (R Z3093 u59 59) u64 64),Z4080⟩⟩,⟨⟨Z307,(R u82 Z1322 82),(R u109 Z2364 109),Z3616⟩,⟨Z565,(R u32 Z1513 32),Z2681,Z3902⟩,⟨(R u79 Z810 79),(R u98 Z1836 98),Z2912,Z4011⟩,⟨Z1071,(R u98 Z2157 98),(R u127 Z3161 127),Z4101⟩⟩,⟨⟨Z369,(R Z1390 u95 95),Z2479,Z3724⟩,⟨Z626,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2749 u101 101) u119 119),Z3923⟩,⟨(R u18 Z891 18),(R u55 Z1977 55),Z2977,Z4029⟩,⟨(R u82 Z1120 82),Z2224,(R Z3224 u128 128),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u55 Z1142 55),Z2233,(R u127 Z3253 127)⟩,⟨Z384,Z1397,Z2488,Z3762⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),Z2761,Z3929⟩,⟨(R u82 Z906 82),(R (R (R Z2008 u101 101) u111 111) u119 119),Z2992,Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1202 32),Z2265,Z3456⟩,⟨(R u65 Z446 65),Z1440,(R u55 Z2600 55),Z3833⟩,⟨Z713,(R u98 Z1742 98),(R u63 (R u55 Z2811 55) 63),Z3950⟩,⟨Z963,Z2042,(R u127 Z3050 127),Z4053⟩⟩,⟨⟨(R u65 Z237 65),Z1277,Z2343,Z3575⟩,⟨Z546,(R Z1497 u95 95),(R Z2645 u119 119),Z3874⟩,⟨(R u32 Z791 32),(R u34 Z1800 34),(R u55 Z2869 55),Z3994⟩,⟨Z1023,Z2063,Z3105,Z4090⟩⟩,⟨⟨Z332,(R u82 Z1331 82),Z2370,Z3632⟩,⟨Z595,Z1535,Z2697,Z3909⟩,⟨Z821,Z1905,(R (R Z2938 u59 59) u61 61),Z4016⟩,⟨(R u18 Z1082 18),(R (R Z2191 u47 47) u59 59),(R u127 (R u109 Z3166 109) 127),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4138,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1167,Z2243,Z3327⟩,⟨Z395,Z1403,Z2538,Z3773⟩,⟨(R u109 Z654 109),(R u98 (R u65 Z1695 65) 98),Z2781,Z3935⟩,⟨(R u82 Z912 82),Z2013,Z2998,Z4039⟩⟩,⟨⟨⟨Z146,Z4156,Z146,Z146⟩,Z1215,Z2269,Z3495⟩,⟨(R Z484 u2 2),(R Z1446 u96 96),Z2623,Z3848⟩,⟨Z723,Z1764,(R u63 (R u55 Z2820 55) 63),Z3956⟩,⟨Z970,Z2047,(R u127 Z3057 127),Z4059⟩⟩,⟨⟨Z275,(R u18 Z1290 18),(R u109 Z2356 109),Z3591⟩,⟨(R u79 Z551 79),(R u32 Z1501 32),Z2655,Z3879⟩,⟨Z795,(R u34 Z1813 34),Z2904,Z4000⟩,⟨Z1052,(R Z2089 u45 45),(R Z3120 u128 128),Z4094⟩⟩,⟨⟨(R u79 Z340 79),Z1344,Z2435,Z3641⟩,⟨Z608,(R Z1547 u96 96),(R u55 Z2704 55),Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),Z2960,Z4021⟩,⟨(R u82 Z1103 82),Z2204,(R (R Z3199 u61 61) u64 64),Z4111⟩⟩⟩,⟨⟨⟨⟨Z88,Z4142,Z88,Z88⟩,(R (R Z1181 u95 95) u119 119),Z2254,Z3339⟩,⟨(R u1 Z408 1),(R u32 Z1412 32),(R u34 (R u18 Z2560 18) 34),Z3795⟩,⟨(R u109 (R u79 Z659 79) 109),(R u98 Z1730 98),Z2788,Z3939⟩,⟨Z922,Z2019,Z3010,Z4044⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4160,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1229 u96 96),Z2275,Z3505⟩,⟨Z528,(R (R Z1469 u31 31) u61 61),Z2630,Z3859⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1789,(R u63 (R u55 Z2826 55) 63),Z3960⟩,⟨(R u18 Z983 18),Z2054,Z3068,Z4063⟩⟩,⟨⟨(R Z299 u66 66),Z1311,(R u109 Z2361 109),Z3613⟩,⟨(R u79 Z557 79),Z1506,Z2678,Z3899⟩,⟨(R u79 Z805 79),(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),Z4007⟩,⟨Z1065,(R u34 Z2134 34),(R u127 Z3152 127),Z4098⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1367 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3716⟩,⟨Z616,(R u32 Z1617 32),Z2744,Z3918⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1955 u101 101),Z2965,Z4026⟩,⟨(R u82 Z1114 82),(R Z2221 u111 111),Z3220,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1190 32),Z2258,Z3413⟩,⟨(R u1 Z424 1),Z1424,(R u98 (R u82 Z2586 82) 98),Z3816⟩,⟨Z671,(R u98 Z1736 98),Z2802,Z3945⟩,⟨Z952,Z2029,Z3016,Z4048⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4164,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,(R (R u109 (R Z2326 u101 101) 109) u111 111),Z3553⟩,⟨Z542,Z1490,Z2640,Z3864⟩,⟨Z777,Z1794,(R u55 Z2862 55),Z3986⟩,⟨(R u82 Z1000 82),Z2059,(R (R Z3094 u59 59) u64 64),Z4081⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1323 82),(R u109 Z2365 109),Z3617⟩,⟨Z574,(R u32 Z1515 32),Z2682,Z3904⟩,⟨(R u79 Z812 79),(R u98 Z1837 98),Z2922,Z4012⟩,⟨Z1072,(R u98 Z2158 98),(R u127 (R u109 Z3162 109) 127),Z4102⟩⟩,⟨⟨Z377,(R Z1392 u95 95),(R (R Z2482 u111 111) u128 128),Z3756⟩,⟨(R u79 Z645 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2750 u101 101) u119 119),Z3924⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1980 u47 47),Z2978,Z4030⟩,⟨Z1129,Z2228,(R Z3225 u128 128),Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
