import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s1313607 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 614467) (lf 13208400238713586335782) (lf 15369207836)) (node (lf 9731956873) (lf 8634058123378647646346) (lf 136905641320661) (lf 12483076154)) (node (lf 120409073901723) (lf 8043744303020015894674) (lf 3522847) (lf 16242221170)) (node (lf 129204361715851) (lf 1794139) (lf 3506545) (lf 129204361715851))) (node (node (lf 13355786375) (lf 1876181) (lf 136905372803241) (lf 126454441230366)) (node (lf 1237015) (lf 12322848423588720623686) (lf 113643749955258445950943320) (lf 15705071722)) (node (lf 10671571094) (lf 65426915254355) (lf 3350935) (lf 16913399920)) (node (lf 1974417) (lf 53332555816989) (lf 3441023) (lf 1974417))) (node (node (lf 11476787339) (lf 118211393151111) (lf 139104396091627) (lf 1876131)) (node (lf 14429642899) (lf 53331750412305) (lf 1925307) (lf 136353267253326)) (node (lf 811043) (lf 1777753) (lf 3359063) (lf 811043)) (node (lf 1482901) (lf 6376087639) (lf 126453501706256) (lf 1482901))) (node (node (lf 87420906365067) (lf 15638143177) (lf 13651122103080490647634) (lf 119858445107246)) (node (lf 50029725442067) (lf 132506252353737) (lf 8657969249) (lf 131956025983066)) (node (lf 15503532199) (lf 123709622509769) (lf 3490145) (lf 15503532199)) (node (lf 1532083) (lf 15101264080) (lf 15369175064) (lf 1532083)))) (node (node (node (lf 1597575) (lf 1663171) (lf 128108608413863) (lf 133051376877596)) (node (lf 3422773267) (lf 6241787981) (lf 139104933028021) (lf 131953878499386)) (node (lf 14832345237) (lf 5973385299) (lf 3359023) (lf 2064613)) (node (lf 1433647) (lf 12765570287955625000986) (lf 3277173) (lf 1433647))) (node (node (lf 11208417415) (lf 56630151028807) (lf 1925227) (lf 136350046027806)) (node (lf 47830836371475) (lf 114912858300615) (lf 16712106216) (lf 16643981379)) (node (lf 18144022470681) (lf 103367511432038939215151174) (lf 3260741) (lf 18144022470681)) (node (lf 12148170899) (lf 139103322218715) (lf 83572547584016) (lf 12148170899))) (node (node (lf 13624500363) (lf 8486466154191170060422) (lf 1135039063399366860) (lf 16107044899)) (node (lf 14429642887) (lf 62128917192721) (lf 2072821) (lf 14362124374)) (node (lf 1859747) (lf 66526963769431) (lf 3490135) (lf 1859747)) (node (lf 1458342) (lf 6376054815) (lf 136349106503696) (lf 1458342))) (node (node (lf 113810124972175) (lf 50033081294923) (lf 16443662515) (lf 126455514972206)) (node (lf 32437673615371) (lf 8855446076609772716176) (lf 3293443) (lf 15369764960)) (node (lf 8486285992611741450374) (lf 119311441666201) (lf 3408231) (lf 8486285992611741450374)) (node (lf 1532061) (lf 8929278099347788546210) (lf 133051108442136) (lf 1532061)))) (node (node (node (lf 1335443) (lf 1646787) (lf 127008761233574) (lf 95668115193886)) (node (lf 10403111059) (lf 14832771277) (lf 8121147495) (lf 13826023502)) (node (lf 18144022454287) (lf 16443416787) (lf 3506479) (lf 136354877866086)) (node (lf 11142112669538808283150) (lf 14832853195) (lf 3424633) (lf 11142112669538808283150))) (node (node (lf 900812294652502150) (lf 56630151012359) (lf 1630361895557480490) (lf 12482723875)) (node (lf 87421443301511) (lf 936862535504150670) (lf 2072819) (lf 117661569302606)) (node (lf 53328528793625) (lf 119311441748167) (lf 3211591) (lf 53328528793625)) (node (lf 16308920467) (lf 139103322218701) (lf 95667175669776) (lf 16308920467))) (node (node (lf 43431850270727) (lf 5973352521) (lf 1657395039200706640) (lf 16644333688)) (node (lf 118757524684948) (lf 123709085573321) (lf 1056887) (lf 131955757547606)) (node (lf 1876137) (lf 53332287332377) (lf 3440987) (lf 1876137)) (node (lf 1531963) (lf 106390194929471084095537232) (lf 10939990040) (lf 1531963))) (node (node (lf 96217938911367) (lf 58829979607051) (lf 16309313715) (lf 136351119769646)) (node (lf 87421711769739) (lf 63228026216531) (lf 3547567) (lf 133055940280416)) (node (lf 1384585) (lf 136903762026649) (lf 3391851) (lf 1384585)) (node (lf 2072733) (lf 1876195) (lf 10940022812) (lf 2072733)))) (node (node (node (lf 4764852231) (lf 1745097) (lf 132506789404873) (lf 117658348077086)) (node (lf 14161240211) (lf 1695823) (lf 7986798679) (lf 15033983072)) (node (lf 86441664369572614550765582) (lf 14564368533) (lf 3473723) (lf 136355146301546)) (node (lf 1433745) (lf 990912328639266970) (lf 3416479) (lf 1433745))) (node (node (lf 5033385995) (lf 118211393167559) (lf 1941613) (lf 14362001443)) (node (lf 118207768879239) (lf 1712209) (lf 1990891) (lf 126457662455886)) (node (lf 53328528777233) (lf 118761685926086) (lf 3440975) (lf 53328528777233)) (node (lf 7852204085) (lf 6510338139) (lf 117657408552976) (lf 7852204085))) (node (node (lf 25840603750411) (lf 13490512009) (lf 1990771) (lf 11677491246)) (node (lf 17044376608787) (lf 123709085573265) (lf 778303) (lf 123159932829786)) (node (lf 56628003282983) (lf 103972048106303450790821912) (lf 3375457) (lf 56628003282983)) (node (lf 1414164371814629402) (lf 123709890961617) (lf 113259898847256) (lf 1414164371814629402))) (node (node (lf 6420178585566483398790) (lf 120410282221707) (lf 66528306159701) (lf 113262180548666)) (node (lf 102815008776339) (lf 133605092925651) (lf 3408159) (lf 15704342629)) (node (lf 32438747488267) (lf 9150593986187843240136) (lf 3375473) (lf 32438747488267)) (node (lf 4228341791) (lf 1892455) (lf 113260167282716) (lf 4228341791))))) (node (node (node (node (lf 1138823) (lf 680003) (lf 13208400238713586106406) (lf 126454307012636)) (node (lf 14026940559) (lf 1679437) (lf 136905641320629) (lf 15369453626)) (node (lf 8043618171440365453450) (lf 8929188018558074372242) (lf 3178789) (lf 16643981413)) (node (lf 837765199679471754) (lf 51133398278171) (lf 3539313) (lf 837765199679471754))) (node (node (lf 10134610055) (lf 1026937276964864194) (lf 8855486620552901755048) (lf 128653464518686)) (node (lf 47830433718291) (lf 12322848423588720623630) (lf 113643749955258445145505848) (lf 16107044931)) (node (lf 10671571086) (lf 48934106587159) (lf 3178821) (lf 136355683172466)) (node (lf 131953073651856) (lf 53332555767837) (lf 3473791) (lf 131953073651856))) (node (node (lf 13624270987) (lf 127008023044231) (lf 132507057873101) (lf 15436374118)) (node (lf 10671546503) (lf 62127843434513) (lf 1794235) (lf 16913121358)) (node (lf 1368227) (lf 53332287348821) (lf 3408215) (lf 1368227)) (node (lf 2007221) (lf 6376087631) (lf 128652524994576) (lf 2007221))) (node (node (lf 113809185431691) (lf 14564270217) (lf 13651122102529593851954) (lf 123156980039726)) (node (lf 50031738724379) (lf 123709085524113) (lf 3162371) (lf 133055537627226)) (node (lf 11745419399) (lf 136904298930391) (lf 3514795) (lf 11745419399)) (node (lf 1532059) (lf 1859683) (lf 126454038577176) (lf 1532059)))) (node (node (node (lf 1204363) (lf 1728707) (lf 127558852821190) (lf 136349911810076)) (node (lf 10134659219) (lf 14027432139) (lf 136905641074869) (lf 133053390143546)) (node (lf 990878240020267148) (lf 7852499029) (lf 3408175) (lf 128658296356966)) (node (lf 1360121175480811558) (lf 12765570287955624935450) (lf 3309941) (lf 1360121175480811558))) (node (node (lf 13355901063) (lf 56630687899719) (lf 59930565173323) (lf 16912728094)) (node (lf 47830836371463) (lf 114912858267791) (lf 16712106200) (lf 16644595832)) (node (lf 18144022470673) (lf 103367511432038939215151126) (lf 3293509) (lf 18144022470673)) (node (lf 16308936883) (lf 123709890977949) (lf 85771570872336) (lf 16308936883))) (node (node (lf 112709673787531) (lf 1646665) (lf 1974385) (lf 16107462768)) (node (lf 7895918115861830975622) (lf 123709085573325) (lf 2072813) (lf 15369683030)) (node (lf 10773348927599370633250) (lf 53332287348761) (lf 3178841) (lf 10773348927599370633250)) (node (lf 1458326) (lf 6375989279) (lf 16912613392) (lf 1458326))) (node (node (lf 96217938911371) (lf 58829979623499) (lf 134706483716275) (lf 128654538260526)) (node (lf 50029859659787) (lf 1728595) (lf 3326211) (lf 126458870415456)) (node (lf 1384615) (lf 136903762043033) (lf 3424615) (lf 1384615)) (node (lf 2072763) (lf 860261) (lf 136349643374616) (lf 2072763)))) (node (node (node (lf 1597587) (lf 1679555) (lf 1908841) (lf 102265185058846)) (node (lf 12013723795) (lf 14027432077) (lf 8121147479) (lf 14362001475)) (node (lf 17044242358287) (lf 14295916693) (lf 3522863) (lf 16913317990)) (node (lf 11745419407) (lf 14832853147) (lf 3449251) (lf 11745419407))) (node (node (lf 1138699) (lf 56630687883271) (lf 15906726115) (lf 12483584058)) (node (lf 10671562903) (lf 114363102478478) (lf 2072811) (lf 119860592590926)) (node (lf 53328528793617) (lf 119311441748119) (lf 3342663) (lf 53328528793617)) (node (lf 8929061900174174208146) (lf 123709890863261) (lf 102264245534736) (lf 8929061900174174208146))) (node (node (lf 25840603766799) (lf 14027399367) (lf 1657395039200673872) (lf 2064419)) (node (lf 118757524684936) (lf 132505178595529) (lf 1056863) (lf 133055269191766)) (node (lf 1876149) (lf 66526963769417) (lf 3473755) (lf 1876149)) (node (lf 34638576050203) (lf 106390194929471084095537184) (lf 95667712540696) (lf 34638576050203))) (node (node (lf 113810124955783) (lf 120410416455883) (lf 16309182643) (lf 16912859182)) (node (lf 120407194837147) (lf 63227757748243) (lf 3383707) (lf 136354475212896)) (node (lf 1908905) (lf 136904298930377) (lf 3457387) (lf 1908905)) (node (lf 16980025501) (lf 1908965) (lf 95667980976156) (lf 16980025501)))) (node (node (node (lf 4765048839) (lf 1876169) (lf 136904835915977) (lf 119857371365406)) (node (lf 14161436819) (lf 44535523139655) (lf 2039929) (lf 1876163)) (node (lf 86441664369572064459407374) (lf 16443482325) (lf 3506491) (lf 16913350762)) (node (lf 1974447) (lf 1810525) (lf 3359103) (lf 1974447))) (node (node (lf 9597722763) (lf 127007486189767) (lf 62129722712141) (lf 14362632278)) (node (lf 14429659287) (lf 53331750412365) (lf 1990875) (lf 128656685744206)) (node (lf 53328528744465) (lf 118761685926038) (lf 3457359) (lf 53328528744465)) (node (lf 1482931) (lf 6510338135) (lf 119856431841296) (lf 1482931))) (node (node (lf 25840603750407) (lf 14564335817) (lf 64329148555347) (lf 13087653934)) (node (lf 17044376608779) (lf 132505178595473) (lf 1720445434319323198) (lf 15369715802)) (node (lf 56628003266567) (lf 123709622509781) (lf 3408225) (lf 56628003266567)) (node (lf 1414164371814563866) (lf 123709823844560) (lf 117657945423896) (lf 1414164371814563866))) (node (node (lf 7600842263877932630150) (lf 129207314800843) (lf 13724904574675183108148) (lf 117660227125306)) (node (lf 120407194820755) (lf 133605361377491) (lf 3440927) (lf 15705350250)) (node (lf 58827831894059) (lf 8265118743802991411352) (lf 3441009) (lf 58827831894059)) (node (lf 4228243487) (lf 57731273482311) (lf 117658213859356) (lf 4228243487))))) (node (node (node (node (lf 1204359) (lf 811075) (lf 13208400238163494748198) (lf 128653330300956)) (node (lf 936828446616682632) (lf 5436448843) (lf 134706483601589) (lf 126456320278586)) (node (lf 1286173) (lf 8929206032956583854226) (lf 3244331) (lf 16644874360)) (node (lf 1053944578863022218) (lf 50033349713947) (lf 3391859) (lf 1053944578863022218))) (node (node (lf 11208351879) (lf 1630279) (lf 9150634525732254580904) (lf 131951999451166)) (node (lf 47830836387863) (lf 12322848423588720590862) (lf 136905641238745) (lf 16107724912)) (node (lf 10671538318) (lf 65426915254295) (lf 3195205) (lf 16913416306)) (node (lf 1466419) (lf 123709890978005) (lf 3506559) (lf 1466419))) (node (node (lf 11476885643) (lf 7896134315035445444742) (lf 139104396091597) (lf 15704342563)) (node (lf 118208171532423) (lf 62128917192781) (lf 1135040162709586106) (lf 119861129461846)) (node (lf 1400995) (lf 66526426882133) (lf 3424599) (lf 1400995)) (node (lf 12013854871) (lf 6376087583) (lf 131951059927056) (lf 12013854871))) (node (node (lf 87420906365063) (lf 15638012041) (lf 16443662563) (lf 11677769774)) (node (lf 32437673615379) (lf 132506252353681) (lf 3187075) (lf 136354072559706)) (node (lf 15503581351) (lf 123709622509721) (lf 3539297) (lf 15503581351)) (node (lf 12550824091) (lf 63229100089443) (lf 128653061865496) (lf 12550824091)))) (node (node (node (lf 1335435) (lf 1859779) (lf 127558852821158) (lf 16912711708)) (node (lf 10403094675) (lf 14832738507) (lf 9298262528114529304756) (lf 136351925076026)) (node (lf 1302559) (lf 14564368595) (lf 3440943) (lf 131956831289446)) (node (lf 1360121175480811534) (lf 12765570287405265141786) (lf 3252619) (lf 1360121175480811534))) (node (node (lf 13356032135) (lf 56630687948871) (lf 1630362445917470794) (lf 11677319203)) (node (lf 10268893331) (lf 113813078204559) (lf 16712007896) (lf 2064451)) (node (lf 53328528793629) (lf 103367511432038939215052822) (lf 3342661) (lf 53328528793629)) (node (lf 12550824083) (lf 139103322218709) (lf 86871082516496) (lf 12550824083))) (node (node (lf 1171471) (lf 5973286983) (lf 62129722695761) (lf 16241680498)) (node (lf 1253401) (lf 132505178595533) (lf 2072797) (lf 126458199326806)) (node (lf 1482915) (lf 66526426882073) (lf 3359067) (lf 1482915)) (node (lf 1360022) (lf 1843297) (lf 85772107743256) (lf 1360022))) (node (node (lf 113810124955787) (lf 58829979639883) (lf 134706483585203) (lf 131953073193006)) (node (lf 50031738740763) (lf 63227757764691) (lf 3482023) (lf 128657893703776)) (node (lf 11342766217) (lf 136904298930389) (lf 3457383) (lf 11342766217)) (node (lf 1482909) (lf 893029) (lf 16912678936) (lf 1482909)))) (node (node (node (lf 873787397950750854) (lf 1745091) (lf 66528037642343) (lf 13087522846)) (node (lf 14161207443) (lf 15906611405) (lf 7986896999) (lf 14362894422)) (node (lf 86441664369572614550798358) (lf 14832836821) (lf 3359035) (lf 131957099724906)) (node (lf 96218677297294) (lf 14698569931) (lf 3187075) (lf 96218677297294))) (node (node (lf 1812062219) (lf 98530627489893313900199942) (lf 15772442795) (lf 1597603)) (node (lf 118208171548823) (lf 114363102445710) (lf 2072795) (lf 123159127523406)) (node (lf 18143888220177) (lf 119311441649815) (lf 3359055) (lf 18143888220177)) (node (lf 1482805) (lf 139103322218653) (lf 13087408144) (lf 1482805))) (node (node (lf 43432789811215) (lf 14564270279) (lf 16175145169) (lf 2064547)) (node (lf 118757524668552) (lf 114912858284177) (lf 1056831) (lf 136353804124246)) (node (lf 125356406538402) (lf 53332287234073) (lf 3490139) (lf 125356406538402)) (node (lf 32439015923739) (lf 106390194929471084095471648) (lf 102264782405656) (lf 32439015923739))) (node (node (lf 113811198697607) (lf 129206509478091) (lf 1099011914909499570) (lf 12482797626)) (node (lf 120407060603027) (lf 63228026183699) (lf 3211535) (lf 16913268832)) (node (lf 15637749897) (lf 123709622395033) (lf 3244397) (lf 15637749897)) (node (lf 138550948823196) (lf 1941733) (lf 102265050841116) (lf 138550948823196)))) (node (node (node (lf 9597689991) (lf 1745101) (lf 136904835915945) (lf 123155906297886)) (node (lf 954862087250813074) (lf 44535523139599) (lf 66528306077785) (lf 15436636262)) (node (lf 87421577519247) (lf 14832803989) (lf 3522875) (lf 133057014022256)) (node (lf 1384593) (lf 53332555817045) (lf 3383707) (lf 1384593))) (node (node (lf 10403029131) (lf 127008023060679) (lf 62129722712109) (lf 14631067738)) (node (lf 10671546515) (lf 53331750412361) (lf 1990843) (lf 131955220676686)) (node (lf 319523) (lf 118761685827734) (lf 3490127) (lf 319523)) (node (lf 12148170901) (lf 6510338127) (lf 123154966773776) (lf 12148170901))) (node (node (lf 43433863667727) (lf 15638077641) (lf 65428660183123) (lf 113261375242286)) (node (lf 32437673631771) (lf 132506252353741) (lf 8658034801) (lf 126458467762266)) (node (lf 11745435815) (lf 136903762043093) (lf 3440993) (lf 11745435815)) (node (lf 11584834533905444192282) (lf 15101296856) (lf 119856968712216) (lf 11584834533905444192282))) (node (node (lf 7600842271574514024582) (lf 120410416439435) (lf 13724918087123332661300) (lf 119859250413626)) (node (lf 102815008776331) (lf 120410953375891) (lf 3473695) (lf 16107044965)) (node (lf 58827831861259) (lf 9150562459341049888920) (lf 3457393) (lf 58827831861259)) (node (lf 1432179320012783646) (lf 65427854647335) (lf 119857237147676) (lf 1432179320012783646))))) (node (node (node (node (lf 1335431) (lf 1630403) (lf 128108608643239) (lf 131951865233436)) (node (lf 1812127763) (lf 7315497035) (lf 139104933028053) (lf 128655343566906)) (node (lf 10537361557) (lf 1744981) (lf 3309867) (lf 2064485)) (node (lf 7315234859) (lf 12765570287955625001034) (lf 3424627) (lf 7315234859))) (node (node (lf 13355835527) (lf 47834058006599) (lf 9150666052578913616040) (lf 133051511095326)) (node (lf 47830433718279) (lf 12322848423038629232654) (lf 136905574121688) (lf 16241942642)) (node (lf 87421510402190) (lf 65426781003799) (lf 3227973) (lf 16913465464)) (node (lf 12550840499) (lf 123709890977997) (lf 3539327) (lf 12550840499))) (node (node (lf 13624369291) (lf 8486430125394151096454) (lf 1135037413930598604) (lf 15704809578)) (node (lf 14429708439) (lf 62128917192777) (lf 16980549853) (lf 123159664394326)) (node (lf 1466531) (lf 53332287348809) (lf 3473751) (lf 1466531)) (node (lf 11946737814) (lf 6376054863) (lf 133050571571216) (lf 11946737814))) (node (node (lf 96217938927759) (lf 1663051) (lf 16443662547) (lf 15369355310)) (node (lf 50029859659795) (lf 8855378520966094717072) (lf 3195139) (lf 16913219674)) (node (lf 15503515783) (lf 136903762043081) (lf 3359079) (lf 15503515783)) (node (lf 1532085) (lf 8634112179769926238370) (lf 131951596797976) (lf 1532085)))) (node (node (node (lf 1597579) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 10940039198)) (node (lf 12013707411) (lf 15906480331) (lf 8121147507) (lf 16912957498)) (node (lf 18144022454295) (lf 14832804051) (lf 3457327) (lf 133056342933606)) (node (lf 1360121175480778766) (lf 14832853203) (lf 3375481) (lf 1360121175480778766))) (node (node (lf 900812294115631238) (lf 47834057990151) (lf 1630362445917470762) (lf 11678277678)) (node (lf 118207768879251) (lf 114363102478534) (lf 136905574121688) (lf 2064579)) (node (lf 18144022437905) (lf 103367511432038389123694614) (lf 3162439) (lf 18144022437905)) (node (lf 16308986035) (lf 123709890928797) (lf 10939924496) (lf 16308986035))) (node (node (lf 17043571204103) (lf 7047028807) (lf 13577380161132188991568) (lf 16643981347)) (node (lf 84122707067016) (lf 114912858316945) (lf 16980549853) (lf 128657222615126)) (node (lf 1482921) (lf 66526963769429) (lf 3391835) (lf 1482921)) (node (lf 11946737814) (lf 53332555800657) (lf 86871619387416) (lf 11946737814))) (node (node (lf 113811198697611) (lf 50033081278475) (lf 16309313747) (lf 133052584837166)) (node (lf 87421711769747) (lf 63228026200147) (lf 3514795) (lf 131956428636256)) (node (lf 15637749927) (lf 123709622493337) (lf 3359083) (lf 15637749927)) (node (lf 2072757) (lf 958565) (lf 86871887822876) (lf 2072757)))) (node (node (node (lf 2617368583) (lf 1679561) (lf 136905372803303) (lf 113260301500446)) (node (lf 12013756563) (lf 14832738445) (lf 7986896983) (lf 14631329882)) (node (lf 86441664369572614550798350) (lf 16443449557) (lf 3391803) (lf 133056611369066)) (node (lf 1433769) (lf 14698569883) (lf 3219847) (lf 1433769))) (node (node (lf 2885804043) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 13825761358)) (node (lf 10268893319) (lf 113813011087502) (lf 2072763) (lf 15369617486)) (node (lf 53328528777241) (lf 118211661586583) (lf 3408207) (lf 53328528777241)) (node (lf 7852171315) (lf 9298154428528259072156) (lf 113259361976336) (lf 7852171315))) (node (node (lf 43433863553039) (lf 15638012103) (lf 132506990739664) (lf 102266258800686)) (node (lf 1269787) (lf 132506252353743) (lf 974911) (lf 16913186902)) (node (lf 1368103) (lf 66526963769369) (lf 3318163) (lf 1368103)) (node (lf 1414164371814629418) (lf 106390194929471083827036192) (lf 13087473688) (lf 1414164371814629418))) (node (node (lf 113811198828687) (lf 113813212455051) (lf 2007157) (lf 13087752250)) (node (lf 120407060603019) (lf 120410953392339) (lf 3359007) (lf 15436914790)) (node (lf 58827026571307) (lf 136904298930329) (lf 3285391) (lf 58827026571307)) (node (lf 4228341807) (lf 2007269) (lf 13087506460) (lf 4228341807)))) (node (node (node (lf 11208302727) (lf 1876173) (lf 136905372803273) (lf 15369224222)) (node (lf 954862087519248530) (lf 44535523106831) (lf 66528306077753) (lf 15704342595)) (node (lf 87421510402190) (lf 1761367) (lf 3309887) (lf 136355548954736)) (node (lf 1974441) (lf 53332555817037) (lf 3408255) (lf 1974441))) (node (node (lf 10403045515) (lf 127008023109831) (lf 13429734148748914294828) (lf 15033720928)) (node (lf 118208171532435) (lf 62128917192783) (lf 1925339) (lf 133054732320846)) (node (lf 352291) (lf 118211594469526) (lf 3539279) (lf 352291)) (node (lf 16443154611) (lf 6510338079) (lf 15369109520) (lf 16443154611))) (node (node (lf 81605370651179753903570950) (lf 14027399305) (lf 65428660052019) (lf 117659421818926)) (node (lf 50029859676187) (lf 123709085556881) (lf 8658034785) (lf 128657491050586)) (node (lf 11342766215) (lf 119311441764505) (lf 3473761) (lf 11342766215)) (node (lf 12550824091) (lf 15101296848) (lf 123155503644696) (lf 12550824091))) (node (node (lf 1187857) (lf 129206509461643) (lf 139104933028083) (lf 123157785346106)) (node (lf 120407194820747) (lf 133605092909203) (lf 3490079) (lf 16108003440)) (node (lf 90067113590792198824411146) (lf 9150593986187708924056) (lf 3482023) (lf 90067113590792198824411146)) (node (lf 581699) (lf 13208400238713586335814) (lf 123155772080156) (lf 581699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca615f83bd0541 0x8160ff820507fd 0x50609e81410801 0xaca395c25b0445) (w 0xffa396c2b704a6 0x16742b3472f8922 0x13de2ce84f68e63 0x1cce37584150de5)) (q (w 0x179a39ac3570bc5 0x1cde38f86ef06ae 0x1cd638887350dd5 0xdfa2c8c5930b21) (w 0xda4111473984b6 0x14262ce850886d3 0x12822aec5930ab9 0x156239dc4150922))) (q (q (w 0x1cfe08c873d89ee 0x13ce279859b09b5 0x166a3a0c59d0ab1 0x136c2ac87438b3a) (w 0x14523a3c3d70e8b 0x170228ac5590b3a 0x15b23a4c70d0592 0x1d36202874b89da)) (q (w 0x1d0e26d87430b1d 0xad23a7c16f084d 0xa2c39547518046 0x15e23aac2b50ea7) (w 0x9dc11147578b3a 0x1d6e27885008eb3 0x1d7637083a10c0d 0x169a3afc5a509b5)))) (q (q (q (w 0x140628084db09e2 0x1d86287857f09f9 0xf5a3b1c2250569 0x1b323b2c2c90276) (w 0x1b123b3c4910926 0x1b523b4c3b90776 0x1d9e3b387110932 0x1da436383c10db1)) (q (w 0x1dae07681168ed3 0x186a3aac755056d 0x18723b6c3b9077e 0x1db63b686d9078a) (w 0x49a3b7c17b0319 0x9dc1574771818e 0x1dd600f80308ee7 0x1dde129825b0679))) (q (q (w 0x1de6016823d02d1 0x115a2b3c7570acd 0xb5c1f044418882 0x197c05a81208ef7) (w 0x2cc090477d8c22 0x1a5431d80148eff 0x1e0e2b185608f03 0x12ba29dc57f0a75)) (q (w 0xfcc1fb870506ee 0x1e1617083e0895f 0x144429ec5630a79 0x1e2639e83d48f0f) (w 0x15323c5c3c10c35 0x1e362ac854d8b3a 0x145a3c7c4ef0a35 0x1e4e27c87918b32))))) (q (q (q (q (w 0x523c7c78f0aa9 0x1b5a31ec6970c7a 0x523cac6e70782 0x523cbc6550d5e) (w 0x5234cc63f0d32 0x88a319c6770c66 0xf841d883ad05a2 0x8fc157479987ba)) (q (w 0x16862d084da8f37 0xec43cec2cb07bd 0x1e641ba836f0446 0xec41d682228f3f) (w 0xd7e1af83688f43 0xda633080770d65 0x1e8e1e183c70d89 0x1b2c34a879f0d61))) (q (q (w 0x1aca3d2c3c10786 0x143a3d3c63d00da 0x1b435a450f89da 0x1b400a47a98d32) (w 0xeec34a863b0d62 0xf1c36347ab8f52 0x1eae3d587ad877a 0x1b5a3d7c2cb0445)) (q (w 0x1ac23d8c62b0792 0x18623d9c6170792 0x1ece3d983cb078e 0x1ed636583c10db5) (w 0x190611186410029 0x13ec3dbc5930a89 0x15023dcc32d09f7 0x13c42c145418b3a)))) (q (q (q (w 0x15fc2d147bb88a6 0x1efe05980ce8f7b 0x63c3e0c4f10a25 0x14e63db85388f87) (w 0xf523e2c4ef09fd 0x5523e3c4ef0ac2 0x19540aa47c9832e 0x13bc28846558e12)) (q (w 0x19ca277c4ff031e 0x5523e5c655032e 0x83a31dc6cb0c76 0x124c34647cd8a46) (w 0x1ac09147cf8cf6 0x1f4e23f84aa8fa3 0x1f561e483bb0c39 0x73a3ebc2fd0675))) (q (q (w 0x18f23ecc143028e 0x1f6e08080fd01f2 0x1f76103820b067d 0x14d23efc077024d) (w 0x1f8e2ac87e18b3a 0x150c3f2c5990a9d 0x1fa611f82b48fcf 0x1bca3f5c53b09f9)) (q (w 0x5523f6c4dd09c2 0x151a31fc63f0dd2 0x151e19684030e96 0x12b40e1817302a9) (w 0x51c0e4474b8956 0x12bc3a587ef8286 0x27a257c49b06ee 0x4260e0831d0212)))))) (q (q (q (q (q (w 0xad4157804300f1 0xc76103824880f3 0x1d2e30f83c90d95 0xabc104828d0445) (w 0x6ec0e447f187be 0x1ee63dc81188fe7 0x4223fac2cb0fe1 0x34c1ee808b8116)) (q (w 0x7e432b410981aa 0x7dc30947f78c22 0x1f223fbc7f703f6 0x1fbe3f781650fe6) (w 0x7040468107013d 0x1efc08481210632 0xf2c30841078166 0x1e2c30c41098cba))) (q (q (w 0xf241e286c48f17 0xf2434a478b8f16 0x5940ca47bf8c2a 0xacc12480490ff3) (w 0x10423fdc06f056a 0x100a3fec207041a 0x1ffe3108625082a 0x10543ff856708a5)) (q (w 0x522b3c6210c4a 0x523ffc62f0cb6 0x523ecc7dd0fb2 0x186231bc6910c6e) (w 0x1f563ea86c7077e 0x200631383e50c45 0x159a04fc1bd013d 0x4622b3c6290922)))) (q (q (q (w 0x200e0fd818f0ec2 0x6ca0b4c14302d1 0x1b4a402c1bf08d2 0x180a403c499092a) (w 0x2026342862101ba 0x13fc2d2c5630b49 0x1406280811889ff 0x1fb437784df0e3d)) (q (w 0xfcc1fb84a88fdb 0x20360d681ca9017 0x19c2276c4ed0af9 0xba22bec65f0692) (w 0x15ba174c219043a 0x5ec0ed456f8b3a 0x161e2c985868b3b 0x203e06280bf0029))) (q (q (w 0x1b62408c3f5088d 0x138a409c6b50786 0x428188158b2a 0x1cc3d4414b8296) (w 0x16162cc85848a07 0x240bc263005d 0xc72271c4e509c6 0xac15a44e584a6)) (q (w 0x206e0b181949033 0xaca40ec0fb0d31 0x9f4272c2b709ca 0x145c2cc850a903f) (w 0x1a340bd86708a2f 0xee41de86b29043 0xb4c11148139026 0x13c6278851c9047))))) (q (q (q (q (w 0x1ac228ec0730249 0x114a412c6b50776 0x1d5c29a48278592 0x11402081228a6b) (w 0x1d5e3d688248083 0x15c23d6c19b0c49 0xef431b45718b32 0x13c40eb48258d32)) (q (w 0x20ae20c84569053 0x1cc3d483b90f4d 0xf6a3d3c8130532 0x1dc3ff47a985ae) (w 0x6940e5482d80e6 0x8e41ad8222905f 0xcf2418c33f0676 0xcf2419c3610472))) (q (q (w 0xc3418783db0552 0xaa641988310446 0xada2b5c5930ad5 0xe9c1114593847e) (w 0xa4016833e906b 0x20e618a8222906f 0x20ee14887770676 0xaba41ec0770565)) (q (w 0x5cc212483f8472 0xd84111442588ae 0x90419f484186b6 0x21161b982229087) (w 0xcf2423c1a5039d 0xc3c11148499082 0x21361d288349097 0x12b2427c4130959)))) (q (q (q (w 0x6040ca485182e6 0x1ebe16887ae8303 0xac2429c4b50d5d 0xada42ac2d900d2) (w 0xb5c157485780ee 0x216e06387dc90b3 0x1a52289c7bb0a25 0x1a5c1e087bb90b6)) (q (w 0x18f41e0878090b7 0x217e04b81ca90bb 0x52430c0bd0242 0x1b6a2e8c5d70ba2) (w 0x2122ebc6b70786 0x218e030819d0062 0x83c00088150a45 0x205618783dc8a47))) (q (q (w 0x219631e83c30c6d 0x482433c2e10445 0x1840914869818e 0xf8414883dc90d7) (w 0x85c10e837d10db 0x1acc1e086b090df 0x24409248718f46 0xf1c35b48738246)) (q (w 0x2f409046cb8d96 0x1e0243bc0fb10eb 0xf7243cc637078e 0x1b3a43dc3df04b6) (w 0x16da43ec6bb078e 0x18da43fc5b9078e 0xf1c32f48818186 0xf1c35e48838cba))))))) (q (q (q (q (q (q (w 0x214c42d48858da2 0x197c1e0866090a7 0x1b441e086e090b7 0xf9e1f883e6910f) (w 0xf5a444c2550489 0x158c2c0488b8592 0x45439e83d28b03 0xf240528114911b)) (q (w 0x22460d481ca911f 0x166427c47c98f92 0x224e0b281c88b33 0xf4a44ac2df07bd) (w 0x1f942cf48978e8a 0x226e26d83871133 0x9a6134826f0a45 0x118a137c295088d))) (q (q (w 0xf420eac43103aa 0x111e15f82a30fc6 0x8601082590061 0x1f8e07681f90229) (w 0x1f8c2a7c5990a9d 0x88a2ccc0ed0716 0x211244ec37506de 0xb74433484586da)) (q (w 0x9be137845690cf 0xe1c2b9857f0aa5 0xc122b9c26d0862 0xf5a2bfc4bf0972) (w 0x37408a489f8e7a 0x1732451c1f91143 0xcfa452c5a90256 0x5ac0ca48a7847e)))) (q (q (q (w 0xad401280789153 0x11c01f82b29157 0xe243c683d2915b 0x136c27f81168f1b) (w 0x15862c0856089ff 0xf4a2c0c0f30245 0x17ca2a2c5450aba 0x4c409b861101e2)) (q (w 0x22be1ab83d28abb 0x174a458c16b02d1 0x16942a448b38262 0x167c26d45a589b6) (w 0x14b6296820e8b3f 0x1cbc26d87bd0ad9 0xf422b6c66d082a 0x15222cdc59b0e82))) (q (q (w 0x13c42d345498ac6 0x1d0626d81dd0e5f 0x184239ec73d0229 0x32419d47bd8242) (w 0xacc01382ae916b 0x113c2b083d0916f 0x1ca429a844e8ac3 0x58420648b9857e)) (q (w 0x22d412383389177 0xabc45b8248916b 0x22f61b184aa8493 0x5a23a1c7430e75) (w 0x22fe0e481cb0052 0x12aa45dc41d1175 0x4cc30848c18622 0x23160d085b09187))))) (q (q (q (q (w 0x149c10748c78266 0x103401682448a4f 0x1d3c20842458816 0x105c253474f8816) (w 0x22ce45986109193 0x18bc00a880f015e 0x3b40ee40af8cb6 0x203e25886728c5f)) (q (w 0x108a465c2750491 0x233e25688cd82de 0xce419f80bb06fd 0x14ae295820e91a3) (w 0x136a469c3631169 0x158c2aa459b8b36 0x158e39784da8aab 0x19b228ac51503b9))) (q (q (w 0x12442b6472f8e86 0x1244397456d8cd2 0x2cc092472f8cd2 0x235606181248e87) (w 0xe222b1c56303b1 0xf8244cc4db1132 0xa8246bc3df062a 0x8fc19c48d9845a)) (q (w 0x237620b845691b7 0xa9246fc055022d 0x5b43ba48e1844a 0x27e047809e8eeb) (w 0x6ca1f3c14907cd 0x82c18041b3828e 0xfde1fb848c8603 0xc121f4c14907d1)))) (q (q (q (w 0x5140c143058416 0x6160a281848307 0x91a181c20b0605 0x8241404247840e) (w 0x123610487528503 0x109a211c3f30845 0xfd4224442787e6 0x1d4e0a388048893)) (q (w 0x20b23d3c7a70ed9 0x81c444480580da 0x15fe105857e905b 0x1cea3bcc1430ef1) (w 0xfbc23d473b89ba 0x8de0ff823688f7 0x10fa23ec3ef08f9 0x4fc0bf43ed87da))) (q (q (w 0x8d60ff823482ff 0x1f8a21fc7ab0fa9 0x1ac0c047ab878a 0x1d9627087648303) (w 0x20ea3eac4e11115 0x443e447e38fba 0x111e27084468f93 0x1fea41dc4e11171)) (q (w 0x1f7441847fb801e 0x80610082689063 0x1e32134c4e10ac1 0x159c31043b98772) (w 0x159e10b87f48ac3 0x1eaa154c7dd0551 0x13a4000478d825e 0x13ae275800089d3)))))) (q (q (q (q (q (w 0x7f2000c4e70001 0x149410741fd8a3e 0x83e294820e89cf 0x136a28fc5a709b5) (w 0x165429744db8b46 0x62cb80008a4b 0x149a273c59709cd 0x15dc10745278b1a)) (q (w 0x13a62ab84e8841f 0x13aa294c5570a55 0x50c00a44eb8a42 0x5360a680148287) (w 0x520a4c1490029 0x51c00a4145828a 0x14863078014828f 0x52295c6430029))) (q (q (w 0x192c00a452f8c9a 0x15de2f880148aaf 0x522c6c6510029 0x16bc00a45958c8e) (w 0x1e0038154802b 0x552006c00d02a9 0x18d40aa40118022 0xf9e10683e682ab)) (q (w 0x5221f4c3f107d1 0x1a6c0aa4149841a 0x148630a852082ab 0x14ba295c69d0a55) (w 0x1a942ab452f8d4e 0x15de2fb85768aaf 0x16522c6c6ab0b19 0x16d400a45958d42)))) (q (q (q (w 0x165e0fb859c802b 0x1662223c3bd088d 0xc3fd4599878a 0x159e10f85668b47) (w 0x7322d3c26d11b1 0x204421245af804a 0x17c607181d88b6b 0x51a2fbc0c70c21)) (q (w 0x72a307c00d000e 0x190e04a86358136 0x72c0e480c31161 0x192e19981ca8c8f) (w 0x19361ef83b303e9 0x1092328c2730491 0x10c140469b888a 0x115a34ec2b5055e))) (q (q (w 0x2a427546ab9022 0x42a054c1190156 0xee07881230076 0xf7a055c2f911b5) (w 0x25418047f585ae 0x30c0b381cc8ff7 0x4400387fe9113 0x40a45cc00d1117)) (q (w 0x37c44748d9800a 0x31c059886e91c7 0x6c405e81ca91cb 0x23a60a781f491cf) (w 0x1ffa475c41704dd 0xcea476c0c10192 0x5ac0e448ef8176 0xbfe17f833e91e3))))) (q (q (q (q (w 0x452479c243067d 0xa9247ac75f0f8a 0xcaa028c0510462 0xe2247bc3890fce) (w 0x13b422948f98a9e 0x88c1d6867291f7 0xcea47ec65b0cce 0x2f43ff45f78bee)) (q (w 0x201409148ff8186 0x240e08a86109203 0x492482c0430ffd 0x1343b1490780ca) (w 0x23f41ee4763865a 0x1fdc25b86729213 0x67c0f6888a9217 0x284092488b8cce))) (q (q (w 0x1edc151832b009a 0x154e2a985510a76 0x38c486c1f10be5 0x195c1368553071a) (w 0x19cc25984b70cd6 0xd04338848f1216 0xbc447e83df0572 0x88c484835b0cbe)) (q (w 0x203c337865b0cce 0x123c2d2490b8cba 0x35c2a9838c921f 0x28c30882010242) (w 0x8bc11380a1014a 0x18b433283290656 0x197432f82f1091e 0x154c485890e8aa7)))) (q (q (q (w 0x174c1a08671060e 0x23f41ef82b906de 0x199c111890906b6 0x154e407866f0cb6) (w 0x68a24fc49f08a5 0x19a4206890b82c2 0x19b43388413082a 0x163c24f84a2921f)) (q (w 0x8ac296449f8af2 0x9ac3a784eb0cd2 0x89405180a704e2 0x1534194832b071a) (w 0x196433286670a82 0x127c25040a38c5a 0x28409040a78b1e 0x1504051832b01ae))) (q (q (w 0xfa43fb890f014e 0x19cc25984b70cd6 0xd04338848f060e 0xbc415c836f0ba6) (w 0x88c484835b0cbe 0x203c337865b0cce 0x154c16b866d05b2 0x1d3a051c8fd07be)) (q (w 0x12cc334822507d2 0x1edc33984150652 0x196c27985a1014e 0x19bc338848f0cce) (w 0x154c16b80a30cda 0xd04407866f05e2 0x88c484835b0cbe 0xf7c15c865b0cce)))))))) (q (q (q (q (q (q (q (w 0x3ec3ff40a391fa 0x12d4339422b81fe 0x28c24fc66104e3 0xd6c138885a8147) (w 0x196c333822307ba 0x12aa051c0a311fa 0x105c2564553890e 0x28c1b6890891fb)) (q (w 0x28e32d86670446 0x89419f490990da 0x41c0b881a2921f 0x244e013833e9223) (w 0x140138305067d 0x484092803f00f6 0xb74488886f11ca 0x12dc1ef87f705be))) (q (q (w 0x87440786730762 0x105405348e58146 0xa84112874f0cd2 0x19b43af84f30a7a) (w 0xfa415c82dd04da 0x196c25983df0cd6 0x19bc338848f0cce 0x19cc05183b1101e)) (q (w 0xd04330865d11ca 0x61c1f648e59212 0x22e20c3c431085a 0x22e60f783ed8cce) (w 0x226a043c08709d5 0x6411b489b84da 0xafc1518729046f 0x166e15f859a9223)))) (q (q (q (w 0x23161e882c11189 0xd400c84eb0a65 0x1ca4151891105ea 0x245615f83870716) (w 0x114a48bc0b50675 0x246e15f8919882a 0xf5448b81110c21 0x1e0c175838b0546)) (q (w 0x1d7c44d87e50a7a 0x113a088c26d0b3e 0x10b4488872907f6 0x13cc2b8853d0af2) (w 0x1d7a1fdc59f0ebe 0x1e0c462491d891e 0x7541c6491f923a 0xbbc17a852283ab))) (q (q (w 0x10c421d817d03aa 0x10541f28229089e 0x89400c874f0cd2 0x19b415f87290546) (w 0x18b432c86650cce 0xbbe1368671091e 0xa8c1508531046d 0xf3e1a983cf09ce)) (q (w 0x1df446283570ba5 0xe2c17880d701da 0x167c3f2826d1136 0x2316247875f0f06) (w 0x19bc46283a11219 0x136c27682ef0cc2 0x161c2b8875f0a7a 0x167c3f2865b07d2))))) (q (q (q (q (w 0x19ac338848f0b42 0x19bc25b86570966 0xbbe33986610962 0xbba462c65d0cc6) (w 0xbac19c42ef8702 0x248e259866a9243 0x246c48a49258ce6 0x155429e892504da)) (q (w 0xbbc12586590c5a 0x13b42cd8349123a 0x246e338848f09b6 0x5fc27582f503a9) (w 0x8c41f28431006e 0x1ca415183cf087a 0xd24492826d07f6 0x161c2aa853d0c5a))) (q (q (w 0x14b42cf85710b42 0x149c28284e70a62 0x92c32c8665073e 0xafc247891d05de) (w 0xde48d839d0ce2 0x13b415f89191221 0x21a1e7c48f09b6 0xbc4195838d006a)) (q (w 0x1ca41518019079e 0x14c401b892504da 0xe7c1ce84e70a5a 0x1554177824b1236) (w 0xafc48e853d0a92 0x123c31686590cca 0x25418240378ce2 0x19ca043c33d0672)))) (q (q (q (w 0x106420542ef8966 0xf940c343cf847a 0x19b446283cf0cd2 0x19c4247859f0ae2) (w 0x196c22c842907d2 0x15d413683810532 0x249408882bb0a4e 0xd4c1a783570ba6)) (q (w 0x196433283410afa 0x19c401b848f079a 0xdc3368671123e 0x44609b890c806f) (w 0xe842f981f10ce5 0x19ba01bc037030f 0xa8201bc037101e 0x11ea11bc2a3046e))) (q (q (w 0x6e625084a30372 0x127a15dc0bb0679 0x12d43304037806e 0x67c0f6800c869f) (w 0xd4e2f986671116 0x2bc06280b91165 0x2e606488f2815f 0x2d605080b51205)) (q (w 0xd5c2e9834111dd 0xffc11282ba879f 0x104412b840c87f7 0x11ee121833c8853) (w 0x110612d82610881 0x1aaa251c86707bd 0x8b4194450584c2 0x15d605285008a4f)))))) (q (q (q (q (q (w 0x22e069808b01a9 0x222e251835b07b9 0x22ce10c8253010d 0x231610c823d010d) (w 0x23be10b84190d55 0x2392459c8b307c1 0x802472c87b096a 0xcac1978345045e)) (q (w 0x38430881210142 0xe241c380d701be 0x16842cf87b70fca 0x123c316866505e2) (w 0x22ca100c24b0ce2 0x1984100865f06c2 0x1e841da83a90be6 0x199c32d88e50736))) (q (q (w 0xdc33186730532 0x6bc0e440378cde 0x92e47c81148403 0xde33984b1006d) (w 0x12b21a2c0f30be5 0x4ec2d848b384ae 0x48c05785d300c2 0x197c30881210efa)) (q (w 0x1f1e3e3875e8efb 0x1232472c04d0245 0xd7411148f3861a 0x106c20548f986ce) (w 0x11ee064847a9207 0x243620582550489 0xa4618a82910e55 0x115a20fc41f0959)))) (q (q (q (w 0x106c256472b8886 0x24661fb84aa9223 0xcf448dc4090399 0x174c48fc0bb095a) (w 0x122425449258262 0x24a620e84ac924f 0xe1419c82250e51 0x70c1fb492b85d6)) (q (w 0x86410e80a2925b 0xdc48889088147 0x24be24484aa9213 0xfb2498c4ad006d) (w 0xe842f981f383e6 0xbc412689149267 0x1ca4499889b0b36 0xfe420b841d0cda))) (q (q (w 0x9b401b862d0cb2 0x155429e86730cc6 0x127c177866b0ebe 0xbd427549358cde) (w 0x14b432b81d502fa 0x19941cf839d096e 0x5f6218862d0cb2 0x5fe30880ed02fd)) (q (w 0x197c0be89211135 0x89411682310452 0x24d433483e507fe 0x15542b585870ae2) (w 0x19bc3af85a10b3e 0x127c177866b04da 0x75620986730cc6 0x7340e480c10ea5))))) (q (q (q (q (w 0xe7624380870812 0x1254334841d1265 0x153448a439f8cde 0x9a42bc824d0fc2) (w 0xafc136883b089e 0xbac49285f6889f 0x1f942af838707aa 0xe1a29bc5370a76)) (q (w 0x21a2fbc38b1256 0x8dc29884e7060e 0x1f942ad83d1049a 0x14dc39482250bee) (w 0xafc1cf844f0876 0x197c33484170cda 0x104c0ea8497092a 0xe0431686590cca))) (q (q (w 0xbbc335826d0cde 0xdc3398663093e 0x8de48481d59262 0x89411680870cbd) (w 0xe7c42783fe873f 0x12541f285a10ad6 0x19bc1c082370cd2 0xdc24f82ef0cd6)) (q (w 0xf720eac1d50146 0x246c19f42378f42 0x10ee47d855e873f 0x10c428380c702fd) (w 0xbd422e84e9067e 0x89400c803505d6 0x15bc150838b070e 0x10f42ac87e10a9a)))) (q (q (q (w 0x1964223826907a2 0xafc24b865f0c5a 0x19b4259866b1266 0x127c2098417083a) (w 0x19bc33186730682 0xfb201ac1d5006e 0xfa40bfc9271176 0xdc339803505de)) (q (w 0x9b449140358cb6 0xd6339849f006a 0x107433689330b35 0x7541a0849f082e) (w 0xda134c0370ce6 0xfa4134867302fe 0x198c01a865b05de 0x5fe08883d2806b))) (q (q (w 0x9a624a82f10a4d 0x13cc2ac817f0cc5 0x9a432f836b0ba6 0x19a424a875f0a92) (w 0x19bc24f8341006a 0x5fe01b867303aa 0x1254118822902f9 0x5f2114c3e504da)) (q (w 0xa9c20282bd002e 0x19cc0bf82290542 0xbbc335826d07ca 0x15542b585870ae2) (w 0x1d7c2d0859f0a7a 0x198c01a8669092a 0x1caa00bc66f093e 0x35c3de403590ce))))))) (q (q (q (q (q (q (w 0xe3405080a502fb 0x1d7c2a485550656 0xbc4177866b04da 0xddc32f85d3092e) (w 0x7541a0801706c6 0x5e01b866f093e 0x23ba01bc4830955 0x203c00b417f84b6)) (q (w 0x72c04d87fe802f 0x10444768167114e 0x1254334823f0ee6 0x8a60b9842283ab) (w 0xe24050810f02f9 0x5f62a485550656 0x4dc30883450ef9 0x8fc20542318262))) (q (q (w 0x1a405781248543 0x18443be85b10aba 0x92215ec1310276 0xee21a2c2af04aa) (w 0x195c07181d908be 0x4ec25b84f10be6 0xf442d8856503e6 0xfa40ea82b9059e)) (q (w 0x1254334841d0966 0xd0433180170cba 0x199c47c866f0ce6 0x7561b585d30cb6) (w 0x198c0ea8111112d 0xdac2e986730682 0xa8425983e88223 0x196c33784950cd2)))) (q (q (q (w 0x76618f82bc83ab 0x174c08881d5112e 0x198c00b865d06d6 0x1ef2088c6730682) (w 0x5f444b410f821e 0x125c0bec2f10ebe 0x19bc33181110cbe 0x446339834f0682)) (q (w 0x236c11f88c1010d 0x125c24a865f0cd2 0xf941ff41d58cde 0x1e6c0f9c2250cd2) (w 0x7cc19c42bd855e 0xcf20f9c2eb11b6 0xe1a1a7c2410ea2 0x7ce15e826703e6))) (q (q (w 0x1974259866b109e 0x1d7c2aa8673002e 0xaf633785a10ad6 0xc1c292854b06b1) (w 0x8941268087046a 0x93620083ff0036 0x93215dc23f0575 0x19a41f2884f063e)) (q (w 0x19bc259866b0576 0x19740ec85d30936 0x15ac1e883d50ce6 0xae427985a10ab2) (w 0x19741c081d5057a 0x7663318111002e 0x89419780a1021d 0x5a2087c0d7055e))))) (q (q (q (q (w 0x12b40e68421082e 0x1a42d882c90cda 0xcbc05480a10c22 0x43c112804d07aa) (w 0x196415782b3116e 0x2a600b865d0c5a 0x138c209823307fd 0x118c23b8089094e)) (q (w 0x11f2044c3e508c2 0x43e2308463036e 0x232416984870445 0x10ac228866d059a) (w 0x2243348673021e 0x83c2c480a90572 0x19ac13587cd0a5a 0x1994333865b05de))) (q (q (w 0x5c32e862d0cb2 0x15641a183470936 0x15243e284f30af2 0x5f42d085870ad6) (w 0xe1c1c4803904ce 0x19bc178875f0aaa 0xe040ea81d90cbe 0x44433180170cba)) (q (w 0xfec32f4039893e 0x2a60d281c88113 0x1e6c1a789050569 0x25419e4111847e) (w 0x44646d823f0222 0x21a0dbc0af0679 0x23420eac2190472 0x1ffc10e88ed0c6a)))) (q (q (q (w 0x98402180250502 0xe4088879b056a 0xfa4150823f0822 0x5c32e865b05de) (w 0x8fc22a874e8223 0xa84088825d0072 0x5c32e82ef07d2 0x446138865b0cce)) (q (w 0x9c4247817d0cc1 0x4442be866f0cbe 0x44601c86710cc6 0x139c00d85310469) (w 0xb1c16284790802 0x19b42b6872f082a 0x19a400b86590cca 0x6e24785a10ad6))) (q (q (w 0xe1c05782eb067d 0xabc15a82670086 0x16c409c8352815f 0x99c30882b300d2) (w 0x109421c842d118e 0x2be33380af0472 0x197444b83d10036 0x13cc2ac83e5002e)) (q (w 0x167c2b8875f0aaa 0xc7c338848f0cd2 0x19b420a808883b3 0x19a42d0856b07ca) (w 0xd0418f866f091e 0xcea107c3570ba6 0x10b41758385016a 0x109424e843908c2)))))) (q (q (q (q (q (w 0x174c10780af03e6 0x7641a0835703aa 0x5c32e86670cc2 0x1d7c2aa87c507ca) (w 0x15c42d085870ad6 0x19c424786690b3e 0xd7c0db40af8cde 0x196c157827304fa)) (q (w 0xc7c11885d30cce 0x1844115877c816b 0x6c05a8241118e 0x5c32e889707a2) (w 0x19a4279855907ca 0x6e18f8671091e 0xbac230849d0111 0xd041ab83cf0ba6))) (q (q (w 0x15ac1f280af0036 0x123c33485a10b0e 0x6e18f866f0ce2 0xbac2d889171185) (w 0x1274336846105b6 0xd5c2e98089082a 0xae41e883d50682 0x5c32e831f0036)) (q (w 0x15ac279855907ca 0x123c33485a10b0e 0x127a00dc66f0ce2 0x6c32f857d02fa) (w 0x19bc3358671091e 0x22627385308037 0x198c17781110035 0xa3441c401b8072)))) (q (q (q (w 0x6e407801a8073 0x115a057c27f0565 0x105c3cd80b5851e 0x9d41574111859a) (w 0x6de166882282fb 0x232a0ecc2d3107d 0x124427941f3842e 0x8ae0238122841f)) (q (w 0x8e434e4231856e 0x93614788108467 0x109205ac0b50d55 0xa34425424d849a) (w 0x9d6294858a84d7 0xa8215dc34907ad 0xab41cc42bd882e 0xc3418242ad867e))) (q (q (w 0xcf404a88da859b 0x24445342d3847e 0x9843a742db8132 0x8ec48143078816) (w 0xb2421d87d48687 0xd3e178832a868f 0x198c33081870035 0xf7a00dc673096a)) (q (w 0x3bc43a41878f5e 0xd663c781da86a7 0xd7e11d8391055d 0x1ebc33987a107bd) (w 0x197432d86670146 0x1a721c0c01b002e 0xe0410b838584aa 0x6c05187af05de))))) (q (q (q (q (w 0x196c33380170cba 0xe060b988b885df 0x85c12a84410d39 0x1ebc17783e0870f) (w 0x197432d86670146 0x19cc25a801b002e 0x6e0cf88b8802f 0xbbe33984e10cda)) (q (w 0xdcc3d043cf8cc6 0x196c1fdc3e107be 0x19c433983cf0cce 0x169a215c01709ba) (w 0x91433482690a72 0x196c259866b07d2 0xe04337865f0cba 0xd0412d8363101e))) (q (q (w 0x196c11b42698572 0x137433882690cce 0xf7211bc0170cda 0x137433884a7098e) (w 0x9a411b825d002e 0x19b426e86710856 0x19cc00b83cf0cc2 0x8dc00d8672846f)) (q (w 0x8de27881da8037 0x12aa134c2ef002d 0x1e843ce42ef8636 0x196c1c0c373108a) (w 0x9a4331801b0cce 0x1fd433643cf8ce6 0xf3c338801b09ba 0x1e841348663002e)))) (q (q (q (w 0x137433682d7070e 0x199c32d83cf0ce2 0x9a4331801b002e 0x19cc33387990ce6) (w 0x9a4331801b0cb6 0x6e0d981ca802f 0x2112134c4170815 0x9c400b43cf8596)) (q (w 0x9c621b84c4802f 0x10ae254831707ed 0xe22216c1c30951 0x7840e4443781c6) (w 0xa404a81428873 0x10f6470833c8877 0x39607280e909d5 0x3a61d983af0445))) (q (q (w 0x20d2220c30d0601 0x6140ca4447862a 0x113e05287b8830b 0xd61b680351089) (w 0xad2228c5910941 0xc343fd445d80ee 0xa06145828088c3 0xa2e1c687e70651)) (q (w 0xf7a0dcc2750371 0x5c4010427585b2 0xa542124021810a 0xd3e24b834e8653) (w 0x45a1c6c0e30b2d 0x772231c0df078a 0x4e42f74479908e 0x121e256862888fb))))))))) (q (q (q (q (q (q (q (q (w 0x1db424ec4b50c55 0x129e3e0818c893f 0xe62263c157031d 0xabc15b8291007e) (w 0x1f04263429184fa 0xce421d833c898f 0x1db425a86f489c7 0x63a1dfc49f077e)) (q (w 0x12b4399449f8a26 0x2fc07d812689cf 0x144e166833c8a0f 0xad2292c093028d) (w 0x23cc19e42818502 0x25c0e74527856a 0x31407f8824812f 0xefc28381250246))) (q (q (w 0x91a062c7571026 0xcfc19d850784aa 0x209229bc2fd0a63 0x204c1df80ff01f6) (w 0x156e0b281cc8a97 0x6522aec1630309 0x215a0a2c1450286 0x49a2afc2070412)) (q (w 0x1b4118456d90be 0x48442f87a68463 0x1da41df80c7024a 0x145e28b81da8afb) (w 0x904421830d0679 0x162607f881c8b0f 0xa6443a85030245 0x1cc46a4503877e)))) (q (q (q (w 0x15f41df85030b12 0xefc43487568a07 0x152c08e85ae8b13 0xefc06285890a97) (w 0x1f6421f40c58a06 0x2fe05f81208a07 0xefa2a5c54b077d 0x1ac4063854b0242)) (q (w 0x3141de83bb077e 0x31c43a843e8a97 0x104221fc3bf023a 0x1cc21f4589847e) (w 0x140a21fc3bf0a96 0xefc2a5807300da 0xefc2be8877087e 0x10fc09283be887f))) (q (q (w 0x152e07f81228a07 0xefc2a580c30f01 0x10fc06283bb0afa 0xefc28180c70a06) (w 0x3162be83bf10ee 0x6a1ddc0c70249 0x6e0e68169029e 0x52e0ad81590295)) (q (w 0x8d20acc80b0e09 0x62a044c1ff0112 0xa8437b43bf8f82 0x229a21fc3f107e6) (w 0x140e11f85930a4e 0x149e18683310ea9 0x15f613082570679 0x101421885710ad1))))) (q (q (q (q (w 0x133e267892c880b 0xcfc19d80270a0d 0x15a62d7801a8a0f 0x8ce10b87770465) (w 0x1e022c8c0c30a49 0x2a22d3c0c3017a 0x62c0eb80a982ae 0x7222d7c7c109e2)) (q (w 0x62a2c8c1cd0b22 0x21843c545b182ae 0x1cc01481248be7 0x1e2c2c885f30c7a) (w 0x17ce1e0869710e2 0x1e2c06180bd10b9 0x184612b831c8bef 0x7d40e484b10365))) (q (q (w 0x48c0a7816b0fb6 0x6241e0844b0346 0x17cc036800b0006 0x1fc08288710f16) (w 0xc5412a87588c5b 0xad41f083df0566 0x221a31ac0c505ae 0x1ed434b86350c5a)) (q (w 0xf0443885f300da 0x8442a462d8f16 0xf431685bb05b2 0x3140668123008e) (w 0x1e2c2f9806d0782 0x1b43a1402190e2 0x842ee88710f16 0x48a010c5f30782)))) (q (q (q (w 0x1b401085fd01e2 0xf04438878b0be6 0x17ce23a84c48043 0x8c402287f90639) (w 0x17dc316c1230006 0x841b4885b024a 0xb441e087a30f16 0x18f231ac871018a)) (q (w 0x18d415a88ad0056 0xda409281230122 0x843c587a30782 0x1742d6402190e2) (w 0x14c2db409180ae 0x5a048c0910c2e 0x8b415241098212 0x18d6161845286d3))) (q (q (w 0x17e232cc05d0a01 0x198633c861701ba 0x1a2431280dd0c0d 0x19a615f82a28ccb) (w 0x1a32335c8290a3d 0x1a5e2ea867f095e 0x14ba394c1990b8d 0x1cae380800d000e)) (q (w 0x1caa397c197000d 0x65c3074733832e 0x3400386328e87 0x1c409247518d06) (w 0xbc41dc47538162 0x1d6600887508eaf 0x187c003800d0a41 0x73a3b4c61f0022)))))) (q (q (q (q (q (w 0x10423b6c163016e 0xb2435e477d844a 0xe84306478f8582 0x3f407c86988f3b) (w 0x2e428347a38cfe 0x3e434180108f4f 0x182c1ab85cc8f73 0x2fe07c80be8f7b)) (q (w 0x1c4033806b0029 0x18403287d88f9b 0x144c3d34065818e 0x4043ec8073004e) (w 0x1e7437347a781fa 0x136426b88f68f3b 0x15162a2834e8fb7 0x5523f3c315076d))) (q (q (w 0x8641db47f5832e 0x1e7437a47fb842e 0x203e3fd887a8f3b 0xb8e16f82e30445) (w 0x12a425582611199 0xc5c10c88ce9023 0xf52409c81107ee 0x219c477481d857e)) (q (w 0x12b2411c2190422 0xce430c48258842 0x10be0bd842e9053 0x1a72243c349090d) (w 0x926124831d051a 0xa3637a84df0e4d 0x51c41ac1430391 0xf943a684da9073)))) (q (q (q (w 0x20ee12e84268e9b 0x31c09281930399 0x19c0cd82e6907f 0x664173406780ee) (w 0x18b40a248478336 0x2f406188470abe 0xd0443683e1024a 0x17441a6858c8c5b)) (q (w 0xf84033862c908f 0x19e41f834110da 0x15843b481570fe5 0x89430f819b0fde) (w 0x18a41a686190672 0x88c18d830f0956 0x19c30a861f0b9e 0xf7443681f909aa))) (q (q (w 0x19e1a083e10572 0x20a22b0c38f0671 0x18a43fd834d071e 0x1da425681ed03de) (w 0x48a30ac3410b9e 0x7243fd83930326 0x18b60dd81ed03de 0x3431d8011108d)) (q (w 0x12b410d862d0e5e 0x9741298615107e 0xd041f083dd00ce 0x50c2c8406783f2) (w 0x1da40aa800d0022 0x202c25581c30e5e 0x1ba41a481588c2b 0xd241a685de8dd3))))) (q (q (q (q (w 0x17ac1a586f28ff7 0x20fc36a46f38ff6 0xd5c2ed47fb8c52 0xd5c2e745db8d8e) (w 0x1fec2ed883f0c3a 0xd0403386150de6 0x21d2033c19703f2 0x6ca04bc0bd012e)) (q (w 0x11b60df846d0136 0x1fee12e84550845 0x20a607d80ff0285 0x176e37985db0da9) (w 0x72a379c1bf0391 0x212e19d884788da 0x732427c7d90f01 0xe6242bc1630192))) (q (q (w 0xe6213cc3a704f2 0x95c45a485b84fa 0x24c0d942578672 0x1dda434c1cd0392) (w 0x19c41a6865f018e 0xf84111825d095a 0x196c1a080a310da 0x31c42548878cce)) (q (w 0xd2c338865f0956 0x174c443866306ae 0x7441a080670fee 0xfb2033c1f709aa) (w 0x34406981c102e2 0x1d0a0b8c3410166 0x23c0aa863b0dd2 0x20fc06881cb037a)))) (q (q (q (w 0x5c40cb83410166 0xba047c06703ee 0x65c0cc817184be 0x1d4c1f083dd0116) (w 0x97e12f83e08117 0x28c43681070446 0x23c045865b0cce 0x19c0fb84d50682)) (q (w 0x2dc12f802e8117 0x1da40e080d101aa 0x121a047c1970332 0x2ec017861904ca) (w 0x70406880d5016e 0x18740cb81990ed2 0x7e40338341011e 0x19e0e8808b0fee))) (q (q (w 0x1e12045c1ed0ed1 0x1da2047c217113a 0xb9404840a3833e 0x10e4434425f85ae) (w 0x18443fd82b485cb 0x121e45983388873 0x174e1a084ad0bb5 0x18da202c4d70809)) (q (w 0xba32dc1430abe 0xcf4069802d04b2 0x1cec107858e84b3 0x219c17181a2841f) (w 0x14b402c84ea8cbf 0xfa610683e880b3 0x10ea010c31f0041 0xccc230443b8416))))))) (q (q (q (q (q (q (w 0x118618d84ce8667 0x169a267c3f31199 0x82401c45a7818e 0x9ae105826a8073) (w 0x183a331c7a50189 0xf041a7460f8022 0x2c60588906869f 0x1daa333c3cb11bd)) (q (w 0x4a44714671878a 0xe1e12d83868dd3 0x121a39dc4e11039 0x8742b3448786ce) (w 0x149e10585268acf 0x83a3a9c80b1021 0xc431420f89ba 0x15ce1e185728ed7))) (q (q (w 0x166a328c2170ca1 0xf04145459b89c2 0xa4600782908517 0x113a09ec13d0295) (w 0x1374053414b8792 0xf260fb85ae814f 0x19c2227c1550c1d 0xef433445af83f2)) (q (w 0x19a61de873a8c1f 0x1d321dec3bd0b35 0x22a421c459b892a 0x1bd4096860c8873) (w 0x1cee34187588ce3 0x1d5a3a6c0231225 0x10023abc3a101c6 0xc46c475987ca)))) (q (q (q (w 0x1e0c1e94785824e 0x1b0c16085ca8f4b 0x204642284aa8ff7 0x72a40ec0bd1121) (w 0x12c4434484b8376 0x6cc002816890c7 0x226e0dd888785ca 0x22a6361822d0e25)) (q (w 0x73245ac2470679 0x5943a948b78046 0x340aa81429187 0x232646181cc918f) (w 0x151e26c84d70a8d 0x109e2068429084d 0x42214c5250391 0x1054393481d903a))) (q (q (w 0xe842dd48cb8e26 0x1cb43b8831c919b 0x1cb60248045056e 0x87418782e707b5) (w 0xfa4205430f8432 0x7bc0b58862919f 0x7dc0e888b911a3 0x23660b582e491ab)) (q (w 0x7de0fb88d50ce5 0x53c46ac16b10d1 0x238601e876a91bf 0x71a471c4170951) (w 0x196c2c841a98352 0x48c09280470186 0x16440b1814291db 0x2f4061814491df))))) (q (q (q (q (w 0x65c40e88ec91e7 0x16dc2af80770b7e 0x7e40fb81990b5a 0x6642d685b7107a) (w 0x7dc0fc82c9057e 0x23cc09248ed8572 0x5247bc0770abe 0x240e09288730186)) (q (w 0x240c3e68193012d 0x64c04b86368f9b 0x2202481c07100ee 0x240c47b812510e6) (w 0x6640fb87cd0586 0x10b41be47cd83ee 0xc540cb862d0846 0x1adc16185be8c5b))) (q (q (w 0x20f43fc862d001a 0x48c0598047008a 0x4941f083df107e 0x66403582b90896) (w 0x18b60fb87cd032e 0x55c12a84e70a8d 0x1b1c2d184390dd6 0x1dc43fc81950142)) (q (w 0x22b411280490fbe 0xb0c35a845d107a 0x1ac0cc862d0b7a 0x7dc03387cd0006) (w 0x1ad221cc8ed0572 0xa2a273c5bd0586 0x1482145c4d705e2 0xacc13e827b0aba)))) (q (q (q (w 0x1d403785208a8f 0x7e421c849c8abb 0x168e30f87ee893b 0xf82316c0751031) (w 0x10a23e6c31d04aa 0xabc0c9806f0412 0x168c31687cd056a 0x1012037c1f903ee)) (q (w 0xa2c311880103a6 0x189c13f822504ce 0x6ac29082b50566 0x1f240ab819302c6) (w 0x188403781cd0396 0xc7c24e861b0b46 0x1da430f82b900ce 0x16b41618617032e))) (q (q (w 0x10e430e81f70332 0xaa2037c1f911da 0x58c29082b304ee 0x187c0e687c90326) (w 0xc6c0e285f283a7 0x88c0ca83db075a 0x8e411f833507ce 0x9fc13b8049066e)) (q (w 0xad41598547001e 0x304316855d0a42 0x185c037861903a6 0x18740cc85ad0586) (w 0xae447684390c3e 0x1260fb81f903a2 0x1be25481bf0395 0x7220e8c1ab07d1)))))) (q (q (q (q (q (w 0x7bc31541d38356 0x7e40fb81970ed2 0x120c46181c88517 0x11442bd42a98356) (w 0x3400881448637 0x5160cb81550e5e 0x135c26a831b08a5 0x163218dc04900ce)) (q (w 0x1c14003800d0022 0x101605e885e875b 0xa2c0fb806b0a95 0x23bc004858c8853) (w 0x1a6221cc705103a 0x12d43cb445187be 0x202c40e88ef0012 0xa2c0cb84290872))) (q (q (w 0x169c3ee442983ee 0x1ba24ec0090f02 0x11422a3c55b0846 0x2843ed839b0742) (w 0x38c24e82f10a8e 0xaa40f6852f0aee 0x157c0aa863d05ce 0x23bc00482110426)) (q (w 0x19c21c880b103a 0x65c0cc828b0896 0x108a154c42903ee 0x202c006842d0fde) (w 0x7dc22581970552 0x1854130842c8853 0x7e4405800d0852 0x10a615481f7032e)))) (q (q (q (w 0x1c1400681ef0e4d 0x7dc0cb82a90852 0x10a60dd800c8553 0xa2c0fb806b0249) (w 0x23bc0c9856c8873 0x65c1458155039a 0x10e621c884b03ee 0x116c23a82310d7d)) (q (w 0x8b4200865b07c6 0x55c14580c3017a 0xbac39881c503ee 0x150419682250656) (w 0x10e405084d70af2 0xc6c23b806709b2 0x7bc454431b8552 0x14ac37b81450462))) (q (q (w 0x30c05e831b0463 0x7dc0b281930516 0x15e42a0832d044a 0x136421c80a109ae) (w 0x1054118431b80ce 0x150419682250636 0x19c26c84d70af2 0x30c05e80a10552)) (q (w 0x7dc0b281930516 0x7bc46542318872 0x114c20a86f7028a 0x126c02484d50462) (w 0x7dc0b281930552 0x18ec0f786d68463 0xa2c21c80c70462 0x1fcc118c1f7032e))))) (q (q (q (q (w 0x65439686b68637 0x1bdc196806b045a 0x554227863b11de 0x19c26c84d70636) (w 0x31c06180bd0142 0x7dc0cb828b0872 0x12422985790a82 0x12611881c909aa)) (q (w 0xfc40c081d10019 0x1243fe842711de 0x10e405e849b0896 0x7240fb81970516) (w 0x10a2024c2310552 0x8c40e481970dee 0x10e405e80c30a56 0x12420a828b03ee))) (q (q (w 0x74c1f440498552 0xfc40a4800d0302 0x65c1188049084e 0x126c21c80bd0186) (w 0x7dc225828b0552 0x19e24284748093 0x420c0c7d103ed 0x155c05e81958352)) (q (w 0x60409180710326 0x7dc0cd86ff032e 0x6542ab41818092 0x65c0388193023a) (w 0x155a038c19b0dfe 0x66c0c0807110e6 0x23ba038c1f70092 0x7dc03880050012)))) (q (q (q (w 0x340f7872080e3 0x66c0cb86ff00e2 0x1243d6804903ee 0xc2024c1f903ee) (w 0xd74255407184ca 0x28c0fd83ec823b 0x66c0f387f68303 0x6a605d81ca832b)) (q (w 0x6540cd819f0301 0x65620a86348303 0x1c00680110291 0x59421341d187e2) (w 0x7de0d3844e83a7 0x340fcc0110285 0xb0c35f423182aa 0x81c15742658b8e))) (q (q (w 0x364275428b868a 0x69c3a140d981b6 0xaa61a6834e81b7 0x12b218dc025116d) (w 0x184a12dc25d04b6 0xfda1a2c049096e 0x8a21fbc1af034e 0xd14315422984c2)) (q (w 0x10a606081ca868b 0x72c0e6816103ed 0x200420a84008873 0x116e2d2834e88a3) (w 0x1084215c42b0959 0x121628b818c88ef 0xe941d3835f0445 0x2f406185d086bf)))))))) (q (q (q (q (q (q (q (w 0x3400885d0893b 0x13ae2f080070bc2 0x4400680070b29 0x1c31b45418df6) (w 0x151e35b8011001a 0x157600b80490cad 0x16bc2b6c0dd0bf9 0x1f043b7457b822e)) (q (w 0x165600388348b1b 0x5542d1c011001a 0x442ca45d1889e 0x126c0ac800d089e) (w 0x17860f7859582aa 0x178421084c90951 0x11fe23f84a88bc3 0x17ce35a826d0db1))) (q (q (w 0x4e609c81370b51 0x17ba30ac4df0e8d 0x185a316c0e301da 0x16f21e1c3c3078a) (w 0x16ba30bc12f0262 0x196e024818d0ec2 0x14aa00ac00d0029 0x1bdc0068011000e)) (q (w 0x1a66008872a8a57 0x5ec316825f0909 0x6343c382a2890b 0x1c1644d88be8df7) (w 0x12dc0cf819b0962 0x1cc60f7873a8e5b 0x132c2a0848508ad 0x12cc39881f103de)))) (q (q (q (w 0x12dc0cf819b1172 0xb5c19a890c890b 0x6cc22b83dd0396 0x21840f784cb099a) (w 0xfa42058207096e 0x1214265c4b10966 0x12439844858e5a 0x12dc2658704899b)) (q (w 0x132e0cd819f0962 0x1e440f8856d03b5 0x186c029876f0a16 0x19f42dd817b0996) (w 0x22e426684850dbe 0x67c25984b5096e 0x196a242c19b0342 0x7bc31f44cb80a6))) (q (q (w 0x1ac2242c19f090a 0x13942e986bf069e 0x28406180b3018e 0x99c136840d039a) (w 0x62c1c5804d02ae 0x143c2a485550ede 0x12406285190a36 0x1241e681db02f6)) (q (w 0x16c40e444cd82f6 0x1d0428f81a50f82 0x182c30484df091e 0xf3406284cd0742) (w 0x147a266c17b0092 0x137c247856d8792 0x1334071860b0c12 0x5ec02483cd018a))))) (q (q (q (q (w 0xefe1df851e899b 0x178426681ef0a81 0x67c25884b307d2 0x12141e680c50aba) (w 0x1cc40f8819b096e 0x15b2266c4b7033e 0x5ec247804909be 0x1b7c371867d0dca)) (q (w 0x12cc25a85e1099a 0xf34062855d0962 0x13360cd84b7090a 0x137c029858d0a3d) (w 0x16ec372861b091e 0x31436f86e30cfa 0x5ec1e4458d879a 0x196e0c0851f0b63))) (q (q (w 0x188c02981330b5d 0x6043af87c50cb6 0x77232dc3cd018a 0x5ec076818b0152) (w 0x1f0432d85c30b5a 0x6842cf851f0f22 0x123c0c083cd018a 0x4cc26540a989be)) (q (w 0x171c31384cb82f6 0x132c314465b8e2e 0x196c05487190b92 0x103434240a98342) (w 0x39c0bb8157027a 0x45c0c6818f01d6 0x247428f87c50f82 0x123c0da80530266)))) (q (q (q (w 0x16cc39d861309be 0x1a2c34086750d1a 0x6042c680a90d0e 0xf34062855d099a) (w 0x67c0d0819b090a 0x12dc25a84b107d2 0x1cfa054c5e10966 0x158a073c66900ba)) (q (w 0x17440140eb8092 0x5de0fd8344827b 0xa8c116826d0e15 0xd641c5418d854a) (w 0x45e0298116836b 0x3c4435435981da 0x10ee13e843a890b 0x147a266c0dd0bf5))) (q (q (w 0x9ec3c54237846e 0xb641f0427b8f66 0x16360e181f48ac7 0x46a32dc1ed0c75) (w 0x19a602481db0f26 0x344067801f102d 0xdbc171401f8382 0x19aa067c3dd07be)) (q (w 0x2112335c04902f6 0xece1ef83e10766 0x3bc3c0807310e1 0x484092803f01e6) (w 0x3be0f7863a80e7 0x75a334c05d0cd1 0x123c36941d782f6 0x1f4c114847e8e5b)))))) (q (q (q (q (q (w 0x108c13084aa8453 0x11e2398c9270912 0x1340ab811f01ae 0x5ec024876f0316) (w 0x21a208fc7c109e2 0x145c3b7447982ba 0x7c0e3451782f6 0x196a00fc1bb029e)) (q (w 0x66c45f41c7833a 0x6740774761882e 0x124c24b87228f0f 0x1f2639f83d68f5b) (w 0x7fe0ff8203065d 0xee41e983270e79 0xc84192824a864f 0xb24390424b864e))) (q (q (w 0x1c9c3fd82ba8643 0x16dc15f85c48577 0x37c44643258f1e 0xcbe23084aa864f) (w 0xfda230c0550a01 0x105c47184ad062e 0x1554191838887ef 0xa1402d80588647)) (q (w 0xe2c23182f50612 0x1f94128875b0712 0x167c3e3851f112e 0x191402cc0df0742) (w 0x1c5c30286f90d3e 0x1d7c19188f484a3 0xc9a125c24b112e 0xe0c19542858742)))) (q (q (q (w 0x1d7c44b88f50a92 0xc8e247851e8613 0x1a62193c48f00b1 0x37c37043838e02) (w 0x131c0e645558c0e 0x131e280851f0142 0x18222dbc1a501d5 0x38c2fc4645892e)) (q (w 0x58443446998d66 0xfbc1f584a08d3f 0x834103840a87d7 0x182406f824a87df) (w 0x7dc45f424b8dc6 0x17ec19386d28943 0x1b2431c86c50daa 0x4400a43278d26))) (q (q (w 0xbc06a4015800e 0x3dc07a86368c73 0x3de0b681cc81eb 0x1afa0b6c8210e31) (w 0x6ac0d44693891e 0x1eb439686d48df3 0x1c00885768e5b 0x125c387473d801a)) (q (w 0x17ea3c7c8070d9a 0x442ab46458c8a 0x34a2abc00d000e 0x120c25440f781ee) (w 0x1df60ab877c8f5b 0x18ba176c2ed0a45 0x111446e452382f6 0x18be02e86ba888b))))) (q (q (q (q (w 0x1c6c38a85e10e31 0x188c1ac85c28f9b 0x4b42bd46878d0e 0x1acc30d85fd00ba) (w 0x1e2423147d38cfa 0x4cc2d547898742 0x7bc1d647db825a 0x182c1c686e48fbf)) (q (w 0x165a400c68d0e32 0x1a34305862901ba 0x1f4e23187d2900f 0x18aa40bc4e10e41) (w 0x5ec38a46718ce2 0x53c0d148198d12 0x1f6c23e85ac9043 0x19e402e861288fb))) (q (q (w 0x1e2615f8788906b 0x17d241ec12d1145 0x4ac2ff47d38fa6 0x1336266867a907f) (w 0xc22343c6870dbd 0x18f2184c34b014a 0x21ce008800d000e 0x58420e847f10d1)) (q (w 0x1b94142860a9103 0x22de06e88f4911b 0x22e6098812d0b99 0x22e42e781370bdd) (w 0x155e37f855691bb 0x23b62ec83570d81 0x21ca3c4c05d0f11 0xd5c34648738db6)))) (q (q (q (w 0x17241ab85a891df 0xf4c1ea88ed0582 0x562df80148583 0x4e42e6813b0b55) (w 0x13ac09b873c8273 0x23de1ab87268b7f 0x20d43e949038bda 0x23bc2ea47d38c26)) (q (w 0x2416029811891df 0x1fee48187fb07ad 0x45e2dc81170c31 0x10aa484c4930c75) (w 0x53c0b581730402 0x1b5c374860c8403 0x4ec2e7490d8bda 0x4c42d449138266))) (q (q (w 0x1b7248ac9130b5a 0x1b1248bc6c50932 0x1b3a48dc6e50926 0x16ea490c5fb071a) (w 0x2482491c6b300ae 0x246c3e788010926 0x176409b85f89237 0x1b44249871e8bb3)) (q (w 0x146c3c183d1057e 0xf343ce84b91236 0x179c09b86069243 0x13ac09b8600924b) (w 0x1fcc43445bf8b7e 0x72c0b380ca9257 0x113a065c8bf0392 0x7b41c1493182b2))))))) (q (q (q (q (q (q (w 0x14043db87629267 0x12ec39247638b42 0x19643614935892e 0x1d8a49bc0a50262) (w 0x24dc3b1c7470572 0x18ac09880a5126a 0x7b4439493582ee 0x1c6c3c8859c926f)) (q (w 0x1eac07684b909f2 0x125c34786e70e4a 0x294098893502ee 0x24419287c88b3b) (w 0x7c4322493982ee 0x4c425886e3050a 0x125c052834b063e 0xd2c0bb859d096a))) (q (q (w 0x125c25e87248b3b 0x16762ce84b70b3a 0x5dc32c866111e9 0x24d418486e69277) (w 0x4c40bb84b10613 0x10aa49ac59d0696 0x24f647184170386 0xd2c09881770611)) (q (w 0xc2c0dc43098b3a 0x24fe25a83088373 0x1afc1a784fb0f55 0x24fc32c86790d66) (w 0x2941a5813102ee 0x1d8a27dc9350b3a 0x1674052834b0262 0xc2227dc4fb02ee)))) (q (q (q (w 0x14c2184c4fb096e 0x13ee0e6833f005a 0x46408a805d0cc1 0x24d615f87468b3b) (w 0x3041488149060d 0x2e4453823f11b6 0x12a41b38422927f 0x99c2cc49418956)) (q (w 0x156445788008b33 0x1e7427c84f70f22 0x1cfc3fd4801879a 0x1b0a39fc1770122) (w 0x2840ab87fb827a 0x250e0e588af8392 0x119c239864b0955 0x12a4203847488cf))) (q (q (w 0xce4252840a8c97 0xcd420484ac894b 0x7243258465094a 0x1042232c4670396) (w 0x12a41cf81c5066a 0x119423884690956 0x4c44a1439f88ce 0x1cfc0d0842688cb)) (q (w 0x4c406680a1038a 0xdfc110844e894b 0xcfc19d823d1287 0x6ac2388473094a) (w 0x3341e6839f08ca 0x24c2232c3090dae 0x6ac32a44a58356 0x251e0c488bf128b))))) (q (q (q (q (w 0x67439f446588ca 0x5840e680a1073e 0x5bc23684a89293 0x252e0e581cd09f6) (w 0xce41a0819f1271 0x3242338487048e 0x25240ce894b0142 0x72c23984fa88cf)) (q (w 0x119c0ce873f0142 0x33436b84651292 0x113a232c3090262 0xc842e544678356) (w 0x170a243c3d70643 0x14c2dd85b30a46 0x15943ad84f10232 0x119c45f4523890e))) (q (q (w 0x119e0c4880b073e 0x1ef6477883d0f79 0x7b422a81d10541 0x16ec2cc85b2907b) (w 0x4640268053056e 0x4c41e6879d1002 0x1ce423788da8b33 0x20f441d82e90542)) (q (w 0x72411f88ab0b32 0x3341e68189117e 0x5dc18484bb0dae 0x119c4a284650972) (w 0xba605083090dae 0x1a3a2ccc1ed118d 0xf8c38d843102f6 0x99c16a856f0e9e)))) (q (q (q (w 0xf4c15b82b50ab2 0x200408c87bd009a 0x10fc0d085990f3a 0x22fc0e483f9047e) (w 0x4c406683cd0312 0x251406080c90142 0x1b5c25c846705d2 0x5dc18484bb08ca)) (q (w 0xba641d807885ab 0x1f543a484910e3d 0x11cc45343e387ae 0x5a4239884288cf) (w 0x15be0e581cd08ce 0x15ba39cc3070679 0xc240c486d705aa 0x11bc3a742d588ca))) (q (q (w 0x229c11f843f0466 0x121a119c4b907f2 0x5dc343446591ee 0xd0423484aa88df) (w 0x23c40d2819f0a46 0x16ca243c0a10972 0x45402985bb01da 0x15943ad856f8232)) (q (w 0x284243819f08ca 0x67425d813102ee 0x5ac0e6446585aa 0xb5616a8465090f) (w 0x119606080c90291 0x1c8216ac4bd05a9 0xf343ce86c301ce 0x24f42cc813102ee)))))) (q (q (q (q (q (w 0x23e22ddc80b05aa 0xaf408884ad041a 0x18c0d14111882e 0x4443cb827f0b26) (w 0x12fc36b84290b76 0x22fc0e4880b0612 0xcd425641118312 0x164a106c41704d2)) (q (w 0x1e5c13e82bd80c6 0x1b5c214820d0346 0x4441f484c5115e 0x6240e488bf0052) (w 0x28416a83090262 0x16ee0dd81b28223 0xb5408886878126 0x1cfe0d0873e8223))) (q (q (w 0xae408c8903113d 0x9fc2c9879b009a 0x22fc0ab87fb0f2e 0x32406081890392) (w 0xc2405081110dae 0x1ef60bb80cd0262 0x200624784910e1d 0x167241ec0911005)) (q (w 0x201c38c459d82ee 0x4c40d0883c913f 0x115403c483d8142 0x62436b823f0542) (w 0xa416a83e90612 0x55c41e81a100f3 0x1b0c15f871c907b 0x156444f83d7091e)))) (q (q (q (w 0x167427c84f70f22 0x123c32c489f9276 0x22be0ac86b70e02 0x13e41ab8791100d) (w 0x166438d859d113e 0x5dc36b80c1115e 0x44405083090262 0x14023c8c02905aa)) (q (w 0x1cb42dc880780a6 0x8fc17482a0913f 0xba60bb8189113e 0x1cb40e384cd11e9) (w 0x20ec1ca879a918f 0xa8421f83070672 0x131417488c7047e 0xa41fc883d0f22))) (q (q (w 0x5dc0c481c9117e 0x44405083090262 0x44616a87bd07d2 0xfa4174c5890dad) (w 0x1d2424885c8872b 0x15643af83d707c6 0x1c8a1f1c4f70f8a 0x1a1c0884749892a)) (q (w 0x212c498411185aa 0x10aa343c1cb0936 0x5ec1df479180de 0x1ef633d86cf0e5a) (w 0x22ac19e830d036d 0xfe4453823f087e 0x16bc37041b78fba 0x172c16480530d12))))) (q (q (q (w 0x2004279483d87ae 0xf8c393883d0ab2 0x20f608881cc87c7 0xcfc19d87791285) (w 0x212c0e581b30136 0x1a1c36b83cd0312 0x33418482d50222 0x10fc39c4111907a)) (q (w 0x5ec38d4687847e 0x10ec3cd47398d1e 0x1d3c41d88db118a 0x8fc21f82a1060e) (w 0x1a1a213c42707f2 0x53c34f443b87f2 0x1a7e0cf81108d0f 0x14c3ea88190321))) (q (q (w 0x147c3c187c10b96 0x12fc39388010ebe 0x5dc0ce881307c6 0x1a1c34f81510262) (w 0xb540a7886902ae 0x190c19d469f8222 0x14c28080a10036 0x1cd439185c9092a)) (q (w 0x57c0b785d3095a 0x1a1c0a7818910d2 0xd5c0bb819d0682 0x3341e681110d3e) (w 0x88c2d50262 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,98967321968656),(11,95663820357678),(13,73148498426724169733521542),(15,99516071198864),(16,14630510679),(26,616566986015765833424005963970),(27,136905506881717),(28,1026942225639629000),(29,990879339733221515),(32,11476918411),(36,516155),(40,100949106390483070995275783),(44,95791751161122347037493868116109686633010728376983581),(50,968361340858146959),(51,8966135550450710519986),(55,136904768397462),(56,1049431082355728518),(57,7895922622210169888854),(60,1544935864179886967814532908091804900019643731148028502041),(67,8929206035155875692742),(68,247614002861602096447494873094),(69,92369581219870),(71,8892357587951592947865),(72,927828394320977935),(75,11141374099),(79,116560246309013),(81,132503232036894),(83,124523824063859528122957904),(84,16980517096),(85,8966158070098450620623),(87,1058460275534053515),(88,87421443252359),(90,9298244509318241714379),(92,127008023134343),(95,118210050646163),(98,1835103),(101,64684099173991606190801042),(103,8412728728487013326993),(108,123615100178952994481725446),(109,8412589098755616530578),(114,123615100291544634567647238),(115,18777313066954026511164838425565323286),(116,8412728729037172129949),(117,4722897959306681270298),(119,139102583586902),(122,8080601732130087682126),(123,118758598451350),(131,123705729687688),(132,927837191353647150),(135,921139219294387343398426804306),(136,5111627781572127786458535900209177),(139,47524241676198501125843350148574609434),(142,136905573982421),(143,15975596522643776823343),(156,702645114417979425),(158,28412671558197507069829142),(160,1612353544764842019),(161,873790146729820294),(162,125356406595726),(163,873796743799586950),(164,124804368777350),(165,2393542236974530736983432948293646),(166,873797843311214726),(170,13087703208),(172,1876088),(180,1035923583082487942),(182,9150639005139001606187),(184,941344690761965702),(187,10603716655),(190,1058460275534569670),(191,9298244509318174679241),(192,16174530623),(193,102266259726474),(194,8633913992245169733770),(195,8412728728488221728962),(198,6774904233074746505169469876854798),(202,111225898316026437949841425),(212,14429864089),(217,1089973376486105234),(218,232760536037143350028437635098),(219,4888632707765602957909279837962384),(220,34346715889685198613663901072164325590920558346306),(227,117658281451606),(232,15235186856),(233,9150666051479267565736),(234,8929206035155875651785),(235,11585037197538547351599),(236,1085485721589465289),(249,71032878368518053767520450),(251,125356876390568),(252,68915929865474765376012422),(254,1819488887966646302),(255,12618104422856248549398),(256,138555176738985),(258,1612353544764842051),(262,9187564043226314367127),(263,36574286196931022201487422),(276,1139547611231813862),(277,111611101692043),(280,1026919682362630278),(281,614091710584567811828033904790),(282,12027664488512367419398),(283,38689980082641982837833754),(290,70126220951341723301773506),(291,1035941177416278150),(292,38884584378153020884084269259488247942),(293,2698686921168702806980737785681257458252906527),(294,5111781311226121239412233716981960),(296,22107821664175601720923258468129030527303282851871),(299,70428415467721786926940354),(300,65289927115838227429376144),(301,16711819465),(303,8892344068353730928655),(306,8929151952371149840465),(308,1121528813870399686),(309,1026942225236975816),(311,76171219020335037466517712),(312,623994928519799479781247369386),(314,123709823770769),(316,8302021236950171861131),(317,1058463573800632415),(320,70730204160228680669446282),(322,21269615559050441873445958086664888342),(325,8486479672687237652682),(326,138555109933185),(328,68916852369334729495330955),(336,1044962122311327951),(340,103367622207080622914215958),(342,544759813907237043329574289551),(349,58491143595836943107211922425399402528),(350,8523364149786708156555),(352,58491062362195244701993486051009331232),(358,1089990971155439762),(361,1040450275608486035),(362,5111768906736606319809874400370713),(365,1040449725315375251),(369,8412728724089973784721),(370,16241819814),(372,9298199468922243432534),(374,156546505898354161178027518096747805097990),(375,136904030486741),(383,1094492920239800467),(384,981902380739747986),(385,1089988771796639890),(386,1089990970819895442),(387,74962256293719262833090758),(388,391227741619499571498249871385),(391,72543851184605551442641040),(397,1171591),(398,1035945575462789254),(400,1135039057157169233),(401,15938563406965527789630),(402,1080977169931051089),(403,22655974065559801405875667508313356146189785104415),(404,614091105752709613889171071176),(407,136905439813848),(409,119861331779735),(417,1121523315976560841),(418,10603716638),(419,316946806048821131826755272721),(423,12618090910408166268950),(425,10671595667),(428,5801001906877113450976767297970193),(431,571997215223593969963784331458),(436,100949106390486919353589774),(448,76473745596118427319787714),(449,133052987932786),(450,70730204205267426326708425),(451,9335137988668561154249),(454,11585037213481465929757),(458,76171255913822633720070230),(462,42041886293353041605664670636415049914),(463,136905507004631),(470,136351522816120),(473,9187505493131415535773),(476,316941969902793790644325449754),(477,14429708430),(478,35667481079691966308540478),(479,38689980082641982032527398),(481,113260301639771),(484,238048227221546),(487,75264044999737504878420162),(497,12656157515223911342931056640768614927879100012038679557308447),(499,15705358563),(500,16242262243),(501,13872528070710259392600),(502,98967724818478),(503,15571148995),(507,9298280541963484094643),(509,9335174022963675136194),(514,10671579283),(527,136905372664009),(529,1080992019110232232),(530,74962293209726508034818248),(531,5030636817228700979763500968902807),(532,14429864083),(533,1135044011537268916),(534,16712007861),(535,13355929156955920621615),(539,104575551798932480008347677),(540,127008895361174),(541,74962256293718162583183510),(542,827009236169668756929677746190),(543,125908511481958),(544,981904030141407378),(546,9335174030110903369933),(547,68917073748282960992862402),(548,138554573168844),(551,125356406628520),(552,59487861733902764436764260410608369694),(557,2596440617876770875692520967749654),(558,936862535235526815),(560,2596440611529356789758327236247569),(561,86441553689108172293513230),(562,124808999395466),(563,8966158069548157657238),(566,134704335896755),(567,47524647472956074956047890093449797664),(571,9298280542513910939817),(572,1089973376486072489),(573,127008090284167),(574,711654512695975969),(575,139104933011688),(578,87421711687819),(579,1384598),(582,1026940026280878283),(590,716155913770188824),(591,316946806048744553038152515598),(592,1035953271171563688),(593,8892357587952868163778),(594,133602676637816),(595,1950092726666346510),(599,16711950489),(611,316948316837003116809793298446),(613,32342344752901634914508817),(614,7896044218846057586715),(615,1080992019110232231),(621,1909596618668884030),(625,7969961822627082592394),(626,8486466158039661658246),(627,8265069165717538734161),(628,14942159955973048975366),(629,98967322034200),(630,3481969),(631,1292567181070221326),(632,3547451),(633,1860057022767808574),(635,3383583),(637,1035946125889749142),(639,316948316837003108563388940302),(640,316948316837003108563388907534),(641,8523422700980246069390),(642,76171219020326789786992841),(643,8486470663288824971407),(644,3383599),(647,3481903),(649,73148055835491134084399250),(650,13023680571654789218330),(651,3947882487389488365582),(654,113810125013127),(655,1945625415687847998),(656,711649014735487006),(657,12656108469378282872511753243050289202907740867376219334893590),(658,873796744135131270),(659,8412692696942356586638),(660,14942313105852063088706),(661,126455918166118),(662,15052993570294320398402),(663,1089951383434608754),(664,8486470663288824971398),(666,3023183),(667,69521315270132641979064454),(668,2810191),(669,3481935),(670,3514703),(672,128654941421674),(674,21269980649851854681295169527417667606),(675,113261778632782),(676,3514711),(677,120407194714251),(678,3383643),(679,2842911),(681,139104932790485),(682,8855419025868774957083),(683,131953476305008),(685,15503581334),(686,102266259095598),(687,113812541137055),(688,995415928669397190),(689,123709555335313),(691,123708951339206),(692,73148498426724169733521551),(693,3449191),(694,38689980082641982837874730),(695,47524322875161557932398246693529968662),(696,3416427),(697,32342381650910976496230442),(698,2596440611529651937663506589097998),(699,702641815480746012),(701,5801308935653081399160779732934670),(702,128107534688406),(703,129206845071506),(704,120407194837134),(706,3416435),(707,968391031765778567),(708,1040455773166624934),(710,138554908295324),(712,106663769268362),(713,1040449725315760270),(714,16711581864),(715,1414189110826229786),(716,8412471994168711987334),(717,316947410622438425180156444710),(718,47524079486250547640262190856686264342),(719,1873567821649920062),(720,1891582220159402046),(721,1026927379749421224),(722,1544805048851873854),(723,87421308977238),(727,10551947470165694996494),(728,238051448545327),(730,5111781311226121239412233716990152),(731,6604510904017817657370),(733,133053390676114),(735,6641584557044945133601),(744,15302295720),(745,1044958273214808153),(747,125908712800351),(748,7600761203479598972961),(749,1117015867252736089),(752,16980582641),(760,11584965139944509423645),(761,8265123242997524987979),(763,981902376645509215),(775,12322934001327489499150),(776,1049465171377447046),(778,299617156397832395134748573728),(779,1008885483583037465),(790,711654509138894875),(791,8634004026296579121167),(793,837749804301860922),(794,13577380161131920351249),(795,927821796849270862),(796,65289373713508319225839750),(797,117659825143894),(798,981864992377716826),(799,123157383282784),(800,64080595611984007657504902),(801,1728659),(802,1089988768037789724),(803,126455783997599),(805,75264635376620353525006503),(806,9298172437428740505780),(808,69521315265630145689002178),(810,16912908456),(812,2596440611529356789766573640638486),(813,117659019747414),(815,68917073707745065244672168),(816,7600896314770914394139),(817,1139528363737342043),(818,8855274911783164182555),(819,86441110967250403264249873),(820,232756605847516373579274076182),(821,38689980141206370179760175),(824,1135030262004154401),(835,133056410632361),(841,1089984367642468430),(843,837735507831504920),(844,8043708243427744768027),(845,626472622171585122908373622984),(846,8634058125577939419334),(853,9298244509318241714380),(869,125908444364895),(884,86441553801714655652192281),(889,16443154598),(892,133605092663449),(893,232756908816962648371078971406),(898,1089997566144528552),(916,133052651946000),(917,1089970077145645170),(918,136355683942519),(919,125356406595719),(920,9335174029561080225960),(921,1089970077615407218),(922,9150621011629736509529),(923,9150666047626010296409),(924,1135035761440448555),(925,102266662355002),(926,1026919682362540060),(927,23021416408432771296650816744879662522308378222614),(928,316948316837003123408071114778),(929,8412589094907325833362),(930,1589841045125578814),(931,316948316947827718983336312864),(932,1117025756548882535),(933,125908443971679),(934,118211594018951),(935,74962256293719262832951494),(936,837768498012897338),(937,1121530463741853863),(938,68916778559838786648817806),(939,2596433184796258281169247512297501),(940,108203214805083494590242854),(941,3547423),(942,8855419025868775497821),(943,1927611017178366014),(944,1121528814004224168),(945,281775069852034128413162889413587722559510),(946,106389641527148872540037137),(947,136354878636151),(948,98967322083358),(949,62871522033746114272919691),(950,97868280176775),(951,11142315339769518088206),(952,118208171557006),(953,936862535705477259),(954,109962371203209),(955,118211527385238),(957,132506252411087),(958,127008760193063),(959,10671571097),(960,963850593868234838),(962,65893320073950822701056135),(963,139102583398486),(964,174243349176587447017527508939833595912221),(965,119861130018911),(966,86441553675596823252877329),(967,133056343752823),(968,1135044011537268886),(969,2580767),(970,138553096585311),(971,138548264124550),(972,9335079445721628926146),(973,1040449725382910154),(974,1135030266030686301),(975,9335079445721024839833),(976,9335079445721964413122),(977,8264857502583775559738),(978,129662016957052695708631072),(979,599227965676726780499659473039),(980,1085491220020134095),(981,10551947470165694996502),(982,136905507012789),(983,8412728724089973891266),(984,138552827691103),(985,117661569892447),(986,125908712865887),(987,3449175),(988,6641584558694414311482),(989,13087531094),(990,337600321879057191271901374645975575289894),(991,117660831694943),(992,3547439),(993,1950092726666313742),(994,3514655),(995,316948316947827721182359568416),(996,21269615559049534883933341935430975502),(997,16912908334),(998,128650914431082),(999,1117010367815278650),(1000,96217939001483),(1001,3189303323845227978463814813855142347509456928),(1003,986407080079573139),(1004,968356393055764614),(1005,702640713216827423),(1006,14430003350),(1007,139104865288312),(1008,3383631),(1009,8412710711340798976150),(1010,3416411),(1011,9298154428528594616476),(1012,1040449725382910094),(1013,2744607),(1014,136355549806721),(1015,15504015535),(1016,68917073707744516361486534),(1017,1482918),(1018,13087703215),(1019,102266259619903),(1020,127005338452110),(1021,623984042947741387884406759446),(1022,15503745190),(1023,783706608773414958),(1024,133056342990967),(1025,28411490926041094410125326),(1026,932332543839166510),(1027,2596440611528729532905826700935185),(1028,8486340030308973068315),(1029,2040037),(1030,12550586515),(1031,1135030815786868892),(1032,9187577552375861838018),(1033,623997044361407791260415459495),(1034,123709555384531),(1035,138554572284001),(1036,8855491099955487432747),(1037,96218677100679),(1038,125355601158291),(1039,69521315265629591570571398),(1040,131953543463056),(1041,76171219020334487710736585),(1042,136905372663977),(1043,13577380161131920498705),(1044,8080547694432385982598),(1045,1085497268072218825),(1046,977398780709625990),(1047,1228851),(1048,68917073721256414755258518),(1049,1013428127551529110),(1050,7600896314764337471503),(1051,118211594215559),(1052,106662426919046),(1055,8264843959342521901073),(1056,8412728726839155589314),(1057,968389382498336903),(1058,9187505493132019597506),(1059,134704335896726),(1060,68917073721253115616313494),(1061,1482902),(1062,8412728729038447247554),(1063,675620217716523094),(1064,16711876777),(1065,13087531103),(1066,8301967189356127182993),(1067,14429839495),(1068,1085491219147604166),(1069,8117553796213210562699),(1070,8043744266731232739423),(1071,10403102867),(1072,1302675),(1073,139100704637094),(1074,8043708237934213775455),(1075,8892357587952331268290),(1076,133053390684326),(1077,87421510361227),(1078,15101264077),(1079,1117016417008984216),(1080,119861130412127),(1081,119858848399450),(1082,10671571091),(1083,14698143891),(1084,7896134285344537362527),(1085,15101296841),(1086,1053959974374162527),(1087,963883579619401744),(1088,9335174024610325102761),(1089,963883581632667694),(1090,1080981572138434655),(1091,73148498426727470214791336),(1092,15503450247),(1093,8892357587952868188354),(1094,2765589156764294691260625411905737697142235158),(1095,86441406115155582617075737),(1096,12147933331),(1097,15503605935),(1098,123709823754385),(1099,316948316947827721182896439328),(1100,316948316837138248991225921562),(1101,8929260061856313491624),(1102,8412728726838417309849),(1103,2765621833508746609153550040083801900446900246),(1104,708130114515660456140170567702),(1105,86441664356061815668711446),(1106,5756068777307792465944),(1107,1040449725517127830),(1108,1135033563759697991),(1110,114363102093451),(1111,40213792054362926667938723761018363926),(1112,126455515504774),(1113,136903694819527),(1114,69521204589668203077222534),(1115,2596440611528729586949022229438486),(1116,702645111263338527),(1117,136904701657257),(1118,136905574064343),(1119,126455783997608),(1120,136903694917843),(1121,1121530463741403303),(1123,2765621833509598512457140910667261196303065110),(1124,1121530463741403286),(1125,1135043460975173737),(1126,8043428987816261165072),(1127,1089999768255258822),(1128,16980066473),(1129,616563661100750440629039333570),(1130,133053390684329),(1131,15101239504),(1132,16241819817),(1133,1040450275608510671),(1134,711654513232846881),(1135,16241868969),(1136,62871522033747764010164363),(1137,136905574195431),(1138,10671570959),(1139,16308756627),(1140,138550948733084),(1141,623997044324487282064988283088),(1142,9150512885652569923662),(1143,9150422813660022513722),(1144,1458345),(1145,7158124917955404873866),(1146,316948316837003108563388940310),(1148,9187505488733838868674),(1149,1914100217960792144),(1150,136905372786904),(1151,783713756471443502),(1152,932332544376061998),(1153,1135043455740551257),(1154,708130114515606412944642064401),(1155,87421241925767),(1156,963869287579066487),(1157,1080990915840237712),(1158,708177872693782347538854559775),(1159,118211594076231),(1160,136904701575369),(1161,711652310518079505),(1162,711652313672720417),(1163,1035947775424913498),(1164,9298280542512233480372),(1165,6369290704536314253480316262866991),(1166,15790989454375851376702),(1167,1121523315305537689),(1168,1544941103023950201102851956308327224059220709101758177327),(1169,8043708236831480209423),(1170,8855139800492855271457),(1171,139104932921525),(1172,136904701575337),(1173,16241868966),(1174,138554908754132),(1175,139104932790453),(1176,98968060362872),(1177,133052182536306),(1178,2596440617272418659860446982946848),(1179,119858043002970),(1180,2676369842749191530955164320352798599383605270),(1181,280423578098762286547066738301097442795542),(1183,614090803558148197280254673103),(1184,9187577558973267239080),(1187,1135040712196554799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1313607,get4 s1313607 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1313607 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c12a820d06f5 0x238c13481cb095a 0x1cfa0afc3f7082e 0xb541f4815f0142) (w 0x44426083cd019a 0x7840e5415f8262 0x57e088815f041b 0x130418480790729)) (q (w 0x684106811105aa 0x128203cc11102be 0x69c32a415f9016 0x1d24388420d917e) (w 0x1e410643959002 0x1f2203cc1110312 0x1b44358805d057e 0x17e406f86b287ef))) (q (q (w 0x1d6c08c811500ba 0x130c3ce83d30aca 0x3040fb81c90b32 0xf3405083f70192) (w 0x10e206fc80b02ee 0x7a42fd44a19016 0x236a34fc6c5050a 0x82447c82231182)) (q (w 0x13415a82b7059e 0xf4c2b2875b0232 0x3040d185990f3a 0x1a7c11f85890192) (w 0x28406f83430986 0x202c26083e90942 0x37e0bb83cd0312 0x123c35f80e70e39)))) (q (q (q (w 0x130c393879d112e 0x22bc0fb81c90b32 0xfdc06480c1079a 0xc2406f81770142) (w 0xb5408880790262 0xafc247874681cf 0x56435b87010dfe 0x39c0bb81cb03ee)) (q (w 0x1e409882d50222 0xb3e1f9840a81cf 0x13041f484270dad 0xfa421d86d68687) (w 0x37c07383430982 0x44416a83090262 0x98448c40df80f2 0x69c21584230432))) (q (q (w 0x62410640e7917e 0x11da06fc11101be 0x123c38f41a7829e 0x1a4c360420d8e3a) (w 0xba40ce89388687 0x10e426080a107d2 0x172a174c15102c2 0x2842808053033a)) (q (w 0xba41008487072a 0x37c0cf830902ee 0x37e09882d50222 0x21a174c4ed0c69) (w 0x340e4848b0812 0x12ac256880b03ee 0x1b5c23d80c10f2e 0x202c21c83410986))))) (q (q (q (q (w 0x44416a80cd1206 0x21a1fbc30901be 0x21e11f88db0622 0x1e41fb80e71205) (w 0x44416a80cd0312 0x804481407981be 0x33408880df00f2 0x55400381f880f3)) (q (w 0x7bc17280df801a 0x44605483f3033e 0x4420fcc8c7113d 0x7bc22741118962) (w 0x16240d081b685ab 0xb960f781b2836f 0x17e2088c11100f1 0x1d7415f86b3050a))) (q (q (w 0x20d407686b287ef 0x5dc08c811500ba 0xf5c2538564822b 0x1ac40bd805d057e) (w 0x4c4368867b0d9e 0x180c14286dc88ef 0x1b943c4860a850b 0xdfa23dc6c10e3e)) (q (w 0xdfe19d833f04aa 0xd0a243c4b100f1 0x12d41fb448b857e 0x13dc2ac83d307ae) (w 0x2840bb81f10b3a 0x1af410686588943 0x1d7c24583d6841b 0x83427b87c50ab2)))) (q (q (q (w 0x4c4250420d822a 0x154a245c11100f2 0x1d52250c3050666 0x8fc2c984a78412) (w 0x154c02688028aa7 0x55c25088db06ba 0x202c07780c10b12 0x12cc1f484b50142)) (q (w 0x109c0fc44a18d0e 0x2840bb86870942 0x4c424584b307d2 0x121c08880790612) (w 0xf4c1fb83d683f3 0x4540f884f70ab2 0x474182411582ee 0x113a08ec09b08da))) (q (q (w 0x47419f8409124e 0x7340e58687096a 0x12cc23b833f9016 0x121c03c830902ee) (w 0x1ac21fbc1f90222 0xb92245c6d1126a 0x88416a42e58136 0xb940e5868706fe)) (q (w 0x3341e681cb07ee 0x12cc23b81f9090e 0x5dc184811100f2 0x8360bb820c85ab) (w 0xcfe343833f01dd 0x1a1c19f843b01dd 0x7e416a84b307d2 0x44403c84870612)))))) (q (q (q (q (q (w 0xd0426484aa81df 0x3bc1ab86870fbe 0x122a077c48700f2 0x47427d41f98f1e) (w 0x12d408a80a10396 0x72c17284fa822b 0x45425a820d0142 0x6ca08ac17703f2)) (q (w 0x5bc0b488bf000a 0x12b4255848910d2 0x28429e843c823b 0x17432c82bf0ebe) (w 0x1cdc2ed88ed072a 0xd0408e8341079a 0x3340bb8189022a 0x44403c83090262))) (q (q (w 0x22208ac0ef090e 0xffc2fd815b0746 0x16e422681c70802 0x15ac16482c5085e) (w 0x225c1f282c70ae2 0x1b3c2cf85a10e8e 0x1e3c36686d10cf6 0x6ca044c6c90da6)) (q (w 0x237c45f89410912 0x1e9428d415b8182 0x7e642188b0838f 0x72c0e6875308da) (w 0x4c4259808902b6 0x17d20adc2990312 0xc2c29680e501b2 0x10541078141040a)))) (q (q (q (w 0x1d7414283eb058e 0x14040f8805b111a 0x15ac279858f11ea 0x1d1c44b82890b42) (w 0x73417281f881b3 0x12d406c80a10396 0xa640c484b30112 0x226098815b072a)) (q (w 0x23d4280805b01c9 0x43c175833b0142 0xa1c294852d0b16 0x15c42c2842f0862) (w 0x5b438c859f07ca 0x1c8c354864f0e06 0x176c4778735072a 0xd541ab811d0966))) (q (q (w 0xf34044834106a2 0x4540c48131019a 0xc240bb848701de 0x1e425b811100f2) (w 0x22a03cc62b00b7 0x237448985ad033a 0x3660d387048113 0x1452077c2fb127d)) (q (w 0xee41e9889708be 0x7c42f7862d0742 0x2240bb84b50c36 0x184c259862302f6) (w 0x1e4258805b0c4e 0x12d41ce410f819a 0xd2c25684ab0c32 0x16c258810f0682))))) (q (q (q (q (w 0x12d430d410f80f2 0x225c0f885ef0742 0x47424a83410223 0x43c31084b10c4e) (w 0x3340bb81890112 0x1e2044c07900b6 0x7c446e410f8962 0x5060f78768822b)) (q (w 0x189c24783570221 0x1e40bb80890c52 0x33408a810f00b6 0xb1c0dc405b80f2) (w 0x225c107858f058a 0x105424884f30c2a 0x43e0d3815e8113 0x16e02d84b700f1))) (q (q (w 0x7b42a040798bda 0x4560f685d08223 0x192c05684bb0881 0x6ac24187f30396) (w 0x4540fa86f9006e 0x20b20adc80b00f2 0x12a20afc02b066a 0x10740e481a788d2)) (q (w 0x7b446e41b982c2 0x6e40ad41f989d6 0x6e60f6865482b7 0x69423381d70fa5) (w 0x13c448d80bb0352 0xf4c44b85650eb6 0x5dc1e681b90f3a 0x12e403c871b02b6)))) (q (q (q (w 0x12ec29141d78976 0x2840d2819f033a 0x75c0b081cd0392 0x7e20ebc4b902ee) (w 0xefa0fcc5a9033a 0x5ec2fd81570926 0x18142fa86f90fe6 0x8160bb81f50c16)) (q (w 0x6942dc84930cd5 0x1c9c2e185b30176 0x5840ce81cd0392 0x4cc0fc82050372) (w 0x56c02d81d7025a 0x1d8c49d415b8972 0x125c12541d782ee 0x5dc266811683f3))) (q (q (w 0x13425382b6822f 0xdc420481190b3a 0x12ac254875b0142 0x70c3f985650396) (w 0x1e740fa83d30376 0x202c0bb83cd022a 0x56c34384bf00f2 0x8362a4834e840b)) (q (w 0x284322845b0bf5 0x17f40dd81cb0352 0x4b408a86090e7a 0x5dc4058079040a) (w 0x81625f815b0d0e 0x28439681d70dad 0x7d40dd81cb0352 0x83e02d85ed0372))))))) (q (q (q (q (q (q (w 0x81410781b90ce1 0x8160ad8687079a 0x83e0bd848f077d 0x15041c183ad02ae) (w 0x92e0f688690e76 0x452142c48f09fd 0xa4426242879016 0x2b418187fb0f2e)) (q (w 0x6a41b884090142 0x59c25584a90396 0x1fcc0e181bb02ae 0x17b4143880b03ea) (w 0x56c343805b040a 0x1a1c1e682870ce2 0x1cb40eb428982b6 0x72c0d487bd0142))) (q (q (w 0x7d43f981bb02ae 0x16c2f682890496 0x5dc0ad8687040a 0x814144824b0ce2) (w 0x56c3438177079a 0x75e056889082b7 0x16e436284cb0cf5 0x2ec12c42058d9e)) (q (w 0x344189809e84b3 0x27e05d81a90676 0x24a425582870b19 0x962144c15b0682) (w 0x1b5c05d81cd02c2 0xd0439383490bda 0x7b40ce865484b3 0xb161a486d68523)))) (q (q (q (w 0x1e4148809f0e4e 0x56c1a0805b04b2 0xff4152415b8512 0x1f043f084f3031e) (w 0x96631a85830af2 0xa1a06cc4b901b1 0xa260f6842b02e6 0xa46405881310d1)) (q (w 0x36425c82c79042 0x22fa06cc15b0312 0xb960fa82d58376 0x202c06c819d022a) (w 0x209a06cc15b0312 0x12fc2ee4115882a 0x12443af87c50b5e 0x16a42f1813300a6))) (q (q (w 0x16c0bb85d50bd6 0xc260cf81b885d7 0x734016809b0035 0x2ec0d4833d0676) (w 0xd041a486d70037 0x11f43ce8727112e 0x12e425f83950612 0xbac0bb83cd0312)) (q (w 0x68a185c15b01b2 0xf8a189c1ed11aa 0x5dc189847d097e 0x6240ad830b01b2) (w 0xd24393433f8972 0x6c189847d022e 0x1d7c3e2833f0682 0x62418584b9072a))))) (q (q (q (q (w 0x56c06c82eb02ee 0x36644388be8037 0x62425c819d0e09 0x19aa00dc01b02b6) (w 0x1cec08bc6f70922 0x69408883ad089e 0xa1c45f81ab0223 0x19ac2e142eb8312)) (q (w 0x4cc482430b8b66 0x12643af87c50616 0x28405d81a50dae 0x5ac38981cd0392) (w 0x44445f413385d6 0x6240f6819d050e 0x1a14335870a8223 0x1a34335871885d7))) (q (q (w 0x5dc0888132867f 0x44603c801b02b6 0x4ce0d5849b1261 0x444474815b128d) (w 0x237c144824a8223 0x6e088801b02ee 0x56c0c488e90e09 0x247a00dc01b0222)) (q (w 0x6c315411186d6 0x6a0adc4b10037 0x7bc275424b83e2 0x6c24a85e30d0e) (w 0xd2e02d815b0bd2 0x7740bd84b30bc9 0x28427881cb034a 0x5dc1a588f50a3e)))) (q (q (q (w 0x173406e88b90036 0x16c2ea85cf0496 0xd2e0ce873c80b7 0x4b43ed860103de) (w 0x132c25a86e486a3 0x12cc3e6868d0b92 0xd5622585e10342 0x7e424b83a10dc5)) (q (w 0x7e43c3820483f3 0x10ec23d42058c8a 0x12d410280bb0222 0x8161aa84b307d2) (w 0xd5645187ab0bf9 0x5ec128c2510dbd 0x44c0e581a50e82 0x12d42bd83550142))) (q (q (w 0x12cc3af87c50496 0xdc60bb815b0036 0x1a2c02c84b50cf9 0x18c434086750bea) (w 0x16c0ad820506e2 0x8160bb801b0496 0xe543c7836b0239 0xdc6259801a823b)) (q (w 0x44c050882f03b9 0xd562bd835502f6 0x17d434580590cf9 0xd5431886810cea) (w 0x13c43af87c504a2 0x92c128c4b50a3e 0x56c102811d02ee 0xdc40c4801b00b6)))))) (q (q (q (q (q (w 0x1742818342840b 0x14642878191009a 0x7340d2815703ba 0x2ec0d4817b01ba) (w 0x1c0434587170c12 0x94424d848f0e5a 0x92c00d81770966 0x776102815b00b6)) (q (w 0xdc412582510035 0x8140ee880102ee 0x92c00d835102b6 0x7740a0801a83bb) (w 0x50600d84b10d0e 0x12d430d862d03b5 0x12cc311817b02ee 0x474309851f09e2))) (q (q (w 0x16c125814102b6 0x7740c481770036 0x43c10080e68037 0x130c0fc86d680b7) (w 0x6c0f481770c8a 0x164373410f8222 0x1ab438387250c1a 0x7a408784c30ca6)) (q (w 0x10e2087c01b02ee 0x43c39341118176 0x43e00d8079097a 0x16a08ec4bd0035) (w 0x1b9202dc01b0312 0x1c8c30580590986 0x1aa43278703072a 0x5dc0f4811d00b6)))) (q (q (q (w 0x1cf202cc10f0036 0x7a440581e70402 0x16c0f4860a80b7 0x16600d8059025a) (w 0x123c39687010221 0x16424d8079097a 0x27c193405b8036 0x5dc44b83410692)) (q (w 0x1e7402c849b097a 0x1e40f483cd0986 0x103202dc05b0036 0x6a2087c16102e6) (w 0x225c1a4832703c2 0x5dc1e684c30f3a 0xe5400d807903d2 0x16424d805b023a))) (q (q (w 0x156415d86d680b3 0x180439e405b89e6 0xe54190874680f3 0x47624d82c50223) (w 0x6c02c81e908f9 0x18040f3834a8283 0x1640a0812d03d2 0x18ac00d84b70036)) (q (w 0xdea00dc01b096e 0x238c1cf817f0902 0x71a02cc4b911fa 0xf343ce891b0bb6) (w 0x113c110837e825b 0x31c0e581ab08e6 0x176c09688968283 0x4e4096c3cd0f3a))))) (q (q (q (q (w 0x67c0a084bb0612 0xf3402c801b0972 0x56e0f6875080b3 0x1640e3c0490d1d) (w 0x113c08b893080b3 0x1cec2a088bf034a 0x45e0c481ed033e 0x1640c481330c8d)) (q (w 0x50409641338036 0x4e41e681330976 0x6c25c8059022e 0x45c0248750822f) (w 0x16432381ab033e 0x16600d818911ce 0x954415843304d1 0xc5c063837b04b6))) (q (q (w 0x23f420b88e30f22 0x82413f8838822f 0x1cb42ed88968267 0x6c08b84bf0f3a) (w 0x17c42d54141879a 0x63c02b89230b66 0xd0c2b287c109e2 0xf343ce81390582)) (q (w 0x7340ab81cb034a 0xc3404d857e83bb 0x7e611f88a7067a 0x7e416081dd0e89) (w 0x4e40a080c70396 0x12fc0cf81b90f3a 0xf3400d8059022e 0x125c2b64117838e)))) (q (q (q (w 0x1504395865b02f6 0x3cc0248121018e 0x3ce1a981ed02b6 0x1e4418b833506f5) (w 0x105c471826902fe 0x20e20a0c3e911fa 0x20e20adc20904fa 0xacc157806d040e)) (q (w 0x1340c7415b82b6 0x2f42c8812702ae 0x56c009800b01f6 0x16c3a387c10572) (w 0x222439685db0a3e 0x67c26280f30272 0x16408b81410036 0x2c2dd405b879a))) (q (q (w 0x6ca079c18900f6 0x3cc45381bb05fa 0x7343ee8829024e 0x222402d80c70396) (w 0x16408b801b098a 0x67c44d405b838e 0x16400d81890c8e 0x124c367405980b6)) (q (w 0x724238810e80b7 0x43e0d180f382c2 0x181a08bc18900b2 0xf220a0c5ab0592) (w 0x15e408a86891032 0xcfc0e384f30a3e 0x69c3b382eb0616 0x7340d280c70972)))))))) (q (q (q (q (q (q (q (w 0x68c0b9816b0392 0x62402c81170036 0x1c3424c86d0822f 0x106020818282b7) (w 0x1640bfc1890625 0x1a1c0d14183822e 0x62402c811703bb 0x156439684f283f3)) (q (w 0x4542d4420587a6 0x1cd439b84ed06ae 0xe5408884db0e4e 0xf340c481f9058e) (w 0x60c09c811700b2 0xc6c41c4059838e 0x446090812501e2 0x4561a980c70fba))) (q (q (w 0x239c08880c31071 0x7b40ce81548223 0x4462428111022f 0x192c186841b06f5) (w 0x60e0d580370952 0xf343ce89210779 0x13c448d84f283f3 0xae41e885650ab2)) (q (w 0x1a40918103115a 0x4b449281f90bb2 0x71c1e6879d0bb6 0x12e406381830976) (w 0x1fcc0e186470396 0x6240d081f50356 0x16408888e7079a 0x1842a5412d8036)))) (q (q (q (w 0x20e40b385908307 0x8ae030822a83f3 0x20e2125c0c3120d 0xd4c1258485022e) (w 0x9c208bc01b00b2 0x20e422481830456 0x101c1bd8215043a 0x12ac25480c70836)) (q (w 0x1fcc0e1884b0c8e 0x6840fa80410376 0x1832020c8610496 0x176c2f68205026e) (w 0x60c0e383cd0f3a 0x7d442580c70f2e 0x45c02088610496 0xf3400d8059025a))) (q (q (w 0x1941dd40418312 0x1960b5828680b3 0x34e06980f7005d 0x34c1bc806503e9) (w 0x6ac3ec8211042a 0x72c0e6831b1072 0x484092803f11ce 0xde406840658166)) (q (w 0x6cc0de8211042a 0x72c18d8839022a 0x2cc0908125007e 0x7d2069c28906a6) (w 0x2cc03280d3003e 0x44425d810280cb 0x125c07540d391ce 0x18cc427852f034a))))) (q (q (q (q (w 0xfc06b88610396 0x2c40698121024a 0x484092803f00ca 0x6c1e680410166) (w 0x19623981ce8083 0xfc03d82db0fb1 0x140b480968163 0x3de01f810281a7)) (q (w 0x31c09080b10249 0x169c2a2863c8163 0x45605e80a10a5e 0x1c208bc06d024d) (w 0x2cc24e407182ea 0x4b602481da824f 0x208a0bac04903f9 0x1243b741bd8436))) (q (q (w 0x7f61e3836883b7 0x7ca102c2130ca1 0x84404741f38426 0x4f61e5813c811f) (w 0x145a108c4210ec1 0xc34187421d8092 0x946024857a8457 0xd620dac0490369)) (q (w 0x78444d426983f6 0x9c6270834683c3 0x8da0c6c3c10319 0x202c40942378092) (w 0x23e10d808e84fb 0x220210dc3c504d1 0x67c32a4269829e 0x104144c1e7050f)))) (q (q (q (w 0x4843d381248577 0x1b40a340bf817e 0x68c0f388d88583 0x104163c189058b) (w 0x176c08a42db8576 0x48c09080610166 0x15da08ac24b079a 0x21d40308127026e)) (q (w 0x18612581230242 0x7a4030879d0229 0x1861e684c303c6 0x554006c00d03f1) (w 0x21840f3820101ce 0x62416d80611016 0x12f415d80410036 0x9c28940618082))) (q (q (w 0x2fc02040278e9a 0x12f400d8061018e 0xb2446640418082 0x225c3a3875d0282) (w 0x2fe25b804080c3 0xe0c03c87570e75 0x2352073c8730c76 0x105413841159042)) (q (w 0x1a1434685b3024f 0x39c02486870d12 0x39a030c72d00c2 0x7c405f8061033a) (w 0x40a030c04103de 0x494068803f011a 0xd042ed80b30242 0x7c405f83cd00c2)))))) (q (q (q (q (q (w 0x10425a80410036 0x2360f788d880c3 0x2cc024811f0a3d 0x2342df873b0a82) (w 0x6c0f881ef00c2 0x12cc05f872d0082 0x23940ed40618082 0x147c11b87c101ae)) (q (w 0x1cec2a0804902f6 0x18425981ef033e 0x6c02080bf0e5a 0x55440e800c80c3) (w 0x7bc434816b01b2 0x62405f80611016 0xeb2006c0410036 0x12c400640619212))) (q (q (w 0x1e14298400d8082 0xc6c3ec40418a0e 0x484092803f10c2 0x6c00680bf818e) (w 0xe3425d86d8801b 0x6e024851f09e2 0x17b2068c53503f9 0x18ac2e580530aea)) (q (w 0x39e36b872d02ee 0x228a068c0d10c69 0x14ec0fe4141814a 0x9c643081f883c7) (w 0xaee0cf81e70c7d 0xdf2164c00d0de9 0x169216dc3e111ae 0x1a3c37382a90092)))) (q (q (q (w 0x4540d142eb8bda 0xb1e0c482c7022b 0x1952175c2eb0e4d 0xb1c0ce82fd83ce) (w 0x41c04081248613 0x38c30640818166 0x5a43f980d88617 0xc240ce824b0312)) (q (w 0x1214138430f858e 0x1b5a189c1f502aa 0x72c050872505d6 0x1cb418783130376) (w 0xb1c0408309033a 0x21dc3cb42eb8592 0xb1c12582eb0306 0x74040802e8497))) (q (q (w 0x2cc0478107024a 0x83448e401d833e 0x1a3c373834d0092 0x1c9c42580a10bda) (w 0x30c18d81248103 0xa1c04086d6820f 0xb241258289003a 0xec03d40818e4a)) (q (w 0x21ec16b837d0632 0x16041d583df07ba 0x98425f826e8077 0x54c1f083df05b6) (w 0x48c021839880f7 0x8540a6820d81fe 0x8561ee837d061a 0x8541d286af10cd))))) (q (q (q (q (w 0x7d40a9807b05c2 0x62408381a10076 0x150200ec877003a 0x15a4092403b897e) (w 0xa2400e808080f7 0x1b9a00ec2c90496 0xaa2040c62b121a 0x1ba43044107814a)) (q (w 0x92e2f486d30c4e 0x202143c12f0b55 0x1cb4040c75f0f8a 0x4ac23142c782ee) (w 0x172c373860d00a6 0xb1a175c1770c56 0x5fe00e830902fe 0x22c49b810709d5))) (q (q (w 0x16843db808103da 0x2060bb86d70e4e 0x20437189330495 0x1d7c3e2817f033a) (w 0x20600e81770e5a 0x452083c0ed0439 0x5fe18481158312 0x1834067839b086d)) (q (w 0x1b9c17886af0d1e 0x1f940dc81f502a6 0x67436b81770b3e 0x20437a872d02fe) (w 0x1c94006801d0612 0x5fe45285ce8103 0x92e31581290c19 0xb1e31281290c0d)))) (q (q (q (w 0x18fa184c4c30101 0xc2408a430f83da 0x183412588a2822b 0x1a3c32a80a503da) (w 0x1f1431586d70bda 0xc2439681770ebe 0x45608a819d003a 0x2362125c1291145)) (q (w 0xf82184c1a31042 0xe941d382e3113a 0xc2438486af019e 0x45404081890592) (w 0x92c18785fe8103 0x19fc052875f0f8a 0x1b1c30e82bb0bbe 0x39a067c19f0e5a))) (q (q (w 0x28c27581290342 0x67c0f481e700f2 0x39a051c01d0102 0x16b404585ef026a) (w 0x2040cf801d0b9e 0x5fc0948286822b 0x39e00e80e7050f 0xf7c12f81db0075)) (q (w 0xe0a01dc73b0756 0x29401d89370552 0x39c32d81ed09d6 0x6840cf801d022a) (w 0x4bc40340e78102 0x17ac31485c9014a 0x33c0d080e70daa 0x143c2d087b7001a))))))) (q (q (q (q (q (q (w 0x20439680a309b6 0x228a051c01d02ee 0x17fc05087c50256 0x19fc0f6801f0ebe) (w 0x187415d85bd0c7e 0x128a067c1a1033e 0xdbc35782eb088e 0x7c05b802f01aa)) (q (w 0x6840fa81530382 0xbf43af87c5011e 0x3439680cf033e 0x740bb80810146) (w 0x76040819f0372 0x8040aa89310b45 0xbe405849b03ce 0x2060a781730855))) (q (q (w 0x21a400380110b31 0x12c3b5401183ea 0x18cc025c81105c6 0xdb4257880b0cee) (w 0x114c370408f8956 0x63c196834f053e 0x15e43db850f0dae 0x28e27985a109b6)) (q (w 0x202c34a804b0b4d 0x12e255836d095e 0x28c25f86a11051 0x48c00084f500be) (w 0x63c179804d0032 0x5ec0ff832b065a 0x1edc287813f02f2 0x125c2d084db077e)))) (q (q (q (w 0x218404780490096 0x55c03f82c9021a 0x104c0e580a102ce 0x1fcc25583410836) (w 0x6ec45f81c30952 0x202c01781a30022 0x600e81890102 0xa5c2b3807d0109)) (q (w 0x2c40882e3112a 0x1c440580cb0026 0x12ac1b684af0952 0xb8c470886a8033) (w 0x218400086a70a5e 0x102420d836d0032 0x22fc25484ab02ce 0x440dd81c30fe6))) (q (q (w 0x62416484af0346 0x74040802f1016 0x70c10884a88003 0x105c06c40198376) (w 0x20400080190856 0x60c4801d005e 0x94200ec22d0db9 0x2025c75f0f8a)) (q (w 0x12cc2a0405f811a 0x21cc071823702f6 0x17c39d8079096a 0x40f781eb03e2) (w 0x5ac06f405f8e5a 0x17c40581eb10d2 0xb6a000c00103de 0x7f202fc3e1070a))))) (q (q (q (q (w 0x21bc02f40718586 0x425e868e80bf 0x1fe39c83c880fb 0x12f403e80490a3e) (w 0x3cc3b3407d8002 0x5b40bd805a811b 0x246c28c850f0316 0x7b43f981570976)) (q (w 0x135c3e7808d00c2 0x62400084bd00fa 0x15c16180d080b7 0x16cc3428679082a) (w 0x18633d868d0d12 0x16e00084b900b5 0x16a03ec3a907bd 0x19fa000c0010962))) (q (q (w 0x1a2434285b3024e 0xd2433f405b8092 0x16e024805b0cf6 0x1b5a046c11d0de9) (w 0x223a047c5ed069a 0x1b5c31585ed01ba 0x1d7c3e2860d0092 0x232051c68f0092)) (q (w 0x181a046c2fd038e 0x32e2f386250282 0x28e39682fd0145 0x33e2ae81e707d9) (w 0x19cc068c19705f9 0x4e437a40e78002 0x6640cb8727011a 0x74c1f887ee811b)))) (q (q (q (w 0x1f1445040f3832e 0x1d7c30e85ff0cfe 0x187202dc05b023a 0x45623e85bd107e) (w 0x454396805b0e4d 0x7d400f80a10166 0x16e0cc80f3011a 0x39c02d81970371)) (q (w 0xb1202dc0010ce6 0x95422e408d833a 0xae436182db07c2 0x1cb420a80a70c6a) (w 0x47638987210af2 0x5fc09781350bdd 0x172c047811d0146 0x1cb4347804909e6))) (q (q (w 0x157407981970332 0x1c9c02d80e70002 0x39c2ae81970372 0xdd401c408f8002) (w 0x1b0c1ef83e10516 0x15e405386350572 0x28e20a84f30b96 0x1994053c12b11e9)) (q (w 0x28c30385c50c4a 0x352051c68f0092 0x29a06ac3e102e2 0x1a1431088090092) (w 0xd0405186030b82 0x28405b80b301aa 0x7d40a981c1003e 0x1f2a051c199032e)))))) (q (q (q (q (q (w 0x1cb405180a783da 0x39c2ae80f300b6 0x22da051c08f0002 0x28405986290256) (w 0x1240f6801f0c16 0x28c34b83ad0b92 0x65c0cc808f019a 0x157402d83cd0e5a)) (q (w 0x33a00fc00101ce 0x7c02dc19f0336 0x32c344401f8002 0x12f40e3408f8da2) (w 0x22438940a3803e 0x1ab438387270dea 0x176c051801f08b2 0x44430640898e42))) (q (q (w 0x4c409b85cb0c56 0x156437a85ed0eca 0x28c00f876709e6 0x1712051c0890bb6) (w 0x179c377813b0332 0x12f42ae80890146 0x2052044c001003e 0x12ec04a83010882)) (q (w 0x70c0d581cb08ea 0x12f425c83e703ea 0x40538089003e 0x110410c86388113) (w 0x1db423a84bb0602 0x70c0d581c103ae 0x2243e58199032e 0x157425c80f307ce)))) (q (q (q (w 0x22600f8001097a 0x425e819b0ab9 0x179a00fc01f0112 0x23432a4089858e) (w 0x23606884bd03ce 0x25631284510c41 0x28e0e481ad01b5 0x29e434816b01b1)) (q (w 0x29c05bc14f05a9 0x3360c487ca8197 0x100412785330469 0x166c230804f01ca) (w 0x1c342e2868907ca 0x15ac38e86a30e2a 0x22447a85010b42 0xf9438d404f8c92))) (q (q (w 0x34620a84010e4a 0x55c0508095009e 0x7b43f987130396 0x16842b580bf0376) (w 0xe5418f80cd038e 0x7c04680cb0332 0x243c201404f8e4e 0x6cc0ab81c50136)) (q (w 0x1c8204ac1bb10d2 0x16842b5871301a2 0x7340ab8395038e 0x23400f804f0176) (w 0x26c0dd83ac8137 0x32c0cb804f0352 0x1fda027c08d003e 0x2340e3409b817e))))) (q (q (q (q (w 0x147c03f868e8177 0x31c3c6862a80ff 0x72c37385ed0142 0x6ac25d86f90b96) (w 0x1d6c34780cd0332 0x2ec03f80170a3e 0x13e027808d003e 0x1c9c02784910e25)) (q (w 0x1fe17383e0809f 0x72c2f680a10495 0x2fc31580950352 0x147c2d0875b0ad6) (w 0x12438984910c1a 0x1c8446584b90d1e 0x256027808d003e 0x29a05dc14f08f1))) (q (q (w 0x25404681ed019a 0x13e393804f0972 0x162421d816f084d 0x21b403f408d8542) (w 0x10e4207823d066a 0x68c0a8816102e6 0x19cc1648655033a 0x13040f383e9011a)) (q (w 0x189a03fc01f009e 0x2563098623041e 0x20d42478129098d 0x32e34585f50baa) (w 0x33649d813d0685 0x1f042d8862f031d 0x17a4094860881a3 0x34428f848f01ab)))) (q (q (q (w 0x23404a80cb019a 0x119204ac55d07d2 0x32e0468133057a 0x1f040c7805d0d85) (w 0x33406a848f0a3e 0x28404a80cb0c56 0x6ec42581a90852 0x24ac0fa815702ce)) (q (w 0x1fc0ee855d0136 0x1fe027801f017e 0x9d42b185670fcd 0x3743344095847e) (w 0x183439c862b0d86 0x28437a80950d1e 0x6ac41081cb0976 0x3425c80bf03ea))) (q (q (w 0x7c03f84bd0aba 0x1fe02780f3009e 0x3c4427409583d2 0x222406383530242) (w 0x1743e1409b863e 0x55c04686b70646 0x24ac0e883830022 0x5dc045868703da)) (q (w 0x13c00f86870136 0x4604a855d00fe 0x26e49b81070a81 0x722065c10f009d) (w 0x3040f68599089e 0x10fc07782330192 0x26a066c19d07f2 0x1cec2a3805d0976))))))))) (q (q (q (q (q (q (q (q (w 0x67404580cd03da 0x4425c80bf0196 0x13c00f80950aba 0x3cc027401180fe) (w 0x222405840118022 0x1fe1b2809e809f 0x22fa008c0110e4d 0x256008819f03c2)) (q (w 0x13412f87e90121 0x27e164855c8137 0xa1c392848f098d 0x604315807f0136) (w 0x2fc144809f0342 0x27e008801f012a 0x46c05085b70395 0x3b4247875f0f8a))) (q (q (w 0x3360d0809a8197 0x32c3e0803b10e5 0x18fc04581810a3e 0x123c0f6873b001a) (w 0x7b41c1863f019a 0x67c006809f03d2 0x7c0088095017e 0xe9c0de82228077)) (q (w 0x1c9a04ac4bf074a 0x2fc0c080170076 0x6a01dc011003e 0x1bac2ff86ed0922) (w 0x6e2ae800d0cfe 0x12440bd862d046d 0x184c31086230c36 0x16cc0298462813f)))) (q (q (q (w 0x86a029c67d0bea 0x170436e85970f26 0x124438586851012 0x34c25d80f68197) (w 0x3460638121024a 0x14c12881130b2d 0x1f14278846f0ade 0xa1c065875f0a3e)) (q (w 0x6c03f81a1013e 0x34425d81810aba 0x4425e84b9033e 0x6e393801f0076) (w 0x12428f80c7023d 0x5ec076823680a7 0x27c25d8872813f 0x14ac24880530116))) (q (q (w 0x7b439d83ad0a82 0x12f42ae819f0036 0x4400f803b0972 0x143c0ed871a8037) (w 0x27e347825109fa 0x32e27e850f03b5 0x6842de81150435 0x1b641c6851b0f8a)) (q (w 0x19fc30e85ff0dda 0x27a068c55d001a 0x68404d862b050e 0x157425c80d100fe) (w 0x3b42cb409b8976 0x6443be82a6813f 0x27c28c850f0a76 0x2840db854704da))))) (q (q (q (q (w 0x33407680cb0236 0x150431f887302f6 0x7b439d808b03a2 0x3405f81810136) (w 0x12f40cf84bb0aba 0x7c01d84b90036 0x46008819b0022 0x7bc053401b896e)) (q (w 0x22fa00fc01b0022 0x12c400f403b91e2 0x55c3ac401f8022 0x105443485410706) (w 0x1cec02485a10ad6 0x14ac1d684b10922 0x12cc00d81ef032e 0x155a045c011003e))) (q (q (w 0x155a04dc0bb03de 0x12c404d409f832e 0x6c008801f0116 0x6c0cd801e8037) (w 0x7bc343863e8037 0x12dc2ae84b1001a 0x14a00fc0110036 0x15041d68383091e)) (q (w 0x13c09080590f72 0x157400081ef018e 0x6c34380110966 0x3740948284809f) (w 0x13ac3b4838300ba 0x1fc1d6854700f2 0x13c3fb873b03e2 0x7c1f48687011a)))) (q (q (q (w 0x12dc2ae800103de 0x12c4008801b0966 0x2ec0e9401f8022 0x7c25884b707d2) (w 0x7e008801b0966 0x18fc0aa87a11115 0x1574006800103de 0x10641f9819f096e)) (q (w 0x6c00f80110152 0x10a2000c01f0336 0x5940514011835a 0x7e41481228037) (w 0x1f5a027c1b10851 0x169c3ec40538182 0xc3445a405981f6 0x1fe29883050432))) (q (q (w 0x1092045c69b0445 0xabc10b821f051e 0xfc272409b8d3a 0x3fc02c40a3808e) (w 0xbcc1764059863e 0x21c42fb851c814f 0x1aca054c0030f16 0x32e1e1861b0796)) (q (w 0x22240e6816300f5 0x1ee06180050976 0x482066c22b0605 0x1ee061807b0202) (w 0x1ec068c4b50f61 0x9cc2b482b080f7 0x314384884081a7 0x36416580d281b3)))))) (q (q (q (q (q (w 0x31425d8009000a 0x1ec0648241067a 0x58c03a81848013 0x1ada004c0030012) (w 0x1b0a03ac61f0796 0x24069c62b0796 0x1dc2004c4c3096a 0x7342b48837072e)) (q (w 0x1ec42b80c9000a 0x2625d80090986 0xbec06cc3e90821 0x240b380b90486) (w 0x2a4004c4bf00f6 0x324032884280f7 0xf1431540a980f6 0x9429340b98dce))) (q (q (w 0x90419e88430152 0x210c182807b0192 0x240658587000a 0x1b6a054c07b0192) (w 0x2a406dc61f078a 0x1943a640a98012 0x1ec0648125004a 0x1401340658152)) (q (w 0x3240048065024a 0x45a002c0a900f6 0xf1c31b400981fe 0x18da013c0050b4e) (w 0x48a032c5210796 0x17dc036807b8146 0x2a6438878b000a 0x1cc03688610205)))) (q (q (q (w 0x2a425e81250242 0x1ce010878b10e2 0x2a629083c50c79 0xcd4064c7af055d) (w 0xad206ec0c506b6 0xcdc06440e58086 0x3c07280c505f2 0x31417c87af066e)) (q (w 0x1dcc42040c9801e 0x3141f0800f066a 0x1406080a901b6 0x19a072c0c70196) (w 0xebc0fa40678356 0x1ebc420806707ba 0xf9c06480e50596 0x36c25e84b10972))) (q (q (w 0x31c06580a9001e 0x1cc00280c50182 0x193406240678976 0x3143d083da8193) (w 0x1ebc17c883081cb 0x11cc0e540e78596 0x72c0d580c881df 0x12f425880ef1062)) (q (w 0x19c3ee80db01ce 0x32625d8073018a 0x213c079c06d0249 0x8400280c9009e) (w 0x32625d807300ce 0x19c06480ef0a61 0x19e00284bb00e6 0x32631183cb0d75))))) (q (q (q (q (w 0x1f62077c36103a9 0xe6407bc03f10be 0xacc06e82af0662 0x1abc384884104e6) (w 0x3ee25a8005018a 0x40e1038209055d 0x3ec38486af0f5d 0x3ee062835b096a)) (q (w 0xabc1038709088d 0x12d407d839107b2 0xab207dc0c506c2 0x37606e833101ee) (w 0xce207bc0fb01a1 0x88a07dc20b040e 0xe3c19c82390e12 0x12d406283a7074a))) (q (q (w 0x3dc06283dd01f6 0x12d406980d101ef 0x36c0c380ca81a3 0x34e3c580c506b6) (w 0x2a600780130151 0x3441ee800501a6 0xf7406240d3818a 0x34c3d080b8820f)) (q (w 0x1e2c06580ef01b6 0x34405480c500ce 0xf1c36040d1800a 0x21dc06840d38daa) (w 0x1e5c036881e81df 0x12d4068800501de 0x16602c8120821f 0x140878111818e)))) (q (q (q (w 0x334062411381a2 0x21e42a580d0819b 0x456089800501de 0x134c38981950d85) (w 0x14242bc80d3110a 0x12fc030887d03b6 0x13403584c31106 0x3fc435887f022a)) (q (w 0x1426980ef10f2 0x44408984b501a2 0x213a030c0d1000a 0x31c1b1800900a6) (w 0x14062810f063e 0xb9a004c06101a2 0x9e442283e104b6 0x3c07f886b019a))) (q (q (w 0x21dc36580c510f2 0x1840688067000a 0x22cc12340538012 0x14c0638363067a) (w 0x1406280610012 0x1403d400981a2 0x1e02029c0d100da 0x84029800510c2)) (q (w 0x1f62029c0d10012 0x14c063800510c2 0x14c06380f301a2 0x264090405381a2) (w 0x21c4063853100fe 0x19c068800900a6 0x9ec2824009800a 0x1dec1ef828b088e))))))) (q (q (q (q (q (q (w 0xb5c102874b0f7e 0x1e2c25a878b018a 0xd8404540538012 0xfcc05a406186b6) (w 0xfcc2da4067849a 0xd8c030406b8d56 0x374159406185ae 0x87c10983a710b2)) (q (w 0xd8c1b0806b00ce 0x2406282d7000a 0x19e25a84bf00a6 0x1aac0ec83f30445) (w 0x3ec1d383a50722 0x12fc25a80670f52 0x14c00480c505ae 0x109414a83de80cf))) (q (q (w 0x21041b182d706c2 0x2a406d8009018a 0x1dec029800500ce 0x17a029c009018a) (w 0xb5c33184b30bc2 0x843628009018a 0x85c3554067821e 0x1ee04d8611063a)) (q (w 0xeda03fc3df0189 0x22e03f831506a6 0xa2c045827f10b9 0x1403d81f30ef6) (w 0x14c00480c505ae 0x203203dc067021e 0xa2c13b885d0bee 0x31416b8005108a)))) (q (q (q (w 0x8434a87b50012 0x922045c07b021e 0x131404587a9083e 0x2406282d7000a) (w 0x43c010869500e6 0x1dea033c07b00ce 0x1ec03381f3108a 0x43c01087b50d2a)) (q (w 0x19e00480c505ae 0x166063800500b1 0x1ce1f983f508ad 0xb5c039806101c9) (w 0x13c2624061818a 0x72c03681470022 0x1094221828f0566 0x44c00283631082))) (q (q (w 0x20cc03082d700e6 0xc7c3dd80c5018e 0x46004806700a6 0xacc0e586430581) (w 0x443d4833b04d6 0x31c3dd883300e6 0xb5c0298067063e 0x460628009000a)) (q (w 0x44438807d0189 0x9bc130806a809f 0x21c406283df074e 0x3c01340538d96) (w 0xe4c223812110ee 0x12fc029837300fe 0x21c40628009009e 0xf8400887b30d96))))) (q (q (q (q (w 0x4c43c4027818a 0x83443c404f801e 0x1ecc002830d10ee 0x14e0628871074a) (w 0x9c43383a507ba 0x1443886cb009e 0x9e00880c50012 0x9ba030c0c10a6d)) (q (w 0x210425f838f04ae 0x3c03f83a9074e 0x1d4065806100ca 0x440628009000a) (w 0x140888061804e 0xf840624067804e 0xd84194884080d7 0x175c03f806b06c6))) (q (q (w 0x2403087bb00ce 0x9c18f8011018a 0x4841cb85d680c3 0x1eec298833d1082) (w 0xb7412380d1018e 0x9c18f806105c2 0x1406280090022 0x3141af807e8013)) (q (w 0x1ecc3a587bf0f16 0xb3c18340118012 0x8ec43a8640804f 0xacc157806d040e) (w 0x2400283910726 0x1fc06283a5074e 0x198c3ca40618022 0x8406286c500be)))) (q (q (q (w 0x1b4057406780c2 0x2434a806704e2 0x19e03080210022 0xe4159806d04e1) (w 0xf841ef806706e6 0x18401086950f6a 0x4606280090022 0xfa41f0882d004d)) (q (w 0x21c400484bb097e 0x18606280050022 0x88c03083731221 0x31403f83a7074a) (w 0x13c36588710012 0xf7a030c0050022 0x13c03084b5012a 0x31400888710d96))) (q (q (w 0x1622008c009000a 0x8fc16984e30292 0x52423282fe80c3 0x222c3a7406787d2) (w 0x210401c817d00ce 0x10c030836306c2 0x1e6c11f82b50412 0xfe400280c5087e)) (q (w 0x19e2021c0110012 0x18ac1e58661043a 0x192030c0910192 0x1d3a009c00f0026) (w 0x19617d833107d2 0x19e111823d0ac1 0x1fc1d383a51082 0x1406280750026)))))) (q (q (q (q (q (w 0x44402180110012 0x32a035c011000a 0x44021806b017e 0x26401f88648023) (w 0xf72021c121024a 0x88c1d287b31082 0x4c16e807505c2 0x31416b80cb000a)) (q (w 0xf2c07a406b8022 0x186065862b00c2 0xe64030855b0211 0x9c24682e3066a) (w 0xf741b1835b00ca 0x130c25f83e910f6 0x4400480c509b2 0x32c03a87b300d6))) (q (q (w 0x32c25a80050026 0x19a013c0cb0976 0x9c1ec83a7074a 0x1ecc03a80cb0026) (w 0x440048005018a 0x3ec17b87ae8027 0xfa4046836311b6 0x1ac00880c5097e)) (q (w 0x4c00483f9087e 0x186255808c804f 0x1963d880270171 0x21c03084b307d1) (w 0x10fc01380a91082 0x1ac00483f9000a 0x19400880130596 0x12d43c54027818a)))) (q (q (q (w 0x4a013c065004e 0x2104055406181ee 0x10fc03080a90f5e 0xb2c00483f9000a) (w 0x9c06280110026 0x4c25d878a8027 0x9e02c8013804e 0xfc0b2809710c9)) (q (w 0xb8c09081250162 0x4400280c506b6 0x4c18f87bb018e 0x10a02cc5d70012) (w 0xcec021c013000a 0x4c063802700b2 0x10fc11f8848804f 0x31c3dd80270596))) (q (q (w 0x241fc80c5063e 0xe62013c0130022 0x1234181887901fe 0x44002805310ee) (w 0x9c43886cb0026 0x12fc4674053820e 0xe94111825d04a6 0x13c4388053074e)) (q (w 0x2400280c50d96 0x216a027c0270022 0x14e320830301fe 0xaac0d9801f0391) (w 0xdbc1b6874f042a 0x9c00280530442 0xb2c168800905ae 0x12fc1f484c3009e))))) (q (q (q (q (w 0x4c062801110ee 0x3141ee84b50d5e 0x214c0368640803f 0xe9443b83930246) (w 0xb440098005003e 0x314008804f0596 0x3f43fc81dc800b 0xb640368123008a)) (q (w 0x4406282d70012 0x1a54138804f0026 0x9c00280090042 0x7e25d80058026) (w 0x314438805907b9 0x10fc0734027803e 0x9c022c795018e 0x441fc80c50962))) (q (q (w 0x7c01087bb000a 0x1f8a013c0090026 0x175c43880c70086 0x44013801f0026) (w 0x843dd84b1008a 0x440098005003e 0x16062800907f2 0x2637f86a50445)) (q (w 0x1b9a008c4dd0e41 0xa3400040138616 0x177c30b861c803f 0x38c0da4021922a) (w 0x140004027800a 0x7e002801e8003 0x1c52008c0110e4d 0x1b82021c71909ba)))) (q (q (q (w 0xeb2022c6e509ba 0x1722027c63f09be 0x1e82029c4dd0586 0x205c37a405986c2) (w 0x196002889880c3 0x462033c3330395 0x141eb406b800a 0x1ee002811a80eb)) (q (w 0xe2203fc0050715 0x141ea4087800a 0x236002832c8117 0xa8a048c0050655) (w 0x141524097800a 0x26e00285008133 0x136a054c0050ebd 0x1402840ab800a))) (q (q (w 0x5e002801680a3 0x1bea057c0050f8d 0x142ae40b1800a 0x2e600280ea816b) (w 0x32062c005077d 0x1412c400d800a 0x12e002804a8193 0x502047c005011d)) (q (w 0x1402d40cb800a 0x1600280ce80b7 0x1fa011c0231035 0x1f9403f40cd8a9e) (w 0x1ba413380cc819f 0x3462a4808c819b 0x1b3a033c06708e9 0xf6a069c26d031a)))))))) (q (q (q (q (q (q (w 0x211c25540db865e 0x396460830481bb 0x2c2073c05500d5 0xf7a058c26d02f6) (w 0x211401a82dd11d6 0x105c353870111fa 0x3ae16e8444806b 0x3ac42288250705)) (q (w 0x1c0420b8035124e 0x230446940358d4e 0x1a9c38082d710ce 0xd43c78363083e) (w 0xd43c7836307c2 0x1ebc17783dc806b 0x3ae3538701079e 0x1c0407583fb0e49))) (q (q (w 0x28407340eb8d4e 0x3ce37984aa81df 0x1ac20982e909f9 0x6fc02a812f0952) (w 0x21a40e480a10e52 0x1c0400d81650ab6 0x3d626b84d10d4e 0x212c05080d50279)) (q (w 0x19bc0f687f302ae 0x1c7425785e901ea 0x189c07586bf006a 0x3de0ce838281ab) (w 0x77407dc1eb005d 0x1d6c07781cc820f 0x18d424f858302ae 0x7ac49540ef80ba)))) (q (q (q (w 0x1b4c052813d02ae 0x104c256842b06c6 0x171c132812f01de 0x3d433780d501ee) (w 0x135c26884af0bd2 0x1afc31380350e3a 0x2ec21140d581d6 0x36c496825b03d6)) (q (w 0xc4401a84ab095a 0x3be3c783630956 0x3dc15c80c90b8d 0x19bc02e81c301b6) (w 0x12ac209825701de 0x135c26886a7095a 0x1afc31380350e3a 0x1e3c1b1870f01d6))) (q (q (w 0xb40e640c981aa 0x22f418887af048e 0xcf435387010eee 0xd8c06480c70676) (w 0x1e3c1b183e10f1e 0x49401f827081ab 0x35406486a70242 0x204416f876a81b7)) (q (w 0xf40e181ef101e 0x121443580f70306 0x2cc29787ef020e 0x1c0406d80c3017a) (w 0x35406480350d4e 0x21a201ac4d10002 0x6fc1c1403d81e6 0x6c01e40b38396))))) (q (q (q (q (w 0x1fba00dc78f02ca 0x134400680170e02 0xf626b80350de2 0x108c25481c30705) (w 0x112c01e878f06ce 0x5c0608732807b 0xd437884d1001a 0x57405940c989ae)) (q (w 0x13440068017039a 0x32426b80350de2 0x6c25581c30956 0x3400b86a70e02) (w 0x135c01a86f109a2 0x6c0cb803c8037 0x1bc4268800d002e 0x200dc4d7006a))) (q (q (w 0x1c7200dc01b09a2 0x3400b801b0336 0xd437884d709a2 0xd62be84228037) (w 0x192018c2630061 0xb8c1ef403d85e2 0x25c3f5866680cb 0x3261f782448167)) (q (w 0x2aa06ac2b9012d 0x34c04b40db89da 0x1d615f8074812f 0x2ca069c53d0151) (w 0x34405440b380aa 0xe2075c22d01a3 0xacc15a80ef84aa 0x15443db808c81eb)))) (q (q (q (w 0x1b841b1807f0da2 0x1a943d0884d0022 0xd041cd84d10dfe 0x150c067804481ef) (w 0x1b44008808d0752 0xa7407b836106e6 0xd0407a86bd053e 0xf8405080d70736)) (q (w 0x1bfc092812307be 0x33e02684d10572 0x1742e281990cd9 0x3bc1f040f780aa) (w 0x1af415982b507be 0x189402686ff01ee 0x42067c2b9019e 0x1bfc35283b50766))) (q (q (w 0xdcc00840ef87be 0x1bfc35283a9109a 0xd8c02c801081ef 0x52a02cc6ff0d4a) (w 0x179c0448567044a 0x1bfc3528377108a 0xaba083c341021a 0x1e7c12a85e7019a)) (q (w 0x1b4408380110f42 0x16430386e10aaa 0xf84077839b01ee 0x134437f86a507be) (w 0x155403f40cd89aa 0xf7c1cd83a90dc2 0x1ac14d84f90fca 0x135426882c70296)))))) (q (q (w 0x33c06686bd021a 0xd3405280110572 0x1ae15c80ef0e3e 0x1a943d0837507c1) (w 0xf7c15c80110dfe 0x1ae15c806b0bce 0x1c8437f86a507f5 0xf82035c06b0572)) (q (w 0x7d202cc3df00b2 0x1a941fd80ef005e 0x1dac0d1402f8dfe 0x72c01488c30286) (w 0x70c0dd881d0392 0xdcc14b802f029e 0x1bfc3528377108a 0x17c3e107be))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031744),(2,11678318638),(3,125356406538375),(4,1080980472493310064),(6,8590729263),(8,138555110064257),(9,1135026963334258715),(10,98967321968656),(11,11677450286),(12,16712081589),(13,16241320050),(14,8486484108109022879815),(15,16913465568),(16,1008893188151312417),(17,96218677174407),(19,3394610777814538207261),(23,75264487721590322749251696),(24,977373488317800582),(26,8855486620552029077654),(27,136905506881717),(28,1026942225639629000),(29,15436497070),(30,316948317611901500087362633754),(32,4665494015684523987948788457373846),(33,1117024664687747178),(34,1117024663614005338),(36,516155),(37,4421951569578301129591412989616142),(39,1117015864971165825),(40,12322888955985366491143),(41,9150233649832362909775),(44,8855450583508202823792),(45,1974318),(47,614088989948012807706455433368),(48,138554573062273),(50,8412728728488221622417),(51,9003105606939157668018),(53,72543850792736850201681951),(55,136904768397462),(56,100949475365900790123339790),(57,16175112400),(58,106390195001530327132397600),(60,98967322066972),(61,10551816850382935736334),(62,139103322202320),(64,138555177189545),(67,1558296054712647706),(68,8855148809893817745441),(69,12987084341976316379168),(70,12618104419557713690646),(71,5801363422547628973613459480379424),(72,12618104419557713788950),(74,623994626103886146435678953666),(75,827014676889547573699134742542),(76,1504246261309030414),(77,38689979938510300208349198),(79,131953476362352),(81,8486466158036507517062),(83,19109680895795185690677187267669344262),(84,235304079245374),(85,233105055989822),(87,38689980096169275803811872),(88,264946674421302481895047946254),(89,198094285300995596590237564945),(90,12483674158),(91,15436521646),(92,576525627449294874),(93,133053390643369),(95,1761439),(98,4722897941713689853990),(100,8560329705974331457736),(101,86441406101644783734988825),(104,38689980055634129707319318),(105,184176788553790),(106,1504317179809054734),(108,1089999768187879590),(109,202868486225982),(110,1121515068632547478),(111,125356406538407),(114,9187568539678445035666),(115,86441110967250403264217105),(116,8412728729037172129949),(117,316948317169161625720263786518),(121,136903694655654),(122,8412710712440176369806),(123,72543851207126848516399216),(125,2039995),(129,13960339651),(150,172627285327898),(162,125356406595726),(166,873797843311214726),(170,13087703208),(172,1876088),(173,1080990368768385136),(175,119310837670039),(180,1035923583082487942),(186,222105577046046),(192,16174530623),(193,120407194738827),(194,8633913992245169733770),(211,136905507012787),(222,9298244509318174744777),(241,15680196381248863199246),(251,125356876390568),(252,1040438177221984394),(254,12322888959833724805134),(270,481917598875992078),(276,1139547611231813862),(280,1026919682362630278),(308,1139547610426065065),(312,127006613430410),(314,123709823770769),(318,76171514204273412018700455),(320,70730204160228680669446282),(326,138555109933185),(328,76171514204273412018749620),(358,1089990971155439762),(370,9298194943330168930460),(382,16912965800),(397,1171591),(402,1080977169931051089),(418,10603716638),(423,12618090910408166268950),(448,76473745596118427319787714),(451,9335137988668561154249),(470,136351522816120),(473,9187505493131415535773),(487,75264044999737504878420162),(500,16242262243),(514,10671579283),(529,1080992019110232232),(533,1135044011537268916),(534,16712007861),(566,134704335896755),(575,139104933011688),(594,133602676637816),(599,16711950489),(615,1080992019110232231),(627,8265069165717538734161),(628,14942159955973048975366),(631,1292567181070221326),(647,3481903),(658,873796744135131270),(664,8486470663288824971398),(668,2810191),(669,3481935),(672,128654941421674),(675,113261778632782),(676,3514711),(678,3383643),(683,131953476305008),(685,15503581334),(687,113812541137055),(689,123709555335313),(697,32342381650910976496230442),(714,16711581864),(727,10551947470165694996494),(745,1044958273214808153),(752,16980582641),(761,8265123242997524987979),(775,12322934001327489499150),(793,837749804301860922),(810,16912908456),(815,68917073707745065244672168),(844,8043708243427744768027),(919,125356406595719),(920,9335174029561080225960),(925,102266662355002),(929,8412589094907325833362),(937,1121530463741853863),(938,68916778559838786648817806),(941,3547423),(949,62871522033746114272919691),(954,109962371203209),(957,132506252411087),(959,10671571097),(967,133056343752823),(972,9335079445721628926146),(974,1135030266030686301),(976,9335079445721964413122),(977,8264857502583775559738),(982,136905507012789),(983,8412728724089973891266),(987,3449175),(994,3514655),(1000,96217939001483),(1008,3383631),(1010,3416411),(1014,136355549806721),(1015,15504015535),(1016,68917073707744516361486534),(1017,1482918),(1018,13087703215),(1019,102266259619903),(1022,15503745190),(1023,783706608773414958),(1026,932332543839166510),(1029,2040037),(1031,1135030815786868892),(1032,9187577552375861838018),(1036,8855491099955487432747),(1040,131953543463056),(1052,106662426919046),(1058,9187505493132019597506),(1064,16711876777),(1066,8301967189356127182993),(1073,139100704637094),(1076,133053390684326),(1081,119858848399450),(1083,14698143891),(1093,8892357587952868188354),(1097,15503605935),(1098,123709823754385),(1102,8412728726838417309849),(1108,1135033563759697991),(1112,126455515504774),(1117,136904701657257),(1121,1121530463741403303),(1124,1121530463741403286),(1128,16980066473),(1131,15101239504),(1136,62871522033747764010164363),(1145,7158124917955404873866),(1149,1914100217960792144),(1151,783713756471443502),(1152,932332544376061998),(1157,1080990915840237712),(1163,1035947775424913498),(1173,16241868966),(1175,139104932790453),(1176,98968060362872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1313607 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x15cc20583e50e19 0x12dc40c83e90d7a 0x19b4259871500be 0x9541d8889d0736) (w 0x1a941ef87a104c2 0x1c7417883e10dfe 0x27c37086d10962 0x3dc017801103de)) (q (w 0x1ac31283df07c2 0x1bbc15c80590da2 0xc9413680b280b3 0x17e2e287150d7a) (w 0x1ae00084b70021 0xa4403fc1c31185 0x1b840768688813f 0x33624a801a814b))) (q (q (w 0x53c067c2610845 0xf7a077c2910952 0x19a06ac53b01aa 0x202c0fb40678976) (w 0x3dc25b808081ef 0x125c00d40f7835e 0x41e14082b68037 0x48a084c3810f31)) (q (w 0xb34072406d80da 0x5ac114886881cb 0x4460818690821f 0x7940e7802d020d) (w 0x23fc3ff88050982 0x195c08080fd01f2 0x2016c3450092 0x195c07cc4d501ee)))) (q (q (q (w 0x240207ec1cb0092 0x197401680fd017a 0x77c319402d868a 0x1014024831b007e) (w 0x215201fc1cb024a 0x10b40b488210812 0x7d40a787f30032 0x18cc08480f1008e)) (q (w 0x1e8c07d86770cf2 0x124202803f0186 0x1354000849b02b2 0x19e40368632807f) (w 0x12406180bd01f6 0x48401f84d50002 0xb426a800d007e 0x1fbc051402d868a))) (q (q (w 0x2fc40580c311e6 0x13540918001024a 0xb41a280770abe 0x19e425b86c2805b) (w 0x12016c049005a 0x10ac13e816f02ca 0x12dc25e81e70002 0x4340c081fb09aa)) (q (w 0xfe07c81c9005a 0x72404987f30e85 0x1fdc02486830cee 0x11e016810d007e) (w 0x1fdc26a807f0001 0x11c0ae873b0302 0x43401f87f70092 0x1354000403f805a))))) (q (q (q (q (w 0x57439d404781f6 0x23240e681cb037e 0xfc02387f70002 0x1354016810d0302) (w 0x59404f402d8092 0x51201fc92b0002 0x24ac46181930912 0xfe000880b007e)) (q (w 0x230c0c984830289 0x65c01f84a50392 0xfe000880b0936 0x11e1038209056d) (w 0x8c2036c01b01a1 0xa4000880b02d6 0x6c1ae86c680ef 0x101c20480670eaa))) (q (q (w 0x11c40584ab0952 0xae41e7845301b6 0x12ac2098409056a 0x440581c3085a) (w 0x158a023c047001a 0x1bbc16c827501ea 0x53c0b48821008e 0x34000880b00ee)) (q (w 0x11e0e28029002e 0x1de48580291161 0x17fc00d81290135 0xf7c36385df0c3a) (w 0x53401c80c1015a 0x19c0418103055e 0x12ac13084070812 0x5a40e1842d03da)))) (q (q (q (w 0x5c006880b029e 0x1340e280290142 0x11c03b806300d2 0x67411840398002) (w 0xa403b8039008f 0x24aa01cc0011016 0x72424d819d094a 0x69a034c00100c7)) (q (w 0x1a40d1892b02e6 0xe600080390392 0x6ec24d816b1261 0xe400081cb039a) (w 0x6740f789308073 0x1de0b581a280d3 0x1fe16c88d70fe1 0x126c0ce81bb1261))) (q (q (w 0x2e406b810a8107 0xecc35c84990526 0x7d420786b101d2 0xdcc422809d08d6) (w 0x11fc0af836d06c6 0x21440e681b10952 0x68c03b892b02e6 0x12bc33c86911016)) (q (w 0x5c00680390d6a 0x694000802d007e 0x72204ec03f1042 0x27601f809d00ee) (w 0x6c35986990079 0x1afc358839b074e 0x101c0338363112a 0x70c21684ab1022)))))) (q (q (q (q (q (w 0x20c01d854703da 0x1ad404e8063033a 0x3401c86910cf2 0x4405803f002e) (w 0x7bc023402d805a 0xf640586c30073 0xdcc216840900fd 0x6642b180470076)) (q (w 0x7240e580291016 0xe640580388077 0xa401e803b00c2 0xee01681c90396) (w 0xf62ab84dd0759 0x440ce803f83de 0x11c041803a808f 0x1ebc1d9403b805a))) (q (q (w 0x7d41b686c30d5e 0xb4468806110a2 0x2ea03fc151029e 0x1dc43140838962) (w 0x53c03f80110106 0x4203bc03b005a 0xb603b802d007e 0xfe03b803b0345)) (q (w 0x12c40b281ef10d1 0x1c118886880ff 0x12c403f8731000f 0xb44058077007e) (w 0x72413084ce807f 0xde0d580370f5a 0x3ba03fc1c30ea5 0x1fc0e480f3037e)))) (q (q (q (w 0x202c3f78655006e 0x1dc016803f0346 0x1fcc32a402d8076 0x6440580de8077) (w 0xa542048456807f 0x7b440783b70fe2 0x944588231012a 0x1dec46b83df01ea)) (q (w 0x414682d700e6 0xa3416b8111007e 0xb401d803f0002 0x13a012c02d033e) (w 0xee2f0819f03de 0xb401285e10002 0xf7c1c387a0807f 0xb5c039879900fa))) (q (q (w 0xfc16b8111009f 0x151a012c02d004a 0x94016819f03de 0xb40cd80250d86) (w 0x9407d806a804b 0xfe07b81c8805b 0x13a039c0fb0049 0x7bc01d854702aa)) (q (w 0x94000819f05fa 0x32a012c073005a 0x138403a402d8252 0x18e07d8062809f) (w 0x2c2039c089011d 0x126407540758092 0x1f610180a680ef 0x18a033c1ab00cd))))) (q (q (q (q (w 0x120c03340398072 0x12e024804a80cf 0x400f803b0fd9 0x7c0de82e4803f) (w 0xeac0008011033e 0xe9c1d287090446 0x130c00f83a90d5e 0x41d480110336)) (q (w 0x32201dc4bf003e 0xa6444583df08aa 0x1abc384803b004a 0x12fc25d83e9037a) (w 0xee00f80010022 0x16c32a8189016d 0x4008819f0076 0x14e02980588077))) (q (q (w 0x1fe2e484dd0b89 0x1b1201dc4b50075 0x7604b8099003a 0x11a021c4b30085) (w 0x7bc00a40838342 0x9402d80570b96 0xf200ac19f0106 0x15c0f78017032e)) (q (w 0x20c00a807f0022 0x56000802509aa 0x2840ab84ef00f5 0x16c00a87f30396) (w 0x4c32a81bb09aa 0x40cf82fd0d1e 0xd3c36b407b8076 0x1fe1cd83dd0682)))) (q (q (q (w 0x1fc04382f10dad 0x142c28687e50f6e 0x72c0ab80a1031e 0x1c6c25c87250fe6) (w 0x87403d862b017e 0xbf40dd868f0026 0x426a86550dce 0x67c00a803b003e)) (q (w 0xe6c06a401380b6 0x38c09680270a32 0x12cc2a0826d02f6 0x21cc03c84b70e76) (w 0xec00f801303de 0x9402d819f002a 0x7b40f886548027 0x1ac009c19f0026))) (q (q (w 0x1a2426e868c804f 0x16c03a804280b7 0x7c1e6804700a6 0x65c05a8025002a) (w 0x4401d8045004e 0x7bc01e80010026 0x600980010022 0x1c008c14f021e)) (q (w 0x56407d81ef0452 0xfe4003c0010936 0x70c3a987f28027 0xfe400980fb03ea) (w 0x7e2009c1050002 0x1b9c31588770306 0x1edc3e2834f005a 0x63c392850d0a22))))))) (q (q (q (q (q (q (w 0x55c1a080670142 0x72c00b8821080e 0x1fbc21687f30956 0x1a3c0fa81c30376) (w 0x424d815901f6 0x17b4357810509aa 0x437a8713095e 0x2009c01309c2)) (q (w 0x1654000401584d2 0x4600a8010803f 0x3ec00ac1ef003e 0x12aa009c0010026) (w 0x1b5c0fa83630386 0x5400080fb0dea 0x414000801301f6 0xa5c032401389c2))) (q (q (w 0x197c3ba8027810a 0x230c130836d0346 0x70c21684ab1022 0x7d4257814f0fe6) (w 0x56400a86f50d5e 0x13427080010936 0x414000801301f6 0x14443e280728027)) (q (w 0xb626a818f005e 0x197c016804d004d 0xdb401880170346 0x2044461802906c6) (w 0x70c0ab81cb0956 0x12bc0a787f30376 0x3ec00a806103ea 0x56408280130d4a)))) (q (q (q (w 0x4e26a80010936 0x5400f81ed0c19 0x4c00080fb02d6 0xfc00a8060804f) (w 0x362014c001004e 0x24bc39881ab02be 0x7240128299029e 0x52016c001039a)) (q (w 0xbe0008027007e 0x1c4018c5390119 0x1c4c02b88a90077 0x134414c85cb0dae) (w 0x7f41168030807b 0x164368870d00ae 0x11ac45d803d0b8a 0x12a400b834106c6))) (q (q (w 0x940b9819710a2 0x2840e484d509a2 0x21a403183cd039a 0x4c017860d03da) (w 0x4013803f0052 0xbc30681ed003e 0x1f404840138026 0x2ac14f88fa802f)) (q (w 0x2382013c01b00da 0x1a5409182710cbe 0x13402e80270c32 0x12bc009849b02b2) (w 0x28413080250826 0xd8c1a081bb0396 0x230c0d1800506da 0x1fcc3a9840700ce))))) (q (q (q (q (w 0x7c0e184ab085a 0x6c36b40278002 0x9c0c7850f0156 0x143a9840700ce) (w 0x70c46184ab06c6 0x7c3f98157085a 0x1daa00dc0130002 0x9c432f8845052e)) (q (w 0x1243fb867700ca 0x3ec257849b02b2 0x12ac1b6842d04c2 0x9e000801f0386) (w 0x89c2a48179002d 0x1b405480c5045e 0x2436884970506 0x1bf432486890e3a))) (q (q (w 0x68c03380270036 0xd8c1b68407000a 0x230c13080a10682 0x55c0e584ab0ea6) (w 0x1fcc0dd81c3085a 0x3ec0098025003e 0x12403b40058002 0x1a24368870d0013)) (q (w 0xd0403b8712802f 0x11ac45d86d7004a 0x2040e481730952 0xd8c0b581cd0142) (w 0x4c000800510a2 0x1264116803a8037 0x16cc342867b00ae 0x9c024801a804f)))) (q (q (q (w 0x28423588bb002e 0xd8c0e481cd0952 0x2040b980b50682 0x6740cb885102d6) (w 0x401280fb000a 0x10d40c240058026 0x1200bc0230822 0x12dc0024007800e)) (q (w 0x59c01c81a28037 0x6c00880070002 0x1a40d14023800a 0x424d80230392) (w 0x8e002801b0022 0x59400f84b30059 0x1400d80110046 0x12dc00a4005800e))) (q (q (w 0x19cc00686f4800f 0x4600380050026 0x149418d802b002d 0x224c2ad803f0ffa) (w 0x12a200ac00102ca 0x2ec0df80f3019e 0x4400a80070522 0x5e000803f0392)) (q (w 0xdc24d81590e5d 0x40088015002e 0x6c3fa88388037 0x7340498017006e) (w 0x4400a80010392 0x401b801e802f 0x4400a801702ba 0x6c0e1827c8037)))))) (q (q (q (q (q (w 0x400a8753000e 0x21a00ac011002e 0x14427482f501c2 0x1a2c33e87e10a9a) (w 0x17d431886750b66 0x22c02481750ab2 0xa640068325015e 0x540198013004a)) (q (w 0x1bd400380050f3a 0x1c3898007000a 0x1e3c0638040802f 0xa4407281ed002e) (w 0x1c00080250532 0x5e08680150016 0x734298846d0ea5 0x9414c80c70396))) (q (q (w 0x6e00a80030002 0x1bac36385d30011 0x28400681730cfe 0x1dfc09086730346) (w 0x4c01280f10fa2 0x6c00a8007000a 0x5c01b81f50013 0x19ca00bc0070002)) (q (w 0x1c009800d0fa2 0x1bd400b801501fe 0x1c200bc007000a 0x1ba00dc49901a6) (w 0x53c04d80a1006a 0x4c0008291019a 0x3b40594023800e 0x12414c86d90be6)))) (q (q (q (w 0x8c25c86ed0976 0x154024801b0d8e 0x19fc37584e70c3a 0x1400986ef0b7a) (w 0x9e00b80250532 0x12ec014c0230e25 0x9402a8049000e 0x40f682908057)) (q (w 0x1c389402d800e 0xbc00d86d6805f 0x12400380130056 0x8a015c02500aa) (w 0x1c01440238976 0xb402540298092 0xa600980290f1e 0x1d6c05585af122d))) (q (q (w 0x12400e853f0a76 0xd0406e8530803b 0x1564073804f0142 0xa6429f87e10eb6) (w 0x1b9a016c001004a 0xb4307871b04da 0xac01484b9003a 0xa6419280150006)) (q (w 0x1240038013004e 0x17a00ec02500aa 0xa437080a50972 0x15402480270532) (w 0x2aa014c01d004a 0x1c340ad86d103c6 0x7438680290046 0x9414c832500aa))))) (q (q (q (w 0x172c0248013004e 0x5c003862b000e 0x5c003868e802f 0x51200bc00101f6) (w 0x66400b401d8386 0x22c403180008047 0x5400180170046 0x22c40c9801c802f)) (q (w 0xc24d81590ea6 0x841b586c68007 0x15c02480090036 0x1bbc2de867f0dd6) (w 0x7c3398851001a 0x18c3f981f50e86 0x5c07d80030392 0x424d8159004a))) (q (w 0x3c00380050026 0x42001c0150016 0x424d81590fde 0x6400f40038006) (w 0x18001033e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h55 h62 h80 h91 h92 h96 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s1313607 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1666 1) 34),(R Z2616 u55 55),Z3954⟩,⟨(R u88 Z385 88),Z1903,Z2994,Z4057⟩,⟨Z660,Z2112,Z3467,Z4148⟩,⟨Z1065,Z2276,Z3831,Z1065⟩⟩,⟨⟨(R u65 Z118 65),(R u98 Z1742 98),Z2691,Z3975⟩,⟨Z512,(R Z1979 u55 55),Z3092,Z4094⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2173,Z3613,(R Z4164 u62 62)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2333,Z3883,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1790,Z2781,Z4004⟩,⟨(R u91 Z554 91),Z2020,(R u127 (R u125 Z3165 125) 127),Z4112⟩,⟨(R u18 (R u1 Z840 1) 18),Z2223,Z3716,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R u63 Z2394 63),Z3912,(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z328,(R u98 Z1839 98),(R Z2933 u61 61),Z4024⟩,⟨Z625,Z2054,(R u63 Z3272 63),Z4129⟩,⟨(R u91 Z952 91),Z2254,Z3762,(R u91 Z952 91)⟩,⟨(R u125 (R u94 Z1480 94) 125),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3933,(R u125 (R u94 Z1480 94) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 (R u65 Z1692 65) 98),Z2630,Z3958⟩,⟨(R u1 Z423 1),(R u34 Z1916 34),Z3004,Z4061⟩,⟨(R u94 Z716 94),(R u34 Z2119 34),Z3536,(R Z4152 u62 62)⟩,⟨Z1129,(R Z2299 u61 61),Z3847,Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1752,Z2700,Z3979⟩,⟨Z525,Z1985,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4099⟩,⟨Z778,Z2191,Z3637,Z778⟩,⟨(R u91 Z1264 91),Z2358,Z3895,(R u91 Z1264 91)⟩⟩,⟨⟨(R u65 Z239 65),Z1796,(R Z2805 u86 86),Z4009⟩,⟨(R u91 Z558 91),Z2031,(R u125 (R u94 Z3210 94) 125),Z4116⟩,⟨(R u82 (R u65 Z866 65) 82),Z2229,Z3722,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u63 Z2401 63),Z3916,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z335,Z1854,(R u125 Z2945 125),Z4028⟩,⟨Z632,Z2063,Z3325,Z4134⟩,⟨Z966,Z2258,Z3786,Z966⟩,⟨(R u96 (R u94 Z1529 94) 96),Z2539,Z3937,(R u96 (R u94 Z1529 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1730 98),(R (R Z2646 u119 119) u123 123),Z3963⟩,⟨(R u65 Z443 65),(R u98 Z1942 98),(R u63 Z3023 63),Z4080⟩,⟨Z726,(R u98 Z2151 98),Z3542,Z4156⟩,⟨(R Z1155 u55 55),(R u125 Z2310 125),Z3860,(R Z1155 u55 55)⟩⟩,⟨⟨(R Z191 u66 66),Z1765,(R (R Z2726 u55 55) u61 61),Z3985⟩,⟨Z543,(R Z2006 u111 111),(R u127 (R u125 Z3151 125) 127),Z4103⟩,⟨Z784,Z2198,Z3644,Z784⟩,⟨(R u91 Z1277 91),Z2369,Z3900,(R u91 Z1277 91)⟩⟩,⟨⟨Z307,(R u34 Z1810 34),(R (R Z2883 u24 24) u55 55),Z4014⟩,⟨(R (R Z614 u80 80) u92 92),Z2042,(R u63 Z3233 63),Z4120⟩,⟨(R u82 Z909 82),Z2236,Z3737,(R u82 Z909 82)⟩,⟨Z1447,Z2456,Z3921,Z1447⟩⟩,⟨⟨Z343,Z1872,(R u125 Z2956 125),Z4032⟩,⟨Z646,Z2076,Z3339,Z4138⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2265,Z3803,(R u88 (R u82 Z1008 82) 88)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R u98 (R u82 Z2577 82) 98),Z3942,(R u96 (R u94 Z1542 94) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1736 98),Z2679,Z3970⟩,⟨(R u65 Z450 65),Z1958,(R u63 Z3035 63),Z4086⟩,⟨Z749,(R u98 Z2158 98),Z3594,Z4160⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z2324 u111 111),Z3875,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1777,Z2753,Z3995⟩,⟨Z547,Z2011,(R u127 (R u125 Z3161 125) 127),Z4108⟩,⟨Z792,(R (R Z2217 u111 111) u123 123),Z3683,Z792⟩,⟨(R u18 Z1303 18),(R u63 Z2385 63),Z3907,(R u18 Z1303 18)⟩⟩,⟨⟨Z314,(R u98 Z1829 98),Z2912,Z4020⟩,⟨Z619,Z2046,(R u63 Z3246 63),Z4124⟩,⟨Z924,Z2247,Z3758,Z924⟩,⟨(R (R Z1470 u30 30) u61 61),Z2472,Z3928,(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨Z347,Z1887,Z2968,Z4053⟩,⟨Z656,Z2093,Z3462,Z4143⟩,⟨Z1037,Z2270,Z3826,Z1037⟩,⟨(R u63 Z1569 63),Z2594,Z3949,(R u63 Z1569 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1668 1) 34),(R Z2619 u55 55),Z3955⟩,⟨(R u88 Z389 88),Z1905,Z2995,Z4058⟩,⟨Z669,Z2114,Z3488,Z4149⟩,⟨(R Z1070 u86 86),Z2283,Z3832,(R Z1070 u86 86)⟩⟩,⟨⟨(R u65 Z125 65),(R u98 (R Z1745 u66 66) 98),Z2696,Z3976⟩,⟨Z516,(R Z1982 u55 55),Z3096,Z4095⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2174,Z3632,Z4165⟩,⟨(R u88 (R Z1231 u86 86) 88),Z2342,Z3884,(R u88 (R Z1231 u86 86) 88)⟩⟩,⟨⟨(R u65 Z233 65),Z1792,Z2782,Z4006⟩,⟨(R u91 Z555 91),Z2021,(R u127 (R u125 Z3166 125) 127),(R Z4113 u62 62)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2224,Z3718,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R u63 Z2396 63),Z3913,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z330,(R u98 Z1840 98),(R Z2938 u61 61),Z4025⟩,⟨Z628,Z2055,Z3317,Z4130⟩,⟨(R u91 Z960 91),Z2255,Z3763,(R u91 Z960 91)⟩,⟨(R u125 (R u94 Z1483 94) 125),Z2488,Z3934,(R u125 (R u94 Z1483 94) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2641 u119 119) u123 123),Z3959⟩,⟨(R u65 Z434 65),(R u98 Z1932 98),Z3007,Z4062⟩,⟨(R Z719 u80 80),(R u34 Z2134 34),Z3538,Z4153⟩,⟨(R (R Z1151 u24 24) u55 55),(R Z2300 u61 61),Z3848,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z129 65),Z1754,Z2706,(R Z3980 u62 62)⟩,⟨Z530,Z1991,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4100⟩,⟨Z779,Z2193,Z3639,Z779⟩,⟨(R u91 Z1265 91),Z2359,Z3896,(R u91 Z1265 91)⟩⟩,⟨⟨Z277,Z1799,Z2859,Z4010⟩,⟨Z560,Z2039,(R u125 (R u94 Z3212 94) 125),Z4117⟩,⟨(R u18 (R Z900 u2 2) 18),Z2230,Z3725,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u63 Z2402 63),(R Z3917 u62 62),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z340,Z1860,Z2947,Z4029⟩,⟨Z633,Z2064,Z3327,Z4135⟩,⟨(R u88 (R u82 Z997 82) 88),Z2259,Z3787,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R u34 (R u18 Z2557 18) 34),Z3938,(R u96 (R u94 Z1530 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1731 98),Z2647,Z3965⟩,⟨(R u65 Z446 65),(R u98 Z1944 98),(R u63 Z3024 63),Z4081⟩,⟨Z735,(R u98 Z2152 98),Z3543,(R Z4157 u62 62)⟩,⟨(R u88 Z1161 88),(R u125 Z2312 125),Z3861,(R u88 Z1161 88)⟩⟩,⟨⟨Z194,Z1766,(R u125 Z2731 125),Z3986⟩,⟨(R u91 Z544 91),(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3152 125) 127),Z4104⟩,⟨Z786,Z2200,Z3651,Z786⟩,⟨Z1286,Z2370,Z3902,Z1286⟩⟩,⟨⟨Z308,(R u98 Z1826 98),(R (R Z2884 u24 24) u55 55),(R Z4015 u62 62)⟩,⟨(R (R Z616 u80 80) u92 92),Z2043,(R u63 Z3235 63),Z4121⟩,⟨(R u82 Z914 82),Z2240,Z3738,(R u82 Z914 82)⟩,⟨Z1461,Z2458,Z3922,Z1461⟩⟩,⟨⟨Z344,Z1880,(R u125 Z2957 125),(R Z4033 u62 62)⟩,⟨Z648,Z2080,Z3341,Z4139⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2266,Z3806,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u94 Z1545 94),(R u98 (R u82 Z2583 82) 98),Z3943,(R u94 Z1545 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1737 98),Z2681,Z3971⟩,⟨(R u65 Z452 65),Z1959,Z3071,Z4090⟩,⟨Z750,(R u98 Z2160 98),Z3595,(R Z4161 u62 62)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2329,Z3880,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1778,Z2756,Z3996⟩,⟨(R u91 Z548 91),Z2013,(R u127 (R u125 Z3162 125) 127),Z4109⟩,⟨Z795,(R (R Z2219 u111 111) u123 123),Z3684,Z795⟩,⟨(R u94 (R u82 Z1319 82) 94),(R u63 Z2388 63),Z3908,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z317,(R u98 Z1836 98),Z2920,Z4021⟩,⟨Z620,Z2047,(R u63 (R (R Z3247 u55 55) u61 61) 63),Z4126⟩,⟨Z936,Z2250,Z3759,Z936⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z2482 u111 111) u128 128),Z3929,(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨Z349,Z1892,(R Z2990 u62 62),Z4054⟩,⟨Z657,Z2102,Z3463,Z4144⟩,⟨Z1038,Z2271,Z3828,Z1038⟩,⟨(R u63 Z1573 63),Z2597,Z3950,(R u63 Z1573 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1669 1) 34),(R Z2620 u55 55),Z3956⟩,⟨(R Z401 u80 80),(R u34 Z1906 34),Z3001,Z4059⟩,⟨Z671,Z2115,Z3521,Z4150⟩,⟨(R Z1074 u86 86),Z2294,Z3835,(R Z1074 u86 86)⟩⟩,⟨⟨(R u65 Z126 65),Z1746,Z2697,Z3977⟩,⟨Z519,(R Z1983 u55 55),Z3111,Z4096⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2180,Z3633,(R Z4166 u62 62)⟩,⟨Z1235,Z2356,Z3885,Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1794,Z2793,Z4007⟩,⟨Z556,Z2025,(R u125 Z3175 125),Z4114⟩,⟨(R u82 (R u65 Z862 65) 82),Z2226,Z3719,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u91 Z1381 91),(R u63 Z2398 63),Z3914,(R u91 Z1381 91)⟩⟩,⟨⟨Z331,(R u98 Z1841 98),(R u125 Z2943 125),Z4026⟩,⟨Z630,Z2057,Z3318,Z4131⟩,⟨(R u91 Z961 91),Z2256,Z3764,(R u91 Z961 91)⟩,⟨(R u125 Z1492 125),Z2499,Z3935,(R u125 Z1492 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2642 u119 119) u123 123),(R Z3960 u62 62)⟩,⟨(R u65 Z437 65),(R u98 Z1936 98),Z3016,Z4063⟩,⟨Z724,(R u98 Z2145 98),Z3539,Z4154⟩,⟨(R (R Z1153 u24 24) u55 55),(R Z2302 u61 61),Z3854,(R (R Z1153 u24 24) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1763,(R (R Z2721 u55 55) u61 61),Z3981⟩,⟨(R u91 Z541 91),Z1997,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4101 u62 62)⟩,⟨Z781,Z2195,Z3641,Z781⟩,⟨(R u91 Z1273 91),Z2367,Z3897,(R u91 Z1273 91)⟩⟩,⟨⟨Z300,(R u34 Z1801 34),Z2871,Z4012⟩,⟨Z565,Z2040,(R u125 (R u94 Z3213 94) 125),Z4118⟩,⟨(R u82 Z903 82),Z2233,Z3733,(R u82 Z903 82)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2435,Z3918,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z341,Z1866,Z2948,Z4030⟩,⟨Z634,Z2067,Z3335,Z4136⟩,⟨(R u82 Z999 82),Z2261,Z3789,(R u82 Z999 82)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R u34 (R u18 Z2560 18) 34),(R Z3939 u62 62),(R u96 (R u94 Z1538 94) 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1732 98),Z2652,Z3968⟩,⟨(R u65 Z447 65),(R u98 Z1948 98),(R u63 Z3029 63),Z4082⟩,⟨Z747,(R u98 Z2154 98),Z3589,Z4158⟩,⟨(R (R Z1181 u95 95) u119 119),(R u125 Z2319 125),Z3866,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),Z1768,(R u125 Z2744 125),Z3992⟩,⟨Z545,(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3153 125) 127),Z4105⟩,⟨Z788,Z2205,Z3680,Z788⟩,⟨Z1288,Z2371,Z3905,Z1288⟩⟩,⟨⟨Z309,(R u98 Z1827 98),(R u88 Z2904 88),(R Z4016 u62 62)⟩,⟨(R (R Z617 u80 80) u92 92),Z2044,(R u63 Z3236 63),Z4122⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2241,Z3739,(R (R u82 (R Z916 u66 66) 82) u86 86)⟩,⟨Z1464,Z2459,Z3924,Z1464⟩⟩,⟨⟨Z345,Z1881,(R Z2962 u123 123),Z4051⟩,⟨Z651,Z2083,Z3384,(R Z4140 u62 62)⟩,⟨(R u82 Z1012 82),Z2267,Z3813,(R u82 Z1012 82)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R u98 (R u82 Z2586 82) 98),Z3945,(R u94 (R Z1551 u86 86) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1739 98),Z2682,Z3972⟩,⟨(R Z509 u66 66),Z1962,Z3085,Z4092⟩,⟨Z761,(R u98 Z2161 98),Z3596,Z4162⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2330,Z3881,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u65 Z225 65),Z1780,Z2757,Z3998⟩,⟨(R u91 Z550 91),Z2016,(R u127 (R u125 Z3163 125) 127),Z4110⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2221 u111 111) u123 123),Z3686,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1322 82),(R u63 Z2390 63),Z3909,(R u82 Z1322 82)⟩⟩,⟨⟨Z320,(R u98 Z1837 98),Z2926,Z4022⟩,⟨Z621,Z2051,(R u63 Z3269 63),Z4127⟩,⟨(R u91 Z948 91),Z2252,Z3760,(R u91 Z948 91)⟩,⟨(R Z1473 u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3930,(R Z1473 u61 61)⟩⟩,⟨⟨Z352,Z1893,(R Z2991 u62 62),Z4055⟩,⟨Z658,Z2103,Z3464,Z4145⟩,⟨Z1043,Z2273,Z3829,Z1043⟩,⟨(R (R Z1574 u27 27) u32 32),Z2614,Z3951,(R (R Z1574 u27 27) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1689 65) 98),Z2624,Z3957⟩,⟨(R u1 Z417 1),(R u34 Z1911 34),Z3003,Z4060⟩,⟨(R u94 Z703 94),Z2117,Z3524,(R Z4151 u62 62)⟩,⟨(R u18 Z1083 18),(R Z2297 u61 61),Z3837,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1751,Z2699,Z3978⟩,⟨Z521,(R Z1984 u55 55),(R (R Z3118 u123 123) u128 128),Z4098⟩,⟨(R (R Z776 u95 95) u111 111),Z2186,Z3635,(R Z4167 u62 62)⟩,⟨(R u91 Z1262 91),Z2357,Z3886,(R u91 Z1262 91)⟩⟩,⟨⟨(R u65 Z238 65),Z1795,(R Z2804 u86 86),Z4008⟩,⟨(R u91 Z557 91),Z2028,(R u125 Z3209 125),Z4115⟩,⟨(R u82 (R u65 Z864 65) 82),Z2228,Z3721,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R u63 Z2399 63),Z3915,(R (R (R u91 Z1388 91) u92 92) u95 95)⟩⟩,⟨⟨Z334,Z1852,(R u125 Z2944 125),Z4027⟩,⟨Z631,Z2060,Z3319,(R Z4132 u62 62)⟩,⟨(R u91 Z963 91),Z2257,Z3784,(R u91 Z963 91)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z2537,Z3936,(R u96 (R u94 Z1527 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3962⟩,⟨(R u65 Z440 65),(R u98 Z1937 98),(R u63 Z3019 63),(R Z4064 u62 62)⟩,⟨Z725,(R u98 Z2148 98),Z3540,Z4155⟩,⟨(R (R Z1154 u24 24) u55 55),(R u125 Z2308 125),Z3858,(R (R Z1154 u24 24) u55 55)⟩⟩,⟨⟨(R Z190 u66 66),Z1764,(R (R Z2722 u55 55) u61 61),Z3982⟩,⟨Z542,(R (R Z2005 u111 111) u119 119),(R (R Z3123 u92 92) u128 128),(R Z4102 u62 62)⟩,⟨Z782,Z2196,Z3642,Z782⟩,⟨(R u91 Z1274 91),Z2368,Z3899,(R u91 Z1274 91)⟩⟩,⟨⟨Z305,(R u34 Z1802 34),(R Z2880 u55 55),Z4013⟩,⟨(R (R Z612 u80 80) u92 92),Z2041,(R u94 Z3222 94),Z4119⟩,⟨(R u82 Z907 82),Z2235,Z3735,(R u82 Z907 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z2446,Z3919,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨Z342,Z1867,(R u125 Z2955 125),Z4031⟩,⟨Z645,Z2070,Z3337,Z4137⟩,⟨(R u82 Z1000 82),Z2262,Z3801,(R u82 Z1000 82)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R u34 (R u18 Z2561 18) 34),Z3940,(R u96 (R u94 Z1539 94) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1735 98),Z2678,Z3969⟩,⟨(R u65 Z449 65),(R u98 Z1949 98),(R u63 Z3030 63),Z4084⟩,⟨Z748,(R u98 Z2157 98),Z3591,Z4159⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u125 Z2321 125),Z3868,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨(R u1 Z206 1),Z1770,(R Z2749 u119 119),Z3994⟩,⟨(R u91 Z546 91),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3154 125) 127),Z4107⟩,⟨Z790,Z2211,Z3682,Z790⟩,⟨(R u18 Z1297 18),Z2380,Z3906,(R u18 Z1297 18)⟩⟩,⟨⟨Z310,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z4018⟩,⟨Z618,Z2045,(R u63 Z3243 63),(R Z4123 u62 62)⟩,⟨Z917,Z2242,Z3756,Z917⟩,⟨(R (R Z1469 u30 30) u61 61),Z2460,Z3927,(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨Z346,Z1882,Z2965,Z4052⟩,⟨Z653,Z2091,Z3460,Z4142⟩,⟨Z1027,Z2268,Z3823,Z1027⟩,⟨(R u63 Z1568 63),(R u98 (R u82 Z2587 82) 98),Z3948,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1740 98),Z2690,Z3974⟩,⟨(R Z510 u66 66),Z1965,Z3086,Z4093⟩,⟨(R (R Z771 u80 80) u95 95),Z2170,Z3611,Z4163⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2331,Z3882,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1789,(R Z2779 u62 62),Z4000⟩,⟨Z551,Z2019,(R u127 (R u125 Z3164 125) 127),Z4111⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2222 u111 111) u123 123),Z3688,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1323 82),(R u63 Z2392 63),Z3911,(R u82 Z1323 82)⟩⟩,⟨⟨Z322,(R u98 Z1838 98),Z2928,Z4023⟩,⟨Z622,Z2052,(R u63 Z3270 63),Z4128⟩,⟨(R u91 Z951 91),Z2253,Z3761,(R u91 Z951 91)⟩,⟨(R u94 Z1479 94),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3931,(R u94 Z1479 94)⟩⟩,⟨⟨Z353,Z1894,Z2992,Z4056⟩,⟨Z659,Z2106,Z3465,Z4146⟩,⟨Z1044,Z2275,Z3830,Z1044⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z2615 u55 55),Z3952,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
