import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9663963152) (lf 548875) (lf 548875)) (lf 11142112670088899674126) (lf 14832738507) (lf 134156727894194)) (node (node (lf 5570256915) (lf 15369224222) (lf 5570256915) (lf 5570256915)) (lf 93091568025198314593337364) (lf 14564368595) (lf 68727329366077)) (node (node (lf 846763051944411276) (lf 14362869824) (lf 846763051944411276) (lf 846763051944411276)) (lf 32439015923739) (lf 1135028616763703452) (lf 3457327)) (node (node (lf 12282355879) (lf 131957099724906) (lf 12282355879) (lf 12282355879)) (lf 106115490054320) (lf 1925227) (lf 3539297))) (node (node (node (lf 13490135177) (lf 138548129792016) (lf 13490135177) (lf 13490135177)) (lf 62125695688745) (lf 12322848423038629232654) (lf 134706483601589)) (node (node (lf 118209782161559) (lf 15704342563) (lf 118209782161559) (lf 118209782161559)) (lf 65424767508519) (lf 118761685827734) (lf 974943)) (node (node (lf 10671571086) (lf 15704342595) (lf 10671571086) (lf 10671571086)) (lf 68723570860085) (lf 106994141352965631956762658) (lf 3309881)) (node (lf 12416589993) (lf 56630151028807) (lf 68727060930667) (lf 3457387))) (node (node (node (lf 25840603766799) (lf 131951596797976) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849681) (lf 7583965201) (lf 66528440295481)) (node (node (lf 972878684850667668) (lf 133052584837166) (lf 972878684850667668) (lf 972878684850667668)) (lf 66524279136309) (lf 1117012018962530504) (lf 3293443)) (node (node (lf 532509) (lf 1753189) (lf 532509) (lf 532509)) (lf 139100906021045) (lf 57731273482311) (lf 3195205)) (node (lf 129204361732267) (lf 7047094345) (lf 8855504637150434525356) (lf 3424627))) (node (node (node (lf 5435957263) (lf 126454307012636) (lf 5435957263) (lf 5435957263)) (lf 92487031319405306755432466) (lf 12470404363979179180050) (lf 136904835801273)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 8389369947) (lf 3227941)) (node (node (lf 1876141) (lf 15436914790) (lf 1876141) (lf 1876141)) (lf 4228341807) (lf 62129454243913) (lf 3457359)) (node (lf 15906218155) (lf 58829979607051) (lf 16175145169) (lf 3391869)))) (node (node (node (node (lf 1368201) (lf 105562780467216) (lf 1368201) (lf 1368201)) (lf 97318524510351) (lf 15906513101) (lf 68727597867123)) (node (node (lf 117108525703317) (lf 133051511095326) (lf 117108525703317) (lf 117108525703317)) (lf 16443154611) (lf 14832836821) (lf 14020088513050675216444)) (node (node (lf 8117414155484147122316) (lf 126456722931776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94905178124557991190806554) (lf 778319) (lf 3326257)) (node (node (lf 1035927981531660455) (lf 133057014022256) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 811075) (lf 13355992207901063921738) (lf 3342691))) (node (node (node (lf 2885804043) (lf 95667712540696) (lf 2885804043) (lf 2885804043)) (lf 62126769446957) (lf 114363102478478) (lf 9298276040562678857908)) (node (node (lf 14429905047) (lf 100067235512366) (lf 14429905047) (lf 14429905047)) (lf 93696104730989123407757334) (lf 5973385241) (lf 2072825)) (node (node (lf 2080612369) (lf 16912449603) (lf 2080612369) (lf 2080612369)) (lf 68723839311917) (lf 133056343867619) (lf 3473723)) (node (lf 15637881001) (lf 127007486189767) (lf 68727060930637) (lf 3244397))) (node (node (node (lf 10671497359) (lf 86871887822876) (lf 10671497359) (lf 10671497359)) (lf 106114751733905) (lf 114912858284177) (lf 13872496543863466164312)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 104576584825608357357961290) (lf 3449251)) (node (node (lf 532497) (lf 16107880560) (lf 532497) (lf 532497)) (lf 106115557138589) (lf 13208400238713586335814) (lf 3342661)) (node (lf 128654538801323) (lf 15638012103) (lf 62129722695729) (lf 3342709))) (node (node (node (lf 114910844559501) (lf 136349911810076) (lf 114910844559501) (lf 114910844559501)) (lf 133603213631667) (lf 133605361361107) (lf 8389615707)) (node (node (lf 119859250954395) (lf 14362820666) (lf 119859250954395) (lf 119859250954395)) (lf 106115288703129) (lf 8389369941) (lf 3162407)) (node (node (lf 30239724216359) (lf 16108003440) (lf 30239724216359) (lf 30239724216359)) (lf 4228243487) (lf 66528037642313) (lf 3359067)) (node (lf 12684992653) (lf 120410416455883) (lf 67627817787491) (lf 3506557)))) (node (node (node (node (lf 1630351) (lf 119856431841296) (lf 1630351) (lf 1630351)) (lf 96768768688294) (lf 15906480269) (lf 68727597867061)) (node (node (lf 30238247673875) (lf 12214255651) (lf 30238247673875) (lf 30238247673875)) (lf 12685058197) (lf 14832803989) (lf 16980549821)) (node (node (lf 2080595983) (lf 136352327729216) (lf 2080595983) (lf 2080595983)) (lf 102816351084699) (lf 6241853521) (lf 3424565)) (node (node (lf 3825606697) (lf 138554706460786) (lf 3825606697) (lf 3825606697)) (lf 1679561) (lf 130307900334251) (lf 3457383))) (node (node (node (lf 80396297311661228071944203) (lf 10201096216) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 106114751783085) (lf 5436465229) (lf 7986896999)) (node (node (lf 119307280507029) (lf 113261375242286) (lf 119307280507029) (lf 119307280507029)) (lf 101717107859607) (lf 8120901657) (lf 2040001)) (node (node (lf 253977) (lf 15369617486) (lf 253977) (lf 253977)) (lf 95507501207548606221221916) (lf 860261) (lf 3277117)) (node (lf 32438747504683) (lf 127008023109831) (lf 132507057873101) (lf 3408241))) (node (node (node (lf 113810124972175) (lf 102265050841116) (lf 113810124972175) (lf 113810124972175)) (lf 8855234388183685070992) (lf 1080978823360118984) (lf 13872496542763149099064)) (node (node (lf 32437673615379) (lf 119858981978166) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023577) (lf 121510733439131) (lf 3383707)) (node (node (lf 811043) (lf 14630559834) (lf 811043) (lf 811043)) (lf 139100905971869) (lf 127008828350631) (lf 3293511)) (node (lf 4094009387) (lf 14564270217) (lf 1657386792527921200) (lf 3424633))) (node (node (node (lf 7674638247921714299016) (lf 100066161770526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133053390700723) (lf 133055538430163) (lf 8255332411)) (node (node (lf 103914386186389) (lf 126456320278586) (lf 103914386186389) (lf 103914386186389)) (lf 136901614182553) (lf 121510733455517) (lf 3424553)) (node (node (lf 10846928735012546469922) (lf 16644874360) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 4362592313) (lf 132506789404873) (lf 3539291)) (node (lf 1433647) (lf 119860593524939) (lf 111830139851395719213236274) (lf 3408255)))) (node (node (node (node (lf 891803995751956616) (lf 128652524994576) (lf 891803995751956616) (lf 891803995751956616)) (lf 1450033) (lf 44535523139599) (lf 136905641320661)) (node (node (lf 100615985504407) (lf 1753123) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 118211661586583) (lf 1139544861982818492)) (node (node (lf 86441664369572064459407374) (lf 14630469699) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 102816283967642) (lf 1585318752055656528) (lf 3473719)) (node (lf 11879653543) (lf 1876173) (lf 129758144512170) (lf 3342697))) (node (node (node (lf 112711552966797) (lf 10201374744) (lf 112711552966797) (lf 112711552966797)) (lf 97318524493969) (lf 5436465169) (lf 66528440393833)) (node (node (lf 119309428007061) (lf 15369355310) (lf 119309428007061) (lf 119309428007061)) (lf 828762948696850582) (lf 119311441666201) (lf 3187075)) (node (node (lf 4362313753) (lf 133054732320846) (lf 4362313753) (lf 4362313753)) (lf 106115557187757) (lf 1908965) (lf 3375425)) (node (lf 90067113590792198824411146) (lf 1646665) (lf 130307900154029) (lf 3506545))) (node (node (node (lf 13892968591) (lf 14362574876) (lf 13892968591) (lf 13892968591)) (lf 63225878454323) (lf 1728595) (lf 136905641238745)) (node (node (lf 50031738740763) (lf 128655075131446) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974297) (lf 120960977551514) (lf 3490079)) (node (node (lf 1417385) (lf 131956025983066) (lf 1417385) (lf 1417385)) (lf 4362592311) (lf 127558852591782) (lf 3293515)) (node (lf 7315365933) (lf 50033081294923) (lf 16175177961) (lf 3539321))) (node (node (node (lf 1812127763) (lf 113260301500446) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 7852433491) (lf 2072701)) (node (node (lf 103914386137229) (lf 136351925076026) (lf 103914386137229) (lf 103914386137229)) (lf 1531963) (lf 139103053717661) (lf 3326251)) (node (node (lf 127005338443943) (lf 131956831289446) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568176) (lf 9150666052579048063176) (lf 3440993)) (node (lf 26941189316623) (lf 5436448843) (lf 134706483716275) (lf 3539327))))) (node (node (node (node (node (lf 1161964990027153418) (lf 95667175669776) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 11142112670088899641358) (lf 15906480331) (lf 134156727763122)) (node (node (lf 5570453523) (lf 126454441230366) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 14832804051) (lf 68727329235005)) (node (node (lf 990878240020267148) (lf 119859653066816) (lf 990878240020267148) (lf 990878240020267148)) (lf 94905178124558541550665770) (lf 1135028616763637916) (lf 3506479)) (node (node (lf 127005875364007) (lf 133056611369066) (lf 127005875364007) (lf 127005875364007)) (lf 581699) (lf 59930565173323) (lf 3162467))) (node (node (node (lf 92919001391241) (lf 85772107743256) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 114912858300615) (lf 9298276040563618513108)) (node (node (lf 12282224791) (lf 16107044899) (lf 12282224791) (lf 12282224791)) (lf 65424633258023) (lf 118211594469526) (lf 974911)) (node (node (lf 10671538318) (lf 16107044931) (lf 10671538318) (lf 10671538318)) (lf 68723570860077) (lf 106994141370980030466244642) (lf 3326265)) (node (lf 11879653513) (lf 1468216364308684866) (lf 62129722712109) (lf 3506539))) (node (node (node (lf 43433863553039) (lf 133051108442136) (lf 43433863553039) (lf 43433863553039)) (lf 106114751766673) (lf 132505178595533) (lf 66528306077785)) (node (node (lf 7969822186296669536392) (lf 136351119769646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 1117012018828214424) (lf 3318163)) (node (node (lf 4362280977) (lf 1876182) (lf 4362280977) (lf 4362280977)) (lf 103916399599773) (lf 65427989127239) (lf 3227973)) (node (lf 129205167038635) (lf 7047159881) (lf 9298240007367613317292) (lf 3473779))) (node (node (node (lf 97316511015049) (lf 128653330300956) (lf 97316511015049) (lf 97316511015049)) (lf 102816619602099) (lf 12470512450370236071954) (lf 1121530463204868280)) (node (node (lf 120409073885339) (lf 105565599039546) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 6241869853) (lf 3260709)) (node (node (lf 1876149) (lf 15704342629) (lf 1876149) (lf 1876149)) (lf 4228341791) (lf 62129454243881) (lf 3490127)) (node (lf 12685025453) (lf 99739700883462732043010058) (lf 16175145137) (lf 3416479)))) (node (node (node (node (lf 1630345) (lf 9664225296) (lf 1630345) (lf 1630345)) (lf 97318524477583) (lf 14027432077) (lf 66528306159701)) (node (node (lf 116560313385109) (lf 136350046027806) (lf 116560313385109) (lf 116560313385109)) (lf 12685090997) (lf 16443449557) (lf 14020088513050138345532)) (node (node (lf 990895282651824268) (lf 128655746220096) (lf 990895282651824268) (lf 990895282651824268)) (lf 103916399648939) (lf 778271) (lf 3162419)) (node (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (lf 696393) (lf 13355992207901063921706) (lf 3359079))) (node (node (node (lf 5033287691) (lf 100065759117336) (lf 5033287691) (lf 5033287691)) (lf 62126769446953) (lf 114363102445710) (lf 8121147507)) (node (node (lf 1253401) (lf 102266258800686) (lf 1253401) (lf 1253401)) (lf 93696104730988573316399126) (lf 66526426865689) (lf 2072817)) (node (node (lf 4362330141) (lf 14362984526) (lf 4362330141) (lf 4362330141)) (lf 68723839311901) (lf 133056612303075) (lf 3506491)) (node (lf 15637749897) (lf 13893181639) (lf 68727060930605) (lf 3342701))) (node (node (node (lf 11745239183) (lf 10469269532) (lf 11745239183) (lf 11745239183)) (lf 132503030800529) (lf 132505178595473) (lf 13872496543863466164280)) (node (node (lf 32437673631771) (lf 12214362166) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 319523) (lf 16242098290) (lf 319523) (lf 319523)) (lf 106115557073053) (lf 13208400238713586335782) (lf 3162439)) (node (lf 128655344107691) (lf 14564335817) (lf 62129722499121) (lf 3252619))) (node (node (node (lf 114910844559497) (lf 138548935098396) (lf 114910844559497) (lf 114910844559497)) (lf 102266796671155) (lf 133605361377491) (lf 8389615675)) (node (node (lf 119859250970779) (lf 119859250413626) (lf 119859250970779) (lf 119859250970779)) (lf 136901614280857) (lf 8389369933) (lf 3211559)) (node (node (lf 56628003282983) (lf 16241279077) (lf 56628003282983) (lf 56628003282983)) (lf 96111964126363120197550110) (lf 66528037642281) (lf 3391835)) (node (lf 15906349229) (lf 129206509478091) (lf 67627817787443) (lf 3539325)))) (node (node (node (node (lf 1368215) (lf 9664503824) (lf 1368215) (lf 1368215)) (lf 96768768688270) (lf 8707854109071898132620) (lf 112434528969722038816768052)) (node (node (lf 30238650343447) (lf 12482723875) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 119311441748167) (lf 16980484317)) (node (node (lf 4228112411) (lf 138551351017536) (lf 4228112411) (lf 4228112411)) (lf 103366643826858) (lf 761945) (lf 3359031)) (node (node (lf 7046832169) (lf 138555109113976) (lf 7046832169) (lf 7046832169)) (lf 1745097) (lf 130307900137643) (lf 3506535))) (node (node (node (lf 9887797121271134814221) (lf 113259898847256) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 97318524526737) (lf 62127843434573) (lf 7986896951)) (node (node (lf 119309428007063) (lf 14362722350) (lf 119309428007063) (lf 119309428007063)) (lf 100617327796375) (lf 136903762043093) (lf 1974465)) (node (node (lf 4362330129) (lf 126457662455886) (lf 4362330129) (lf 4362330129)) (lf 95509714816837451367415836) (lf 893029) (lf 3309885)) (node (lf 58827026571307) (lf 14430101703) (lf 132507057873069) (lf 3441009))) (node (node (node (lf 113811198713999) (lf 105563585773596) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 1080978823360118928) (lf 16712114409)) (node (node (lf 50029859659795) (lf 12214640694) (lf 50029859659795) (lf 50029859659795)) (lf 66524279021593) (lf 120410684874907) (lf 3211529)) (node (node (lf 368681) (lf 15369715802) (lf 368681) (lf 368681)) (lf 139100905906333) (lf 127558852821190) (lf 3342663)) (node (lf 7315234859) (lf 15638012041) (lf 1657386792527724592) (lf 3449251))) (node (node (node (lf 936845489248256140) (lf 102265185058846) (lf 936845489248256140) (lf 936845489248256140)) (lf 1482805) (lf 1744981) (lf 8255266907)) (node (node (lf 121506572230805) (lf 128655343566906) (lf 121506572230805) (lf 121506572230805)) (lf 9150449853405433594024) (lf 139103053766861) (lf 3162411)) (node (node (lf 10847144912192706764834) (lf 16912449637) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 4362575929) (lf 132506789404841) (lf 3318163)) (node (lf 26941189349415) (lf 128656686547147) (lf 111829992268435379385417778) (lf 3441023)))) (node (node (node (node (lf 1188989885655154697) (lf 131951059927056) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 35737416622125) (lf 12322848423588720623686) (lf 136905641320629)) (node (node (lf 118208171548823) (lf 14630469667) (lf 118208171548823) (lf 118208171548823)) (lf 34638441930803) (lf 118761685926086) (lf 1007735)) (node (node (lf 87421577519247) (lf 827459) (lf 87421577519247) (lf 87421577519247)) (lf 1548349) (lf 1859683) (lf 3522871)) (node (lf 12416524455) (lf 1876181) (lf 129758144315562) (lf 3359083))) (node (node (node (lf 112161729937549) (lf 15369175064) (lf 112161729937549) (lf 112161729937549)) (lf 132503030849705) (lf 62127843434513) (lf 66528440393817)) (node (node (lf 119309428007049) (lf 126455514972206) (lf 119309428007049) (lf 119309428007049)) (lf 101167352037526) (lf 136903762043033) (lf 3195139)) (node (node (lf 237593) (lf 136353267253326) (lf 237593) (lf 237593)) (lf 106115557187741) (lf 1941733) (lf 3522881)) (node (lf 90068884478223274941366282) (lf 5436416071) (lf 132507057627309) (lf 3539313))) (node (node (node (lf 113811198828687) (lf 119857237147676) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 63228026200147) (lf 136905641107641)) (node (node (lf 50031738707987) (lf 131953610063926) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 120410617757850) (lf 3522847)) (node (node (lf 1482921) (lf 133055537627226) (lf 1482921) (lf 1482921)) (lf 4362592303) (lf 127008761233574) (lf 3359055)) (node (lf 11879686315) (lf 58829979623499) (lf 132507057856689) (lf 3187075))) (node (node (node (lf 3422740499) (lf 14362591262) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 6241853525) (lf 68727732084845)) (node (node (lf 121506572181645) (lf 138550948364346) (lf 121506572181645) (lf 121506572181645)) (lf 34638710399027) (lf 139103053652125) (lf 3359023)) (node (node (lf 12282306727) (lf 133056342933606) (lf 12282306727) (lf 12282306727)) (lf 12953559225) (lf 8855486620552901755048) (lf 3473761)) (node (lf 34637904994319) (lf 6241787981) (lf 134706483585203) (lf 83572547584016))))) (node (node (node (node (node (lf 1171593) (lf 100065222246416) (lf 1171593) (lf 1171593)) (lf 11142112669538808283150) (lf 13758980237) (lf 133605831098546)) (node (node (lf 1220629) (lf 128653464518686) (lf 1220629) (lf 1220629)) (lf 12685058227) (lf 16443416787) (lf 14020088513050675347548)) (node (node (lf 990895282651873428) (lf 12885729344) (lf 990895282651873428) (lf 990895282651873428)) (lf 94905178124558541550665754) (lf 1135028616360984732) (lf 3522863)) (node (node (lf 15503581351) (lf 136355146301546) (lf 15503581351) (lf 15503581351)) (lf 614467) (lf 59930565173291) (lf 3195235))) (node (node (node (lf 110511187435657) (lf 86871619387416) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 113813078204559) (lf 9298276040563618513076)) (node (node (lf 14429708439) (lf 16643981347) (lf 14429708439) (lf 14429708439)) (lf 93696104730989123407855654) (lf 1777753) (lf 778303)) (node (node (lf 87421510402190) (lf 16241279043) (lf 87421510402190) (lf 87421510402190)) (lf 68723570860061) (lf 133606435250403) (lf 3359035)) (node (lf 15637815465) (lf 1468229558448218178) (lf 68726792478797) (lf 3539307))) (node (node (node (lf 25840603750411) (lf 136349643374616) (lf 25840603750411) (lf 25840603750411)) (lf 132504104607917) (lf 114912858316945) (lf 66528306077753)) (node (node (lf 972878684850667656) (lf 138550143057966) (lf 972878684850667656) (lf 972878684850667656)) (lf 66524816023607) (lf 1794139) (lf 3326211)) (node (node (lf 204817) (lf 15436791910) (lf 204817) (lf 204817)) (lf 139100906021037) (lf 65427989127207) (lf 3260741)) (node (lf 129205167055019) (lf 14027399367) (lf 1974385) (lf 3506547))) (node (node (node (lf 114910844559503) (lf 131951865233436) (lf 114910844559503) (lf 114910844559503)) (lf 133602945179827) (lf 120410953392339) (lf 8389615731)) (node (node (lf 120409073901723) (lf 12482797626) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297257) (lf 68725718605901) (lf 3309861)) (node (node (lf 125356406571176) (lf 15705350250) (lf 125356406571176) (lf 125356406571176)) (lf 4228309039) (lf 66527500755017) (lf 3162451)) (node (lf 11879686285) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 3441021)))) (node (node (node (node (lf 1237135) (lf 113259361976336) (lf 1237135) (lf 1237135)) (lf 96218744414351) (lf 15906611405) (lf 66528306159669)) (node (node (lf 116560313417877) (lf 138549069316126) (lf 116560313417877) (lf 116560313417877)) (lf 12416622741) (lf 14564368533) (lf 16980549869)) (node (node (lf 1302559) (lf 131954281152576) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 6376087631) (lf 3277107)) (node (node (lf 3288670247) (lf 138554572243056) (lf 3288670247) (lf 3288670247)) (lf 696397) (lf 13355992207901063725098) (lf 3408231))) (node (node (node (lf 2885902347) (lf 102264782405656) (lf 2885902347) (lf 2885902347)) (lf 62126769446929) (lf 113813011087502) (lf 8121147495)) (node (node (lf 84122774184073) (lf 105564793733166) (lf 84122774184073) (lf 84122774184073)) (lf 101717107957927) (lf 8120901705) (lf 2072769)) (node (node (lf 253981) (lf 119860592590926) (lf 253981) (lf 253981)) (lf 68723570810909) (lf 1876069) (lf 3522875)) (node (lf 8560118009301034123400) (lf 127008023060679) (lf 110016824868412175078228012) (lf 3285391))) (node (node (node (lf 13892722831) (lf 95667980976156) (lf 13892722831) (lf 13892722831)) (lf 132504104607889) (lf 132505178579089) (lf 13872496543863466033208)) (node (node (lf 50029859676187) (lf 113261912113206) (lf 50029859676187) (lf 50029859676187)) (lf 66524279119897) (lf 104576584825608357357895706) (lf 3514795)) (node (node (lf 352291) (lf 16644751480) (lf 352291) (lf 352291)) (lf 139101174472877) (lf 13208400238713586106406) (lf 3211591)) (node (lf 1417261) (lf 15638077641) (lf 62129454063665) (lf 3375481))) (node (node (node (lf 792713258540826760) (lf 10603487262) (lf 792713258540826760) (lf 792713258540826760)) (lf 133053122248883) (lf 119861130461395) (lf 8255332459)) (node (node (lf 1286173) (lf 12483076154) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 8389369885) (lf 3309863)) (node (node (lf 56628540153895) (lf 16242221170) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 108807456308923179341512744) (lf 3473755)) (node (lf 15906218125) (lf 129207314784459) (lf 111830139851395719213367378) (lf 3359103)))) (node (node (node (node (lf 1630359) (lf 15369109520) (lf 1630359) (lf 1630359)) (lf 96768768655502) (lf 1695823) (lf 112434676543674628493180980)) (node (node (lf 30238650327059) (lf 12885426211) (lf 30238650327059) (lf 30238650327059)) (lf 16443154581) (lf 119311441748119) (lf 16980484285)) (node (node (lf 2080563215) (lf 13825065027) (lf 2080563215) (lf 2080563215)) (lf 103366643826842) (lf 761937) (lf 3408183)) (node (lf 7046897705) (lf 1876169) (lf 129207851638955) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 14362542104) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 5436465225) (lf 7986798647)) (node (node (lf 101715094446217) (lf 119858445107246) (lf 101715094446217) (lf 101715094446217)) (lf 101167352135846) (lf 119311441764505) (lf 138555110064320)) (node (node (lf 253969) (lf 128656685744206) (lf 253969) (lf 253969)) (lf 95509714830349899516968988) (lf 958565) (lf 3244351)) (node (lf 32438747488267) (lf 15503843527) (lf 139104127639757) (lf 3457393))) (node (node (node (lf 11745353871) (lf 10469531676) (lf 11745353871) (lf 11745353871)) (lf 32439284441139) (lf 1080978823360086160) (lf 16712114393)) (node (node (lf 32437673615371) (lf 15369420854) (lf 32437673615371) (lf 32437673615371)) (lf 94298575369917379513745432) (lf 120960977617098) (lf 3490059)) (node (node (lf 434221) (lf 126458467762266) (lf 434221) (lf 434221)) (lf 9298010295745849426076) (lf 127558852821158) (lf 3162443)) (node (lf 4094042157) (lf 8560262142083443769480) (lf 1657386792259289136) (lf 3473785))) (node (node (node (lf 936845489248256136) (lf 105563719991326) (lf 936845489248256136) (lf 936845489248256136)) (lf 3825639475) (lf 5973385299) (lf 8255266875)) (node (node (lf 103914386186381) (lf 131953878499386) (lf 103914386186381) (lf 103914386186381)) (lf 9150418326558640242840) (lf 121510733389981) (lf 3244331)) (node (node (lf 100617059377319) (lf 16913309820) (lf 100617059377319) (lf 100617059377319)) (lf 4362575921) (lf 136904835915977) (lf 3375457)) (node (lf 34637904994347) (lf 128657491853515) (lf 111830139851395168316571698) (lf 3473791)))) (node (node (node (node (lf 10268844169) (lf 133050571571216) (lf 10268844169) (lf 10268844169)) (lf 62125695688749) (lf 12322848423588720623630) (lf 139104664576213)) (node (node (lf 12282175639) (lf 1876003) (lf 12282175639) (lf 12282175639)) (lf 31339772796967) (lf 972895731106496662) (lf 1007711)) (node (node (lf 87421510402190) (lf 1876035) (lf 87421510402190) (lf 87421510402190)) (lf 35738222026781) (lf 63229100089443) (lf 3211577)) (node (lf 11342766217) (lf 125358554317000) (lf 129207784521898) (lf 3391851))) (node (node (node (lf 112161730035853) (lf 126454038577176) (lf 112161730035853) (lf 112161730035853)) (lf 106114751783057) (lf 7583965261) (lf 66528440393785)) (node (node (lf 828746454143238280) (lf 128654538260526) (lf 828746454143238280) (lf 828746454143238280)) (lf 100617260679318) (lf 136903762026649) (lf 3219847)) (node (node (lf 4362313745) (lf 138552290541646) (lf 4362313745) (lf 4362313745)) (lf 139101174472891) (lf 2007269) (lf 3547567)) (node (lf 90068884532266470469812234) (lf 7047028807) (lf 9298240007368016167116) (lf 3359091))) (node (node (node (lf 927837191354318991) (lf 10469810204) (lf 927837191354318991) (lf 927837191354318991)) (lf 63225878470707) (lf 63227623530515) (lf 16712016089)) (node (node (lf 50031738707979) (lf 133053121708086) (lf 50031738707979) (lf 50031738707979)) (lf 106115288719529) (lf 1810525) (lf 3178789)) (node (node (lf 1876137) (lf 136354072559706) (lf 1876137) (lf 1876137)) (lf 4362592287) (lf 1908841) (lf 3408207)) (node (lf 12684992683) (lf 58829979639883) (lf 16175177937) (lf 3219847))) (node (node (node (lf 5570224147) (lf 119857371365406) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 7852466261) (lf 68727732019293)) (node (node (lf 121508719730837) (lf 12885450816) (lf 121508719730837) (lf 121508719730837)) (lf 34638710399019) (lf 1135028616763703500) (lf 3408175)) (node (node (lf 127005875314855) (lf 136354877866086) (lf 127005875314855) (lf 127005875314855)) (lf 12953559217) (lf 9150634525732254580904) (lf 3490145)) (node (lf 25841409253391) (lf 7315529805) (lf 133605898215603) (lf 85771570872336))))) (node (node (node (node (node (lf 1237129) (lf 102264245534736) (lf 1237129) (lf 1237129)) (lf 97318524510375) (lf 14832771277) (lf 2007157)) (node (node (lf 99516339658901) (lf 131951999451166) (lf 99516339658901) (lf 99516339658901)) (lf 12148170901) (lf 14295916693) (lf 14020088513050675347516)) (node (node (lf 990895282651873420) (lf 15369502784) (lf 990895282651873420) (lf 990895282651873420)) (lf 94905178124558541550600218) (lf 778331) (lf 3211569)) (node (node (lf 15503646887) (lf 138554169589866) (lf 15503646887) (lf 15503646887)) (lf 680003) (lf 58830516477995) (lf 3309923))) (node (node (node (lf 1812062219) (lf 10200834072) (lf 1812062219) (lf 1812062219)) (lf 62125695688721) (lf 114363102478534) (lf 9150688575524852891828)) (node (node (lf 118209782210711) (lf 16912449571) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407855638) (lf 8120901717) (lf 1720442135784439870)) (node (node (lf 2080612377) (lf 16643981379) (lf 2080612377) (lf 2080612377)) (lf 68723839311925) (lf 128658297356515) (lf 3391803)) (node (lf 12416524425) (lf 118211393167559) (lf 68726792478765) (lf 3178861))) (node (node (node (lf 43433863667727) (lf 138548666662936) (lf 43433863667727) (lf 43433863667727)) (lf 132503030833297) (lf 132505178595529) (lf 66527500640313)) (node (node (lf 972878684850651272) (lf 102266795671606) (lf 972878684850651272) (lf 972878684850651272)) (lf 66524279136297) (lf 67626206978123) (lf 3350935)) (node (node (lf 532505) (lf 15705227370) (lf 532505) (lf 532505)) (lf 139100906021021) (lf 65427854876743) (lf 3293509)) (node (lf 102266259734699) (lf 14564270279) (lf 62129722695761) (lf 3309941))) (node (node (node (lf 97316510998665) (lf 133051376877596) (lf 97316510998665) (lf 97316510998665)) (lf 133603213615283) (lf 133605092925651) (lf 8389615723)) (node (node (lf 119857371906203) (lf 113262180548666) (lf 119857371906203) (lf 119857371906203)) (lf 136901614297241) (lf 68725718605853) (lf 3326245)) (node (node (lf 1368103) (lf 16107044965) (lf 1368103) (lf 1368103)) (lf 4228309023) (lf 66527500754985) (lf 3342675)) (node (lf 15906250925) (lf 99740291233316286277107722) (lf 1990771) (lf 3473789)))) (node (node (node (node (lf 1368207) (lf 14362476560) (lf 1368207) (lf 1368207)) (lf 792729753094504590) (lf 14832738445) (lf 68727597867093)) (node (node (lf 1237015) (lf 11677319203) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 16443482325) (lf 16980549853)) (node (node (lf 2080595991) (lf 133053792796736) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 6376087583) (lf 3326259)) (node (node (lf 3825541159) (lf 136355683172466) (lf 3825541159) (lf 3825541159)) (lf 11953940565911115726914) (lf 13355992207350703931434) (lf 3424615))) (node (node (node (lf 5033517067) (lf 105563317338136) (lf 5033517067) (lf 5033517067)) (lf 91880723694654925561987088) (lf 1712209) (lf 8121147447)) (node (node (lf 101715094462613) (lf 11677491246) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957911) (lf 5973286937) (lf 2040049)) (node (node (lf 4362330137) (lf 13825253454) (lf 4362330137) (lf 4362330137)) (lf 68723570745373) (lf 827491) (lf 3244349)) (node (lf 1400875) (lf 14430052551) (lf 139104396091627) (lf 3375473))) (node (node (node (lf 96217938927759) (lf 100066027552796) (lf 96217938927759) (lf 96217938927759)) (lf 8855301943827497320616) (lf 132505178546321) (lf 13872496543862660726840)) (node (node (lf 50031738724379) (lf 14362787894) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023593) (lf 104576584825607806998102042) (lf 3547567)) (node (node (lf 417827) (lf 16913186940) (lf 417827) (lf 417827)) (lf 139101174472861) (lf 13208400238163494748198) (lf 3227975)) (node (lf 3288703019) (lf 15638143177) (lf 1657386792527921232) (lf 3408249))) (node (node (node (lf 936828446616682632) (lf 95668115193886) (lf 936828446616682632) (lf 936828446616682632)) (lf 133053390684339) (lf 133055269994707) (lf 8255332443)) (node (node (lf 86322065875085) (lf 15369453626) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184537) (lf 139103053766869) (lf 3326247)) (node (node (lf 56628540203047) (lf 16643981413) (lf 56628540203047) (lf 56628540203047)) (lf 35738356228145) (lf 108807751456828358694338600) (lf 3490139)) (node (lf 8707709976289488486540) (lf 129207314800843) (lf 111830139851395719213367346) (lf 3383707)))) (node (node (node (node (lf 1630375) (lf 126453501706256) (lf 1630375) (lf 1630375)) (lf 96218677297294) (lf 44535523139655) (lf 139104933028083)) (node (node (lf 10671562903) (lf 13825064995) (lf 10671562903) (lf 10671562903)) (lf 9002857885867424759956) (lf 119311441649815) (lf 139104664395965)) (node (node (lf 17044242358287) (lf 1753155) (lf 17044242358287) (lf 17044242358287)) (lf 103366643761306) (lf 729169) (lf 3424567)) (node (lf 89464347826477860678582280) (lf 1745101) (lf 129758144512202) (lf 3211625))) (node (node (node (lf 112710479126669) (lf 119856968712216) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783081) (lf 7583965263) (lf 2039929)) (node (node (lf 119307280490633) (lf 11677769774) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135830) (lf 136903762043081) (lf 3162371)) (node (node (lf 532511) (lf 131955220676686) (lf 532511) (lf 532511)) (lf 106115557187765) (lf 1876195) (lf 3350935)) (node (lf 58827831894059) (lf 15503909063) (lf 139104127639725) (lf 3482023))) (node (node (node (lf 13892837519) (lf 113260167282716) (lf 13892837519) (lf 13892837519)) (lf 63225610018867) (lf 1080978823225868432) (lf 16712114361)) (node (node (lf 50029859659787) (lf 126456051843126) (lf 50029859659787) (lf 50029859659787)) (lf 106115288719541) (lf 120960977617050) (lf 3326221)) (node (node (lf 10773348927599370633250) (lf 128657491050586) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 4362592315) (lf 1044962122311188646) (lf 3244363)) (node (lf 7315267629) (lf 1663051) (lf 13577312604388730732592) (lf 3506553))) (node (node (node (lf 936845489248239752) (lf 10603749406) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094074931) (lf 6241820755) (lf 8255135803)) (node (node (lf 121506572230797) (lf 133053390143546) (lf 121506572230797) (lf 121506572230797)) (lf 9150449853405299277976) (lf 139103053766813) (lf 3309867)) (node (node (lf 11745435815) (lf 128658296356966) (lf 11745435815) (lf 11745435815)) (lf 4362543153) (lf 136904835915945) (lf 3408225)) (node (lf 34637904994343) (lf 1679437) (lf 134706483716307) (lf 3506559)))) (node (node (node (node (lf 11342651529) (lf 136349106503696) (lf 11342651529) (lf 11342651529)) (lf 35737416622121) (lf 12322848423588720590862) (lf 139104664576181)) (node (node (lf 14429659287) (lf 15435874339) (lf 14429659287) (lf 14429659287)) (lf 65424767508531) (lf 118761685926038) (lf 1007679)) (node (node (lf 10671571094) (lf 15435874371) (lf 10671571094) (lf 10671571094)) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3277113)) (node (lf 15637749927) (lf 1630279) (lf 1941613) (lf 3441003))) (node (node (node (lf 1171471) (lf 128653061865496) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 7583965257) (lf 66528440295513)) (node (node (lf 972861642219094152) (lf 131953073193006) (lf 972861642219094152) (lf 972861642219094152)) (lf 1515577) (lf 136903761928345) (lf 3285391)) (node (node (lf 237585) (lf 14631485530) (lf 237585) (lf 237585)) (lf 103916399665309) (lf 1892455) (lf 3178821)) (node (lf 102816082665643) (lf 5973352521) (lf 9298240007368016167084) (lf 3391859))) (node (node (node (lf 1187857) (lf 15369207836) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 63228026183699) (lf 16712016057)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719513) (lf 6241869909) (lf 3195173)) (node (node (lf 1482925) (lf 138553095848026) (lf 1482925) (lf 1482925)) (lf 4228341815) (lf 66528037642343) (lf 3440975)) (node (lf 11611234445) (lf 50033081278475) (lf 16175177905) (lf 3375485))) (node (node (node (lf 3422773267) (lf 10604027934) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 7852499029) (lf 68727329366109)) (node (node (lf 121508719730829) (lf 113262583201856) (lf 121508719730829) (lf 121508719730829)) (lf 33539064422427) (lf 995415378645057692) (lf 3440943)) (node (node (lf 15503532199) (lf 138553901154406) (lf 15503532199) (lf 15503532199)) (lf 12953526449) (lf 9150666052578913616040) (lf 3514795)) (node (lf 11142112670088899674150) (lf 14027432139) (lf 134156727894226) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b24cac46b0935 0x17441fe89978a66 0x8b445643fd8baa 0x8944044999844e) (w 0x16b24cdc9991006 0x26762e785d503ae 0x10dc4cfc5090835 0x173c299899c9343)) (q (w 0xe0c1c48548933b 0x52c0a8854a9347 0x54c0c683fc934b 0xff61e5839c82a7) (w 0x269e216842b07d6 0x26a621683c50851 0xe9c4d5c09f0941 0x15224d6c3eb073a))) (q (q (w 0x266c2ea49af8c5a 0x26ce3f7878a9363 0x4dc44349b58e72 0x26e609b8882936f) (w 0x1e3c4ddc7d30dfd 0x157c258883c937b 0x270609b888a937f 0x1cea4e1c4450851)) (q (w 0x4dc412473b8d9e 0x1f424e2c9c10962 0x1f4c3d949c78fa6 0x272e2ea89c98fa2) (w 0x165c4d680a51389 0xecc24d84a10bee 0x1a34354853d094a 0xf2c26149c58c3a)))) (q (q (q (w 0x165c21385f70936 0x273630e868d0d52 0x12824e7c5250aa5 0x274e21589d1801a) (w 0x128a4eac3cd079e 0x12e41ce49d7813e 0x165c1f589ad13b3 0x1a3429e89d70bee)) (q (w 0x1fbc37d49ad8c3a 0x192410087cd0df7 0x20a42af862d06ba 0x22a24edc83d104a) (w 0x276a4eec35b06b2 0x26dc4cd89c1028e 0xfc02c804d00ae 0x276e303853d134e))) (q (q (w 0x1ffc2af822d0ba9 0x277e3d981371106 0x20942af82d10ca1 0x18b432449e19106) (w 0x4dc4f049e38abe 0x27044ef86c90fa2 0xf542178449136e 0x276c2508007014a)) (q (w 0x1ab435586a90c0e 0xe744ea8553138a 0x273429e861d07d6 0x1a342cc81af135a) (w 0x128c00689a6938b 0x89443749a78936 0x277c09b85d500a6 0x278c3e886c90f66))))) (q (q (q (q (w 0x19dc35349cd8abe 0x1b443f686a693ab 0x27863f787cc93b7 0x14f44e285f7134d) (w 0x1f4432649a78c3a 0x271c4f149c58d92 0x1dd24efc9df13cb 0x1fbc3f649e78fde)) (q (w 0x27ae4d987cc93d3 0x18b42af89e30a92 0x1c963f7872493db 0x205a4f7c09b0245) (w 0x1ffa4f8c9790882 0x1e424f9c8870882 0xecc4d349f58d96 0x5bc0e288b2934f))) (q (q (w 0x27524fbc8cf04d6 0x9a40b888e906b6 0x54e0a989f70532 0x1ae435e87a70dd6) (w 0x153429187830f0a 0x245c44c85e713da 0x1ecc3c5855f1282 0x1b443f687d10d92)) (q (w 0x27e631689e30f9a 0x1bb429181530a95 0x1af436187a70f0a 0x1d2c3a687510d72) (w 0x1fb43d989f90746 0x1f4436886c90f16 0x18b42af89e30f9a 0x250448b88990bce)))) (q (q (q (w 0x1af6007842a82a7 0xea42ad8553079a 0x181c0a989450753 0x253430f8679082a) (w 0x166435589490d52 0x269c1f7893f0a0e 0x165c1f5839d0772 0x54e29e861d0d1a)) (q (w 0x1a9c361c9e90f99 0x18b44fcc9e313d3 0x54c236860493f7 0x269c2cb83ef0c3a) (w 0x187423641538d1a 0x1a344d3859707de 0x192c4f0871293fb 0xd6416289e1854a))) (q (q (w 0x18b412988cf13ee 0x192c15f80c493ef 0x1a9c3f686d10f9a 0x27447483570cee) (w 0x157c01089f704d2 0x18141d489450c5a 0x1294258883513fa 0x24fc1ce850702a6)) (q (w 0x165c2cc83ef07d6 0x187c30e86070a7a 0x269c4a486a9129a 0x21ea0a9c6ab0d1a) (w 0xadc04c83a9826e 0x192c25882bf106a 0x27de2af862d13c6 0x16544fec00d0859)))))) (q (q (q (q (q (w 0x23a41ab89d493ff 0x59c15e89ff0626 0x1fb42a4854b073e 0x27dc3e686d10f16) (w 0x27562af862d0a36 0xc4a4fbc3ef09a9 0x19dc45988e9038a 0x1fb42a586a702de)) (q (w 0x192c3e686d10f16 0x27fe3168359058a 0x141c4ff89d5119d 0x25142af89f7127e) (w 0x146c29285f70bf2 0x269c4a6894902a6 0x1a3c35586a90c0e 0x4dc44241538d22))) (q (q (w 0x10b24eac0a7134f 0x59c2a6839f001e 0x27fe2af862d057a 0x27fa500c147107d) (w 0xada4ffc78b13aa 0x1f344ea864b057e 0x18b42af89ff0da2 0x5f41e6857e93ab)) (q (w 0xec42ad8553084e 0x181c29e89d512ee 0x1aa44c286ab1302 0x27fe0cf857e93ab) (w 0x156c2a98427079a 0x280e35586a90762 0x13402c842f1361 0x1ecc1d9842d084e)))) (q (q (q (w 0x18bc32587d10d92 0x181c4ea88d9058a 0x1aa44c2855f0d5a 0x14f44a38a0312ee) (w 0x26c60a986ab1302 0x130c04d842f1399 0x10b421384a50796 0x23624e6c49b0946)) (q (w 0xb1424f883f0142 0x278c32584a50962 0x269a4eac62d0abe 0x1104214881900a2) (w 0x1ae43d3899d085e 0x1ecc4d785230f06 0x1f4436886c90f16 0xe741fb89d50f9a))) (q (q (w 0x17ec4e6839f074e 0x19e42f386071362 0x258c49088a10c3a 0x25dc35489850abe) (w 0x260429e89471406 0x13524cec6ab02a6 0x3421549a788d6 0x27361ff83fc9363)) (q (w 0x128c00689d58856 0x14f41d98a038936 0x26740a989470c3a 0x11044ef8976940b) (w 0x128440c855b094a 0x340268057001e 0x1eba4efc3ff0856 0x28263f68a078fde))))) (q (q (q (q (w 0x11ac1d989df07e9 0x2604303899d140a 0x251c35489850d56 0x52440c499d82a6) (w 0xf2c1ce844513bf 0xec424d8a03084e 0x251c4ce85270bee 0x54e30e853d02a6)) (q (w 0x11144cec4490739 0x1b6e36786da9407 0x10b421583eb1339 0x1f2c3d4499d809a) (w 0x1ea61c785ad0e86 0x7fa502c1c5042d 0x272c4f14a0b82de 0x283613482b69397))) (q (q (w 0x274507c1810575 0x13542fb85969423 0x284e347868d07de 0x219250ac6fb0f5d) (w 0x1a9a50bc95909c6 0xc744324a198fee 0x21bc0e288729437 0x5144ce8808943b)) (q (w 0x24041d389ad105e 0x14f42cb83eb073a 0x54c485861d0d1a 0xd84456468d8d5a) (w 0x19dc02986a7133b 0xc4c22488e30856 0x26b61f58595073a 0x26b64d68a03084d)))) (q (q (q (w 0x266443a805b0429 0x11042ea81350432 0x152c0b389ad1012 0x1b243c587ed0f66) (w 0x1f343e8839f0da2 0x181c29e89e313da 0x18b42af851b0a0e 0x24041d9849a9333)) (q (w 0x17e44848999094a 0x240c34685250bee 0x242c48689111426 0x1ab435586a902a6) (w 0x21d20a9c61d0d22 0x23aa2fcc8c906ce 0x231a346c6730cea 0x25124ccc35706b2))) (q (q (w 0x141c49f49ad8c5a 0x284e4d6894c93db 0x287e4a6862f119d 0x235a4eac9d50859) (w 0x25f2510c62d0c5e 0x288651088df0c6a 0x5f42ac81a90569 0x141c285887c9447)) (q (w 0x289e0db8200944b 0x22aa514c86f10e6 0x1562515c35b06ae 0x1f6c3854a2d830a) (w 0x28be05381248e17 0x17fa518c2c50549 0x28ce233849f0916 0x18a251ac31f06f1))))))) (q (q (q (q (q (q (w 0xc843434a37851e 0x15ac2e84a398c22 0xf2c2504a3b8442 0x281c3c54a3d878a) (w 0x2906141826a947f 0x216c42b83ef10c5 0x291624089cc9487 0x23ea523c1830aa9)) (q (w 0x592524c9130676 0xd1c4714a4b85d2 0x47a524ca49069e 0x21bc4598a4d8136) (w 0x294636887de949f 0x1d82529c77f0ef9 0x1dfc3b147618f6e 0x1c5a52ac7030ec7))) (q (q (w 0xd7c43946c98d92 0x29663f7876894af 0x19a447d4a5b8eea 0x1b343954a5d91d6) (w 0x29863f1872694bf 0x1f7a52fca5f0edd 0x1b1c3a44a6394b2 0x109a532c6e7071e)) (q (w 0x1fcc3534a678762 0x292e1768a4a94d3 0x1c024ecc4b513b1 0x1fbc3894a6b8d96) (w 0x29be129830494db 0x29c62ea86cf0f75 0x29ce49d862f1199 0x29d61ab836310e9)))) (q (q (q (w 0x1c0453bc7b70fe9 0x29e610187018d4e 0x253253dc6cf0e09 0x29f648088cf058a) (w 0x1f8253fc4f30739 0x1b3436c4a818fc6 0x1b6611881648d9b 0x1a22541c975118a)) (q (w 0x1afc3864a858cca 0x231235fc6e304c2 0x592386ca83046e 0x1cfc1c74a839286) (w 0x2a264ba8164950f 0x2a2e438862f1115 0x1b1e0ab86c70dcd 0x1802373c35910e1))) (q (q (w 0x2a3e29b8a8d8a7a 0x166a548c3651159 0x18bc4884a93838a 0x298438a4a959192) (w 0x2a5e30b86008e2b 0x1d6a54cc5250b31 0x2a763ba8a9b8fde 0x1c5a3b5c7e30ed5)) (q (w 0x3f404647179376 0x255a4ddc2910922 0x1a3634688f30cee 0x2a7e43783631155) (w 0x2a7c1b4836110e5 0x2a863e9875e953f 0x1562551c0f10119 0x60c10b4aa58306))))) (q (q (q (q (w 0x23c418e8860954f 0x21d41ad886e9553 0xd741b488ac9557 0x157c2a64aab9556) (w 0x2abe285887a955b 0x2212558c50b1105 0x142c559c8890a3a 0x2ade143808c956b)) (q (w 0x40a55cc50b1101 0x14f42ff4abb89ea 0x98c1894abd8a6e 0x115a560c337157f) (w 0x10ac21683cb07fe 0x2b1636587b49587 0x2b1e0ee81eb0b35 0x2b2629d84090b85))) (q (q (w 0x115e1c9839708ad 0x193a565c7ef0f35 0xed42154acd9392 0xc940db8306959f) (w 0x5640af82f495a3 0x1f063e987c095a7 0xbca56ac7ef0f79 0x6256bc15902be)) (q (w 0x5bc4aa4ad98766 0x5244814adb91a2 0x2b543d74add9022 0x1ef652887bc95bf) (w 0xf52528c3b30859 0x1f3432743d58352 0x2b8e09d885895c3 0x2b96141828b0629)))) (q (q (q (w 0x2a0a573ca810f9d 0x1f6c35b4ae98342 0x55c00186dd15d7 0x394024881095db) (w 0x2bc6258864c95df 0x1efa579c6091115 0x2b543e647bf8fc6 0x12340464af58bde)) (q (w 0x2bce579888c95ef 0x1ade35c86b70005 0x162a35cc0e10241 0x163257cc6d10f36) (w 0x1c4c153479b8f36 0x1c4e3e682530da2 0x1e6a57dca810f61 0x76c0e5479b8da2))) (q (q (w 0x1c9c3f186fc95fb 0x2bfe24185048e4f 0x2c0616182c51089 0x2c0e47c81b71185) (w 0x2c1647f814110ad 0x2332583c5091271 0x39426b4b098a12 0x141c284892c9617)) (q (w 0x2c3e09d8848961b 0xe7224ec39f0939 0x9741844b11888e 0x1cb2589c6a50d3a) (w 0x29409146cf8d9e 0x2bc61648af08e5b 0x14a258ac16f0a9d 0xc7c47f45298a6e)))))) (q (q (q (q (q (w 0x2c6639287de962f 0x1c6258dc0570245 0xfbc21646cb8d96 0x27b41f7892a963b) (w 0x89c2ea4b1f8a12 0x281c3ad4b218882 0x14242858878940f 0x2c9651283ef1647)) (q (w 0x2b660cc81a315b1 0x1752593c4410ba9 0x142c4124acd959a 0x2cae16288749653) (w 0x21c2596c03f0401 0x9742fa4b2f8a16 0x13be2778a7e9663 0x14244954a7f89aa))) (q (q (w 0x2cd60a088749667 0x212459bc13f0ffd 0x2cee11f88869673 0x55c3b287db0db9) (w 0x2cfe285886e967b 0x22125a0c1450ffd 0x1edc3d04b438a16 0x1b2e3658790968b)) (q (w 0x1b23cec7e30f39 0x1b3c1814b478492 0x285650a82009693 0x2c225a5c2271642) (w 0x15c5864b4d80ae 0x2d3e0b782a4961b 0x1d925a8c0c9023d 0x2d4e39f87658fb6)))) (q (q (q (w 0xf8c39f87db0ea9 0x8642e943e3871e 0x22fc111881a8eab 0x1a2a5aac1f1044a) (w 0x6bc18c4b578b42 0x2d6e23584da96b3 0x1e3a5aec5a10ba5 0x29c08f4b5f8fa6)) (q (w 0x2d8e1d8842c96c3 0x2d9600980170945 0x127c5b3c4890739 0x109a5b4c407147a) (w 0x15c47f4b6b874e 0x2dbe00b84a096db 0x12825b8c3c7093d 0x128c4804a45948a))) (q (q (w 0xb2415d88c896e7 0xecc2514b75857e 0x2de6269849e96ef 0x48a5bdc15905ed) (w 0x1424285887516da 0x2dfe241839c96fb 0x21d25c0c0110245 0x2df65be850b014a)) (q (w 0x163238ac715054d 0x2df44804b83968a 0x2e1602d842c96fb 0x1c52382ca710e09) (w 0x1a943508b1304ba 0x29c63d985d48e2b 0x1b4636887df0d15 0xe3c0018aeb0e7d))))) (q (q (q (q (w 0x95412d8aec95d7 0x1a5c1498628970f 0x2e2e28d86009713 0x2c4a5c6c2690579) (w 0x9a418c4b138e4e 0x29965328156971f 0x24d2293c5370a4d 0x14244584b918a12)) (q (w 0x14041cb85029727 0x140e0a488028a03 0x127a5cac77f0f71 0xfb426c4b9788d6) (w 0x27644d54b9989e6 0x2e6e24785fe9357 0x128a5cec3ef084d 0x1afc0ab4b7196e2))) (q (q (w 0x101c20780708d7f 0x136c20084d6973f 0x2bc63178af09743 0x19325d1c2690c09) (w 0x1824361c6a70d86 0x1dac3f84ba58c56 0x2ea635384c9174f 0x2baa5d5c50709c2)) (q (w 0x1562575c3d907be 0x13525d6c3cd078a 0x17ec3134baf87e6 0x1b443b44bb18512) (w 0x2a7428c46d18992 0x162254ec437083a 0x19325d9c6670b42 0x1edc3b64bb586e6)))) (q (q (q (w 0x163c26487a18f42 0xc4a5dcc3dd176f 0x1ca5ddc2890526 0x128a5dec077000a) (w 0x13842664bbf8762 0x16d42cb4bc18cd2 0x2f1602881229787 0x270a5cacb950ef9)) (q (w 0x8ac2e84bc787d2 0x1dcc37281570ac6 0x9fc194838f0e8e 0x1f7c342868b08fa) (w 0x9a43004bc98f5e 0x158421f85ce9797 0x2f3e06f8120979b 0x19a4460846b1169))) (q (q (w 0x16cc2bf4bd18cca 0x2f4e310861902ca 0x2f5614782830c05 0x200a5ebc1371159) (w 0x10dc2e74bd9826a 0x15ce2b9855497b7 0x1a9a5eec12d1099 0xb8c15d4bdf8fe2)) (q (w 0x1f8c3f84be182f6 0x2f963538be38fc2 0x1d241c74be78d0a 0x2fa600e80bc8e93) (w 0x22a25f5c7df0d0d 0x5fc2b94bed86ce 0x15522b9c1650b86 0x2fc62a98bef802e)))))))) (q (q (q (q (q (q (q (w 0x18742b9815917a6 0xe5c29285ff0c42 0x2f4e098886e8ae7 0x29c0914bf39052) (w 0x1a9c53b879097eb 0x1e4645f855f135e 0x157c4d789eb0c9d 0x22b253bc8bb117e)) (q (w 0x29dc5fbc1470d66 0x22b25fcc4a3073e 0x145c2e74bfb828e 0x279c28c4bfd8f5e) (w 0x28fc2a449e78fda 0x2ffe2af84370b9e 0x2f8e3538be30d15 0xc24600c6cf0ff1))) (q (q (w 0x2c643454c038d4e 0x278c4e485ce980b 0x272645d88bf0abe 0x1fe438dc73d0e35) (w 0xb2439ec6a7054e 0x12cc054849e980f 0x18b431a88c31152 0x4c4091886e9813)) (q (w 0x127c00884b51052 0x127a605c0a90946 0x2fe2606c49b002a 0xb24098886f014a) (w 0x22ec6048c0b1152 0x12cc46184b51052 0x303424585ff0a36 0x198a5fccc0d094a)))) (q (q (q (w 0x109a604c82905ce 0x22ca605c4290022 0xecc4fe4bf997f2 0x303445949fd96ee) (w 0x30461928304981f 0x272645f84371391 0x173c5cacb950a31 0x305618988aa9827)) (q (w 0xaaa60bc09b10dd 0x15cc5fc4c198e36 0x1ac445645739172 0x14642528c0c97f3) (w 0x22cc4fe88b1086e 0x1a143f087e30eee 0x306e46285ff0c0e 0x22b260ec9dd17f1))) (q (q (w 0x14643588bcd1792 0x1fb43f787750f5e 0x223c4578c1d0d4e 0x22a431a88bf116e) (w 0x129424d4bc99176 0x157c5ff8c13073e 0x10dc5e488c317ff 0x18d445f89fd1162)) (q (w 0x307e45988bb1152 0x2fca5eccbd910dd 0x128c25d8c21814e 0x5415d4c238936) (w 0x308c613c017184b 0x18b45ff4c2385ca 0x141c45d8c231186 0x302c45988b1086e))))) (q (q (q (q (w 0x22e460f826502ca 0x13842838669117e 0x2eec3144bff8a36 0x1a9c1af8c1d1156) (w 0x307645c88a90c6a 0x1da60fc0a9056d 0x1ac415a899b033a 0x230c30d816505ca)) (q (w 0x173c2e9855f0432 0x307460588b1086e 0x1f843f187f10f62 0x2ffc30186070d0a) (w 0xfdc2cf8c1b0b22 0x10442dc84090806 0x19a42d888bb117e 0x16d446284e10a0e))) (q (q (w 0x2ffe45c8573073a 0xad460dc013056d 0x2ffc26a88b4983b 0x15cc1ce840d0806) (w 0x15dc5f84bff9172 0x181414481650c52 0x16e45ff85250bfe 0x22e42b9839d0b6a)) (q (w 0x22c421b8bc88ae7 0x2f2645f859f1816 0xd5c18f8c050605 0x22ac35881af115a) (w 0x94c2fe82690b3a 0x21ba5ffc5730b3e 0x4dc4374bd797ae 0x195c15b846d014e)))) (q (q (q (w 0x301635888ad098a 0x305618d831f1829 0x12940a3855d1811 0x1ddc3d885190b9e) (w 0x305434587e10fc6 0x22b460286010b22 0x22c421b8bff0d62 0x19a42708bc91816)) (q (w 0xfdc2da8409118a 0x141c2b9859f072e 0x119c4594bc9917e 0x22e45e48bff873a) (w 0x10246054bc98ae6 0xd9c0648a4e980b 0x1fd43b686a70996 0x1ed425887b71052))) (q (q (w 0x22c421b85cf1826 0x15cc22c859f180a 0x230c2af862d0a0e 0x231427086691176) (w 0x5c15d47b58b6a 0x28452587b78942 0x1ad425284b11052 0x22c421b88b31826)) (q (w 0x13843da88a91816 0x16d420485b9118a 0x157c283859f1172 0x22ec45f8bc91186) (w 0x1ed62b988b917fe 0x1ed4527c5b117fd 0x2ffa3dac5731172 0x15cc45c87b50806)))))) (q (q (q (q (q (w 0x22d423588b28f6b 0x1a9a3dac5730f6a 0x1240914a099412 0x1e0c3ed873e9793) (w 0x44c265473f871e 0x1fbc3f887690d4e 0x44e3f087df0fc6 0x1da6555833d153d)) (q (w 0xad23f0c55f135d 0xedc2a947e385ba 0x200c04d8bc88fe3 0x51c0a4886f1052) (w 0x30264568bff826e 0x231260ac8b30d62 0x1d0c1c74c238d52 0x30a657d86848e87))) (q (q (w 0x18fc31d8c2b8b9e 0x30b62bf87f08c77 0x156a3f8c5250fe1 0x30b43f8819f076e) (w 0x1ed429288b91166 0x1dd428c47b5982a 0x30b62ae8bf08fe3 0x156a617c3b50ab5)) (q (w 0x1ed24ffc55313fe 0x15ce2b988b9149e 0x2a415d82e117f5 0x293e5c084a28f6b) (w 0x22a41b3886f014a 0x1dfc3fb86a70f6a 0x138433485190efa 0x1ed65b284370a0e)))) (q (q (q (w 0x19dc181831f17f1 0x2fe61f589fc8fef 0xae6301865b0571 0x26840d783d70b35) (w 0x1fbc395875b0fee 0x14643be87750efe 0x308c21b850709c2 0x2e3445582b904a6)) (q (w 0x2d9405484a3073e 0x15cc35186351152 0x303425288b11176 0x22fc3da88b08573) (w 0x303425d8829094a 0xe745fc82b91846 0x20a215cc8bf1172 0x303425d872b8276))) (q (q (w 0xfb426a84f5109a 0x22e41ce82b9116a 0x196e32d82b68573 0x22b23adc0d90611) (w 0x7403745038a06 0x1fde1f58c0a8f6b 0x13322bdc19f0af5 0xae44594bfb81b2)) (q (w 0x128c05084c28573 0x2fe41ce4c238936 0x1d1c1c74bf99172 0x26bc3b983a10e8f) (w 0x17fc0ab851b0dca 0x181c30786110322 0x1ee44f1864f0baa 0x1df43bf87d70f26))))) (q (q (q (q (w 0x18b460985190b56 0x13523bec4370abe 0x137427088b507da 0x2e4c60684a50efa) (w 0x223c4578bf91162 0xe741fb88bb116e 0xae446188bf1172 0x30c628d85fe8f73)) (q (w 0x278c4d78c338c0e 0x1fbc3e987cd0f1e 0x1fb62af87ed0fe6 0x17fc30282890c51) (w 0x30d65b282ba8fe7 0x22b23dcc7b91165 0x131c4d04c378d5a 0x1f4c3ba875f0a32))) (q (q (w 0x141c3c5878f0fde 0x75c53844c7886e 0x1e9c3e885ad0fa6 0x181c3ed86491392) (w 0x146c29185ff0f06 0x179c45b888f115e 0x22ec2af862d0b02 0x30da2d6c8bf086e)) (q (w 0x29dc26386a706e2 0x157c31687ed135e 0xdc645f85071176 0x26c4378137186d) (w 0x16b41b8839f0946 0x22c460684a50986 0x22e41ce83f717f2 0x1ee446282b91186)))) (q (q (q (w 0xdc61f68a7e8573 0xdc445a82b91165 0x22e41ce87b9118a 0xdc60eb87a88573) (w 0x1a9a263c67f0a31 0x2945e445ad93ce 0x1e9e3598c088f17 0xe3a15cc8b30572)) (q (w 0x12cc60647b996a6 0x1dbe3bf876e8fa3 0x1f4615c87d11165 0x22fa3f6cc010d4d) (w 0x18b43c847ef93f2 0x18b43f747919176 0x16a460947ef9176 0x279e1af88aa9393))) (q (q (w 0xc124fcc3f10b2d 0x1f8445f47ed8fda 0x10dc4e44a719176 0x2dda3bec55f0efa) (w 0x29dc16488a9014e 0x128a4e4c8bb0c5a 0x2f4c4e4839f014a 0x22bc45f877d1162)) (q (w 0x22ec46188b7111e 0x27644148bf709c2 0x17fc28d8c0d094a 0x1f4415c83971172) (w 0x2fb4437477d9166 0x29de2458c0c9393 0x1df645982b90efa 0x303c4ec81471051))))))) (q (q (q (q (q (q (w 0x231435688ad16a7 0xe5c45c88b30efa 0x2a843c7477d8572 0x29c4550c9a10f1f) (w 0x2945e94a71917e 0xf5c538839f0946 0x12244ec84d51052 0xe5c45c88b1181a)) (q (w 0x22d445987d11186 0x17fc28d82b90efa 0x2f4e1f789fc8fa3 0x22cc3be88b50fa2) (w 0xe5c45c8b528efb 0x122460647d1915a 0x1df435987d096a7 0x22cc53b82b91166))) (q (q (w 0x2f4c45a42b98572 0xae45c988b30a0e 0x1a9c5d384ca8573 0x1f4619d83148efb) (w 0xc2e18581dd038d 0x2e4e2ff848b181d 0x2e4a5d3c3b10935 0x22ca5c9c2b90a4a)) (q (w 0x2fb645c89ff076e 0x17fc5f6865317e1 0x1aac35787f28ca7 0x149445c8b930ca6) (w 0x59c2a542b98572 0x2e4e1cf841e8ca7 0x189a311c53d0c45 0x14f431246278a7a)))) (q (q (q (w 0x28de29e8a368c4b 0x1702314c53d0c51 0x14e42bc45c18a76 0x15fe29c857e8af3) (w 0x16f22e1c53b0b85 0x14ec2df45bd8a76 0x15f629c857c8b7f 0x2ec2586cb0d1449)) (q (w 0x123c5c44bb18a7a 0x6ee0a681ba9713 0x18522b6c5310ad9 0x19ac51c46158a6a) (w 0xe961c183a49473 0xf921f3c38507cd 0x5340de43e5870a 0x15be298856e837b))) (q (q (w 0x982309c5350c25 0x53c12f4261829e 0x5c60a5817084bf 0x118a230c38708c1) (w 0x5340dc4463870e 0x5ce0a581728373 0x14821d1c3830745 0x54428f452182a2)) (q (w 0x148e0a885228a3f 0x2f825a6cb4d165d 0x141c5e04be1813a 0x28d61ab8a349783) (w 0x2dd2518c3591461 0x19ac5684b7585a2 0x2eae3348baa95a3 0x2baa514ca9f1451))))) (q (q (q (q (w 0x19a43684aeb870a 0x1b0636080028da3 0xa362c6c50005 0x1b5401840038d76) (w 0x1aee36e81568063 0x55a36ac6df02ad 0x1b8c0ab46dd8dc2 0x55e37281568dbf)) (q (w 0xa020cbc6f1032d 0x1cd41b542818e22 0x1b863a0838e86d7 0x1a9a1c7c745071d) (w 0x1fd435346e38ff2 0x65e3e981968d4f 0xc2140c7d30501 0x1f6c3c140318efe))) (q (q (w 0x1bc63ed874a8dcb 0x1bca374c7db0dd1 0x1f743c246f38fb6 0xe3ee80028e23) (w 0x1b8236ac7dd0da9 0x1f2c3a746e18fba 0x1b763e586dc8e6b 0x1b7a3a0c7cb0e85)) (q (w 0x1eb41c746df8f5a 0x1d0e3b98750871f 0x1b023a2c7730eb1 0x1dcc3a346c18ee6) (w 0x1b5e39b86d68e8f 0x1be2377c7370ddd 0x1cdc38446f98e6e 0x1c3e39b870e8e13)))) (q (q (q (w 0x1b12391c7370e45 0xe2429046c58e6e 0x147e1c4851e8a43 0x1482291c3890a45) (w 0x14bc28f45218a5e 0x148e29785228a3f 0x2ec2295c5370a55 0x14f45c44737890a)) (q (w 0x1d3e3178a308e97 0x2a723a8c36115a1 0x3c09147598a12 0x9aa3bfc2bd0ee7) (w 0xedc2364783830e 0x1eb63b5875c8f0b 0x22a23e5c0cf1821 0xaf23e9c35f014e))) (q (q (w 0xefc53247db801e 0x15942b38a64877f 0xc540ee81c88fbb 0x28242e947f58632) (w 0x28c617f858c8ff3 0x2e6a54ec71b054d 0x12143024ad18906 0x3240904b898c02)) (q (w 0x1a9a5d8c03f1737 0x22fc5d98bed968a 0x37c18a4bf7917a 0x30063b58bde97f3) (w 0x2eca607c4591861 0xcec1894c118a36 0x30465a28c109863 0xf5c1ee8a671161)))))) (q (q (q (q (q (w 0x30ee052811e9873 0x2e2a61ec4590c05 0x16845f14b8b84a6 0x1fe25f1c8bd117e) (w 0xedc25147f98b42 0x310622f8aea987f 0x1e32621c39f0835 0x167c3424c459502)) (q (w 0x31263ef8688988f 0x1f163e2876f0995 0x1b462d083dd0da1 0x2a7a625c76f0f25) (w 0x47a3e9c8ab0fa6 0x167c2cb4c4d8146 0x31460f085c2989f 0x31562cb8c538b3a))) (q (q (w 0x15a42b581d514c9 0x173c2e986871472 0x136262bc7af0fbe 0x134c6054c5987de) (w 0x317602b872c98b7 0x48a62fc0a30245 0x16a45324c61811e 0x28242e74c638b56)) (q (w 0x319e2d085ce98cb 0x127a62ac3ef18a9 0x442514c6988b2 0xe941c5846298d7) (w 0x20436287530ece 0x268426484cd004e 0x1d9e45c81648717 0x1322231c7b908c5)))) (q (q (q (w 0x31b622c87b987ba 0x26825d4c3dd1751 0x59c2aa4c6f874a 0x1462639c55d18e3) (w 0x10dc2d64c7594a6 0x19240ca856c98ef 0x26c24f456d8d86 0x13e427d839c98f3)) (q (w 0x31e4088886e98f7 0x1d8c22c84cd083a 0x2f7c50c8ba90ed6 0xf5c2644c7d87ba) (w 0xae429284590b2e 0x2e065c084a098ff 0xb43a980810d89 0x31bc26484cd1903))) (q (q (w 0x22f42b483dd0b1a 0x22bc2cf85731826 0x2f9a637c437111e 0x15cc460862b0c12) (w 0x64432545738b3e 0x147a641c56b0baa 0x9ec2f7864b0abe 0x1e1c641815704ee)) (q (w 0x2a142d585a90e8e 0x2b1425684a70d0a 0x31dc3e089c71502 0x18245348bdf0d4e) (w 0xa9a642c4370c56 0x55c03c807f0582 0x16ac0c6817115d6 0x148c2e785d50a96))))) (q (q (q (q (w 0x22ec37587870abe 0x31fc26586e10e8e 0x2b1425684a707b2 0x2eac38d8b5f0ed6) (w 0x29a45ef86a718ee 0x11642b984370dc6 0x22fc64288c10572 0x22bc44784e10cd2)) (q (w 0x1a1203cc8bd116e 0x1824642807f8b42 0x18ac5ef8a8109c2 0x22b45ff88b28ae7) (w 0x32264628c878d5a 0x22bc44788c30ae6 0x116424d4573916e 0x322e4d084c9073e))) (q (q (w 0x154a646c4710935 0x2a12647c3ad0ae2 0x22b44628609176a 0x2ed631586b30d56) (w 0x132a648c51b0bdd 0x32560648c9388b2 0x22ca64bc51f0bdd 0x15cc45f8c998f4e)) (q (w 0x326e35588c48ae7 0x149464ec3ad0aa5 0x173c2ae855f1176 0x1a9c63e8ac5117a) (w 0xb043254c9f886e 0x6340b881570c22 0x22ec2af854b0baa 0x271c5af888f116e)))) (q (q (q (w 0x22fc3538ac514d2 0x328e1c889f89943 0x146c29286eb1941 0x16a44fc86e10e8e) (w 0xe4464f859f0b56 0x22dc63e88bd00f2 0x10dc2628415115e 0x119c3c24079917e)) (q (w 0x22a405084a1093e 0x1e4316862f1176 0x2ffc45686ad118a 0x129c25684a5098a) (w 0x20a42b988c11166 0x128203cc8c30962 0xe9420d4bff8136 0x22cc3d3807898fb))) (q (q (w 0x13346408c7c80f3 0x22f41ee858d0992 0xee41d6855d139e 0x22bc2cf8c6f1826) (w 0x31be45d8437111e 0x13142928ca318fd 0xf741c5875898ff 0x2b2c6378c7f117a)) (q (w 0x1dd445d8a9b14b2 0x31dc28c862d1166 0x105444788af086e 0x1e42b988c11186) (w 0xe2e3d388be80f3 0x14943f9407980f2 0x1e603c88b28ae7 0x165a637c60f0d09))))))))) (q (q (q (q (q (q (q (q (w 0x1ab46044c7f8a4a 0x193c13e86149813 0x327e60488c49903 0x17fa03cc07909c2) (w 0x1922650c61d08ce 0x1e44594c819902 0x328e05084a080f3 0x15b2652c61f0c01)) (q (w 0x1b843cb8a69138e 0x1e5e02481208adb 0x329e2e981d50d0d 0x17bc13a81570b56) (w 0x15a43a387870a3e 0x18245d28c830c92 0x2a0453489c70f82 0x32a63538ac517be))) (q (q (w 0xcc2655c67f0c91 0x315c1bb827b03aa 0x315e3048ba50d0e 0x17bc2f6808308c1) (w 0x16c41f68596995b 0x106c01583e6995f 0x150428e83e7883e 0x1d5c3b28515195a)) (q (w 0x19242b28741150e 0x1f0445788b70c12 0x28643b18a69138e 0x1ba2a0c4e909d6) (w 0x275c4144765880a 0x145420d8131073e 0x135c1eb80e110de 0x213426e846b09aa)))) (q (q (q (w 0x15042b649d789da 0x22bc45b8435086e 0x150630484e909d6 0x16843978c570ba5) (w 0x278c2b48ca90e82 0x19242a08c99117e 0x13a44eb88c10c12 0x22bc45b84ed09d6)) (q (w 0x1e445a88c3111e 0x29a44e389db1166 0x28643b18bdf1502 0x150664486a7158a) (w 0x15b6052809f17e5 0x275e1cf87418946 0x2fce23580a9187d 0x18ac45d88a91182))) (q (q (w 0x230c2a0862d0c5e 0x150603c88b51166 0x150262bc39f0941 0x11ac60645418a26) (w 0x1e6636387989913 0x126a60bc12d182d 0x31dc1c54ca9875a 0xae21c5c8b30a82)) (q (w 0x32b645c85730726 0x16842e786390d09 0x2b145408cad117a 0x10dc28c877b0eee) (w 0x150433c87a7117e 0x2304235862d1176 0x22cc461838b0c56 0x126a658c079116a))))) (q (q (q (q (w 0xae41d689cf079e 0xf5c6218c229967 0x2ebc26a8391072e 0x27646104c23882a) (w 0x13cc1d6849b0946 0x2a6c6598c2309de 0x22fc21b85190eea 0x11ac65888c50d56)) (q (w 0x18ac45d88a91182 0x22cc1c5862d0c5e 0x1e445a88c31172 0x2f74437438b8a82) (w 0x16046428c9e89e7 0x22cc44788af116e 0x326445f85411186 0x182403f4bdd9182))) (q (q (w 0x2f7445e8c9f00ff 0x2a0446188b31182 0x326445f854117be 0x11ac2b6849e8a83) (w 0x22d445984a50a82 0x2e5a2a0c38b00f2 0x18ac45488c10142 0x12c441485410c5e)) (q (w 0x22d41c584a51166 0x180203cc8c300f2 0xf242aa438b8c0e 0x1a3c2ff45418ab6) (w 0x1a5c18a4bdd8a4a 0x28dc60e46978c06 0x308e07183149843 0x13ca621c2930c51)))) (q (q (q (w 0x27e2279c0e301ca 0x32162928c7f0802 0x22cc4608665193d 0xedc2504cb180f2) (w 0xc5c142826c996b 0xf1c3a04cb78632 0x32e633a88bd0572 0x135c65c84f31155)) (q (w 0x1e4658846b1912 0x19ac64d44f39166 0x265c1c68c809937 0x9f436387ab0f92) (w 0x278c32781d70322 0x1de456289c70baa 0x157c28c8c130ef6 0x127c60b8828871b))) (q (q (w 0x10dc1c684a50962 0x22ec4268c9b117e 0x22f42358bdd09ee 0x19ac33a88c1118a) (w 0x1a6c44788b70ce2 0xebc3a0438d89ba 0x231433388bd0572 0x29c23a0c6ab08d6)) (q (w 0x38c5ad83d713ae 0xe4c3f985050a36 0x22f415c8cb30722 0x230c45c88c50cce) (w 0x12e439549d788d6 0x13dc42683af0936 0x11ac3a089d709de 0x13cc1c688ab1962)))))) (q (q (q (q (q (w 0x22cc03c88c31172 0x22cc3348c9e871b 0x1e603c838d116a 0xe3630f82670c01) (w 0x135c30180c914dd 0x8ac1678a3489df 0x1d0651884cc89e7 0xde24ebc2bf0d85)) (q (w 0x183c63182cf0456 0x29c634586890c22 0x16742cb81c30b85 0xce40e1831696b7) (w 0x305e2d485ce97bb 0x19c44ed44338866 0x326e13482b49903 0x1d221c5c51b0715))) (q (q (w 0x13c41ce4cb189d6 0x10346284cb389ea 0x32d2628c5970b3a 0x2942504cb9814a) (w 0x47a65ec3af1977 0x32fe459886f0ada 0x47a660ca070ba5 0x19fc2c44cc381c2)) (q (w 0x1e5e0708796998b 0x11641eb8cc50bd9 0x213407084d709b2 0x38465f4cc589da) (w 0x5c2a94cc7909a 0xaec141826e9993 0x28c0c38ccb857a 0x128401f8b92999b)))) (q (q (q (w 0x165a667c1251727 0x12cc1ce4cd18b62 0x15b425044b7896e 0x16742dc81c699a7) (w 0x15d464e4cd58b2e 0x335e0548cb4993b 0x12f625f84bd0739 0xff6244840707f9)) (q (w 0x2f0a25fc46f09a9 0x9b41894bc387da 0x1aec37981b899b3 0x29a43e085ec99b7) (w 0x337e2ae855299bb 0x1e2627c3d7189d 0x8c0624079982a 0x310622d8c4099c3))) (q (q (w 0xc4a32dc65b0c01 0x16846094ce38386 0x29646454ce5886e 0x1cfc2904c8b9536) (w 0x33a6203839c99cf 0xf9a675c2690629 0x10dc63343e7886e 0x1cfe39f852298cf)) (q (w 0x17fa676c03500d9 0x9a460e4cef88da 0x32762928c9c99e3 0x33ce29186e50d75) (w 0x12fa67ac0510241 0x33de62a8c51072e 0x4c409d8cc710dd 0x33e61d88552998f))))) (q (q (q (q (w 0x200c028856d0245 0x33ee098814510de 0x38467a4cfd9052 0x514437884d1006) (w 0xf8a67fc1310276 0x33e445943e3805e 0x340e24089f69a03 0x274a682c1e1038d)) (q (w 0x4c2ad49d38766 0x334a683c3b10942 0x34264598549073e 0x136267bc3ef19ed) (w 0x4fc4014d0b9966 0x276467e4d0d909a 0x22c445c8a6707d6 0x12246814d0f80f2))) (q (q (w 0x22c468789d29a07 0x18ac2d64d0f80f2 0x128404f88288b5b 0x16b4688c4a50962) (w 0xec4687842f0b5b 0x305446180791162 0x344e46088b50cde 0xe7c631818f0a99)) (q (w 0x12b42538d1104f6 0x1fbc542864b0d0a 0x223c45788b70c12 0x1f3445f88bb0abe) (w 0x29a45af89db0fbe 0x22d43378c9f0c56 0x30544618d131182 0x33461f58cd09a23)))) (q (q (q (w 0x23023d3c7a71a21 0xec460a88c30b5a 0x1e9c1f78a67085e 0x231433280791162) (w 0x302a2d6c8c11812 0x30245644d1187de 0x16740f08d110bba 0xfbc2d685290b2e)) (q (w 0x16b603c88b10f4e 0xfbc4fb8c5b09b1 0x1f343ef8bb48bbb 0x16b62d688b28f4f) (w 0x13524fbc6091509 0x1af42ad4bb58846 0xf344ff46bd8762 0x1af4689c5e118b7))) (q (q (w 0x22cc45c83b119f2 0x14ac60a80791162 0x1d341d146bd8b5a 0x10f43058d158dc2) (w 0x22fc3c887ef087e 0x182e03c88af116e 0x15b43c8c4590945 0x15b621383d70992)) (q (w 0x342645f855f1a11 0x109c1f489d919a5 0x331e66388291172 0x1dd428c87a70c15) (w 0x22ea305c62b13b6 0x18ac5348b5f1a12 0x27c24f47a7894a 0x231430485ed08b2))))))) (q (q (q (q (q (q (w 0x12c441487a70d56 0x29a43e0860b094a 0x22ec28e88b30c56 0x16b445e866d0d7a) (w 0x16b64608c151186 0x1b1a305c39309fd 0x152a114c2290456 0x10a20b6c56702da)) (q (w 0x11645d5804d07ae 0x8ae2b683a70572 0x184a15cc3a70571 0x230a2b3c7470f8e) (w 0x10045b34613982a 0x304c2178c388d7b 0x1a1434586390e82 0x296456589db1502))) (q (q (w 0x1d062d087750eee 0x12e43b68c1113fd 0x20a44e98c390ada 0x1d0428c8cfb085e) (w 0x1e445888b90762 0x343a3a0c637117e 0x22e429289cf18b6 0x1e9e03c88b10762)) (q (w 0x33ec41482df183d 0x1f1e31788a904d2 0x1dbc28c842f0ad9 0x1f1c4ed8a190eea) (w 0x22f43a088ab0d6a 0x231431b86690f4e 0x22c41d885ad0c26 0x28467e456d80f2)))) (q (q (q (w 0x14623a0c0791162 0x1dd466387c7885e 0x1d04454862f13b6 0x32b45df88bd0cce) (w 0xec42b688b508d6 0x231430986370b5a 0x15b645980791162 0x17440ea8191045d)) (q (w 0x22f45f185a106e6 0x200c3a4822b0e12 0x10bc220843d087e 0x1f343b785190c9e) (w 0x286430787750f5e 0x22dc33487ef13b6 0x18b403c88b1115e 0x1c2645f88bb0abe))) (q (q (w 0x1fba3a0c46b17a5 0x149c33385ff0c0e 0x22d42358741117a 0x231403c88b10e12) (w 0x22cc2b685ad0c26 0x159a2b6c8b31812 0x17fa384c27f08fa 0x1a1230cc4670c32)) (q (w 0x126a384c68b0e12 0x280c11542b98572 0x32fa115c6691172 0x3241158803026a) (w 0xae422c84670996 0x22d43348a190ede 0x1e445888b30e82 0x23142b684a50b5a))))) (q (q (q (q (w 0x11241d5842a8457 0xec465142b9809a 0x18b431788bb1152 0x1ebc32185ce8757) (w 0x168408989db0d0a 0x22fc5e887a7117a 0x10bc5d384590756 0x21bc4ca88b513a6)) (q (w 0x22c41d884a10136 0x12c441484a500f2 0x22cc64f86371166 0x20a41d5822a8227) (w 0x22c425288b30962 0x8ae2b6861300f2 0x199c2d089db17f9 0xeac462822b117a))) (q (q (w 0x129445984b11052 0x22ec2af80791162 0x22fc2d6856d0226 0xfac4e141138c26) (w 0xae4026839d0457 0x321c08942b99172 0xeae1f584268227 0x2daa2b6c4431621)) (q (w 0xfd45334447888e 0x15c0268bd88b5b 0x1d061e784c08c27 0x44a3d3c28504d5) (w 0x10045bf41139932 0x270e12986008fdf 0x2b142c58bcd07c5 0x2f7c3538bf70f3a)))) (q (q (q (w 0x22bc45b86310a3a 0x22fc2d0866500f2 0x335462a43e3917a 0x10b40068cb50a52) (w 0xfbc26c80e30766 0x1341da842c9623 0x33dc25f852908ae 0x331222bc5dd07de)) (q (w 0x14745ef879d0f7e 0x13641f788bd0cca 0x1374276884d01c2 0x22c408984e1116a) (w 0x12042384b6b80f2 0x154c1e789fe97a3 0x2f8e204839c97a7 0x230c45984bb1a0d))) (q (q (w 0x15746804bf78c56 0x2ff64ed87af0b9e 0x302645983b1198d 0x304609a86b910dd) (w 0x115e22b8d031621 0x44c2708c091169 0x2f5a588c0791162 0x18c41f18b6b0d66)) (q (w 0x13742ee8b111176 0x138445a84eb09d2 0x230403c88b10226 0x38415c8bd88bbb) (w 0xae61f7845709b2 0x14ac2d08bf717f9 0x137445f82b9117a 0x20a4276884d0a2a)))))) (q (q (q (q (q (w 0x44c27088b519fe 0x230433280791162 0x1acc2814457918a 0xf8c45d45038896) (w 0x177428182b908ae 0x13a426e80791162 0x213427088b509d6 0x230408988c509da)) (q (w 0xf8e4d588b28573 0x184c21583b31165 0xf8a22bc0791162 0x11a426a84231172) (w 0x200c2228449073a 0xae467f88291172 0x138445a80791162 0x115c08984dd118a))) (q (q (w 0x13b442686131822 0x44c46284e1116a 0x2ffa089c0791162 0x52461b42b993b2) (w 0x25c5e243e39006 0x51c09b882910de 0x22c408986ad115a 0x1e608983e300f2)) (q (w 0x2652089ca5f060d 0x1b3c18343a7874e 0x115e38d82a887c7 0x48a281cb950ba9) (w 0x157c4e545dd8132 0x117414d825e8c27 0x1c2c28f85ed0bde 0x318c36386bb0f12)))) (q (q (q (w 0xa6e05c810a84bf 0x15fa22ec5cb0a31 0x318a385c3cf034a 0xea4e5c6110c1e) (w 0x15a412f4b11880a 0xcbc19683250ad6 0x1a14326864913c6 0x1a7c3048a8500fe)) (q (w 0x2a043ba8ad50d46 0x97e3bc89c70eee 0x318c3728275192d 0x13ac2b485a1150e) (w 0x19244f1868709d2 0x1a7c30486890c9a 0x2a043ba8ad50d46 0x2a163bc89c70eee))) (q (q (w 0x1a8c2b582d30c9d 0x10fc2b485d496d7 0x2f5e06784ca978b 0x149a5ecc52513fd) (w 0x2fde0e28215030a 0x12825fec0a50249 0x25c0914bff8766 0x20ac608c0491813)) (q (w 0x4dc0a3880510e2 0x166c46c4c158292 0x10741eb859f0b42 0x307e56287610ba6) (w 0x19a446380e511a1 0x6bc1004c398cd6 0x307e3538a6b183e 0x88c46d86b31191))))) (q (q (q (q (w 0x30544644c5b844e 0x325e16888de990f 0x321a64cc27b02ad 0x3408f4c878d5a) (w 0x37c09f884e993f 0x18b460f8361118e 0x1ac446f8c5b0872 0x238461c86b311b6)) (q (w 0x201460a88c90d5a 0x2d3402b88cd0092 0x2f25a6cc9f007e 0x56c17683811546) (w 0x1c2c1e784c30afe 0x1acc5a688d70ab2 0x327c60a88c90d62 0x4425184a10902))) (q (q (w 0x233c006800f000a 0x2a8c02a88a89547 0x2d3611e82149547 0x275260fc0a5119d) (w 0x2ddc1d984a10902 0x2a8c60f81229873 0x15a42b58c629547 0x2d5e3338b56983f)) (q (w 0x1b025fdc67717f5 0x3202069c0d301ae 0x4c44384c5b8c62 0x17b2640c82b1546) (w 0x4dc4644ca38c12 0x201265fc871195b 0x146c66f4cc5826a 0x122c24085fe998f)))) (q (q (q (w 0x2a8c09a887099a7 0x33de025821499bf 0xc5a67dc13710e1 0x14946694cfd838a) (w 0x337e66f880499ff 0x11b2680c1411191 0x4c44154d038902 0x85457e82169a0f)) (q (w 0x34260bc855495fb 0xc4a687c3ff07e9 0x26d42a54d1784ce 0x346646a8164936b) (w 0x153268dc34b0692 0x27924f5c64f13d6 0x146460987790cf6 0x314a4f2c55f0d3a))) (q (q (w 0x1802629cc7f0a4a 0x1a1268ec2670c36 0x442504d1f8c86 0x303e6078bb29a43) (w 0x842691c1790421 0x3462692c213001e 0x2cfa693c2e905da 0x1c540d781b7042e)) (q (w 0x2d945bb808f001a 0x222c16484d30192 0xfa44ec8b29096e 0x2ae45578a251646) (w 0x1c565928b430a16 0x1c5443980e3161d 0x2c8c1f489d91652 0x142c55c8aaf144a)))))))) (q (q (q (q (q (q (q (w 0x1f640478a9c8e2b 0x94c3038af116ee 0x1c5444486050bfe 0x1a84352853f0a4e) (w 0x222c16484d3164a 0xfa44ec8b29096e 0x2ae45578a251646 0x1c4c30147158a16)) (q (w 0x14ac2ae848b0c9e 0x342ad855913aa 0x2efc1d8808f16ca 0x2ca416487151106) (w 0x134c25b89d91116 0x1a843528b2507d2 0x28945918aaf1572 0x2d2a389c4a50a16))) (q (q (w 0x10242cd8887035e 0xe74295855d0886 0x156c2ac87ff167e 0x1642358465147a) (w 0x27f4006800f009a 0x299c1d8842d007e 0x2c8c5578ab90d4a 0x2f8a38ac50b144a)) (q (w 0x2a765ce8597147a 0x28a4071813f1091 0x2cfc2218887044e 0x13402c839d0ffe) (w 0x302c2168a3d007e 0x11ac2948a9d1686 0xecc5bb84650e2a 0x2abc5918a250a16)))) (q (q (q (w 0x1aa44454a299572 0x2d742ea888d0abe 0x89c54e87af1686 0x221c55885290df6) (w 0x2cfc22187151452 0x1641ce84d90ffe 0x10bc51e83fd009a 0x11ac2328c0b085a)) (q (w 0x2ae41d98b770942 0x110e5128b23155e 0x1c562518b691769 0xe742328b5309a9) (w 0x28a655c8aaf144a 0x135c38980a9165d 0x28a4211849b07fa 0xe742328b230e2a))) (q (q (w 0x11245128aaf1572 0x2d5a224cb23088a 0x1c5619287511632 0xecc3a8c04d0855) (w 0x2c8c55784491453 0x2a760548aae8893 0x126c2518713165e 0xecc5574713955e)) (q (w 0x5145944ab19646 0x2ae4557849b13b2 0x2aba59fc4490ffe 0x2cfc1f48b2313fa) (w 0x2abc1d98a251646 0x9742f74b3f9646 0x17b456f85ce9697 0x1a844458af30abe))))) (q (q (q (q (w 0x2dd43264b698d3a 0x129456a86b30f9a 0x3c4e985ed1652 0x222c57989ab001a) (w 0x109c21583e90d5e 0x2abc55c869d0d42 0x2ac42b68b23144a 0x119422c8b231572)) (q (w 0x2cfc2358ab51112 0x2df22b6caaf144a 0x2dd635889d38292 0x1ffa221c00d0885) (w 0x11045b4844916ea 0x22342d084490ffe 0x2ad42b688871686 0x2abc512846b1112))) (q (q (w 0xe722b6cb3f08b2 0x2e742048ac9088e 0x165c2ce81e11562 0x2ae423584650a52) (w 0x2c945128b23155e 0x2abc2b68b2513fa 0x1d5a223c53f1646 0x28fc2a5456d8dba)) (q (w 0x1ffc35689d28eaf 0x111e22384498892 0x12dc1ce8c8f17a5 0x2ae459283e90a56) (w 0x2c8c22388830762 0x2894557846508d6 0x28fe00984a093a7 0x2cbc3ec82c908ad)))) (q (q (q (w 0x2ca40478a9d0c92 0x27645df888b15e6 0x28fc25289d3096e 0x154c2ad855d02ce) (w 0x1a8435288890a56 0x111c44183b11572 0xfa45928449155e 0x27521f4cb23144a)) (q (w 0x1c4c26b8489001a 0xfa42358995177e 0x220c1d88a251572 0xfa65578b23088e) (w 0x2c8c1d884430859 0x2abc1f484471106 0x1c1410143e98a16 0x2d740db8a148887))) (q (q (w 0x112602c842c888f 0x2cca22bc05507d1 0x142e1f484570e5a 0x115e22b812107d1) (w 0x33a2382cbd10941 0x1c4e26d84d90906 0x4c5c28b1f15f9 0x274e1f480a5002a)) (q (w 0x18142ff828904d5 0x2896687842a942b 0x2e14522ca450855 0xfa254ec3b316ee) (w 0x169c3434aaf8246 0x2ac623586048b4f 0x11ac2ff82890c09 0x2ad41358604956b)))))) (q (q (q (q (q (w 0x60c15d4ab588d6 0x3944e981229573 0xfa4285805b08ae 0x16c0528a9c88af) (w 0x142c22b8953127e 0x48a22bc3e90a0e 0x27b41f480a5161a 0x274e0a388368a17)) (q (w 0x163a4f6c05718bd 0xaf45844a9d8a36 0xc0a584c25304ba 0x2c4c1004b0d8e4e) (w 0x34142cb4b138d4a 0x51c4194b1f8b3a 0x2b1459089369647 0x15643e1855d0bb2))) (q (q (w 0x167428d85290bea 0x6bc0db8b910b36 0x115c458869d0d42 0x24da2eccb070a12) (w 0x88c1138b7d0d66 0x332c55185d91626 0x134c2358b071612 0x4440684a308b2)) (q (w 0x46c4738049001e 0x142c1f480c901ca 0x115c458892b007e 0x47c1f4411b8a12) (w 0x156a08dc00d0236 0x15c08d44578762 0x1766557811b87d2 0x20d409d86b910b1)))) (q (q (q (w 0x46c28583e9012e 0xfa42ec80a50bb2 0xfa611388068237 0x3452285c6f30d75) (w 0x1efc2f845d98706 0x1a8653d81fe8d3b 0x2582557c25d0549 0x2c1e29b853919f2)) (q (w 0xec45b18a45177d 0x120424989d4948b 0xe242978aec9613 0x2c4e1d885588a5f) (w 0x2c961e783c90941 0x1e32594c16f0a3d 0x1a04181478d8f3a 0x2cce0f585c2965f))) (q (q (w 0x81259fc00f1995 0x129462b4b43961a 0x3c008855a96d3 0x2dde592857896eb) (w 0x4925bec0150ab5 0x6bc5964b858146 0x2e4605182ba965b 0x7fa573cae70d0d)) (q (w 0xc841814bb582ce 0x2b3a5f1c35f04aa 0x14742f74c5780ae 0x1664201859c991f) (w 0x10c02387fe99d3 0x21e4020880c99f3 0x4dc47f4cf999f2 0x10ec2ea4d0590f2))))) (q (q (q (q (w 0x277454888c89a1f 0xda41b2887093bb 0x345601b80769523 0x21d4694c1351011) (w 0x34b6090887a9a57 0x48a5a7cb4f00f1 0x4c443e811f15de 0x47a577c837028a)) (q (w 0x21ac098888d01be 0x2bbc27084e3108e 0x1662577c4370a32 0x4dc6954d2f8b66) (w 0x10dc20e4d3180ee 0x166459983169a67 0x2d243714b3399d2 0x34d6335831f1693))) (q (q (w 0x34de47f804710e9 0xf5c2cf8cc11341 0x330621b859d0b32 0x1b6269cc96d02c9) (w 0x23bc0b246d9846e 0x34f607283189a77 0x25c69fc0550245 0x295e52b88709a83)) (q (w 0x10724f3c36513cd 0xd8c4634d438f5a 0x2a444e44d4586ce 0x37c0248d0c9393) (w 0x350404b811f0246 0x2a446a089e69523 0x295a548caa306ca 0x6fc6924d0d9a8a)))) (q (q (q (w 0x352644081651a8f 0x35241b38d471a4d 0xdfc54889c91a1a 0x2a4616f82e905da) (w 0x17e62fc835d0dcd 0xb8c16c8d491555 0x2a442fc8a7510e6 0x44251887a8dcf)) (q (w 0x134424184709a97 0x353434c86b49a9b 0x9a410b8d4b0e6e 0x8d41898181013a) (w 0x1b9c17381db03ce 0x2aac2fc8a7510e6 0x22040b24d4b9522 0x78c6a583169a9f))) (q (q (w 0xb643738d4f03b6 0x29d443985f905c6 0x2bd432546e79522 0x22245598af315eb) (w 0x1a8c34f825304d2 0x2b9c3254d4b9116 0x2222573c6a30d3e 0x2b9c3038af30c02)) (q (w 0x16846a583130636 0x222c2af8885111a 0x35460df81649a97 0x8cc6954d53920e) (w 0xab40b282111556 0xb8c6a989070626 0x238c55585f905b2 0x2a4453a86e706ba))))))) (q (q (q (q (q (q (w 0x355e48381649aab 0x35660c0809d0579 0x356e3008b89146d 0x35546aec1e31a49) (w 0xd744718d531aae 0x17e416c82e30dce 0x1b9e5488a751556 0x354e2f787bd13ed)) (q (w 0x277402a8c090dcd 0x357e5488d558dce 0x47a6b0c0550249 0x139c3e24d638132) (w 0x243c48188530be2 0x1a7c5c680e501be 0x1f1606486a50d46 0x20226b2c5dd0dcd))) (q (q (w 0x35a64298d67827e 0x27724cec99d11c5 0x2dca6b2ca911aca 0x94c3e2801108b2) (w 0x243c304811f057a 0x3c1738911171a 0x238c4ee86e71aca 0x1f1654888ad06c2)) (q (w 0x156a5b9c11f0dcd 0x14942aa4d658a4a 0x35b66a086e69ad7 0x1f1637380970f8a) (w 0x8426b7c28b0625 0x359a6b8c1a10336 0xc5c06f88531792 0xc4408f4d67868a)))) (q (q (q (w 0x355c37380991ace 0x1f1448982d905c6 0x1b9c04c877f1522 0x1b9c04c8d3e8f8b) (w 0x238c5488361115a 0x11b23e2ca910f8a 0x1f146aa4d3f8906 0x8405f47c59522)) (q (w 0x2a462db85988043 0x2dce373809716e5 0x83a6aac2831add 0x24da6b3c1a10336) (w 0x21aa6b7c4390882 0x85a6b9c4e109c6 0x4f44014d758302 0x28ac06f884d0092))) (q (q (w 0x1f141ad8b730dce 0x357c04c81231ada 0xc443bf47c58dce 0x1cac4264b738132) (w 0x21a425888228e57 0x257425888369adb 0x2676515899c9aef 0x130a2becb250af9)) (q (w 0x5144014a2b875e 0x5144034d799052 0x1f146bc8361105a 0x29c09180550092) (w 0x34ec1af8d189af7 0x35fe02a872c9afb 0xd7c6bd83611152 0x1b1c3c485209b03))))) (q (q (q (q (w 0x106e1ee841a9b07 0x36043e281451059 0x361e027872c9b0b 0x231c4f38d85100e) (w 0xfca4f3cd7b1b02 0x35821f9c4db1742 0x60415e4d61814a 0x277405387729af7)) (q (w 0x1c146354d819afe 0x47c07287058022 0x27740538d81171a 0x29c09189e71afe) (w 0xc5a6c0cd7f13ba 0x1ac46c04d8581ca 0x22d41b288d09b03 0x216c276895e9b13))) (q (q (w 0x18244c14d739ae6 0x2a8c1b28d789b17 0x12842408471171a 0x1246bf87c50946) (w 0x394091800f0022 0x279e4f380a5023e 0x363646783651165 0x36326c7c11f1391)) (q (w 0x363e4e48d8f014a 0x364640183651009 0x2bde0628af70179 0x36426c9c097003e) (w 0x20a404b8bc9027e 0x2a8c1b2884d0276 0x363e4e48d8f01be 0x350409180a51069)))) (q (q (q (w 0x1fea6c8cd8f00aa 0xa1c1894d95827e 0x365e0048207017a 0x5dc10a800d15ed) (w 0x4b44384af7803e 0x2cda6cccd91109e 0x2bdc6a74b37847a 0x2cdc1c08339066e)) (q (w 0xd9c42488250dce 0x363c6c885f91b32 0x2bde02a81208dcf 0xd9c4128b3781be) (w 0x36463738d8f1056 0x36664808359119d 0x363a6cdc33b0701 0xd9c68c4d9d80aa))) (q (q (w 0x2f41438d9f9a9e 0x8dc189800d000a 0xcec1c082090462 0x1b9c6c78d9d0bf2) (w 0x365a104cd911abe 0x181c6144d978026 0x221414b85a116ba 0x365c10b8a1d0622)) (q (w 0x21f422084e1010e 0x221c44687ff1a9e 0x38c10c81f105f2 0x30a41b38cc49853) (w 0x1ab435982090d3e 0xe0411b8231047a 0x36446af86e70676 0xea614c5f91b1e)))))) (q (q (q (q (w 0x30a40808105081e 0x8dc6cf8087047a 0x357c19d83810462 0x1b9c6c885f91b1e) (w 0x8263738209179e 0x214a373cb371b1d 0x167259bc84f06b2 0x181c61e4c29838a)) (q (w 0x48c0528ae2987b 0x363c02a86e70412 0x23441ac89028dcf 0x236c1b3888695c7) (w 0x357e2d08884998b 0x34fa6c8c1310411 0x8f45a044d189a2 0x36442fc82091b1e))) (q (q (w 0x61410a4d978dce 0x162a6cfcb751b3b 0x2acc2af854b0f1a 0x59c0c286011106) (w 0x1ffc025821517ee 0x71444285a1028a 0xa0c1478d55035e 0x1a8c34f83370702)) (q (w 0x1ab444686b11116 0x36860bb8cf68f1b 0x84a6d1c1bf1a9e 0x2d046d1cda30096) (w 0x363c3598cc50f1a 0x1b9c6c885f90412 0x12c10742099b2e 0x2eca373c23902ee)))) (q (q (q (w 0x4c10a478d8f3a 0x8d46a74b41801a 0x57c6a44cc58476 0x365e0f38d8f82b2) (w 0x35761348d5d0625 0x64413d83fb077d 0x1a1c34285cf03aa 0x2406243bf8ba2)) (q (w 0x114c1c884549b4b 0x5640e58d7088a7 0x369e2af85d088ab 0x36a6123824b1a9d) (w 0x1aea6d5c025017d 0x4f43ff46f18de2 0x19dc5eb4dad9092 0x20940a3887497af))) (q (q (w 0x36c60a388249b5f 0x20926d9c1451049 0xf742664db5961e 0x113e227839c9b6f) (w 0x31926dcc0e309ad 0xf3c2bf4c658b42 0x162a330c6610352 0x138443e4dbb836e)) (q (w 0x36fe35688749b7b 0x37061e783c7139d 0xada6e1c3b710f5 0x8640384dc59ab6) (w 0x371e10281ff19f2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950939722170378),(16,972888030699503764),(24,129660024460957366941220875),(60,95663820357678),(63,940872213290302518854589177948),(105,14942272563556993196059),(137,104878816136379232241926170),(141,95),(169,1139545412208287850),(171,14905419600110310195234),(182,108203325499056536303362089),(184,1324087980348211239),(185,1324114369164148775),(203,127243279689435022388150280),(220,10994520702001000833034),(221,10994736874783114616842),(222,10994736881380184383498),(260,12550848575),(276,123616834470152191827386402),(277,1058459725644046478),(303,3936251688831021646868733900778557884997058589),(304,11289920815357093109778),(320,127243722429311588778786836),(333,66498926812511039862808716),(348,8412683683694915084441),(389,103915862737067),(437,119686017608848389104320542),(440,2515288693821595292415957181939761),(453,133602609111139),(454,1139544311555645621),(455,14794739153262386675778),(465,179225630408775),(466,179227241021511),(467,8966104026902922125513),(468,14362591297),(469,1058460275534569670),(479,284383374490721734512147088713562060227569061898690594),(490,65289669010057027776749704),(497,130870721258093759498108954),(498,12175328513094859710474),(499,6775141882201651809824564260208710),(500,6862837375892594237487),(505,1053962723422486682),(510,125359158403281),(525,100949253964441708053258310),(537,13577366650333038239821),(545,279805883901564223847603159054),(547,2535581007247054731934273276076046),(548,113813011087535),(551,8892357580805304320145),(553,131955422773392),(554,1053944579802652841),(555,1040455773166624934),(558,106389641581192068337434673),(560,1522266157712302098),(561,282280555201983913344918634514),(590,972895731106103367),(603,1121521666105204940),(606,1121521666105114777),(607,8929215044004330766538),(611,106390084339086880857063504),(616,121510397894811),(631,52177148344206597112451215731802472507),(633,96718677800186443045756969),(640,138553297944732),(641,34155991750269554186125360),(645,11031603344631304355874),(655,194620672491619),(656,194621209362531),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(663,29922832695026113986052106),(672,127008761258150),(691,2434178864865468816033824912195636),(694,12212194965348715659298),(695,13282196222757367775272),(697,623996742166823858302160109778),(700,1117024664621465800),(701,8855486620552901755047),(702,9150634525731381903510),(703,1117024664621220008),(723,114852565098911132379742253),(726,70730683825120790760251596),(734,1135039063399416012),(735,1135039063399415980),(736,1080994218401956012),(737,1135039063399170220),(748,3689727159996663791687),(750,100615985504398),(764,105565331374143),(773,995415378108162204),(777,36574286196931021798768688),(778,13724936101522781667380),(780,1121529913046393045),(785,1135043461982863572),(786,1135043461982863540),(787,1117027414004367540),(788,1135043461982617780),(797,2535603294400441313178694900719696),(809,13208620922791976034402),(813,75264598406563314047271062),(816,131957033476281),(838,128657491705979),(843,76473524203656097062863002),(846,126035018231867612016033842),(848,15975159617400802197542),(851,1909593320134000702),(859,1751936541212688394),(860,120407194837134),(861,14315123789751604543522),(862,1026942225639629000),(863,2312442300355490579888528234397714),(864,1823994135250616330),(865,302093943945630200243102924856),(866,1842008533760098314),(867,15089887040847405711394),(868,3449143),(869,2941239),(870,3514655),(871,3547451),(872,2535581007247571375893920432644156),(874,14499591230488700059682),(875,3350797),(876,1026926829993599151),(877,3547423),(878,14647165183078376472610),(879,14794739135668052885538),(880,14499591248083033849922),(881,1945622117152964670),(882,3187043),(883,96218677321873),(884,3186983),(887,3350823),(888,12064621012759039246370),(889,3186987),(892,3350827),(893,3383599),(896,1364657765222170686),(898,1089990971020722319),(900,4237311749177439973278897065300328415385681986),(901,1117024664621359281),(902,9298028306845622304814),(903,3350835),(904,3219811),(905,8412701700842472407194),(906,309519165923766777377276010522),(907,2548015),(909,3547447),(913,3350841),(914,3383611),(915,2580783),(917,95667981844526),(918,14429708430),(922,3252551),(923,136355885244595),(925,3547457),(926,302093036365578558460349792278),(927,282282369181081207639739269186),(928,1117020815256895700),(929,3318087),(930,3318091),(931,14942313105852063088706),(932,15052993570294320398402),(933,136355885326525),(935,11437526296992653131814),(936,114363102445713),(938,1657421977235587152),(939,13614228608335196471334),(940,4169378540207890579470),(941,777463220266303735857462722591),(944,3481935),(945,3514703),(946,7674768884196946591880),(947,810743601982406702),(948,1139514621251797055),(949,3416411),(951,3514715),(953,11208482966),(958,302093036365713685692436430874),(959,100617260621974),(961,1040433780585029799),(962,1040451374918820039),(965,14429708433),(966,15385147569556775780426),(967,2941263),(968,118210788769875),(971,120407194837137),(972,13318999609771288756258),(973,15237560103419437989930),(974,3416427),(976,2974043),(979,103916332564659),(980,2515288693821595292415957181939756),(982,2842959),(986,936832844864536716),(987,972895729361543318),(988,856691383371008017142481829967),(990,3121523),(991,3416435),(992,3449203),(994,12416393279),(995,1585381974108504152),(997,777464128104497185438401183773),(1000,869297544366366874),(1001,7932937716893443678254),(1005,100617260548239),(1006,20106703344301110340738612848971055138),(1008,13208413754460270772294),(1009,869295345343209638),(1014,302093036365578560659641483290),(1015,1026942225236975816),(1016,1855534729697886288),(1017,76171477315282266889027794),(1018,1053945129088696474),(1019,129206576603341),(1020,2535603293493525560509543353925680),(1226,1094495120471548102),(1227,13429788191944845393964),(1228,102266795728959),(1229,864786795631353905),(1230,105565599940671),(1231,1504246261309063238),(1232,1504264403250921542),(1233,1612353544764842051),(1234,1612353544764842019),(1235,1094495670428688586),(1236,113813011112078),(1237,1026938926232289433),(1238,126458199482487),(1239,13208413749512468447302),(1240,114363102445719),(1241,3383655),(1242,11843341177259079516198),(1243,131951999451201),(1244,126454441230401),(1245,14832607381),(1246,2941231),(1247,8486186887577791701081),(1248,136350046027841),(1249,134156727894067),(1250,15532703510497325678648),(1251,3449209),(1252,100067236364351),(1253,20771641895413477735266988153133924386),(1254,1026940026280878283),(1255,1094503917638443206),(1256,118761685827727),(1257,119856968712257),(1258,8412692695292820635790),(1259,458074691237732502274229076030),(1260,1026940026482163865),(1261,1860053724232925246),(1262,105565331505215),(1263,128652524994625),(1264,2454463750953809441888038166085670),(1265,13872496542763753201752),(1266,309522188754919247798531194960),(1267,118209916428351),(1268,1697924137647587390),(1269,299617156656127344562657493030),(1270,13893034143),(1271,118208171548814),(1272,1080990364070625361),(1273,1080950781651853342),(1274,3481959),(1275,14020088512500852293692),(1276,8707921672962785788108),(1277,302093943871829718097587798078),(1278,118211594543306),(1279,74962256293719262832951494),(1280,128653061865537),(1281,1026937277300465809),(1282,1058448728514674830),(1283,3023183),(1284,1661895340628623422),(1285,91277699689437103546294314),(1286,1094477526137757846),(1287,101167352111254),(1288,101167352111257),(1289,136354878636151),(1290,1094498968359354550),(1291,1080983767806247005),(1292,1927607718643482686),(1293,8855139778499468304443),(1294,8670739917045080899614),(1295,136353804632183),(1296,136354878374007),(1297,1040440377856114857),(1298,8634058125027915120782),(1299,91277847263391892245962766),(1300,118211460325521),(1301,9150562459890805694616),(1302,127558852591791),(1303,968374535870169230),(1304,896305464665092210984210620443),(1305,1094498968695120022),(1306,11806479192865622130736),(1307,1135043461982617785),(1308,14020088512500382261301),(1309,13577348635934796931113),(1310,118211527385238),(1311,118761685827751),(1312,102266998014131),(1313,7490080713748104462364),(1314,8523422700980246069390),(1315,1044962122311065775),(1316,851266649557827642),(1317,1026926830329102489),(1318,118208171557017),(1319,118211594150038),(1320,118211393175694),(1321,3514721),(1322,2744623),(1323,837769596852756510),(1324,3383643),(1325,2892123),(1326,1135026965348048954),(1327,2842939),(1328,3416379),(1329,3121499),(1330,2028448957264014187371642338213922),(1331,1040449725382910154),(1332,1891578921624518718),(1333,3481903),(1334,3383607),(1335,94907281323600021660590106),(1336,284378989985809742634159955213967892797199856072884258),(1337,1117005969500332110),(1338,105563719983163),(1339,134704604553426),(1340,302093036365578554061766311950),(1341,3547439),(1342,1117010368218447929),(1343,9335079442422691348680),(1344,3416445),(1345,117659825176744),(1346,3936251688831021646868733753105524454049775650),(1347,14315123807345938333762),(1348,1135006073687965820),(1349,1116992773750186014),(1350,133606032556210),(1351,16309330098),(1352,1139539913509019818),(1353,1062978718233223343),(1354,1116998272918937664),(1355,1139547611231699122),(1356,1094504467595583658),(1357,3383631),(1358,13356465093558519021610),(1359,102266259619903),(1360,1616854393935183942),(1361,12215115830),(1362,1044962120432017583),(1363,1040432130981970062),(1364,8486340029205837258813),(1365,105564794503231),(1366,108203325499062034197168166),(1367,767558491911644794567556259878),(1368,1094498968963571890),(1369,8929278060856559296542),(1370,8966135553749580988598),(1371,116560246309013),(1372,1040432681274695830),(1373,8080597228530393317516),(1374,16309330130),(1375,846779546565255338),(1376,869297544702107818),(1377,8855414550312466382990),(1378,3481969),(1379,129206173802669),(1380,1135039063399211180),(1381,3383659),(1382,299617156988173241489727881264),(1383,127007553347726),(1384,133605831188693),(1385,1116994424628682904),(1386,3383667),(1387,1116998273120780461),(1388,7933032294136094572686),(1389,8486484158686758821927),(1390,119859653509210),(1391,3039601),(1392,15200662117169748443192),(1393,981890284097585215),(1394,102816753819802),(1395,309521584107519482296520900664),(1396,963872037163901100),(1397,247615514018881117783834509330),(1398,247607957051759260403119570954),(1399,58491143521554798647692929610120101967),(1400,1693419988129865753),(1401,9298275992726473170974),(1402,2474753588802602694975889844142130),(1403,11745353882),(1404,15237560103419438186538),(1405,3121521),(1406,1053944579131490446),(1407,1135028616293875868),(1408,1116976274834137143),(1409,9150422825756194070571),(1410,113262583840846),(1411,125908511481958),(1412,8412692696942356586638),(1413,990912328639144095),(1414,91580632120618311320223786),(1415,86871887822873),(1416,111611974123661),(1417,1044962121573064870),(1418,108203214751035348977377327),(1419,7600923318221502128187),(1420,3121467),(1421,13892837526),(1422,1058466322848465038),(1423,1058470170803519662),(1424,1657386792259018769),(1425,113259898847297),(1426,128107534688406),(1427,1657386792259026961),(1428,13060772240176380764199),(1429,7084261359569871495198),(1430,11142603614676092059695),(1431,6368986137433000385474047752159274),(1432,916112505662629218849355423799),(1433,76171182131347188388020378),(1434,105563719712797),(1435,864791194482761756),(1436,86871888756766),(1437,7121240445803803050014),(1438,12507342870528068485154),(1439,1089973376687194255),(1440,11812593815),(1441,2474607494346439414101610206642190),(1442,3481963),(1443,7121204400513036157064),(1444,302093036365578560659641483306),(1445,916112505662633731795905372215),(1446,869290946491195534),(1447,6287977815932801275042511207194674),(1448,10671538203),(1449,121510465020114),(1450,1080943079768596527),(1451,14020088508102268911676),(1452,102816283836459),(1453,76171182131347189529133243),(1454,13577366650333239574576),(1455,3449191),(1456,118209782210714),(1457,1040449725315760270),(1458,14430126247),(1459,1026942225639637192),(1460,118207567044679),(1461,113643491664796120766554137),(1462,864778549226750016),(1463,118761685573782),(1464,118211594494102),(1465,6899906536318096859289),(1466,15503999119),(1467,9150666052579047956630),(1468,8080646800015419990166),(1469,9150449853405299318936),(1470,127008760971415),(1471,1026942225236984008),(1472,118761685508246),(1473,15680281961188467228714),(1474,100615985512590),(1475,2028404386284037923462673126932490),(1476,133605831123122),(1477,134156726853683),(1478,1094477526070509718),(1479,1094477526070542490),(1480,101167352037535),(1481,827009236169668783868652159055),(1482,1661879945720954960),(1483,1094495120471548054),(1484,1139539913039519898),(1485,10671472667),(1486,1058466322915647686),(1487,8154384215269987958920),(1488,120410617782426),(1489,1094498968359362743),(1490,309521886523473346392421285944),(1491,1040450275608510671),(1492,2474746157837009218424827670028350),(1493,4612217493216700219454),(1494,127007620407462),(1495,8634067138824709456076),(1496,10670530575),(1497,13356005721448725102666),(1498,11142585555746422120490),(1499,2474718920436061845925864246165546),(1500,2474718920436061845925864246206506),(1501,134702725243050),(1502,114361021636748),(1503,1040449725517127830),(1504,1558314196654440474),(1505,1139539913509396685),(1506,1657391190909722672),(1507,986402131606118542),(1508,10671538321),(1509,1099011914909311159),(1510,1657386792527913033),(1511,102815008792718),(1512,133055538471123),(1513,74962256293719262833090758),(1514,133604757151925),(1515,104575551798932480008347677),(1516,614091710584585833374241325254),(1517,1657386792527921231),(1518,1058452027854921882),(1519,1873564523115036734),(1520,12282306713),(1521,94905289075238411425980458),(1522,1715938536157069374),(1523,309521886412797393246775640126),(1524,828746454143238289),(1525,15200680133768086650940),(1526,1634873742864400446),(1527,127558852821191),(1528,15571149026),(1529,1094501717742641335),(1530,118209782210702),(1531,8375664079363223412878),(1532,846779546229530781),(1533,104575551798932479471476767),(1534,118208171557006),(1535,118761685901462),(1536,1562816148826472510),(1537,302093036365578560109281624090),(1538,130306021105866),(1539,2474753588801790799518925116874774),(1540,10671562894),(1541,13960339658),(1542,14497276114),(1543,896342341883292443312474710090),(1544,10671562897),(1545,34156139369259239916372048),(1546,12214345782),(1547,13577366650333038248013),(1548,130870573684138420438614038),(1549,101167352135847),(1550,12349530290),(1551,20771641885508748347590385332159676450),(1552,9298276040561604878514),(1553,986391685037965469),(1554,109413756493990),(1555,13356171447),(1556,1058470170803527855),(1557,309521886338996906153726410832),(1558,15503999081),(1559,127008761307302),(1560,869297544366473373),(1561,133604756594787),(1562,968389380955103382),(1563,139099898380334),(1564,1026938926433222798),(1565,14429708442),(1566,133602609111123),(1567,127008023134358),(1568,284756435538809092576119423010),(1569,1135043461982617789),(1570,3121511),(1571,14020592917858611003484),(1572,15200680133768086519868),(1573,2941275),(1574,12282224794),(1575,129207783759947),(1576,9298240006267967611082),(1577,76171292834334579537576138),(1578,76171182131347190535807180),(1579,127007553347743),(1580,1058466873409659034),(1581,15237528575472394813499),(1582,14430101663),(1583,12282224782),(1584,10671472663),(1585,20771479616325677961960456857401491490),(1586,2535603293493525560515041851736126),(1587,13577366650333239771215),(1588,118761685434451),(1589,118211594076303),(1590,856718282523955312747640217679),(1591,114852565098913881226182741),(1592,127558852821031),(1593,127008760471591),(1594,1932095923363184720),(1595,302093037066698968242812739646),(1596,972895731106177177),(1597,1139536064882999453),(1598,827042477460491789297842208840),(1599,1094504467595583690),(1600,12215058486),(1601,931042135182654066981213962281),(1602,73450951463264434129682638),(1603,16980033590),(1604,133605361385687),(1605,68625776815221763999069926096676446282),(1606,8929206035155875692742),(1607,916112505662633731796509712434),(1608,111834013685666696307564594),(1609,104579868472155366803333146),(1610,104579868620789547803574363),(1611,9150404751430072582169),(1612,122105197404643204859756578),(1613,1094477526137757862),(1614,9187573052624927908041),(1615,10671571087),(1616,1139544311555875029),(1617,916113412504594915006008279122),(1618,1139544311555596466),(1619,7708226811039982191973114514636845),(1620,1040450275608510665),(1621,930968692939112474409955991640),(1622,105565330522143),(1623,1085496717980950733),(1624,123315045737121698873409602),(1625,1026942225773822109),(1626,127008090284182),(1627,1089973926376063130),(1628,127008090284191),(1629,118761685827743),(1630,118761685852319),(1631,105565331374134),(1632,71032730596354845093445680),(1633,120407194837142),(1634,8892141388779454971934),(1635,127006881423459),(1636,127558852821159),(1637,1089973376687325334),(1638,1089998115900416159),(1639,6774859662702258768415708425093199),(1640,1085496717980852429),(1641,133605831155925),(1642,8670987640872774353070),(1643,127008090284215),(1644,8929070911221921120426),(1645,2028384577127457100133599765872650),(1646,302093037177474011576182390846),(1647,12214992950),(1648,7969822195092963901585),(1649,1058449279075893421),(1650,309519165923820839817278324815),(1651,282281160255261593010564563010),(1652,129207784546474),(1653,1094478076094898330),(1654,6494033123002691993736),(1655,9003105606939157643476),(1656,133603213639863),(1657,282282369181081190045405478946),(1658,113810125045905),(1659,96768768655505),(1660,927828394320977935),(1661,100066161860662),(1662,1058449279075868826),(1663,1094503917571219669),(1664,105565330522141),(1665,119861331804371),(1666,113262583857230),(1667,100065759117343),(1668,1044962122311000233),(1669,8412701696994047139994),(1670,102266796490815),(1671,13577312602188029493265),(1672,129207314809039),(1673,74961998039302230899302598),(1674,7674768869354344947848),(1675,1094478076094881962),(1676,819754099772031030),(1677,7121294492848293650486),(1678,1121529913046163637),(1679,940872213290302515005761486937),(1680,118761685434511),(1681,1040428282691272873),(1682,11812593834),(1683,7121276478450052571190),(1684,105562780467231),(1685,105563720646720),(1686,117658080100382),(1687,1085496717980573866),(1688,62871226962405426784698399),(1689,12322933999678222057486),(1690,309520676601304354207429967914),(1691,7600923336362504347663),(1692,1089970077414260850),(1693,837768498281513018),(1694,986391134678106271),(1695,121510666354899),(1696,11745353881),(1697,12802463769505168965646),(1698,102266795712543),(1699,102816149790893),(1700,56523923687580202316316702),(1701,23021416398908188681120645541893263233163828068382),(1702,133055739748507),(1703,810742502202261534),(1704,8412557569709665771688),(1705,20771662187728113116816957907787022386),(1706,102816753819818),(1707,864790096045736000),(1708,100617260753049),(1709,9298276039463032791218),(1710,8965959893570219778218),(1711,8633787863964255625246),(1712,118209245339802),(1713,100615985512601),(1714,1094503917571063974),(1715,833262149740863630),(1716,105563586428992),(1717,1094503917638443174),(1718,1116978479696125980),(1719,131955220422673),(1720,101716571013289),(1721,138553096110173),(1722,100617059385486),(1723,1117012564556595289),(1724,95667713343534),(1725,100617260753046),(1726,6863008549519725232191),(1727,14429839519),(1728,1121514517131681855),(1729,282281160255261575416230772770),(1730,986391685037899935),(1731,118209245339793),(1732,981884786002575423),(1733,8929278042715825545322),(1734,117659959410751),(1735,6899875013320668069918),(1736,102816551526431),(1737,6789212559977445818521),(1738,83572547624984),(1739,8744598960287524306974),(1740,117660630564927),(1741,869297544769175709),(1742,127005405601934),(1743,127008761053359),(1744,96768768680081),(1745,56523923687580201645121566),(1746,972878685790216342),(1747,13577348635934797389872),(1748,8892141388778314014750),(1749,7969898747490334834833),(1750,711654512695713822),(1751,105563720712222),(1752,86871619674142),(1753,86871619387409),(1754,86871888822302),(1755,856691383371008017142481805338),(1756,990912328639144093),(1757,109412288167125515646754863),(1758,981871588574732318),(1759,139098824638494),(1760,1094503917571219657),(1761,127006948966430),(1762,76171477315281164491440278),(1763,411095663346951682003142609444756890402854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe726e4c66b0d4d 0x314a6e5c5b10ae2 0x187c6e5857f0722 0x373e0c281c69b9b) (w 0x99c6e74dd19a3a 0xe442bf4dcf8c02 0x373c3108dcc9ba7 0x7842c98d4f1ba2)) (q (w 0x14942ad819f1102 0x1afa2c9cdc3139e 0xa9410e82210122 0x29ec38d81ff0552) (w 0xb2417c864b0fb2 0x2a2c43781c71392 0x21b40c3818510e2 0x222c0d7816710fe))) (q (q (w 0x371c28687008123 0x33441ff840510f2 0x15c64408571073a 0x2f4c04880c31049) (w 0x21f43348571110e 0x2dd4004831509a6 0x179c43781c71392 0x6bc0b389cf0aba)) (q (w 0x181c139859318fe 0x2a2c44682950526 0x18843f98013056e 0xa24147861f1102) (w 0x156c0af8dd11b9e 0x156c0c285251b86 0x11b2048cdc30a4a 0xe741f68a3f090a)))) (q (q (q (w 0x2e2431485750cb2 0x31fc44087830c02 0x353c33c81c30b26 0x14942ad819f0122) (w 0x156a2b8cdc3139e 0x1ebc59345938f06 0x89c0ff86fb0cb3 0xf4c5ba80710ffe)) (q (w 0x1aac443857f079a 0x18142b8888d0c2e 0x21bc54f85930c02 0x76c0ef81c10386) (w 0x15740d780911a9e 0x14942ad819f02ce 0x1852048cdc3139e 0x87436384ab0f92))) (q (q (w 0x174451d864f0c96 0x1c645368ac50f9a 0x30c41282c9054a 0x59c43f886d0026) (w 0x21ba061c8710ab6 0x2a2c52b80c3030a 0x9941338283050e 0x9cc30f860104a6)) (q (w 0x15fc5e98d4f07a6 0x16bc2db888b110e 0x179c44086790d52 0x273c2ad819f0aba) (w 0x2442cc859f1b86 0x365c13540c38a4a 0x164a255c15f0306 0x142a2b8c5251b86))))) (q (q (q (q (w 0xa40de82c1058e 0x1c6c0ff8203054a 0x89c2e887bb14f6 0x27245ba80710ffe) (w 0xbe413488711516 0x94c255886f0ae2 0xf341e986290c02 0x21b4445857f0726)) (q (w 0x59c2ae858110fe 0x370c4e7855b033e 0x7340af88870b3e 0x33a42e181ed03ce) (w 0x149404885990186 0xe7430c887a80e3 0x273c44080710aea 0x14940488ce91b86))) (q (q (w 0x17fc233887a80e3 0x34bc6e58d4f0c42 0x156c0cf888100e2 0x2442cc8dc3139e) (w 0xfbc21440718a4a 0x21cc335888c8123 0x12ae3e280c08187 0x3432285c3cd0afd)) (q (w 0x15c61af82f91546 0x15405181810031 0x164e25888348aeb 0x9ba2d7c4b11049) (w 0x253230ac2890bf6 0x1e0e17086218b26 0xada3e4c3dd130d 0x173a30ac49f0c2a)))) (q (q (q (w 0x1ef43434cd18f5e 0x3116622854a8f7b 0xf923c1cd7f0f05 0x9bc15a43e58ada) (w 0x1ac4258888a8adb 0x371e43a88251b87 0x1e0c31080a7141d 0xf242bd47838d62)) (q (w 0xaec30a81830cc6 0x360435780a70942 0x20bc25889111202 0x371c2528783120e) (w 0x15c41b1835705f2 0x15ee35888c28793 0xf244ce88290962 0xaea1e4c36105f2))) (q (q (w 0x26430ac123001e 0x1e0e3e288a90cc7 0x1f145518099141d 0xd841af83c90f06) (w 0x3606050887a8f07 0x1b646e5c34b0701 0x121c1438ab71a9e 0xadc15d81750956)) (q (w 0x220443d80a1093e 0x1e0c52b8875153e 0xd5c1b183c90f8a 0xaea1e4c2f9094a) (w 0x90c6e544ab9b02 0x1ede05087b68f07 0x295e25282df10f6 0x36061a583491a9d)))))) (q (q (q (q (q (w 0x372e00f809f0189 0x220c6e6c0711111 0x6940cf82149b9f 0x149c0bc81649ba3) (w 0x327c09041798a6e 0x4dc0a487fe9bab 0x272c163864e9baf 0x1a24345843f0b8e)) (q (w 0x166a6ecc62f0a32 0x92468c4ddb835e 0x21c0634d198486 0x123404384c29bbb) (w 0x12f41758ddc891b 0x340e24a8d029bbf 0x349a6a2cd911a89 0x375c6954d2785be))) (q (q (w 0x143e2878bfa9a57 0x34325f1c66b17c5 0x2a46bd4bfb80aa 0x1f2e33487ca9af7) (w 0x14ba0b6c62f02d9 0x19d46dd415182a2 0x1fce55e87f28a5f 0x1fa231c38708c5)) (q (w 0x14d42b3407f8cda 0x34c60868d308acf 0x364a6c8c00d18d5 0x58c6ef4d9382b6) (w 0x2ee62868bb89b77 0x33925d4c6731751 0x14cc6314ce58a12 0x2ede3398bb698c7)))) (q (q (q (w 0x272a60fc531183d 0xd5c69a49cb8a66 0x1f7629887dc9a6b 0x34ca577c50915dd) (w 0x19945d24d338a12 0x31de2848c76974b 0x31925d4c50d1751 0x4b44354c658cce)) (q (w 0x2e2431486009baf 0x37862af85489bbf 0x2fba6f1c4dd09ad 0x29925f7c9cf0a4a) (w 0x14742a54de583b2 0x37a607481249bcf 0x37ae16e82d702c9 0x8526f6c3d300e9))) (q (q (w 0x267402a8def8302 0x26762b882f914ea 0x1d9a6f8c53b13f1 0x26723b3c2dd05ae) (w 0xd5c4804df38d66 0x37de358899c9beb 0x37e62aa85410afd 0x12c02a8db30ffd)) (q (w 0x15c41b182bb0f8a 0xe7c5524dfb842a 0x346fd4dfd8aba 0x3415d4dfb842a) (w 0x3806356888c9bff 0xb52701c0a30579 0x33ca702c6d50e3a 0x271c4f18a8504fa))))) (q (q (q (q (w 0x157c4c94a858ef2 0x4ec6ca4e0792fe 0x15c40c08dfa9b2b 0x38260288c5e9bf7) (w 0x10dc22088b11006 0xf2435285191c17 0x22fc17c8a9f0ae2 0x38361b08df31bf6)) (q (w 0x138442687971169 0x3846b1479789da 0x1e5c42688b51af2 0x38346bcc4ed09c2) (w 0x157c32787d714a6 0x2a7c2b883c90d46 0x230c6f988bf05f2 0x383e1b08df71bf6))) (q (q (w 0xe02626c0e11899 0xc6c2aa8601055a 0x272c460868b0a4a 0x15ac2b486070c12) (w 0x271c327864d0aba 0x38343bb87791502 0x22fc1e486a30d3e 0x37dc46188af111e)) (q (w 0x37cc6bc8e0f1176 0x26746fd82f9153e 0x360a708c3610ae2 0x2b2c4e3858b16d6) (w 0x384e34f87750ef2 0xd4458805100e5 0x1464401842f086e 0x1d9c4148e13028a)))) (q (q (q (w 0xbf419183810f8a 0x1fc5ab8a390636 0x223c2b883c90d4a 0x16846fb88c3116e) (w 0x2a7c1b08df3117e 0xbf64ce82f91bf6 0x10bc21b8c571161 0x1fa4529851918af)) (q (w 0x22fc1e486a505fa 0x2a7c6bc88bb1be6 0xd842b88dfb05f2 0x1cac608880285fb) (w 0x22f417e884d027e 0x383c17c8a9f1c22 0x231217ecdfb06c2 0x267417e872b8d5a))) (q (q (w 0x166217ec3611bf6 0x1ab44ce4e0f838e 0x1bae37581709c23 0x1a8c54286d50a96) (w 0x22dc447835f0792 0x37dc461855f115e 0x9f43ba89b30b56 0x38343bb8a810d12)) (q (w 0xe0418d88bf0b42 0xafc6bc869f1176 0x2a7c70888c51be6 0x15c44ce8dfb05f2) (w 0x1cfa542c2fd06c2 0x63c0c8854b178a 0x27dc344860f150a 0x1ddc4d98ac51502))))))) (q (q (q (q (q (q (w 0x168470687750ef6 0x22dc351869f0b52 0x38444628d79115e 0x157c2b882f9153e) (w 0x37cc45f8df71186 0xd8445d83810636 0x267417e82bf1bf6 0x3d40f4803c950b)) (q (w 0x10a40908073080a 0x1104458880300a2 0x2a14609842f086e 0x1a9445d855f0702) (w 0x37dc46188bf0792 0x37cc17e82bf1af2 0xbe454f8e11118a 0xd842b8899d1bf6))) (q (q (w 0x8bc0a282d4807b 0x9f436a87070e3a 0x16ac2ea86490322 0xd7c1ab86a31826) (w 0x37dc46188b7111e 0x1de44e3877b158a 0x22fc01e8c570a32 0x1a942b888c51af2)) (q (w 0xbe454f82fd1c22 0xf246fd83611be6 0x1c7618d838086bf 0x2a041af86450d12) (w 0xf462b85190eee 0xafc70888c51af2 0x2a7c45f88c305fa 0x37cc6fb899d1bf6)))) (q (q (q (w 0xd8417c86a50d3e 0x71a01ec5710792 0x17bc4608a9903b6 0x9ec35d86e50a3e) (w 0x16ac34488bd05f6 0xbe4351869f16ba 0x14fc1b088b7111e 0xf410c85d30b3e)) (q (w 0xbf63e988b285f7 0xd844628357186d 0x191456a8a8105f6 0x1dd43bd8ac50ad6) (w 0xf2435285190eee 0x19344e5872a85f7 0x1a8c2b5856905f6 0x22bc4478357115a))) (q (q (w 0x174c3bc89c706c2 0x1a9428c877b158a 0xbee01e82190792 0x15ea1afc7990add) (w 0xd841ab88ad05f6 0x1ab43cb88c485f7 0x66417e82ba8adf 0x22b42e2876704a2)) (q (w 0x15c401e82f906ae 0x35e438642fd86c2 0x15bc17e815f0d5a 0xf42b88c5705f6) (w 0xd5c45682f9153e 0x1acc45f42fb86c2 0xd841ab88ad05f6 0x86462b85d485f7))))) (q (q (q (q (w 0xd8417c8a9f007a 0x35e462b8b9505f6 0x1ab435988c5117e 0x2a7c2b883c90d4a) (w 0xd841ab88ad05f2 0xf24352850285f7 0x23146bc803d0432 0x15c417c8a9f0d5a)) (q (w 0x22ec35888c30abe 0x22b435988bf05f6 0x22fc705836106ae 0xbe454f88ad0d66) (w 0xbee2b8835706c2 0x15c217ec1811721 0x29d4027836198be 0x140e1ab880905f6))) (q (q (w 0x1ffc406805b06c1 0xd8c17d803d047a 0xd8622084370a06 0x317a281c05b18bd) (w 0x15be17d857100aa 0x48a2bdc04f18bd 0x2846d9404f809e 0xf417d823d0ffe)) (q (w 0x1cae2b88a7506c6 0x1d9e2af86b11115 0x8c46a782d7141d 0xd8c01e82fb046e) (w 0x21ec395857114ea 0x33a42e1472b86c6 0x157c4c747798b32 0x1a8c566479792f6)))) (q (q (q (w 0xd8401e82190792 0xf264b8816486c3 0x68411882d705c2 0x15c41ab89e71202) (w 0x1e6639582fb007a 0x82e15d820b0245 0x15c23e9c0a71be9 0xbec3cc872b05fa)) (q (w 0x15c41bf820a8f33 0x223e39582fb007a 0x15c2456c3dd099d 0x1cac17d803d0416) (w 0xaf40c189088417 0xbdc1b082830abe 0x82c15f87c50342 0xf42b88357111e))) (q (q (w 0x82e3cc863705f6 0xd5e39585710fa6 0xd8640781451069 0x15c410580a70132) (w 0xbec1ab823d0e56 0x18244a7420b807a 0xf742c743579296 0x15bc59d8a748ae3)) (q (w 0xd8c01e82fb0416 0x57c0e48ac0807b 0xbee05082b68417 0x163a1b1c2691ab5) (w 0x5f4293456f8f42 0x9a464d872b9bbe 0x1e860648b588f33 0x168428e8c450d0d)))))) (q (q (q (q (q (w 0x37aa3e9c6a30d3e 0x18244ba488f8a6e 0x59445bc97112da 0x22f629b81649177) (w 0x262245fc26302c9 0x1742461c98d0c12 0x14742af85ef15be 0xcc2462c6a30d3e)) (q (w 0x1cc2397c6dd0e5e 0xd9c468499d8dbe 0x182446f4a0f90fa 0x2a16579888894eb) (w 0x349254cc55f0c95 0x6142944a9f838a 0x2b7e23585fe959b 0x343259dc0e309b1))) (q (q (w 0x1b741b54b598412 0x173c2e98193044e 0x353a1b5c03d0882 0x8f412482430416) (w 0xdac3ff83810dbb 0xcac196832f10ea 0x2b145408b570636 0x2d6414c877b0eee)) (q (w 0x21fc436803d10e6 0xcae2d085810f8a 0x8c43d80a10189 0xe0419c83371a9e) (w 0x50443a86dd094a 0xf443986a50a32 0x8c6a7436b8f8a 0x13419c833700ea)))) (q (q (q (w 0x50443a86dd0702 0x368c1198d4e8dbb 0xadc15d826302ea 0x10dc36e8878972b) (w 0x4fc3ff836b085e 0x21cc5ac85810656 0x2f72195c7c5007a 0x2aac45f8b1d01ce)) (q (w 0x6045f08017001e 0xdae01e88731102 0xacc25287c51b49 0x2d64255882516b2) (w 0x21ea255c8250f8a 0x2d6425586dd85f6 0x2d62255c8250f8a 0x1b7641287c50dba))) (q (q (w 0x1ac428c825f1115 0x60443c8aab086e 0x1a9404e82bb06d6 0x1f1443f886d10ee) (w 0x2094195888501da 0x2d6436e82691112 0x97e255803d10e6 0x97c44386b31669)) (q (w 0x2d5c57d8b5c84bf 0xc5c1a188be8657 0x12c10b436b8632 0x1f145088b588957) (w 0x339443c46dd904a 0x16643b38ac3110a 0x76c2948883018a 0x61c004824303ce))))) (q (q (q (q (w 0x22fc1348017001e 0x2745f082b70576 0xcec443838114ae 0x212436e8aab0d66) (w 0x2d6441287c504be 0x97e440803d10e6 0x1b761218249117d 0x5143ff87678702)) (q (w 0x2d6455588810676 0x97c587803d10e6 0x2a0462381ee9423 0x1ffc3e786dd006a) (w 0x22fc0a284b10c9a 0x2c3c4458af31b02 0x284415f82e105ba 0x1a8c34f82691112))) (q (q (w 0xf44398b590cf2 0x2846555825f1102 0x2aac01e8c3110e5 0x284612f8a11161e) (w 0x222252bc2690625 0x162c03f851b06c6 0x1dd43bb8acb1502 0x21cc5ac86790d3e)) (q (w 0x2b0e2d0888b007a 0x2b0c28c842f1779 0x76c0e181df110a 0xb744458d4f0962) (w 0x2d6435282d705c2 0x1ffc0d786b3110e 0x2b0e01e8873028a 0x307257dc1870569)))) (q (q (q (w 0x2cd61c08b0f8dba 0x1ffc424833b1586 0x21cc5ac81450276 0x2b0e5558881007a) (w 0x326a5e2c8bf1839 0x2b0c5084c1b9836 0x34553425f84be 0x35742948a119572)) (q (w 0x21cc0e28d970b32 0x16410b4ac3807a 0x1f140a188249863 0x1ffc43a800d0576) (w 0xefa61bc1bf042e 0x192432585ed08ea 0x271c3e087af0fbe 0x157c2c5879f1596))) (q (q (w 0x21fc43688771566 0x22142d086a30d3e 0x50c3ff44759112 0x21d40c082150096) (w 0x17e43e288251556 0x17e40c08aaa8bdb 0xf410488728f3f 0x1a8c34f8af4988b)) (q (w 0x220c3568d4a95eb 0x221c15f852b1bf2 0xab452b82e10d66 0xb5c6a783390626) (w 0x1ada623c03d10e6 0x38c018887d08be 0x1b1c19688490066 0xeec54387490dae)))))))) (q (q (q (q (q (q (q (w 0x7d40fd83fb0a9a 0x173c23b822703ee 0x17c43428a3b0ba2 0x26cc56a8a81158a) (w 0x1f343e787d50fae 0x22345798ae70c96 0x16742cf85b707ae 0x14fc2af85290b32)) (q (w 0x1a7c43f886d10ee 0x222c01e88730d46 0x21bc0648889039a 0x37e42cc88831b2e) (w 0x1f3456a85ef0a36 0x1ab45798dc70c9a 0xc5c12982ad188e 0xafc351869f0626))) (q (q (w 0x1acc443836d0f8a 0x295c44482e11116 0x21cc16b8d4f0672 0x1b1c6584031807a) (w 0x2234307861104be 0x193c5b585690d5a 0x21fc43688770c9a 0x221c41282bf0d46)) (q (w 0x6fc6e381cd0d66 0xb84445803d10e6 0x2122019c7c506da 0x13b41eb887d1676) (w 0x97c2c684dd09c2 0x1a7c356888d0b42 0x1acc443803d10e6 0xcc3e68acb03ef)))) (q (q (q (w 0x6bc0df81c3110a 0x21cc16b8d4f0062 0xf1c5b34031807a 0x2122019c49f0946) (w 0x353c1a181fb8272 0x209401e88730516 0x97e01888750f8a 0xc4c11982ad186d)) (q (w 0x21cc0af81bf1a92 0x97c0188aab007a 0x117e6bd887a84bf 0x220412f88bf1556) (w 0xc6018803d10e6 0xc416e81a10bd9 0x149c1db85588063 0x21cc018820884bf))) (q (q (w 0x2a443d4031807a 0x37fa2f6c2bb08ef 0x35d455546d7801e 0x311401886d70d62) (w 0x2dae662821095cf 0x30de0188c1d1889 0x5d4623c0310bd9 0x22041a288bf188a)) (q (w 0xf44398c37188a 0x32c636c821098af 0x343662280310dad 0x22146a5c5a11189) (w 0x83c50288830432 0x2dac4438d0d154e 0x223413182531116 0x9a44448c5715e6))))) (q (q (q (q (w 0xf44398c45186e 0x13b44fb4aa795ce 0x2dae2f78ad50fbe 0x220c56188491566) (w 0x5d40c188bf06d6 0x315c4468af3154e 0xc4351869f1102 0x94c18d8ae71116)) (q (w 0x30dc1348889061a 0xdae01e8873188a 0x2daa553c17b1889 0x1a8c34f8b330a36) (w 0x1acc445803d10e6 0x2224579888d1556 0x7da599c84915ce 0x15542ae85d103ea))) (q (q (w 0x1acc44385a110de 0x17bc55988831556 0x1f9c5658ad5158a 0x14ac2d086870fbe) (w 0x22fc5538b33110a 0xce44468af3110e 0x2aac3b486b30676 0x9a4186888906d6)) (q (w 0x1a7c4408c3704a6 0x311401e88730d46 0x1f4a0fac31b15ce 0x34920fbc6090abe) (w 0xc363598aab198a 0x311401e8abf10e5 0x221c1b5c30d03ea 0x1da6573888b0abe)))) (q (q (q (w 0xf443981f50625 0x1fc23d83be8fa7 0x278c700869f0b42 0x2b5456287cd0fbe) (w 0x2acc2f78af50f86 0x21fc4368877110a 0x2b9c44586a30d3e 0x31140fa8a571112)) (q (w 0x1f4c129803d10e6 0x11ee3b4836b110e 0x2a9e3bc81e70b31 0x14a40188abf8702) (w 0x31140fa8a570a7e 0x11ec1b5803d10e6 0x1ffa23dcdbf10ea 0x1b5c10b4b33844e))) (q (q (w 0x220456188bf02ea 0xf44398c450062 0x1b5437541759556 0x27d4462854b0b46) (w 0x1f0c1b782cb059e 0x221455985ef15ea 0x11ec1b6835b02ea 0xdac44387d304a6)) (q (w 0x1a7c43f886d0ed2 0x2b9c44582990d46 0x31140fa8a571112 0x2842165c03d10e6) (w 0x17b2167cc450062 0xb2c4418031030e 0x1ab457942cb988a 0x2b9c52b88890596)))))) (q (q (q (q (q (w 0xf44398c4503ea 0x26cc32c87fe8597 0x59c159854b172a 0x349410c8d0d042e) (w 0x220c2af81751566 0x1a8c1658aab059e 0x295c189888b0062 0x21cc62281f515ce)) (q (w 0xc344434175807a 0x7d4189826302ea 0x5d6622803d10e6 0x311401881810bd9) (w 0x60c15a40319556 0xcdc0bd8d4e83eb 0xb2e22c8de28567 0x220c167c1871bf1))) (q (q (w 0x2234579888b08ea 0x2f7429586ad0d62 0x221c0d78881117e 0x5d418880310d66) (w 0x311461b82691112 0x311a018c03d10e6 0xc6622803102f6 0xadc15d817d117d)) (q (w 0x19945f289f682eb 0xace19c82b2861b 0xdae2658c3d0d11 0x28644ed876f0fbe) (w 0xacc15a436f8cd2 0xce419b8d4f05ba 0xc36315830c8567 0x13b423ac6b11116)))) (q (q (q (w 0xacc13488890236 0xcec424831b0062 0x348a159c33d111a 0x276c624447b846e) (w 0x1f7c6ec45ed8cd2 0x19664ed87750f9a 0x221443e842f1a21 0x1964333866913ca)) (q (w 0x18d443f886d10ee 0x272c34446598062 0x12946e58dc68dd7 0x353c1b6887b0cb2) (w 0x220c4438339066e 0x1ac4445837b10e2 0x223419d884909da 0x2f6a32cc31b067a))) (q (q (w 0x1ebc3ef84ad0dd6 0x21ea375c9db18ee 0x27942528dc71b96 0x196443c84370dd6) (w 0xdec358888b0abe 0x21b443b88830c6a 0x62c18d836d0062 0x21c419c83371a9e)) (q (w 0x2234276811b0566 0x221c19d8849067a 0x1c444246598d66 0x199c3b4c8890dd7) (w 0x1ac454547d38cca 0x22145ab87df13b6 0x1f4c276803100e2 0x284423a88889423))))) (q (q (q (q (w 0x13b435988870cb2 0x212418d80310236 0xacc19e888d0676 0x11d60e2847a8567) (w 0x11ee33287bd0bdd 0x19666aa8d711179 0xb9616d82e51179 0x156c0d4801502e9)) (q (w 0xc523dec17d0aaa 0x8244164a118682 0x20ec0b24ac3807a 0x2bd64b2816495cf) (w 0xb8416e88bd1bbd 0x2e56498816496d7 0x2f76499816f1199 0x22aa5f2c9bd0a95))) (q (q (w 0xc1a61bc079007a 0xd944634c3d8cea 0x2dfc6064c45807a 0x19c433688f296ff) (w 0x312631a897a988f 0x2aba01dc03b0215 0x24c41e4aaf807a 0x12c428c409382de)) (q (w 0x33164b0816498af 0x29561008a550839 0x1b8a686c3d70b19 0x5bc4be4d118d42) (w 0xcc26b4d5d91be 0x26525d0c46b1742 0x37221e2c3c50796 0x28ac2514d75807a)))) (q (q (q (w 0x1fb601e87ec9457 0x152a4dac9b506f1 0x181c5c545e98bd2 0x2d7c325874f0a96) (w 0x2a425c5c9c70d92 0x195c5e54a918386 0x70c52b4d7986c6 0xdec16b8b6b1b2f)) (q (w 0x36445b28a049b4b 0x3946ea4dbf88d6 0xc4c1be8d249b93 0x177c5534dd9838a) (w 0x28c3bf45df8b32 0x1b1c2d586868eff 0x148c30087890c0e 0xb40dd4de38a36))) (q (q (w 0x37ce01e8303060a 0x55a6fac4110b85 0x9f629a818f04fa 0x414080803709f9) (w 0xd761ae80309bef 0x252a6fdc3690061 0x266c4864dff8c66 0x5bc4bb499b96aa)) (q (w 0x2d561018a2711b2 0x14ba700c1a1049d 0x68c1274e0b8b42 0x8420d1c07300de) (w 0x239a706c313055a 0x180a708c03d0412 0x57c5bd4e1384d2 0x19dc08984cc96f7))))))) (q (q (q (q (q (q (w 0x7b40f380728227 0x385e0b38df89c2b 0x85270cc073101d 0x35e46784e1b82ee) (w 0x7c401e8d8d11d2 0x387e08d89da9c3b 0x24aa710c53f135a 0x2f6c2178e239816)) (q (w 0x542712c55f0b9e 0x86c0158ddf04e6 0x81403d8253043e 0x5bc154874f03fe) (w 0x18dc28d88cf14fa 0x546480853f135a 0x23a210dcd5b1839 0x86c12982691a6a))) (q (q (w 0x2524359890102a2 0x1b8c53d871b1c4a 0x387471087af0236 0x253c3338637135a) (w 0x14fc2c3851b07ae 0x251a0a8c51d1296 0x146c2cf85830b2e 0x16744a3458387ae)) (q (w 0xf5c28d81af0b0e 0x24ac3fb8c548b0f 0x1fde4a4842f086e 0x24aa1d1c4150745) (w 0x17541dd83a3086e 0x1bec5af87af0a9a 0x7c46c681ff0dfe 0x157c467863502de)))) (q (q (q (w 0x94c4f043a3929a 0xb044a78ddf0c22 0x240436386ad04e6 0xe8c1128221043a) (w 0x363444c89410abe 0x233c31a816f03e2 0x27a432543a3929a 0x240460883a8935b)) (q (w 0x9a410d43a98d66 0x19ac4a588e90437 0x33ca4f0c94f0cca 0x23a24f4c6090c22) (w 0x75c4f44a7d953e 0x29f2679c6890d16 0x34d64a78a7d8cd6 0x1d1a710c7c505f9))) (q (q (w 0xfbc49f4e2589d2 0x203a714c5971c4f 0x51c0a488350752 0xea64a486b31202) (w 0x38ae0e285df1a49 0x34d447481c50bbd 0x350443d4d358cd6 0x10f46f24e2d826e)) (q (w 0x20d26f2c5d50ba2 0x203a716c1471c5a 0x4dc0a4887b1822 0x38c6340864a9c5f) (w 0x20d2719c0df1ba9 0x2f12717c1471c5e 0x250c2cc81c317c2 0x38d63078462978b))))) (q (q (q (q (w 0x22ca71bc30d0d12 0xe040c7823d03fe 0xafc13d84a718c6 0xc6c340864b13f6) (w 0x2f040d780811c6e 0x203c2cc84e11756 0x11042cf8583127e 0x174421f843d0fee)) (q (w 0x22644a089170baa 0x157c2e289470a36 0x2b14356894f129a 0x28643b786a714d6) (w 0x29a44e38bdf1502 0x240408d853f1426 0x305a0c7c3a91c5e 0x182439f4c17887a))) (q (q (w 0x193c32584a7095a 0xcec18188e88e7f 0x12b4631838104ea 0x19fc2cc89fb035e) (w 0x21643fb85cf0b3e 0x138427684e9127e 0x251c28d889919e6 0x2a0437186cf0b8a)) (q (w 0x64415f821917be 0x1a9c5628c170e7e 0x253c08d8a69138e 0x157c71789010d5a) (w 0x14fc509894d0752 0x38de0c789171282 0x27ec25384ad0e8d 0x9ec0ea815713d2)))) (q (q (q (w 0x305c39f81911c6e 0x29a456289c7031e 0x22644a089170d4e 0xea42af853f1426) (w 0x1ab44a7811b129a 0x253a0c7ce2f1202 0x2a6c6994d359a6a 0x173c0de87af0052)) (q (w 0xfbc2cf81cd1256 0x161c2ce85990ef2 0x22cc4f083a3035e 0x1fdc3a186f91a6a) (w 0x148c49f87870f12 0x1994334866b1296 0x2404356894f031e 0x17144a3851b1c5e))) (q (q (w 0x63e4a683a90abe 0x11044958e09101d 0xd5a1d1c5d5086e 0x18822c3c6071796) (w 0x192c4f182bf0cc6 0x25342af853f1426 0x24fc62688588b3b 0x1a123a1c4e109da)) (q (w 0x30442c9874308ba 0x294c1d18227101e 0x1f543eb8a81158a 0x37ec2c3859d0f9e) (w 0x253c71588b31b1a 0x1a9434f894d0abe 0xbf222ec03d11d2 0x1a5418988bf0342)))))) (q (q (q (q (q (w 0x71454f859903ce 0x36641ad835d1166 0x23a422e86ad1202 0x251c1d4818f007a) (w 0x23a20c7c51b1286 0xa94467445d84d2 0x55c16f818d0d2b 0xc6c0ea82530702)) (q (w 0x18443a38b570c02 0x188425385110c0e 0x250448b864f0c96 0x10f421f894d1132) (w 0x1f3e10c811b18ca 0x10a43ebc1af1a19 0x1d42626c0530426 0x16340f9854d073e))) (q (q (w 0x86462688b302a2 0x2d14495880f0ba2 0x10dc2208ac513ea 0x46c63286a7085e) (w 0x284c4a786670b42 0x25342af818f0a7e 0x1d4628b864e82a3 0x10ac3a882bf1849)) (q (w 0x59c0b7803f119e 0x38b445981ff0402 0x161421784371256 0x25342af85d10baa) (w 0x29ac56286ad1202 0x284c53489c70d4e 0x63c0a8811b0a7e 0x89471688b28ea3)))) (q (q (q (w 0x54435689010ea2 0x343671988588ea3 0x23a409b814110f6 0x1ab448087510cea) (w 0x5461d4818f02a2 0x1d4618a80e508d9 0x1d4434882931bbd 0x2f2c1348ba31712)) (q (w 0x23a41b6835d1b32 0x161c1044293807a 0x14fc50987518c96 0x1ecc4e3803d11d2) (w 0x16844a6855f0ba2 0x1acc4a486ad129e 0xafc67882089c13 0x253271bc03d11d2))) (q (q (w 0x1ab401e88e90ea2 0x24ac626880e8ea3 0x2f6c21784411c73 0x1f545658ac50b9e) (w 0x382410c87510f9a 0x1684459855f1c6e 0x1acc4a78e1d1292 0x1a7c14989010d5a)) (q (w 0x63c28e894b02a2 0x14fc28d8a13129a 0xa601481bc82a3 0x24020c7cbc11c4d) (w 0x54435882939c5e 0x13ac274874882a3 0x270e30389c28ea3 0x38260e681af0ef1))))) (q (q (q (q (w 0x1de26f9cdf30606 0xa41014e1d838e 0x4c64d402983fe 0x38962758e249c4f) (w 0x85271bc2651505 0x178c71dc55b0022 0x7fa71eca470306 0x27415d4b0d961a)) (q (w 0x86c4a54e3f830e 0x39064a68a1f0c56 0x251428d81831c75 0x1e1c2904e3b82a2) (w 0x11fc3048ce69c87 0x1a1c2e883c107f6 0x199c2d08b5d16ae 0x18243088d828783))) (q (q (w 0x11fe0c28c2e87f7 0x30be2ae81870aa9 0x60c6fc81590f79 0x360e5a08ab899cf) (w 0x15520b9c17303fd 0x390a722c55d030a 0x6a46c14e479c4a 0x291c0c18df9034a)) (q (w 0x5444a2851b1c93 0x7fa725c6a90d56 0x8dc71d4c7398e6 0x251428d81831bf2) (w 0x393635886b302a2 0x393e39f843d0bad 0x16c407813510f5 0x37446fc4e5180a6)))) (q (q (q (w 0x1ac43598dd18aaa 0x253c3358e1e9ca7 0x395671789010d5a 0x393e72785a90e7d) (w 0x389468fcd1f0a31 0x378c19186c69caf 0x2abc12982551296 0x15ac2aa8167054a)) (q (w 0x147c72787890aba 0x1c6c4a2851b1132 0x1ebc3e687df0dc6 0x2524358894d1caa) (w 0x245c4a081510d66 0x46c356894f0cd6 0x313272cce2f1202 0x1104495880f047a))) (q (q (w 0x2d742178437189b 0x39344678e590b42 0x39543d78d75168a 0x46c35989490cd6) (w 0x38bc48086ad129e 0xfec2cf8be69c9b 0x5cc0d781b10b32 0x15a42b58e250dde)) (q (w 0x393c72c87870f12 0x146c44c89470a3e 0x1ebc3e68d7514d6 0x1ac44a6866b1caa) (w 0x252448b894102a2 0x1ab44a7811b0d66 0x39344598e2f1202 0x6dc63985d09cb3))))))))) (q (q (q (q (q (q (q (q (w 0x39344598e590b42 0x251428d8d7514d6 0x1acc4a4811b02a2 0x38bc48086ad129e) (w 0x175a639ce550f5e 0x1a1c7128645087e 0x19ac19185ab0d16 0xb1c16086c68baf)) (q (w 0x60c5be8ab89c9b 0x3096612855a9cb3 0x167c51c8a3b0d8d 0x59c0ff81af0b32) (w 0x29ac72c88b3184a 0x175c72688cf1aea 0x251c28f87870f12 0x146c44c8941122e))) (q (q (w 0x253c08d8151128a 0x253435989490d5a 0x1ebc71789010d62 0x31cc15f8e550fbe) (w 0x55c7128be68baf 0x10fc191856b0c8a 0x2d741e08a390ba2 0x1f7c63985d70b42)) (q (w 0x245c3358e550f5e 0x46c0a888991282 0x1acc4a486ad129e 0x38bc48086b1129a) (w 0x175e023887a8783 0xed409282011256 0xc440d78b75002a 0x56c0ac8ddf0ef2)))) (q (q (q (w 0x5444a2855b1bf2 0x1ab471588b30d62 0x38bc48086b30a36 0x55403d826098e7) (w 0x59c01482a50552 0x252c10d88cf18e6 0x1bec53689db0cca 0x1be44a7811b0d62)) (q (w 0x54428f87890e1e 0x1ab44a38e2b1166 0x240428d83c111d2 0x30b472742619c5e) (w 0x245c13087af0f9a 0x5444a2851b1282 0x1acc4a486ad129e 0x38bc48086b1129a))) (q (q (w 0x24ac1da855284c3 0x2d742e884370aba 0x199c2d089db0f5e 0x46c0a889450a36) (w 0x1acc4a486ad129e 0x7fa387ce2f1202 0x233c0b38e4d1c12 0x19944a5821b18e6)) (q (w 0x22644a086fb13b6 0x1ac44a6894f0236 0x54428f878904c2 0x1c3c4a38e2b1166) (w 0x146c1e088e90d5a 0x31ce71789010d66 0x233c2e885ab1c99 0x25042aa8c250aba))))) (q (q (q (q (w 0x5444a2851b1132 0x1acc4a486ad129e 0x393e15f86b1129a 0x38260ff8e090051) (w 0x16ac2e8855d1991 0x252c10d88cf1c9a 0x382453586a70cca 0x31cc3d78e4f02ce)) (q (w 0x38ac3c488b30df2 0x1c3c4a3851f04c2 0x22644a083c111d2 0x46c0a889450a36) (w 0x1acc4a486ad129e 0x38bc48086b1129a 0x6bc0b988b284c3 0x62c0d287791c76))) (q (q (w 0x146c2aa8df902b2 0x287c35986ad128a 0x14843c486ef0c5e 0x1ac44a682610c56) (w 0x61c0a88e2f1202 0x98450f8151128a 0xf0671789010d62 0x15546fc81a91849)) (q (w 0x129c30786508e1f 0x175460b843f0e8e 0x14642e3868498e7 0x15a431f86391c4a) (w 0x271c52987af18e6 0x1bfc38186fb1502 0x250448b83c10dfa 0x2524356894f0236)))) (q (q (q (w 0x14843c3869b0d66 0x1ac44a682610c56 0x31ce0a88e2f1202 0x23a445981b702e5) (w 0x6940d487991c76 0x15546fc815b0316 0x1acc35689450a36 0x1bbc4a5862f143e)) (q (w 0x98431585210f12 0x38bc48086b1129a 0x18a23ccc94702a2 0x2f2c5d18ac1090a) (w 0x7fc0d781b711d2 0x1e640b381831166 0x1ab40a889450a36 0x984315894b143e))) (q (q (w 0x38bc48086b1129a 0x38943424485928e 0x174421f86390f33 0x1bec54087af16ba) (w 0x251c2d084850dfa 0x1ab44a78941122e 0x1e1c34d86b31292 0x2534130862b0a42)) (q (w 0x54471789010d62 0x24ac2878e28890b 0x21ec2cf85831c4a 0xe8c2e8843f086e) (w 0x19043b587af0baa 0x31cc47486fd0df6 0x1e1c2428e410782 0x98450f862b0a42)))))) (q (q (q (q (q (w 0x54428d8941122e 0x1acc4a486ad129e 0x38bc48086b1129a 0x305c1f3892a84c3) (w 0x192c3ea8ac5076a 0x156c2aa839f0aba 0x377c12982a502ce 0x87436389e904e6)) (q (w 0x22cc3a288cf0442 0x38ac3c387890436 0x23a44a3851f1296 0x395433386650cd2) (w 0x146c44c894113b6 0x253c08d8151128a 0x253435989490d5a 0x98471789010d62))) (q (q (w 0xb3a1e0ca9b14da 0x6dc4a3877902b2 0x23a41908303035e 0x9cc6ef825304d2) (w 0x22cc110821d0d8e 0x252c2908e3b0f12 0x250434d8a1f0c56 0x5444a2851b1132)) (q (w 0x1acc4a486ad129e 0x38bc48086b1129a 0xf9e39282610432 0x22cc467821d1c99) (w 0x252c715821b0f12 0x199447489470a3e 0x276c72a83c10cce 0x146c44c894107ce)))) (q (q (q (w 0x1ab44a7811b02a2 0x1ac44a686b31292 0xf061308e2f1202 0x245c6168c170e7d) (w 0x5444a2851b1282 0x1acc4a486ad129e 0x38bc48086b1129a 0xf9e1e087cd0f5e)) (q (w 0x253c3e783570c95 0x253435989490d5a 0x1c6c72284858d62 0x1ab44a786670dc6) (w 0x1f343ef83e70236 0x38bc48082610782 0x160e0a889450a36 0xe0413b82df0d29))) (q (q (w 0x1884712831b02ae 0xfec3618be70d0e 0x59c2c188b3043a 0x15742b4856b0aaa) (w 0x1684371871b090a 0x250448b83e70cce 0x5444a2851b1132 0x2524356894f0236)) (q (w 0x2404358894d0d66 0x1f3413082191c5e 0x38921f3c3c10fbe 0x17243448651095a) (w 0x9a44748a390642 0xfec36382731bbe 0x1e244598221043a 0x252c2908e3b0f0e))))) (q (q (q (q (w 0xf9c34d8a1f0c56 0x146c44c8941122e 0x2524356894f02a2 0x2404358894d0d66) (w 0x1f3413082191c5e 0xd5a1f3c3c10fbe 0x1a1c129825d1bc6 0x39340ea85ab1be6)) (q (w 0x1b8c46786cf0582 0x38ac69a8e5911d2 0x146c44c894103e2 0x1ab44a7811b128a) (w 0x1ac44a686b31292 0xf043ef8e2f1202 0x9841f38191057e 0x147c3c486f9128e))) (q (q (w 0x12b4324448582a2 0x33cc2e485839c4a 0x1a1a328c66b1472 0x2f144a5859f0cca) (w 0x20d432888e90436 0x1b1c467827b059a 0x22cc10e8e4d07f6 0x147c3c38789090a)) (q (w 0x22644a08917128e 0x1ab44a781510a36 0x1ac44a686b31292 0x1f7c3e68e2f1202) (w 0xf9c0c882bf0782 0x10bc626448584c2 0x25242d08c6518ce 0x199c3538b450d66)))) (q (q (q (w 0x194608d86ad129e 0x1a1c71281d51931 0x6442b4864517ce 0x2f9c28886488d2b) (w 0x1944459821d07f6 0x199c2d0869518ca 0x22644a08917090a 0x1ab44a7811b02a2)) (q (w 0x1ac44a686b31292 0x1f343d78e2f1202 0xf9c0c883c10fbe 0xc2c2cc43fb84c2) (w 0x167c2d089470702 0x9cc13d8ddf0d0e 0x1e24459821d0d8e 0x18f44a585211c76))) (q (q (w 0xfec34d8a1f0c56 0x1f7c1f382bf0322 0x253413082190782 0x1acc358894f1292) (w 0x250471789010d5a 0x6460a8851b1132 0x28c54182d702e9 0x250c2cc81c30f7a)) (q (w 0x23a40a889450a36 0x24046fd8d8d007a 0x9860c888b306b6 0x36641ad8e4b1165) (w 0xf060c886ad1202 0x18841f3c7c50cc5 0x1a143f289c70c9a 0x253c351869f0e86))))))) (q (q (q (q (q (q (w 0x161c130859f1bf6 0xd6c48086b1129a 0x251c7158d8d1166 0x64401e88e90782) (w 0x160c34243fb8a36 0x1ec43d98a81138e 0x1a7c4a089170746 0x147c3c3894f0d46)) (q (w 0x9842cf8dfb02a2 0x2404358894d0b0e 0x38ac6c688b306b6 0xf447483c1128e) (w 0x2514617851b0322 0x251c7158d8d02a2 0x64401e88e90782 0xce40ba42618a36))) (q (q (w 0xb3441a83810132 0x864110821d0d8e 0x25341fd82bf04c2 0xd6c6fd89010d62) (w 0x38ac3c488b31b1a 0x250c4a089470a3e 0x5444a2851b1132 0xf040c8803d11d2)) (q (w 0x60c32f8b9084c3 0xd6c1ae88b3148e 0x146c35889011b32 0xe8e0c88151128a) (w 0xfee01e820911d1 0x24ac42c80df19e9 0x2b142e984370276 0x203c3a186850fce)))) (q (q (q (w 0x37ec1f38835028a 0xfec67385871166 0x5444a2851b1286 0x64401e88e90d3e) (w 0x9842d083a3129a 0x12162e283c1129e 0x271c28c85cd0c91 0x1a143f487e514a6)) (q (w 0x37ec1f385930e86 0xfec67385871166 0x171413085a1090a 0x5444a2851b1286) (w 0x23a435286a30d3e 0xf044a78191007a 0x22ca130c3a3129a 0x24046cc835b1c7a))) (q (q (w 0x64413089490d66 0x54628d8151128a 0x15742a285551289 0x61c387419182ce) (w 0x38c62c42618b8a 0xf0634085d08747 0x2f2c1348bbb1bbd 0x382c2c588e9035e)) (q (w 0x1684333867902a2 0x1aec3748172890b 0x15160b7854a8a23 0x13b449f83a310b1) (w 0x203a2c1c4dd09c2 0x1104215863d80a6 0xd5c5a546e9885e 0x1cfe4a7866b1296))))) (q (q (q (q (w 0x24ac40780530121 0x1d0e21784370882 0x2423a2c0e310b1 0x1104495880f009a) (w 0x10a2048c42f086e 0x63a3dec59b165a 0xf5c2ca83170192 0x18ac292894a831f)) (q (w 0x10aa3e7c94d1426 0x59c2a88203007e 0x27a60268ace8fab 0x5c62af81710a95) (w 0x1f32523c18319ed 0x61467b4af995f2 0x2d2e5a2858a965b 0x10dc1cf86e91255))) (q (q (w 0x2b144fa85d51bc2 0x251a374c55f02a2 0x1ab44a786671a6a 0x46c37486a69777) (w 0x2f1614986b1129a 0x2eec5e28d9f1289 0x1fe44a34c2f8526 0x203c10384410bbe)) (q (w 0x30bc11b823d1bf2 0x17145dd8bc5128a 0x1ab44a7811b0d62 0x129c4eb4bbb8526) (w 0x1cfc52388ce93af 0x253408d8bdf0f7e 0x1ab44a786650d62 0x14940a8894b0526)))) (q (q (q (w 0x291e54f88e91776 0xad2617ce510429 0x964631818313ae 0x17bc2b488cf04a6) (w 0x17542e98c830e7e 0x29a456287bf138e 0x203c22086a717be 0x199454f88e9148e)) (q (w 0x245c292894b06ae 0x253c08d81511132 0xa4c358894d0d5a 0x2d1471c49d79776) (w 0x1a9c21784370882 0x251c33385a10ff2 0x1ab44a7811b13ae 0x13a428c49d78526))) (q (q (w 0x17542e98c1f094e 0x1a9c50c8ac514a6 0x245c292894b0cca 0x1ab44a7811b1132) (w 0x11045dd86b1129a 0x2a0c139823d101e 0xa4c4eb82370462 0x1fe633387f8948f)) (q (w 0x203c2208a47128e 0x253c08d89d7047a 0x2a0a4ebc2930d5a 0x8dc118831304ce) (w 0x152c0b3821106fa 0x1d0c2ea87af1366 0x19a4474893f038a 0x157c3748bc51aea)))))) (q (q (q (q (q (w 0x275c4a285270a52 0x253c08d81511776 0xa4c358894d0d5a 0x110431e892a8dd3) (w 0x2b2c3d78b5d086e 0x84410a81af0b16 0xad231ec5a102a2 0xdfc11b82311c6e)) (q (w 0x252c3e789470c7a 0x284c31581831c92 0x1714374869b143e 0x1ac44a686ad129e) (w 0x2dd4729463d8526 0x37aa374c293030a 0x60c15a82110382 0x1cfc2f788cf04a6))) (q (q (w 0x252c1ab8bdf0f7e 0x23a433586e90a4a 0x46c0a88943153e 0x1ac44a686ad129e) (w 0x1ba631e82190526 0x107c36287530749 0xaa403d8e511256 0x60c01f88cf054a)) (q (w 0x6bc108821302ce 0x173434a8569005e 0x2a043288bb30b16 0x1c6c5628761168a) (w 0x168437186a717be 0x245c37489470cce 0x46c0a888991282 0x1ac44a686ad129e)))) (q (q (q (w 0x14fc31e82190526 0x319c6fe841e805f 0x1ebc728892b086e 0x162c3d18acb0ec6) (w 0x6bc01f89470b42 0x392410882150f9e 0xbc34d8a1f0306 0x46c35885c502a2)) (q (w 0x86414986ad129e 0x59c617402f8c7a 0x46c35389f50a96 0x284c0a8894d0abe) (w 0xbc4a282930d62 0x5c234ac63d0432 0x318c3a482c10dde 0x272c4fd864b094e))) (q (q (w 0x1a544958bdb0742 0x305c6f0854b031a 0x29a456289f5138e 0x22644a089170d4e) (w 0x1ab44a7811b02a2 0x157c509863d03e2 0x1ac44a6802f128a 0x1ab44a78a7d0526)) (q (w 0x5c631e82190526 0x251c3338a090ca1 0x2514509855f02e2 0x1ab44a7811b005e) (w 0xbe14986b1129a 0xb040b8c4a718c5 0x10fc4e5864b0c92 0x15740c585d50ba2))))) (q (q (q (q (w 0x1c3c2aa8df9119e 0x25342e28899122e 0x10bc2208e188c7b 0x1de42cf81ed0ba6) (w 0x80c0d7803f0b32 0x171431e816703fe 0x29ec356894f0d62 0x271c3538ac50dc6)) (q (w 0x46c01788b314d2 0x164c32646518526 0x164e15a82bf05be 0x15a463184a70a31) (w 0x1a562ea85d31906 0x10bc2cf818f0f79 0x1a2434a86850636 0x253c44c89170b06))) (q (q (w 0x1a9c56286e314f6 0x29a44e38a810ed6 0x17bc12b8a1914a6 0x1cfc474894b06ae) (w 0x22cc08d8bdf0f7e 0x1ac44a686ad005e 0x307a0c7c1510526 0x17542e9869509d2)) (q (w 0x95c0c7892b086e 0x2b144a78899122e 0x294c53489c70d4e 0x1efc4a585ef1432) (w 0x25341ab811b17be 0x54414986ad0d62 0x1a2413b8694831f 0x2c74217893f09c2)))) (q (q (q (w 0x253c44c89170faa 0x294c54086a7158a 0x80c01f85511432 0x63c467859302ce) (w 0x1efc4a585ef04a6 0x14941ab815117be 0x253453489c70d5a 0x46c3718a7b0d62)) (q (w 0x1a5601788b30526 0x24ac0238c5f10f5 0x59c101803f0d2a 0x94c0c788cf0b26) (w 0x14944a583570bde 0x253435681510ca2 0x1efc3718a7b0d62 0x22cc53489c717be))) (q (q (w 0x1946149811b005e 0x165c212842300e9 0x2b246fa80768847 0x15540d5855b0846) (w 0x1ab43588df902b2 0x2682211c5c50526 0x108c4958bdb189e 0x15542ad855d073e)) (q (w 0x3240888d2c8847 0x24fc1028bc1007e 0x16641eb83ef035e 0x29ec356894f0b2e) (w 0x46c5ef876b0dc6 0x109601788b30526 0x1d444748a390d8d 0x173c2b48d1f0b06)))))))) (q (q (q (q (w 0x250448b84250b3e 0x2534356894f1132 0x2a043538ac50d62 0x46c50c8a5317be) (w 0x10bc4f444258526 0x87411084250b07 0xbc4598227101e 0x27fc6898dec884b)) (q (w 0x268401f839f0aa6 0x1ac42e289431a66 0x167c61685ce8dd3 0x10dc37483d70b2e) (w 0x108c0b384251256 0x46c3538761158a 0x1944113880f0526 0x318a211c02f1166))) (q (q (w 0x192413a84a7095a 0x118213ac5c90c96 0x13842748277167a 0x20c13a8be70d0e) (w 0x252c1ab8cdd0bde 0x88410e84230a4a 0x1efc54089c70ca2 0x250448b8bdf14d2)) (q (w 0x253c08d81511132 0xa4c358894d0d5a 0x165a211c02f1166 0x10961f78c55180a) (w 0x29ec09285d70401 0x1de43dd8311035e 0x2dd400a85d51bbe 0x156c2ae815b02b2)))) (q (q (q (w 0x1ab42e285551bf2 0x149401788b30d62 0x1186149892b086e 0x4c023812310f5) (w 0xf5c0d78a5516ea 0x22cc08d85970b32 0xe922ebc437005e 0x1bd41dc8cc10e6a)) (q (w 0x38240cf857f035e 0x1eec53d8bf103fe 0x59c2eb859f0ba6 0xbc45985c508c2) (w 0x1ac4474853f0b02 0x24ac21b85250d5a 0xc2c1c044618526 0x5640d48ddf0ef2))) (w 0x1ac42aa8df902b6 0x19944a585250b8a 0xa4c356894f0846 0x30b805e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950939722170378),(16,972888030699503764),(20,6126025544605040431963892701560870),(23,117659489148990),(24,10603716638),(25,8412710711340798935190),(29,66498447197157976588845200),(30,516155),(39,96217938968721),(56,1094503917570736158),(60,95663820357678),(63,114852565094406983399596124),(72,1058466323317530705),(73,69518842685763405895426071),(97,1135009371282956318),(105,14942272563556993196059),(137,1906774311216278323433512003518490),(141,95),(168,1753187),(169,1139545412208287850),(171,14905419600110310195234),(182,13208413748962376736809),(184,20771641885508747757168464287343378466),(185,6126015639875800311292665824362536),(186,69823878640316744065187990),(188,8634098642579275219111),(199,40213913800840023166338859510310297648),(200,1017931171516719143),(203,127243279689435022388150280),(209,594274090083935937876026572940),(220,10994520702001000833034),(221,10994736874783114616842),(222,10994736881380184383498),(250,1040432681274720431),(251,2535600816706752625042968336105510),(253,711654507393826841),(260,12550848575),(261,8633945524040772264110),(269,9298276039463032807607),(276,123616834470152191827386402),(277,1058459725644046478),(303,1053969871388991654),(304,1117019716348993649),(314,4192710258614184667656775487641526145328152610),(318,14905496164052754554914),(320,127243722429311588778786836),(329,1753280),(333,66498926812511039862808716),(345,869298644481982494),(348,8412683683694915084441),(357,120406858768467),(359,9150666051479267631272),(370,1121521114201645228),(381,968375087236792473),(382,101167352111263),(389,581901641826210662386917843006),(390,37783396492988639789695036),(405,37783101309053563100954672),(427,1135040161366614133),(430,10603733055),(431,2434149150677748454006948261855266),(432,14362542224),(433,76171477315281164759933111),(437,517286691759710440200607293248786412306458),(439,40378910950396946238214569407233359898),(440,2515288693821595292415957181939761),(453,133602609111139),(454,1139544311555645621),(455,14794739153262386675778),(465,8670960626971927077021),(466,179227241021511),(467,8966104026902922125513),(468,1753200),(469,1058460275534569670),(479,284383374490721734512147088713562060227569061898690594),(480,111225787617547597250011184),(482,1094495120404390089),(484,1116991675178483832),(490,65289669010057027776749704),(497,130870721258093759498108954),(498,17614299378252118969355661541422415882),(499,100615985504319),(500,6862837375892594237487),(505,1053962723422486682),(509,14362787903),(510,125359158403281),(525,100949253964441708053258310),(529,581901641826210638197662031934),(530,9298240006267967594703),(537,13577366650333038239821),(545,279805883901564223847603159054),(547,2535581007247054731934273276076046),(548,113813011087535),(551,8892357580805304320145),(553,131955422773392),(554,1053944579802652841),(555,1040455773166624934),(558,1094492369477591098),(559,824256600089018398),(560,4929207435329182258760416984776752),(561,34458075586179676921987090),(570,8671010152272834715817),(571,100615918379038),(573,309520677413186298723403530290),(575,127008761307311),(578,60152597448556320160696139551907602479),(582,9150562451642387767445),(590,972895731106103367),(597,96218677297297),(603,1121521666105204940),(606,1121521666105114777),(607,8929215044004330766538),(611,106390084339086880857063504),(616,121510397894811),(631,52177148344206597112451215731802472507),(633,96718677800186443045756969),(640,138553297944732),(641,113811735830687),(645,1117024664621293736),(647,12765561280205473407007),(648,3367551376800435427685103380448792050972033058),(655,194620672491619),(656,194621209362531),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(663,13355929156955920621615),(672,127008761258150),(674,108203214755541699262865455),(691,297140974714950986839901093940),(694,8929061902373466046630),(695,12802589885139417382954),(696,109412288162616967747461162),(697,623996742166823858302160109778),(698,891813343278653576),(700,1117024664621465800),(701,100617059295377),(702,9150634525731381903510),(703,1117024664621220008),(705,127007485730897),(707,76170665527916091600216181),(713,7626715907647265328630659942367348),(718,931005870839452783431430053991),(723,114852565098911132379742253),(726,70730683825120790760251596),(727,711652312129151006),(734,1135039063399416012),(735,1135039063399415980),(736,1080994218401956012),(737,1135039063399170220),(748,3689727159996663791687),(750,100615985504398),(751,1135036313881682090),(756,886402246951244012455650451494),(758,309520677413091714334665982012),(764,105565331374143),(773,995415378108162204),(777,36574286196931021798768688),(778,101167351980182),(780,1121529913046393045),(784,136353804386393),(785,1135043461982863572),(786,1135043461982863540),(787,1117027414004367540),(788,1135043461982617780),(797,2535603294400441313178694900719696),(798,511845829367507133495037857884435599204400),(809,13208620922791976034402),(812,8375664084311025746090),(813,75264598406563314047271062),(816,131957033476281),(817,101167351980185),(838,128657491705979),(842,39050758174889810306830842224894787632),(843,76473524203656097062863002),(846,126035018231867612016033842),(848,15975159617400802197542),(851,1909593320134000702),(859,1751936541212688394),(860,120407194837134),(861,14315123789751604543522),(862,1026942225639629000),(863,2312442300355490579888528234397714),(864,1823994135250616330),(865,302093943945630200243102924856),(866,1842008533760098314),(867,15089887040847405711394),(868,3449143),(869,2941239),(870,3514655),(871,3547451),(872,2535581007247571375893920432644156),(874,14499591230488700059682),(875,12349530255),(876,1026926829993599151),(877,3547423),(878,68915893003520062491336849),(879,14794739135668052885538),(880,14499591248083033849922),(881,1945622117152964670),(882,3187043),(883,96218677321873),(884,55499954620252263639179069205483479114),(885,1094501713648107550),(887,3350823),(888,12064621012759039246370),(889,3186987),(892,3350827),(893,3383599),(896,1364657765222170686),(898,1089990971020722319),(900,4237311749177439973278897065300328415385681986),(901,1117024664621359281),(902,9298028306845622304814),(904,3219811),(905,8412701700842472407194),(906,309519165923766777377276010522),(907,2548015),(909,3547447),(910,106115221553213),(913,3350841),(914,3383611),(915,2580783),(917,5111781311830583937523975525310631),(918,14429708430),(919,2028399435128454376716930002468892),(923,136355885244595),(925,3547457),(926,302093036365578558460349792278),(928,1117020815256895700),(930,986405978688938012),(931,14942313105852063088706),(932,15052993570294320398402),(933,136355885326525),(935,11437526296992653131814),(936,15053106169082238533698),(938,1657421977235587152),(939,13614228608335196471334),(940,4169378540207890579470),(941,777463220266303735857462722591),(944,3481935),(945,3514703),(946,7674768884196946591880),(947,564558995521747857224142053521),(948,1040418382992457758),(949,3416411),(951,3514715),(953,11208482966),(956,9298240006267967209642),(958,302093036365713685692436430874),(959,12282380447),(961,869295894763380881),(962,1040451374918820039),(965,14429708433),(966,15385147569556775780426),(967,2941263),(968,118210788769875),(971,9150675058121249792105),(972,8215316761692216801695644059762754),(973,15237560103419437989930),(974,3416427),(975,105564324741183),(976,102816282927131),(979,103916332564659),(980,2515288693821595292415957181939756),(982,2842959),(986,936832844864536716),(987,972895729361543321),(988,856691383371008017142481829967),(991,3416435),(992,3449203),(994,12416393279),(995,1585381974108504152),(996,9298212923638247186507),(997,94905288935628472513347613),(999,1117021915439612023),(1000,869297544366366874),(1001,1040418383730794526),(1002,6125859697215169354720878369570863),(1003,13356357034106503921771),(1005,100617260548239),(1006,2454431560583041301546289728946210),(1008,13208413754460270772294),(1009,869295345343209638),(1014,36876591353218939564212250),(1015,1026942225236975816),(1016,1855534729697886288),(1017,9298276039463033012434),(1018,1053945129088696474),(1019,76171182131347190535864401),(1020,309520677302469797786337919024),(1095,1022423230701822124),(1110,856691383371008016592122011674),(1115,1135043461781430389),(1117,76171477310752275358351477),(1118,124806650757288),(1119,8412557571359201657000),(1121,9298249016208954138736),(1122,20106926480521241346459497879342301232),(1226,1094495120471548102),(1227,13429788191944845393964),(1228,102266795728959),(1229,8855301942176215605295),(1230,11695686131284848214050),(1231,1504246261309063238),(1232,1504264403250921542),(1233,1612353544764842051),(1234,1612353544764842019),(1235,1094495670428688586),(1236,113813011112078),(1237,1026938926232289433),(1238,302093943945630205741063716920),(1239,13208413749512468447302),(1240,114363102445719),(1241,3383655),(1242,19608222563471558072780125445514723366),(1243,131951999451201),(1244,126454441230401),(1245,14832607381),(1246,2941231),(1247,8486186887577791701081),(1248,136350046027841),(1249,133605830336563),(1250,15532703510497325678648),(1251,3449209),(1252,100067236364351),(1253,2535600817311215543840439949131810),(1254,1026940026280878283),(1255,1094503917638443206),(1256,118761685827727),(1257,119856968712257),(1258,8412692695292820635790),(1260,1026940026482163865),(1261,1860053724232925246),(1262,105565331505215),(1263,128652524994625),(1264,9298276030116378632315),(1265,13872496542763753201752),(1266,309522188754919247798531194960),(1267,118209916428351),(1268,127007553347729),(1269,299617156656127344562657493030),(1270,13893034143),(1271,118208171548814),(1272,1080990364070625361),(1273,1080950781651853342),(1274,3481959),(1275,14020088512500852293692),(1276,8707921672962785788108),(1277,302093943871829718097587798078),(1278,118211594543306),(1279,74962256293719262832951494),(1280,128653061865537),(1281,1026937277300465809),(1282,1058448728514674830),(1283,3023183),(1284,1661895340628623422),(1285,91277699689437103546294314),(1286,1094477526137757846),(1287,981884784928833599),(1288,1139513522210095258),(1289,136354878636151),(1290,1094498968359354550),(1291,1080983767806247005),(1292,1927607718643482686),(1293,8855139778499468304443),(1294,8670739917045080899614),(1295,136353804632183),(1296,136354878374007),(1297,1040440377856114857),(1298,8634058125027915120782),(1299,91277847263391892245962766),(1300,118211460325521),(1301,74961407671425480988491926),(1302,127558852591791),(1303,968374535870169230),(1304,896305464665092210984210620443),(1305,1094498968695120022),(1306,11806479192865622130736),(1307,1135043461982617785),(1308,14020088512500382261301),(1309,13577348635934796931113),(1310,118211527385238),(1311,118761685827751),(1312,102266998014131),(1313,7490080713748104462364),(1314,8523422700980246069390),(1316,851266649557827642),(1317,1026926830329102489),(1318,118208171557017),(1319,118211594150038),(1320,118211393175694),(1321,3514721),(1322,1906744597028558015456429025345550),(1323,1094478076094898346),(1324,3383643),(1325,2892123),(1326,1135026965348048954),(1327,2842939),(1328,3416379),(1329,3121499),(1330,2028448957264014187371642338213922),(1331,1040449725382910154),(1332,1891578921624518718),(1333,3481903),(1334,3383607),(1335,94907281323600021660590106),(1336,284378989985809742634159955213967892797199856072884258),(1337,1117005969500332110),(1338,9150404784419448447030),(1339,134704604553426),(1340,302093036365578554061766311950),(1341,3547439),(1343,9335079442422691348680),(1344,3416445),(1345,117659825176744),(1346,9298276038908713017374),(1347,14315123807345938333762),(1348,1135006073687965820),(1349,1116992773750186014),(1350,133606032556210),(1351,16309330098),(1352,1139539913509134509),(1353,1062978718233223343),(1354,1116998272918937664),(1355,1139547611231699122),(1356,113643491687329515422146616),(1357,3383631),(1358,13356465093558519021610),(1359,129205167063215),(1360,1616854393935183942),(1361,12215115830),(1362,1044962120432017583),(1363,9298240006267967250602),(1364,8486340029205837258813),(1365,105564794503231),(1366,108203325499062034197168166),(1367,93696104969681552993083430),(1368,1094498968963571890),(1369,8929278060856559296542),(1370,8966135553749580988598),(1371,116560246309013),(1372,1040432681274695830),(1373,8080597228530393317516),(1374,16309330130),(1375,623994324019996170574406025386),(1376,869297544702107818),(1377,100065759191064),(1378,3481969),(1379,129206173802669),(1381,3383659),(1382,133056142106791),(1383,127007553347726),(1384,133605831188693),(1385,1116994424628682904),(1386,3383667),(1387,1116998273120780461),(1388,7933032294136094572686),(1389,8486484158686758821927),(1390,119859653509210),(1391,1099011914909573335),(1392,15200662117169748443192),(1393,981890284097585215),(1394,102816753819802),(1395,810742502202212376),(1396,963872037163901100),(1397,247615514018881117783834509330),(1398,247607957051759260403119570954),(1399,7140032168158544756798453321498703),(1400,1693419988129865753),(1401,9298275992726473170974),(1402,1053941280395296874),(1403,11745353882),(1404,13909394530112350470186),(1405,127005942538418),(1406,1053944579131490446),(1407,1135028616293875868),(1408,1116976274834137143),(1409,9150422825756194070571),(1410,113262583840846),(1411,125908511481958),(1412,8412692696942356586638),(1413,990912328639144095),(1414,2474607494346439414102160298033190),(1415,68915893003520612515586193),(1416,111611974123661),(1417,1044962121573064870),(1418,108203214751035348977377327),(1419,7600923318221502128187),(1420,3121467),(1421,13892837526),(1422,1058466322848465038),(1423,1058470170803519662),(1424,1657386792259018769),(1425,113259898847297),(1426,128107534688406),(1427,1657386792259026961),(1428,13060772240176380764199),(1429,7084261359569871495198),(1430,127005405601937),(1431,6368986137433000385474047752159274),(1432,916112505662629218849355423799),(1433,5829819707764255350814),(1434,68915893008025861477556369),(1435,864791194482761756),(1436,86871888756766),(1437,990912328102273181),(1439,1089973376687194255),(1440,11812593815),(1441,2474607494346439414101610206642190),(1442,3481963),(1443,7121204400513036157064),(1444,302093036365578560659641483306),(1445,15680281961188467425322),(1446,869290946491195534),(1447,6287977815932801275042511207194674),(1448,10671538203),(1449,121510465020114),(1450,6125867125761139547940346212507662),(1451,14020088508102268911676),(1452,12215107647),(1453,76171182131347189529133243),(1454,13577366650333239574576),(1455,3449191),(1456,118209782210714),(1457,1040449725315760270),(1458,14430126247),(1459,1026942225639637192),(1460,118207567044679),(1461,623995229164649726271867469996),(1462,864778549226750016),(1463,118761685573782),(1464,118211594494102),(1465,6899906536318096859289),(1466,15503999119),(1467,9150666052579047956630),(1468,8080646800015419990166),(1469,1116998273120706712),(1470,127008760971415),(1471,8412710711890890293448),(1472,118761685508246),(1473,15680281961188467228714),(1474,100615985512590),(1475,2028404386284037923462673126932490),(1476,133605831123122),(1477,69955552203332041823603197646649876518),(1478,1094477526070509718),(1479,1094477526070542490),(1480,101167352037535),(1481,827009236169668783868652159055),(1482,927840490828922958),(1483,1094495120471548054),(1484,1139539913039519898),(1485,10671472667),(1486,1058466322915647686),(1487,8154384215269987958920),(1488,8966144560948835467414),(1489,1094498968359362743),(1490,37783396492988639521259576),(1491,1040450275608510671),(1492,35667259696244533498601534),(1493,4612217493216700219454),(1494,127007620407462),(1495,8634067138824709456076),(1496,10670530575),(1497,13356005721448725102666),(1498,11142585555746422120490),(1499,264948790558054204299589271594),(1500,302089711967283698051882541098),(1502,114361021636748),(1503,1040449725517127830),(1504,1558314196654440474),(1505,1139539913509396685),(1507,986402131606118542),(1508,10671538321),(1509,1099011914909311159),(1510,1657386792527913033),(1511,102815008792718),(1512,133055538471123),(1513,74962256293719262833090758),(1514,133604757151925),(1515,104575551798932480008347677),(1516,614091710584585833374241325254),(1517,1657386792527921231),(1518,8486430115490425069607),(1519,1873564523115036734),(1520,12282306713),(1521,11585118260682304167978),(1522,11179258390605535658022),(1523,309521886412797393246775640126),(1524,828746454143238289),(1525,15200680133768086650940),(1526,1634873742864400446),(1527,133606435258599),(1528,15571149026),(1529,1094501717742641335),(1530,118209782210702),(1531,8375664079363223412878),(1532,846779546229530781),(1533,837769597994262591),(1534,118208171557006),(1535,118761685901462),(1536,1562816148826472510),(1537,302093036365578560109281624090),(1539,2474753588801790799518925116874774),(1540,10671562894),(1541,13960339658),(1542,14497276114),(1543,896342341883292443312474710090),(1544,10671562897),(1545,34156139369259239916372048),(1546,12214345782),(1547,1657393389933232205),(1548,130870573684138420438614038),(1549,1094477526137757874),(1550,12349530290),(1551,2535600816102142132265419658395682),(1552,9298276040561604878514),(1553,986391685037965469),(1554,1040455771086053542),(1555,13356171447),(1556,1058470170803527855),(1557,309521886338996906153726410832),(1560,113811198918822),(1561,133604756594787),(1562,968389380955103382),(1563,102266259095598),(1564,1026938926433222798),(1565,14429708442),(1566,94904624722236330264051738),(1567,127008023134358),(1568,284756435538809092576119423010),(1569,1135043461982617789),(1570,102266795712559),(1571,128655343706227),(1572,1089997561647743031),(1573,2941275),(1576,9298240006267967611082),(1577,76171292834334579537576138),(1578,76171182131347190535807180),(1579,12987052815129657344025),(1581,15237528575472394813499),(1582,14430101663),(1584,10671472663),(1585,2535581007851665260734022372622370),(1586,309520677302469803284835729470),(1587,13577366650333239771215),(1588,118761685434451),(1589,118211594076303),(1590,856718282523955312747640217679),(1591,114852565098913881226182741),(1592,127558852821031),(1594,1932095923363184720),(1595,36876591438804926616690750),(1596,972895731106177177),(1597,1139536064882999453),(1598,827042477460491789297842208840),(1599,1094504467595583690),(1600,12215058486),(1601,931042135182654066981213962281),(1602,73450951463264434129682638),(1603,16980033590),(1604,133605361385687),(1605,68625776815221763999069926096676446282),(1606,8929206035155875692742),(1607,916112505662633731796509712434),(1608,111834013685666696307564594),(1609,104579868472155366803333146),(1610,104579868620789547803574363),(1611,9150404751430072582169),(1613,1094477526137757862),(1614,9187573052624927908041),(1615,10671571087),(1616,1139544311555875029),(1617,916113412504594915006008279122),(1618,1139544311555596466),(1619,7708226811039982191973114514636845),(1620,1040450275608510665),(1621,930968692939112474409955991640),(1622,105565330522143),(1623,1085496717980950733),(1624,8412584591307429986470),(1625,1026942225773822109),(1626,127008090284182),(1627,1089973926376063130),(1628,127008090284191),(1629,118761685827743),(1630,118761685852319),(1631,105565331374134),(1633,120407194837142),(1634,1035926881885814886),(1635,127006881423459),(1637,1089973376687325334),(1638,1089998115900416159),(1639,6774859662702258768415708425093199),(1640,1855545176132223056),(1641,133605831155925),(1642,8670987640872774353070),(1643,127008090284215),(1644,8929070911221921120426),(1645,2028384577127457100133599765872650),(1646,302093037177474011576182390846),(1647,12214992950),(1648,7969822195092963901585),(1649,1058449279075893421),(1650,37783101309060160976257103),(1652,129207784546474),(1653,1094478076094898330),(1654,6494033123002691993736),(1655,9003105606939157643476),(1656,133603213639863),(1660,927828394320977935),(1661,100066161860662),(1662,1058449279075868826),(1663,1094503917571219669),(1664,105565330522141),(1665,119861331779735),(1666,113262583857230),(1667,100065759117343),(1668,1044962122311000233),(1669,8412701696994047139994),(1670,117660294832156),(1671,13577312602188029493265),(1672,302093036365578554061766344742),(1674,7674768869354344947848),(1675,1094478076094881962),(1676,7121262966551994310710),(1677,7121294492848293650486),(1678,1121529913046163637),(1679,63145469517485875874361892038515589200),(1680,118761685434511),(1681,1040428282691272873),(1682,11812593834),(1683,869296444452053046),(1684,105562780467231),(1685,12886196368),(1687,1085496717980573866),(1688,7674710322558048206879),(1689,1504264403250921486),(1691,7600923336362504347663),(1692,1089970077414260850),(1693,837768498281513018),(1694,986391134678106271),(1695,121510666354899),(1696,11745353881),(1697,12802463769505168965646),(1698,12214329375),(1699,102816149790893),(1700,56523923687580202316316702),(1701,20771641892938202267211529747220021296),(1702,133055739748507),(1703,810742502202261534),(1704,8412557569709665771688),(1705,20771662187728113116816957907787022386),(1706,102816753819818),(1707,864790096045736000),(1708,100617260753049),(1709,9298276039463032791218),(1710,9150620988537844391975),(1711,8633787863964255625246),(1712,118209245339802),(1713,100615985512601),(1714,1094503917571063974),(1715,833262149740863630),(1716,105563586428992),(1717,1094503917638443174),(1718,1116978479696125980),(1719,131955220422673),(1720,101716571013289),(1721,138553096110173),(1722,1909594969401442363),(1723,1117012564556595289),(1724,9298253512116429856951),(1725,118209782366383),(1726,6863008549519725232191),(1727,14429839519),(1728,7121294485151041167390),(1729,1040432681274704047),(1730,986391685037899935),(1731,118209245339793),(1732,981884786002575423),(1733,8929278042715825545322),(1734,117659959410751),(1735,6899875013320668069918),(1736,14430126223),(1737,828755250840305817),(1738,10201727005),(1739,8966176069101918019757),(1740,117660630564927),(1741,869297544769175709),(1742,127005405601934),(1744,96768768680081),(1745,56523923687580201645121566),(1746,623995230714212259459847610546),(1747,13577348635934797389872),(1748,8892141388778314014750),(1749,7969898747490334834833),(1750,711654512695713822),(1751,105563720712222),(1752,86871619674142),(1753,86871619387409),(1754,86871888822302),(1755,856691383371008017142481805338),(1756,990912328639144093),(1757,9187397382547679944840),(1758,981871588574732318),(1759,8966176086146227331247),(1760,1094503917571219657),(1761,869281595474034713),(1762,76171477315281164491440278),(1763,711652309981462558),(1764,14698373279),(1765,972895729361428633),(1766,1058472916629209118),(1767,1058432781501906974),(1768,74962256293718159898493070),(1769,1117024664621260968),(1770,1302682),(1771,138548935098399),(1772,1058452027854962863),(1773,129758144315435),(1774,7969822201690302128264),(1775,9298276039463032750258),(1776,108203325499062034197397574),(1778,4103490941441475316388018822223659590756925474),(1779,108203214805083494590242854),(1780,8043618173089700036750),(1781,1026926830329192620),(1783,100617126535310),(1784,8671001163217602461900),(1786,1135039063398908045),(1787,623987674079266906143974391953),(1788,9150666051479267508390),(1789,10603716655),(1791,133055269232695),(1792,8855301948225745174700),(1793,100617260679327),(1794,2028399433919380983149711151349784),(1795,9298276032309361516649),(1797,109412398870107956040917039),(1798,56826413437437686773571754),(1799,8707921672960638042284),(1800,113261912113215),(1801,1099011913835569335),(1802,1067467472507117710),(1803,9150666051479267508263),(1805,96768768680078),(1806,76171182131347188320944300),(1807,227057339383870),(1808,824254949747793983),(1809,117661704470606),(1810,14942425704639981224002),(1811,1094477526137757847),(1813,1135036313881764015),(1814,14362730561),(1815,1753153),(1816,930968692939112474409955729464),(1817,12550660253),(1818,2535600817311252396802238707204114),(1823,127005942538393),(1825,222109000056931),(1827,309519467970790291087813050434),(1828,9150666051479267631279),(1830,123617129618052973334986786),(1835,36998497815664545222296745761430536383175571603522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc1dc81710c91 0x1d7c54189ff138e 0x70c374817f002e 0x19ec2cb859907ae) (w 0x250c48b859f0b92 0x24ac358894d1132 0x19944a58525084a 0x19a449f866b11d2)) (q (w 0x8842e286ad129e 0x1ba20b8c227101e 0x1ebc6298a9b07ae 0x67c2bf8bdb0722) (w 0xc2c0b88bef0aba 0x24ac2308227101e 0x252c49f8525084a 0x108c33286690cd6))) (q (q (w 0x1ab44a786b10b8a 0x5c601788b30526 0x272c2ec84a713f5 0x305c2ea85d1087e) (w 0x12b42ec419f8abe 0x2cbc5e6430b894e 0x18042ec88e904a6 0x181c1ab860f0b0e)) (q (w 0x67c0f9830b13f6 0x46c44c8941122e 0x1ac44a6855f182e 0x5ac14986ad129e) (w 0xbc459816f119e 0x161e1eb8d328847 0x17542cf81f90b2e 0x152c211843717b6)))) (q (q (q (w 0x2b143b089f51bc2 0x54437186a70d9e 0x157c01788b30236 0x7e614986b1129a) (w 0x12b4211ce4d0e91 0x19ec4f2864b094e 0x17542e7821d0cfa 0x26cc3d787cd182e)) (q (w 0x233c3fb816f0a96 0x7e433489e1127e 0x54444c8941122e 0x22cc356894f0b8a) (w 0x25344a2855f005e 0x67a0fcc2930d62 0x67e2af85d5086e 0x176421f84c71799))) (q (q (w 0x131e18589fb0c1e 0x318c474827b0605 0x164c13a84a704d2 0xe844e589fb0c96) (w 0x67c0f984c717b6 0x59c0b7816b119e 0x294c60b8de10a96 0x1b3c56289f5138e)) (q (w 0x1b8c3538a691432 0x54444c8941122e 0x22cc356894f0236 0x1ac44a6855f005e) (w 0x26cc4d7419f8526 0x17544f287af0616 0x5444a084150122 0x19a449f89450abe))))) (q (q (q (q (w 0x233a13ac67d0b52 0x59c0b782bf1936 0x26cc4e3854b0c96 0x10dc2ea87af0f66) (w 0x54433d82751256 0x23a429489450abe 0x369464d42758cd6 0x59c0b788cf04d2)) (q (w 0x9d42e8430b8d5a 0x21ea13ac9450abe 0x2164467812d0b3a 0xe043a4833b1c9a) (w 0x192c25384ad057e 0x172c33e867b13ca 0x157c44c8941122e 0x19ac47486b1129a))) (q (q (w 0x173a263c6ad129e 0x9d410e84c70122 0x26cc3d787cd182e 0x24fc474830b0a96) (w 0x14a40cf86690cd6 0x5c44a2855f03f2 0x2534356894f02a2 0xbc45982930d62)) (q (w 0x2d5c27688588123 0x388a0b8c31b0676 0x24fa263c42f086e 0x167627084ed0e8a) (w 0xc5c2638c651a3e 0x23a41eb81af02e2 0x294c7058bb30b16 0x2f7c50c8b451502)))) (q (q (q (w 0x54433385a10d4e 0x2534356894f0236 0xbc45982930d62 0x24ac4f4880e898f) (w 0x172e21784370882 0x177c31e81af1769 0x864356894f0d62 0x29ec26389470122)) (q (w 0x271c3538ac50dc6 0x46c01788b314d2 0x28c43d45d78526 0xadc0b38203008e) (w 0x17bc46782530b26 0x1a544a5818f1256 0x15a44e585d70a4a 0x172c2ea85d30ad6))) (q (q (w 0x253c0a88899122e 0x864358894d0d5a 0x131c4a3809106fe 0x1a9c56286e314f6) (w 0x29a44e38bdf0f7e 0xa4c08d802f1166 0x7e40cf8528831f 0x131c4a3818f128a)) (q (w 0x14942128460831f 0x251c04882190b8a 0x24fc332894b098e 0x253c0c7866b0cd2) (w 0x9d20cfc2930d5a 0x7e42af830b0eae 0x252c474819f128a 0x8640c786650cd6)))))) (q (q (q (q (q (w 0x54426389470122 0x1ac44a686ad129e 0x24601788b30526 0x1f3c5098261143d) (w 0x63e14980910d62 0x6bc0db8a5711d1 0x64434381ff0636 0x168434d85d10c72)) (q (w 0x1f7c3d787a514f6 0x63c4a384851596 0x244315894b143e 0xbc45986b1129a) (w 0x64614986ad129e 0x10fc3a38e2518dd 0x1f7c3d785cf182e 0x17342b48e56833f))) (q (q (w 0x377a0cfc7df033e 0x55c1398a3908ba 0x28ec0c8821d033e 0x2b2c52987af0fbe) (w 0x250448b84850f46 0xbc459811b1132 0x18ac4a58a1f0d36 0x1684358894d0122)) (q (w 0x1ab44a7818f128e 0x389437641918526 0x29ec3ef81730d0a 0x382c0db87a51596) (w 0x77c5de41f98b42 0xdec1bf8b6b14ae 0x77e13486ad1936 0x109c37e83d70f19)))) (q (q (q (w 0x82c0ef85510faa 0x24ac40781f911d2 0x10fc21b84410c72 0x28ec5ae85d1085e) (w 0x22cc0a88941122e 0x284c50f869b005e 0x18ac4a5862d0c5e 0x1684358894d0122)) (q (w 0x1ab44a7818f128e 0x295a0c8c1910526 0x162c47481af02e2 0x1ec45658a811c16) (w 0x253c2d081510f5e 0x28e40ab41df8d5a 0x294c3ef819f03f3 0x168470587a31596))) (q (q (w 0x160c495419f843a 0x253c2d08c670b9e 0x22cc4a381df0d5a 0x2e3400a855884c3) (w 0x23a4130855d030e 0x644113880f033e 0x251c2d081df1476 0x284c315894b031e)) (q (w 0x22cc048869b143e 0x46c4a7894d005e 0x245c14986ad0d62 0xea40a888991282) (w 0x24636b8dee805f 0x22f20c7c2691bb1 0x14a454f84750462 0x38ac1048ac1031e))))) (q (q (q (q (w 0x4ec686418f838a 0x6466fd83e7106a 0x23a40c788b31b1a 0x240433c802f007a) (w 0x5e410841df9c5e 0x295c6ef837d0672 0x5e613486b11582 0x5c4345859d0629)) (q (w 0x6bc2c58acb0fbe 0x1a7c0a8826902f2 0x168433c803d11d2 0x25240ef894707f6) (w 0xbc71789010d66 0x271c0b3859282e3 0x25143f2825303ee 0xd5c724868708f6))) (q (q (w 0x5440b8894b0a56 0x168433c86a30d3e 0x25340ef894707f6 0x240435989490d62) (w 0x22ca0b8c02f1c5e 0x23a41fd81710322 0x48a0b8c02f007a 0x5e605182bd041a)) (q (w 0xd046928ae905f9 0x23a40bc8313068a 0x22cc1ae8d99007a 0xbc356890106b6) (w 0xc4402a8b8482f3 0x24041ad88b306ba 0x23a43568d9902f2 0xbf20c8c02f007a)))) (q (q (q (w 0x1f145bd41df9ae2 0x6440ef88bf05fa 0xd6c1ae88b302f2 0x1ab435489011b32) (w 0xbc01e88e91286 0x6461fd802e82f3 0x6fc6f581810569 0xf447489430626)) (q (w 0x253c0b8831b005e 0x38b4480819102f2 0x1f0c0d78b4a83bf 0xd5c36c85ef1a4a) (w 0x94c13482631296 0x25344a385a103be 0x1acc358818f1292 0x5444a18e2d1202))) (q (q (w 0xf447486a30d3e 0x6440bc894f005e 0x37ec3bf8190831f 0x77e017818f1166) (w 0x193440782bf0ecd 0x17bc56a87cd028a 0x94c134894b06ae 0x20d4310894d03be)) (q (w 0x37ec48083e70d62 0x6440c788b306b6 0x5e44a781710636 0xf434f86a311d2) (w 0xbe4a18151005e 0x35d20a8c0d50d6d 0x5c633585a11696 0x11b20bcc3e30dc5))))))) (q (q (q (q (q (q (w 0xdaa0c7c6051712 0x55a0c8ca810ed6 0x1dac64941df9c4a 0x8362718bd683ef) (w 0x1b0a130c03f0425 0x174a13ac11b0c42 0x19d44a342938882 0xd06338894a8617)) (q (w 0xf40ff82a30605 0x2c32151c6fb0e4a 0x1ce451a829f0542 0xc7c335803d0546) (w 0x2541638aec853f 0x81408b82aa8543 0x14bc1c58686822f 0x3440a842a38cd6))) (q (q (w 0xc8c0b486bb02a3 0x300c1818be3022e 0x1b8c367871b14f6 0x1ada1abc03d0cd6) (w 0x5a45c3436b812a 0x14621c5c1b1036a 0x6dc5a443a9895a 0x8844e543e3807a)) (q (w 0xfee003806c87cf 0xde2212c25307c5 0x18342f744278e72 0x11763c381570a3e) (w 0x642022c0450d81 0x29bc33584e101b2 0x646335803d01b2 0x166a230c3dd0a1d)))) (q (q (q (w 0x113a0f3c1db03ce 0x6dc181444f889a 0x11d601a807288db 0x152223dc51d02e1) (w 0x1c9c61e44858742 0x21aa263c1b7144e 0x255a271c8670c12 0x256a2c1c6670cd2)) (q (w 0x13844ae45938cca 0x1646ce459d9326 0xcce4ce83328b97 0x173627086690d11) (w 0x164a2e8c5b90b35 0x19944c145938cd2 0x71425545d78cce 0x18160e185d08957))) (q (q (w 0x35bc40684371035 0x257c33789908c1b 0x13842f645938b26 0x2c0464b882a8bdb) (w 0x19bc33989828c7b 0x19ee50485d48ca3 0x19f631a816f14f1 0x34da34acabd12d9)) (q (w 0x138440846b7844a 0x36f444646e99042 0x219406689588ddb 0x24645d489208deb) (w 0x1c5c3a7470f870e 0x94c3f64717840a 0x1cd6335895e8e4f 0x19222b6c17d0ad9))))) (q (q (q (q (w 0x242a39fc5350a62 0x18bc4344743836e 0x91c23a4745909e 0x255c336895a88eb) (w 0xd408346518ca2 0x1d5e011806c8ea7 0x2f2350c2250d41 0x67415d4767810e)) (q (w 0x1cd633b8734833b 0x8123bfcb031309 0xd146cb478d937a 0x1ece1718ce08f63) (w 0x1eee16c826505f5 0x7ba3decc1f0ba9 0x16ce01a81c30b66 0x1fb23e1c5510a4d))) (q (q (w 0x216a3e7c63304ba 0x23c39e47d58282 0x19b444447e584a6 0x5040a487fc8fef) (w 0x22660c38526901f 0x233e31a86331b9d 0x132a1d4c4350751 0x260221ac4cd1882)) (q (w 0x261a49fc98d0cce 0x160e2c1895f0ce6 0x25064c0867312b1 0x250e4c6866912b1) (w 0x25161a1833f1a9d 0x253649a85a1126d 0xd461a983511a75 0x2676445862d1105)))) (q (q (q (w 0x254444d891914c9 0x261c2708956935f 0x275e06e86c0937b 0x275a0cec19d0189) (w 0x292442949d781b6 0x94c726873c93c3 0x284e09688529413 0x143a3adc1b70eb5)) (q (w 0x1a122b7c1b70ade 0x76c0b24a1f94c6 0x22243198870948f 0x18cc31888d694cb) (w 0x235c62488dc91af 0x29be0b78de691af 0x311c47b86751305 0x29e633689869307))) (q (q (w 0x29f6428812d10e5 0x2214560c12d10c5 0x2ba609688689593 0x2bb64ae862f11a1) (w 0x2c0647c86751309 0x2c36442867510e5 0x2cbe09681350ff9 0x221a59ec1351031)) (q (w 0x19ac4794b339666 0x19d433388fa9693 0x2e166eb888c9697 0x2e2647a81b71301) (w 0x2ed6470862f1325 0x2eee44286671119 0x2ef60ad815f04a1 0x2232597cb2f1671)))))) (q (q (q (q (q (w 0x6dc5a14b3996ba 0xfa61f488f49687 0x2f1649b82271019 0x2f8e1048c45186d) (w 0x22223e7c6710f9d 0x1cd452e4bef8ce2 0x297629d81648e6b 0x2a22467c8cf10e1)) (q (w 0x2642602cd3b0cd6 0x23da616c6710cd6 0x30b661688fb0cca 0x1b41ff802508a1) (w 0x4d44064c2f80e6 0x19a44084c3d90f2 0x4d43744c419042 0x2432623c76f0a1e))) (q (q (w 0x23da624c841028e 0x20ba626c66f0cee 0x256a627c1370262 0x313662688eb0ce2) (w 0x20b2629c1371b61 0x262a62cc8370cee 0x20f262fc8db0c5e 0x210a637c82b0c6a)) (q (w 0x2b9a639c8370cde 0x4d409887fb0486 0x4c409688229927 0x59264ccdb5192f) (w 0x1fdc4424c9b92d2 0x33063398db68fef 0x1ff2664c95302c9 0x33866ca8823028a)))) (q (q (q (w 0x339e121824d1935 0x1fea679c1351b65 0x33d667987ff0262 0x33de49680431021) (w 0x204467b82270405 0xab46fc4cf792b2 0x344e2708c769a1b 0x51441b84e1108d)) (q (w 0x4ec4324d2d8dd2 0x37c18b4d359082 0x24f44a6868a9adf 0x41c248808a9ae3) (w 0x1ac41e44d8d8202 0x366612183809b2b 0x2d226cec3491a71 0x99460e4b499696))) (q (q (w 0x2f9c2e386489b3f 0x33226d2ca69138e 0x86a6d8c34b0692 0x345c64db38a4a) (w 0x175c53c89909b6b 0x5f42928c248baf 0x136c2fe8c5094f3 0x2d244c34c2589b2)) (q (w 0x334c3f94b499696 0x110411384469697 0x154425140418082 0x17f424c855a888f) (w 0x36de5e984a08aa3 0x2efc1d88b070bfa 0x18b447c4dbd8a7e 0x13461c4dcf91e2))))) (q (q (q (q (w 0x23ec27088ea9bb3 0x379e1cb84c29bc7 0x1cae0ad872b0fc5 0x1c523f1c2d716d5) (w 0x25ea065c4ed0196 0x263a38ac62b0c5a 0x18c423d4b6b8c62 0x24e421c881c88f7)) (q (w 0x26345d289889bd7 0xec45838db69bdb 0x2614020898a9b6f 0x37be47c8993103e) (w 0x37ce27189e310c1 0x37f647d81b7130d 0x262a285c50b0855 0x25f44c2877f08f6))) (q (q (w 0x11ee47c8993131e 0x15b26dbc53f1b6d 0x2dac4be456d82b6 0x14e42a947158e2a) (w 0x2dae6f6898a92fb 0x22ec4b0866513f5 0xf2445f8d391512 0x12826f6c2631936)) (q (w 0xc2c4744e098762 0x2b864ed8ae08617 0x2b82515ca2b093d 0x8642ea4e198abe) (w 0x38a61d889d49c47 0x31dc0b885691c8d 0x38ae21b866b18ca 0x1a1a6cfcd9f1a9d)))) (q (q (q (w 0x2b143ef8c670c72 0xc6c23687290e4a 0x924395838104a6 0x16840db8e2b1b3e) (w 0x37ec29f8071110a 0x2234335887f10ee 0x1ac444586b3110e 0x3342715c7830bce)) (q (w 0x27ec63b89db0cfe 0x334621b862d0abe 0x222c6688e2b1105 0x19ac35988870d62) (w 0x4c46fd888d10e6 0x34366868d5a9c57 0x1ebc5ae8a3b033d 0x343428d852f1596))) (q (q (w 0x22142d08e2b05ba 0x21fc436887700e2 0x222c6688883086e 0x19ac35988870d62) (w 0x4c46fd888d10e6 0x307c3aa83809ab7 0x1f342b686491b02 0xafc16684e90f5e)) (q (w 0x18ac5d28c7713b6 0x220c6ad888915e6 0x10dc358888b19a2 0x33cc3ff86b3110e) (w 0x21dc0558dfb1932 0x21cc446866b10da 0x4c46e1813110f2 0x2a46de82b68eab)))))))) (q (q (q (q (q (q (q (w 0x183c31c8de49ab7 0x1a1451c843f033e 0x1f7c28c8a3b16ae 0x1e8c5658a530f5e) (w 0x18e62d0866b0a5e 0x18e428d80a91b6d 0x21dc43d8bf30dda 0x222c446887f10da)) (q (w 0x18e60388885110e 0x1bbc363821d02e5 0x148451d8a390f12 0x5c453d87af0fbe) (w 0x6dc31c86e313b6 0x179c03888850b42 0x21fc4368dfb0532 0x221c445888d0cd6))) (q (q (w 0x369428c40718a7e 0x174a0b9ca1914a6 0x5cc274851518c6 0x36042b483810432) (w 0x1ebc3e6856d0c92 0x276c15f82d3059a 0x2224579862b174a 0x21b443b8dfb00e2)) (q (w 0x222c258888d0cd6 0x1ac43598c99110e 0x2ac09888730eaa 0x10ac37687c680e3) (w 0x146c6f0839f163a 0x221c11585c31c1e 0x1094395422b8c5a 0xe0418d822b110a)))) (q (q (q (w 0x1e0c0268d9f0492 0x294c5af82bf1112 0x28645348ae115e6 0x220c316855f13f6) (w 0x326467987ff00e2 0x222c25886b3110e 0x223433587550d62 0x21cc0558dfb03e2)) (q (w 0x2bea038c6ad0262 0xcec3ff83810dba 0x22040558c9919e6 0x27ea115c0710262) (w 0x1ac4443888b15e6 0x370c44686650d66 0x33c4444822b1106 0x8ae09880711bf6))) (q (q (w 0x22240c384771719 0xafc4468dfb174a 0xb8444584b100e2 0xd8a166c1310456) (w 0x2224169cd970a4e 0xce425882cd174a 0xb8416e8d4f1116 0x223411582bf05ae)) (q (w 0x1ab403881311bf6 0x2b9c1a48c9880e3 0xb3629282ce8457 0x2d746ad84371065) (w 0x7fc37d87af106a 0x86415a81b702ce 0xb341c08265107e 0x211c6fd822b15ce))))) (q (q (q (q (w 0x1c43598841105a 0x30ca115cc990f06 0x20d470586870aa2 0x1ca43928b450fbe) (w 0x29e441f85a108da 0xad41c082530636 0x8ac0be82490576 0x210433581350ff6)) (q (w 0x1c46fd882d108e 0x20520bec6b30d62 0x2a2457a81650082 0x21a2115cc9b1a76) (w 0xb3e4c589850196 0x5c4688851b1c2d 0x94c1514425836e 0x2f7c1f187df0f3a))) (q (q (w 0x38fc0be42a393b6 0x11b61aa838082fb 0x117223bc0a1005d 0x55451c82590b42) (w 0x15ac712872105aa 0x1f7c3df86490ad2 0x276c5ef81730f9a 0x21143158609174a)) (q (w 0x20b442388411086 0x30b441c88271062 0x22f452e8e0e8aa3 0x1bbe1a4834b0c73) (w 0x1acc3588e3f0aa1 0x37ec038853f02fa 0x174a2a8c29906da 0x96422e47218f7a)))) (q (q (q (w 0x1c409a87fa8e4b 0x1ac453c82cc8e53 0x145c39042cd8d66 0x9cc1a483810432) (w 0x4d43fd878315ce 0x129c31589db0f5e 0x15b442186b1108a 0x209c2a88dfb059a)) (q (w 0x20b4423866b1062 0x325c03886b31082 0x304043826e859b 0x1d5601780a105f6) (w 0x127c0608487156d 0xb323dec0a105f6 0xb3c47c42cd9c7e 0x32c47442cf9326))) (q (q (w 0x251c4a48859129e 0x38940fc47bd8f7a 0x2f9c110821d0fbe 0x18ac304842513b6) (w 0x211442185a1095a 0x20b44238841107e 0x37ec41c88271062 0x8641c041f99692)) (q (w 0x1ef42528754884b 0x1ac40be856d03f2 0x154425286b3059a 0x157c590417d80e2) (w 0xb360508c3483f3 0xf5c1f78c471021 0xe040f381648aa3 0x2f8460e86ef04ca)))))) (q (q (q (q (q (w 0x2864668880d0aa2 0x2084403862d0cd6 0x205c40d8815103e 0x7c43598dfb026a) (w 0x15460be86b10e52 0xb362fe82cd005d 0xe0412881db0bbe 0x15b60f88c1d0dde)) (q (w 0x12942b684770339 0x2cbc35987290aa2 0x9440ed85de833b 0x38720edc6ef0702) (w 0x14a459781db02b2 0x7c40be86b3033a 0x30741328ae6833b 0xe3c2d58bcc83b7))) (q (q (w 0x184416a871f0dbe 0x1f344f18ae10c1e 0x276c3d7855f182e 0x3224310438f8c5a) (w 0x6441c78837094a 0x62c12483810636 0xdb414c878303b6 0x2f7c41888271072)) (q (w 0x20f431686e30d9e 0x1acc420866b108a 0xefc2cf8e0e871f 0x18244fd864b094e) (w 0x210429488430abe 0x325c3598783071e 0x276c3d787cd0fbe 0x211441e866b0c5a)))) (q (q (q (w 0x209c418882d108e 0x1c46fd81f11072 0xe3e0ce86b102fa 0xefe60e82650c71) (w 0x19ea23bc78317c2 0x11da2a8c62d0abe 0x924236447783e2 0x30ba236c15b02b2)) (q (w 0x7a456383ef0dae 0x7ac166859883d3 0xefc121838103ba 0x7c423b846d183a) (w 0x30720cec19d071e 0x71c2ef426f84de 0x9bc0af82850702 0x7c40ce8529183a))) (q (q (w 0x1c74151419d82fa 0x18b4151c5a10492 0x1e0c422884103b6 0x37ec39486b10d66) (w 0x20fc423882d1692 0x5f4038883d033a 0xb36359884083b7 0x210c318851d02e2)) (q (w 0x20f40db8c9703b6 0x1c44168847107e 0x205a0edc17d033a 0x23c44bf89770082) (w 0x16846d3404192f2 0xe3e41088191036 0x276c3d783bf826a 0xe0410c80410c5a))))) (q (q (q (q (w 0x1acc1158def0696 0x2d243588c1d04ca 0x201c1f188188457 0x1ebc10c83be8adb) (w 0x15b21dfc62d13b6 0xefc1c0831b026a 0x1cac6f782530c5a 0x8ac35986b10082)) (q (w 0x10946d340419692 0x276c1f187af0636 0x2a244b085a10c5a 0x59464d8af51a76) (w 0x307412982651b2a 0x1e0c5f0822b9692 0x5f46fd80410d66 0x2cbc020c1db033a))) (q (q (w 0x25dc0658860877f 0x32e4bc88f112fe 0x4b443183e310a1 0xe0418d80cb0c5a) (w 0x1ac411582cf0486 0x11b460e82530d66 0x5f46fd8041077e 0x2d72020c19d1692)) (q (w 0x25ec4bb807f0a2a 0x1f7c3d7897912fe 0xba115c21913b6 0x323a167c4a50f6e) (w 0xefe4c489811186 0x300a212c5a11b15 0x1b8c53d8a270222 0x10944c38dfd11f6)))) (q (q (q (w 0xb3c1df8da713c6 0xe0423d82190456 0x9bc12983490d66 0x1f343d781f1183a) (w 0x1c545ef87bf13b6 0x6746fd8b490d62 0x76e02081db02fa 0x175409685171be5)) (q (w 0x1f343df83bf0abe 0x8644ed8bdf0f5e 0xe0438a8ae90196 0x94c14286b10d66) (w 0x1040ed8c1d04de 0x5f40ce8b491bf6 0x32e2208b5c8083 0x1040388e3f1049))) (q (q (w 0x676359888682fb 0x11dc6cf82a31109 0x221c0fc87ff0f06 0x18b44ed87af0d66) (w 0x20946fd86b11116 0x21cc446866b00e2 0x76e020817d1106 0xe043e581e910f9)) (q (w 0x367c60e824304a6 0x2d5c3ff888508da 0x1ebc3ef86cf03f2 0x222c31689db0dc6) (w 0xc9435988870d62 0x37ec0ed884909da 0x22343358071104a 0x1040be888310e6))))))) (q (q (q (q (q (q (w 0x221c16789fa83b7 0x1ac44458af30d66 0x22343358071104a 0x220c6fd81db1112) (w 0x106020887302fa 0x28ec51c819f0a21 0x2b2c53d87af0fbe 0x6dc2d08e0b0f4a)) (q (w 0x343428d8525107e 0x20e46fd82990a7e 0xb844228831104e 0xb7416b8ae7039a) (w 0x210441688470cd6 0x1c402082df0d66 0x88400d819682fb 0x1844369815702d6))) (q (q (w 0x305c32586e10e8e 0x1f3425384ad03f2 0x276c5348ae10f5e 0x5f441e862d0abe) (w 0xafc6fd86b31082 0x211441888271072 0xb5c57381cd05c2 0x20b4423866b05ba)) (q (w 0x6e038804105be 0x1a1c712872518c5 0x276c3ef8609061a 0x19ac3158bdf0f7e) (w 0x55c631879882d7 0x28e42d0816a82fb 0x157c2b5817d0642 0x12b43e687df0c96)))) (q (q (q (w 0x21045d289db094e 0x210c31586090d66 0x20e415f8dfb0036 0xb844228831104e) (w 0xb7416b8ae7039a 0xb7c41688470cd6 0x6e35680710082 0x2f9a020c34111d1)) (q (w 0x1ac4422416b8b42 0x65e16f8e3e82fb 0x207c0cfcb0f1b35 0xb7c358897110d2) (w 0x1c4096813502fa 0x67c3fd41db8036 0x19944ed87af03f2 0x6c6fd8cf11086))) (q (q (w 0x210441e862d1076 0x26b20f4c0710d66 0xb4c42186650c12 0x2e3400683fa8457) (w 0x324c5738035030e 0x9a46d9820b0e56 0x82e64b81350ff6 0x1b740ba80130569)) (q (w 0x5d619d83810f06 0x2e9413a84a519ad 0x18243158175057e 0x18dc10588430cca) (w 0x4d43fd88471076 0x8ac5734175992e 0x7a415f82d705ba 0x5d441e862d0abe))))) (q (q (q (q (w 0x325c19d86b31082 0x1c46fd81f1108e 0x5d60ed86370036 0x34e40f4c6651511) (w 0x8ae42f81648417 0x9be2ef81c304a1 0x366213ac9f116b9 0xb7c67842858672)) (q (w 0xe3c5f0826e8547 0x1ebc0cb8529102e 0x1994359821913b6 0x208440e8d9b0c56) (w 0x4d416f8dfb165e 0x6c0ed81750546 0x65c0ba426f83e2 0x366c3d78e22832f))) (q (q (w 0x217c28b89db0abe 0x37b41058c9b12c2 0x37ec60e8263117e 0x18dc38a801b050a) (w 0x9bc0cb8be10d66 0x5d416f812d0546 0x262a0bac01b03b6 0x5d20cbc81f0526)) (q (w 0x38fc44141758d5a 0x18ac4ed87af03f2 0x1acc35888871116 0x22343328dfb0ffe) (w 0x209416f8cf11112 0x76e0ba801b00e2 0xb7c44082b31669 0x82c35681da8417)))) (q (q (q (w 0x1c400d8175104a 0x1c631689608037 0x5d63fe844110c9 0xba0edcb5712b1) (w 0x6c30a820b814e 0xa16053861484df 0x16fc2de84091c29 0xa8e0518bc88527)) (q (w 0x2572167c04917e9 0x296426589550c5a 0xd0669685190eea 0xd044ed8d2d0fe1) (w 0x198422c85fd0aa6 0x279c2508d91094a 0xaf4359860d005e 0x38400780110e6a))) (q (q (w 0x2c6c08f81230192 0xb8416f801b0146 0x18b44c2434184de 0x10962fe855687f7) (w 0x9bc16f834119c1 0x48a1a0c01b0546 0x6c1b080a7167e 0xa8c1a0826f05be)) (q (w 0x7b46fa426f8036 0xd860f8899a8683 0x339a13ec14b04f9 0xd1c1a8446d8492) (w 0xc1601e830486a3 0xc22183c03d060d 0xf41814309807a 0x11de01e8a268607)))))) (q (q (q (q (q (w 0x2aba23dc9610db1 0x143420d45118c66 0x836283820c8837 0x316a2b6c6731771) (w 0xf426345bd807a 0x16ce12385b2898f 0xd7a2dfcc93189d 0x53466d435f8a62)) (q (w 0x44e01e81128a63 0xe2a1f1c67507c5 0xd9433e438b829e 0x1886339875a8c2b) (w 0x300a2b7c6770add 0xf45aa4631807a 0x53e0a78b868c73 0x5e233dc3650e2d))) (q (q (w 0x18b44f54179807a 0x1b4e31a8b4e8cfb 0x13ba1dfc62d077d 0xda408b44ef807a) (w 0xda63378434822f 0x64221ac62b08b9 0x1acc2fc41918a0e 0x1a963528be288bb)) (q (w 0x16ca1d4c5090751 0x143466045098686 0x188601e86208b67 0x2d0a283c5070bd9) (w 0x24fc1df45ed8cea 0xda62868368877f 0x25e2286c4390839 0x33821dfc98b077e)))) (q (q (q (w 0x6c1378e330cc6 0xc5236bc01b0546 0x37c19d811f055e 0x9bc36b82df19c2) (w 0x6e00d82a30036 0x31ac6f4426f8d5a 0x210c338882c8daf 0x20fc33a882c8dbb)) (q (w 0x201c33b88108ddf 0x1c7612983048e2f 0x6dc5c482271031 0x2b845d28e068e3f) (w 0x2234093886a8e4b 0x1cae1a483808e53 0x25823aac3390fc5 0x25d44b689691a96))) (q (q (w 0x259412988bf116e 0x147457c475b917e 0x1c943cb47998b42 0x7143bc472595c2) (w 0x1c945b547978672 0x26cc32982b48e4b 0x2632329c7af04a6 0x19944c947a58cca)) (q (w 0x25e411388168f6f 0xbf64f382fc8f7b 0x33123e3c1311089 0x326c45d864b0abe) (w 0x194c6d347cb8e2a 0x14742af85a1118a 0x23d447988f10c12 0x194e01e88fb11ee))))) (q (q (q (q (w 0x192c2ea83e70b9d 0xf9e2af89a3134a 0xedc33084250579 0x48c6c88cb5030e) (w 0xe72212c0a7050a 0xc44fd487b9952 0x230e443888b1106 0x842310c2530c41)) (q (w 0x2fbc43941cb8396 0x20a416f819e918b 0x279c142419f8262 0x4d40cf880291d3) (w 0x21bc45c812d109a 0xbc137807911d2 0x2a40c38b8c833f 0x67c1378c369007))) (q (q (w 0x9be1248380833f 0x25c2437c6610ab1 0x2afa3adc8bf0eb6 0xc4a3cbc797038a) (w 0x1f2a45cc2b5040e 0x2bd46628a890f32 0x6fc69c83c91936 0x2a7c2eb8e0d035e)) (q (w 0xb5c1bf82dd06f6 0xb4c3f142d7857e 0x1ab41348cf106f6 0x259422087f88f33) (w 0x20543ad897512d2 0x8dc45c8797117e 0x1ab410c8231047a 0x1e6438a85290d66)))) (q (q (q (w 0xdf4048475b8702 0xdf60cf875b0123 0x1e6435986ad05ad 0x1b6216bc19f06fa) (w 0x60c15a8d8304c6 0x223c0df8e0c86fb 0x14dc1be837f06f6 0x67c35982d71c92)) (q (w 0xf432988f885af 0x16840cb437d8e2a 0x1fea0cbc993130a 0x262a329c13119e6) (w 0x2a144614197832e 0x2c9c1c7475b9b8e 0x9d44bb438f8abe 0xefc0cb838f12fe))) (q (q (w 0x2f7c35387bf158a 0x65e38a8c2d06fa 0x177c10380a90575 0x14a410c8253032e) (w 0xbec329875a832f 0x30b40178285032e 0xb5c35986ad06da 0x2c9a0cbc19f047a)) (q (w 0x157c6ba8815158a 0x11ec1e48c9b02ca 0x7c41328d3b0e1a 0x8dc11e82310432) (w 0x11ec31683c884eb 0x8dc118826504ea 0x9d417d8cf484eb 0x8f40cb802f050a))))))))) (q (q (q (q (q (q (q (q (w 0xb5c0cf86b30d5a 0x2460cf80910702 0xb5c6668e3f19e9 0x14dc36c8265047a) (w 0x60c72482b51b06 0x24604886b3033e 0x65e416813110e5 0x9d6025805519e9)) (q (w 0x67c1bf8181042a 0x852048c09105be 0x36ba142cb411a42 0x51440442b5989e) (w 0x7fc35b820486fb 0x238c0a3882c871f 0xf2613d8c62877f 0x272a23dc9b71219))) (q (q (w 0x27ec6d385d5087e 0x1ebc2af89a3134a 0x177e5348b5f13b6 0x240a329c4370835) (w 0xdf441746b78ce6 0x1c361f78b1e86fb 0x243a38aca1310e9 0x240a3adc90b0cda)) (q (w 0x21223cbc8e30cee 0x1c543ccc141026e 0x1f2e27b84d68e2b 0x23fa3f1c9b91211) (w 0x223e4858903115a 0x22b647a867712b1 0x106a084c2870211 0xeec2a647ad8f5a)))) (q (q (q (w 0x22fe35589129173 0x230e0a481470ff5 0x24fe44285b310f1 0x13f24a4c46b005d) (w 0x203c6b4499b95a2 0x2f041fc87dc9347 0x1dac308860f0a32 0x2f7c3618ae10eea)) (q (w 0xfe6270862d13b6 0x1f764408137120d 0x26b6530831f0321 0x35424dcc4a5093d) (w 0x279e10a82170342 0x2f4a4f5c487017d 0x6cc0ab497d92fa 0x6ce48a89350e8e))) (q (q (w 0x31423cdc1af0f35 0x27c656887f30fde 0x2eba509c09b009d 0x1ff2234c39708d2) (w 0x2c6a0a1c1390286 0x2945c04a27812e 0x29e602d872c94bb 0x2fc062828d0119)) (q (w 0x2abe31788d8950b 0x257a3d6c7ad0b65 0x2ade4c3893d0b66 0x27420edc1db12ad) (w 0x4ac3fe49d18022 0x2ea44424abf8266 0x132a563c87d10f2 0x2b1a574c11b01b2))))) (q (q (q (q (w 0x18b44994af9933a 0x28044854afb9276 0x232431a89089403 0x2c864e88a2e961f) (w 0x2c9e406814911fd 0x244a59ac6351751 0x4dc4854b3f8292 0x2d3e09b89029687)) (q (w 0x240a3d6c0d90f59 0x4dc48949d393a6 0x2d3e5a7887c96ab 0x21ca5b5cb431109) (w 0x29642d94b87826e 0x2f7c5ab8c5e9773 0x46c52c876b0fbe 0x20bc093887497a7))) (q (q (w 0x4bc4114be390a6 0x1dac5da8bde97df 0x16cc17f8b5697e7 0x2d143b787df0b1a) (w 0xf46ba8a1913b6 0x240a601c11b0b42 0x1bf418f876b0b66 0x206260ec477098e)) (q (w 0x242c0a48c2f9822 0x32402a8c37183a 0x26c091811f007e 0x51c5874c1d8236) (w 0x30444194c3398de 0x30d647f8b27028e 0x76e481831f03b5 0x10dc3f4cc750fd1)))) (q (q (q (w 0x311e08d895903b6 0x2d5a62dc1371119 0x4dc44384370fd2 0x14623f4c11b063e) (w 0x21d421b850f14b6 0x46c1ee87e9121a 0x26123f4cc4716d6 0x11844434a5b955e)) (q (w 0x28c42d94aaf92b2 0x28c65658a5907ba 0xefc0a48c11100d 0x1c9c1b74c6f91c6) (w 0x28521b7c11b007a 0x2f7c22c879d153a 0x21ac095888c8e4f 0x31d629b8df0953b))) (q (q (w 0x323e1c8839309f9 0x277c0a38c11107d 0x325e22c8b349927 0xbe401e87271755) (w 0xf7408947278236 0xdbc31789850efe 0x20ba3bfc11b05f2 0x46c62b8ccf0136)) (q (w 0x132c0648dd49937 0x303464b897e9953 0x2cfc4104c97927a 0x21c431a8ac6967f) (w 0x1c041024cc19106 0x1c0608d816f0c6a 0x16961d485a508c5 0x3214292840d1335)))))) (q (q (q (q (q (w 0x1b3c38e86029337 0x13f43f58483091e 0x13742cf840d0d16 0x1a2a38ec2f90e6a) (w 0x294c06d860f0b4a 0x2b1c1b785071502 0xf42f38bdf1432 0x169608d888510fe)) (q (w 0x108401f84751a9d 0x13f43b684070ec2 0x1164241839f0992 0x1eec24f84a10f66) (w 0xf742d28a8b0142 0x1404442888b1b5e 0x1cd46828d2b063e 0x4dc08d84dd05f2))) (q (q (w 0x18b466b890888eb 0x16cc3b58bdf152a 0x21d4485891101b2 0xf426e847511fe) (w 0x46c35782f90e6a 0x1ece52f830688eb 0x2baa3f5c0d915d2 0x294c06d860f0752)) (q (w 0x28641b785071756 0x21b443c888b133a 0xf418f87eb10fe 0x18b46004a5f8236) (w 0x21d4488890915d2 0x10042cd81af14be 0x116424184fd081a 0x137423a899b181a)))) (q (q (q (w 0x297417c8735007a 0x29745a7811b0d5e 0x2d5444644758d66 0x11d6359847514ba) (w 0x300647f831f1ae1 0xdbc2d9831f1215 0x46c01e8bdf0ed6 0x300e1ee8c02999b)) (q (w 0x233266dc90d1216 0x21ea673c62f084a 0x46c368487b957a 0x33ce22c887a8da3) (w 0x2c5e1b78ccd162d 0x2e02074c0e91641 0x270c3444b21814e 0x18b448449c3860a))) (q (q (w 0x270c18f8b819222 0x1dc452c86cf0fbe 0x3122666c0d915d2 0x168422c8d0d98f2) (w 0xea45384d219752 0x14cc4508981130a 0x343444348a18d16 0x22845d485a108b2)) (q (w 0x1c3c66d831f0d16 0x2a0452980d91802 0x2f7c50c8b170e76 0xbe439a803d0dc6) (w 0x339c57d48a18236 0x106a538cd051276 0x1f7c24d8a9b073e 0x10dc3688b5708b2))))) (q (q (q (q (w 0x343662f8a5b19cf 0x34b618f84dd1642 0x2a2c52d8bd308c1 0x10dc31d4461807a) (w 0x2214443888b0b42 0x29c469687e9026e 0x137445082f90e6a 0x109431d87e894e3)) (q (w 0x10dc31685a11212 0x2434488890b152a 0x13744508a7111fe 0x319a212c2f90e6a) (w 0x1f9c4ed8ac50c7e 0x25744ab8c470fbe 0x1094496895903b6 0xbe439a803d09ba))) (q (q (w 0xdba0edc11b08ea 0x2b1a067c325019e 0x29041c0442595d2 0xbe409a880d047a) (w 0x9940c18cb08c77 0x5c461b81af0c76 0x180c28d85270a5e 0x21e457484590bfe)) (q (w 0x2f9c18d860714ba 0x253449b89351ae2 0x1e743b582f91262 0x46c01e8bdf1502) (w 0x21040478c068a5f 0x1c9c63c849f0602 0x16cc4c588db08b2 0x1dac1ee8c031752)))) (q (q (q (w 0x18ee08d803d17be 0x20fc4f7809b1725 0x26044c2843718ae 0x294c3b180910c76) (w 0x18ee08d803d1432 0x6ea31fcc03155d 0x1be43188119008e 0x118c3a4808300fa)) (q (w 0x129c1ef83d90646 0x3642878ae90322 0x26144428c770752 0x18ec31f89631302) (w 0x1dac529852f0e1e 0x2f7c50c86db0d9e 0x1cd401e85e70dc6 0x29ca03ec11b05f2))) (q (q (w 0xd7a041c11b0122 0xf0c0c98d1f114a 0x1f7c28c85cf16ba 0x168451887750f5e) (w 0xc8419184370a7e 0x34345108c5f14b6 0x1f4041811b0122 0x11d417c873509ba)) (q (w 0x190c632407d83b6 0x46c21b8c7702d6 0x20c0488aec8107 0x24b44ac895d12ae) (w 0xf426e81db00fa 0x46c23a82f90e6a 0x6ee4e8811c80fb 0x221c62481db8136))))))) (q (q (q (q (q (q (w 0xf9644b83e48a5f 0x18ee44f83a91395 0x157c4d289d702ad 0x13241c283e50c76) (w 0x14cc06e8c0d08b2 0x46c2d485ab0c22 0x21d421b8c9a87cb 0x14bc1f284f311fe)) (q (w 0x1a2c34480c901b2 0x1dac371873b06de 0x294c3b18bdf1502 0xf45348b5f1432) (w 0x1a0464143e58236 0xea45ed84a718c6 0x24242af843718ee 0x225447f88fd121a))) (q (q (w 0x1f341f2831f0642 0x28644ed8a530f5e 0x205a1f2c11b007a 0x24240a487e3059e) (w 0x1cd41f28a210c5a 0x76c42243e585f2 0x26b40a380c91116 0xc7c01e8bdf06de)) (q (w 0x2c844e044f38236 0xf9448884f31442 0xbe439a84dd1336 0xf9603e858108ea) (w 0x1dac60684591951 0x13ce08d803d17be 0xea4297c4a715d5 0x220c43c886d19a2)))) (q (q (q (w 0x36c279888710fe 0x116457484cb0992 0x2f7c3b584dd181a 0x1f44cd8a1914a6) (w 0xf417c873508ea 0x4c441945338236 0x12bc575463b90f2 0x333c04d88450952)) (q (w 0x132444580c901b6 0x303422c8ae90996 0x46c49d896f114a 0x24ec4c5843718ee) (w 0x28643b587630a66 0x1cd401e84dd17be 0x12a608d847505f2 0x266c25480911441))) (q (q (w 0xf9608d807d07ca 0x318c344827b0c95 0x148c2a5818d1396 0x17542538a870dca) (w 0x10dc6688bdb0752 0x1ebc3e68b5f0866 0x276c5348a8114a6 0x179c26e8bdf1432)) (q (w 0x160417c8735007a 0x24b444d89511232 0x1f44cd89550abe 0xf944ae847512b2) (w 0x266c4aa862d0236 0x1f603e83e512ba 0x2a043458d211301 0x32d20c6c11b17be))))) (q (q (q (q (w 0x16840a3883f0136 0x336c18f868b031a 0x46c01e8bdf1502 0xf9631f8884831b) (w 0x1dac5408c01031a 0x137458b8bdf01b2 0x11d417c8735007a 0xf920c6c99b0236)) (q (w 0x300406480d91baa 0x2a043b584dd162e 0xbe439a847517be 0xdba1f2c11b007a) (w 0x23fc43c831f01b2 0x1cd426e84f28953 0xf0c24244af85f2 0x6bc18182790ace))) (q (q (w 0x11f42cb859b0a36 0x103418f8c770a0e 0x221c43b83d707b2 0x132427e888310ea) (w 0x137422c848315d2 0x18dc17c8735007a 0x12bc2548c0d0236 0x1b3c3b58b5f07ca)) (q (w 0x6343718bdf14d2 0x1cd401e85e709ba 0x46c03e847505f2 0xd7e1e1835e831b) (w 0x30dc5ab8d411891 0x44c52c81b70fbe 0x46c17c83dd0b66 0x293462443c39926)))) (q (q (q (w 0x29c28d8a1487cb 0x1164565849f1766 0xf945ab86d10fbe 0x30da1f2c2f907ba) (w 0x121608d822515ee 0x12140a38c1d107d 0xf0c06483e51302 0x339c48543c385f2)) (q (w 0xf0e61a83c3121a 0x1464633819306bd 0x10dc3ba87af16ba 0x243448585a11462) (w 0xc84191889511fe 0xf0c1afc11b063e 0xbe439a86370a7e 0x1216673847a87cb))) (q (q (w 0x1624633839f198d 0x2a6c5658ac50836 0x168421b87df0fce 0x2daa257c3dd16ae) (w 0xd7c1f28d05090a 0x1cd426e853f1336 0x1f431b847505f2 0x24cc31a88cc87cb)) (q (w 0x25dc31a88d8890b 0x148e18f8b0e89e7 0x14ce2d08a1f0b65 0x375406487b30995) (w 0x13741e1859b035e 0x116423a82f90e6a 0x120c27e8401081a 0x2c84291811b181a)))))) (q (q (q (q (q (w 0x1f8a1e1c3e5031a 0x2b2c20d85890a8e 0x168421b87df1536 0x2dac1ee89b716ae) (w 0xbea291c2f90e6a 0x233c15a854785ce 0x165c0d785fd0fd6 0x13f420684010b36)) (q (w 0x148c60684590906 0xf940c6807d09ba 0x1cd423a83c31a0a 0x298c2d9452385f2) (w 0x376c3f5464396ae 0x2dac60684590fde 0x21d406c871d0c86 0x13742918907121a))) (q (q (w 0x11d41e18d05191e 0x159a291c2f90e6a 0x11f427e83a107ee 0x1fa456887ad0a66) (w 0x179c26e85271216 0x242447e82f90e6a 0x21d406c890d086e 0x17f42a38c4e88fb)) (q (w 0x11f460687ef18a2 0x21d448486351192 0x148c18f8321120e 0xf9464783c31a0a) (w 0x1f431b8475031a 0xf0e5308190831b 0x146c36786210c01 0xf742d9856f0ee2)))) (q (q (q (w 0x357c44343e581b2 0x25e431a88da88fb 0x1f4358818c8a47 0x159e4e887b4831b) (w 0x101c2078add13a6 0x634606848309fa 0x322a03ec07d0d62 0x32e4446418d8236)) (q (w 0x15be03e8913026e 0x132c42380c903b5 0x18d45ef876b028e 0x25fc26e8b2111c2) (w 0x303422c8c5b0236 0x257c17c8735007a 0x76e2b7807d1226 0x2f7c05086b11769))) (q (q (w 0xe7c3b588470942 0x22343d6850f0262 0x10dc4c383dd1972 0x1cd401e84dd1336) (w 0x11d44c6895f05f2 0x46c0ed807d127a 0x3244e8812088eb 0x18d45ef876b0996)) (q (w 0xf426e8b2111c2 0x264a090c11b12fe 0x1dac5ef862d0d62 0x1164090888d15d2) (w 0x137423a897f181a 0x257c17c8735007a 0x1f608d81db00fa 0x1692090c12b17dd))))) (q (q (q (q (w 0x76e43a888b063e 0x2c9a23acb51162d 0x341404d81230092 0x3c2fe82bc8adf) (w 0x1dfa2d2cd9116ea 0x2a8c6a08a95063e 0x48c0648b170b4a 0x76a310c09b023e)) (q (w 0x30da0edcb1701b2 0x2ae412981670bda 0xfc05d82fb0576 0x22146d4807300ee) (w 0x305405087bb026e 0xbe401e831f1a56 0x17b608d862f0d6a 0x2ae412080bb1a61))) (q (q (w 0x18a440483e5186e 0x232405087bb026a 0x18bc2f6890b10ea 0xf9608d86b505f2) (w 0xf942f6c9c11221 0xbe439a862103b6 0x103c20384dd0ade 0x1224261899b09fa)) (q (w 0x2b721f2c07d191e 0x2d3c04d81230092 0x122464784c307ca 0x2c8c47f43e580fa) (w 0x28042578c488adf 0x1abc2b78c4706be 0x266c1f286370976 0xbe439a84dd0a7e)))) (q (q (q (w 0x12a21afc07d094a 0x1cd44968afb08ea 0xc7c3a143e585f2 0x94c4e18c370612) (w 0x371436787df00aa 0x132c510877114b2 0x47c09180c9162e 0xc2608d852705f2)) (q (w 0xf457c8ccd03b5 0x18b44bc41db8a4e 0x1cd418481da88eb 0x12408e41db85f2) (w 0x2b744e180c9023b 0x2f7c5308a81169e 0x240c4aa831f0c5a 0x340c1f281db12ba))) (q (q (w 0xf429387f308b2 0x76e08d82f90e6a 0x2bec26e8b5106dd 0x341404d88ff063e) (w 0x2f415e8ad68613 0x154002800f038e 0x48c0798c6b0bfa 0x26c2cb859b023e)) (q (w 0x122426182f907cb 0x21d42318a5e8953 0x36c29a860f0752 0xdbc2838a5301b2) (w 0x179c3f1862d1432 0x153a283c11b007a 0xbec20b88c9053a 0x2d7c129850f0a32)))))))) (q (q (q (q (q (q (w 0x18c415f876b14a6 0xfe45ef8a1914d2 0x21d448480d90c5a 0xc7c191889511fa) (w 0x6bc08d803d0a0e 0x17b42cb859b0a36 0x129426e83090952 0x130c200840d07ee)) (q (w 0xf945a743098912 0x137426181db0612 0x323c28082f90e6a 0x122427e8401081a) (w 0x22120edc35f00fa 0xb3c61943098f72 0x105e3578c4918ee 0x129401e84dd1186))) (q (q (w 0x105c40444a98976 0xf4254882f028a 0x1cd425284bb0ade 0x1f41af81db09ba) (w 0x76c25d82b505f2 0x7dc6c841db80fa 0x7de08d8a7317be 0x46c26584591b21)) (q (w 0x10dc3598c5e86bf 0x1dac3ba8bdf0a32 0x2440fb835f14b2 0x10e428c41f78236) (w 0x28640248a531022 0x3240fb892d15da 0x2444f7809b023e 0xdac50441f78236)))) (q (q (q (w 0x10fc54387490c06 0x181c30783e108b2 0x5cc2878ae90a32 0x24dc3b58a530646) (w 0x1acc5ef8a1906de 0x21e453988cd01b2 0x245444b893b126a 0x24427e83f7125e)) (q (w 0x323c24484c303ee 0x1cd403e84a503b6 0x46c26e803d05f2 0xd7e35981da82e7) (w 0x31dc3b5863f1301 0xf8608d803d17be 0x168421b8a310fe1 0xf8462f8a5b08c2))) (q (q (w 0x7dc048817306be 0x76c64784890986 0xbe439a807d094a 0x5ce08d84dd007a) (w 0x2bb463b86b312b1 0x13740488173125a 0x1f42528735007a 0x5ce08d82f903b6)) (q (w 0x21040fbc131110d 0xf86098887c86bf 0x5ce0ed86b102e5 0x26c6358c95023d) (w 0x256220bc11b13de 0x105c28c892d086e 0x2f7c50c876b14a6 0x24da20bc11b0d66))))) (q (q (q (q (w 0xe0410c824d0bbe 0x20341fc82bf058e 0xdbc09a831b0646 0x36444b8915007a) (w 0x21e449988cd0236 0x4621b7ca211276 0xf7c20c83f90542 0x64428783210646)) (q (w 0x248c4bc88db01b2 0x221c4c589671146 0x1dac530836f18ee 0x294c28c86cd17be) (w 0x46c01e8a211432 0x24b463b89588323 0x288420b86b30322 0x1cd401e84c30122))) (q (q (w 0x64608d84a505f2 0x20da150cc7706bd 0x1ac40c8436f87c2 0x1f42448c8f1336) (w 0x5ce0ed817309ba 0x2ea20c8c3dd1765 0x18b43f981db88b2 0x261c4c9897f0a4e)) (q (w 0x2adc2d28bf287bf 0x26c091811f0192 0xbe439a803d0236 0xf7c4898137111a) (w 0xf7e4af893d007a 0xf7c09b83e51119 0x140417c84dd0986 0x10344ba8c8f0d7a)))) (q (q (q (w 0x244c03e848909fa 0x51c42343df82e6 0x5cc48983df0976 0x1acc4c643df80fa) (w 0x13740488bb518ee 0x129417c8735007a 0xf7c03e8173127a 0x1f61ef86b10236)) (q (w 0xf45d48bd710c5 0x29c50a41738236 0x1dac0b943df893e 0x5ce08d803d17be) (w 0x2aa418e862d10d1 0xf861fd8976863b 0x1d121f2c3af1355 0xfee54a83f98282))) (q (q (w 0x5cc20bc7d51205 0x14dc29c8bf082e7 0xb3e16788c28833 0x28045d48a211702) (w 0x31ea21cc4dd13a6 0x13745d48965075e 0x12a6355807c88c3 0x836496820d10ad)) (q (w 0x28845ef876b02e6 0x149c1ef845901d2 0x1a3401e84dd1972 0xae20b9c11b05f2) (w 0x51c41982b9875e 0x13ec49888ff18f6 0x11845908a208a0f 0x141c21c809b0942)))))) (q (q (q (q (w 0x11640b9807d007a 0xbe465c852707be 0x274c15c8c7a87bf 0x5cc27d83df12a6) (w 0xae638a817380fa 0xf7e54581371529 0x116424f80a11429 0x1a3401e84248873)) (q (w 0x2ba4184442585f2 0x2841ef43098236 0xad463d83ad0942 0xc243b58bdf0fba) (w 0xf426e887b08b2 0xc2608d84f909f6 0x1dac21284390569 0xbe4346803d17be))) (q (q (w 0x4dc5c043df8236 0xc2429383df133a 0x1a3403e84dd1a0a 0x2d3c15c817305f2) (w 0x11d44c5417382e6 0xc263498c848573 0x13fa18ec2f90639 0x3214292840d1942)) (q (w 0x10961c8860a87bf 0x14dc29e826b0c01 0x10e65908c7b02c6 0x3ec56b8e0100ed) (w 0x10dc4434461818a 0x1c44b8447590f2 0x141e33b8ae880e3 0x129c5ed83710ba9)))) (q (q (w 0xea421b8c770abe 0x217442a886510c2 0x1dbc5eb820d10d2 0x276c50c87750f5e) (w 0x105c08d803d0cee 0x116424184ff07ee 0xc240748c0d1442 0x19e426e87150d56)) (w 0xbe403e81730b02 0x1d3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1769950939722170378),(13,1135013221251137583),(16,972888030699503764),(20,6126025544605040431963892701560870),(23,214),(24,10603716638),(25,8412710711340798935190),(29,66498447197157976588845200),(30,516155),(32,133055269781627),(34,122406174417886809864421391),(39,96217938968721),(56,136354878759031),(60,95663820357678),(62,76171292748756839694975035),(63,114852565094406983399596124),(65,2535603294400404419689997725720638),(72,136352395354206),(73,69518842685763405895426071),(97,1135009371282956318),(101,13577366650333239312401),(103,601676642526094800087486521373),(105,14942272563556993196059),(116,41210997042101471207199943871182372923),(132,66497856869826268782346380),(137,232760536037143348928926007322),(139,51513710416536266725746101328833404955),(141,95),(142,87421510402193),(144,85772108046367),(161,85771571175449),(167,247607957310063223078939590666),(168,14351864159359312584731),(169,1139545412208287850),(171,14905419600110310195234),(181,2535603293493636268002731140808766),(182,13208413748962376736809),(184,309520677302469799986300674090),(185,41210997074288818996776026833648353339),(186,1080949682140225564),(188,36876591353218939564146714),(190,106113073610776),(198,8377170021389375488166616009138250),(199,1094498968896454834),(200,109412398870107956041179215),(203,102265185828922),(206,106113476198430),(207,106115154427998),(209,594274090083935937876026572940),(217,2609467597515479623713346385846942370609037346),(220,10994520702001000833034),(221,972895727683584150),(222,10994736881380184383498),(229,8633913992795529773222),(237,63775190898208828191006782),(239,2535548816574497813501294384840738),(243,129206173704365),(244,9297969755651815989363),(250,1040432681274720431),(251,131951999451161),(252,13577348635934461386769),(253,711654507393826841),(260,12550848575),(261,12282224791),(269,9298276039463032807607),(276,123616834470152191827386402),(277,810742502202245148),(303,1053969871388991654),(304,96768768688143),(311,869298094524932241),(314,11745296527),(318,1819518574713471015),(320,127243722429311588778786836),(322,972895728824606886),(329,9298240007368015487118),(333,66498926812511039862808716),(335,309520977762821076142776508458),(336,4868169539872497764299441672151102),(337,12282224785),(345,869298644481982494),(346,12886196376),(348,1117024664419229808),(357,120406858768467),(358,106113073545240),(359,968374535870152769),(361,5111781311830436386093232746324141),(363,1116998823010820190),(370,1121521114201645228),(381,968375087236792473),(382,968374536943951935),(385,11585104750433446281258),(386,11585104750433446281242),(387,11585104750433446215706),(388,76473524266718039000170702),(389,128657223270523),(390,37783396492988639789695036),(398,74961887021007882399752251),(405,37783101309053563100954672),(409,2515266397298923014271456770277404),(416,138554573168781),(424,1139514620849135674),(427,1393957204802607286540847644049235681617395743),(430,10603733055),(431,131951999778928),(432,1080969473349263407),(433,76171477315281164759933111),(436,7017998479299053705295269300813850),(437,117570471175457090184601610),(439,119857371873370),(446,105563317993536),(453,247607957310063223079140941863),(454,1139544311555645621),(455,6125797789633259066275666839552038),(465,8670960626971927077021),(466,179227241021511),(467,8966104026902922125513),(468,1585333595462557769),(469,1058460275534569670),(479,105565599760442),(480,111225787617547597250011184),(481,126039482375444899532595231),(482,1094495120404390089),(484,20771479616320841815933116225465679906),(490,65289669010057027776749704),(495,5132051339615880605609152222970012),(496,1117021365884346474),(497,35667259705234688779370543),(498,1026938926232314009),(499,4193041052453353184219531882097124371404881967),(500,8855274904080005603375),(505,1053962723422486682),(508,1116992773615968321),(509,1116998272919240823),(510,125359158403281),(523,119859653607514),(524,1892581),(525,12322906976431257542726),(529,20106601885204116591857456178595725346),(530,121510666248348),(531,15200409884801337065520),(537,13577366650333038239821),(538,4505254168279410255556399132841752717999538210),(540,5132051335384086807604243509534877),(545,279805883901564223847603159054),(547,8523418197380820164758),(548,113813011087535),(551,1085492868750647441),(553,131955422773392),(554,1053944579802652841),(555,1040455773166624934),(558,132503366254655),(559,824256600089018398),(560,185597556890815075452080252278084903956401756786794632),(561,34458075586179676921987090),(564,8966171583096624423118),(566,869293696008462448),(570,1080977170870444062),(571,11142315338119512449038),(573,131954281529456),(574,8855491084563197567006),(575,127008761307311),(578,1035941176207663182),(582,9150562451642387767445),(590,972895731106103367),(596,73451135867647629213679675),(597,1058448728514674833),(599,4685546140329764157343131786403900),(603,1121521666105204940),(606,1121521666105114777),(607,8929215044004330766538),(611,32340979549718945017839630),(616,121510397894811),(625,9298248970029465772060),(631,6369280803736156874078517545369659),(633,1053968768856678506),(640,138553297944732),(641,113811735830687),(643,12765561280206010277919),(644,8892389092256384262289),(645,74962256302714915336290446),(646,12322848423038628798478),(647,12765561280205473407007),(648,11437499272096421175334),(655,194620672491619),(656,194621209362531),(657,1080990366620901488),(659,15705358563),(660,16242229475),(661,16242262243),(663,2454419177556055469856138335633426),(664,247605539200129040543652315146),(665,2535603292889062650701129993281562),(672,127008761258150),(674,108203214755541699262865455),(675,1121514516997619865),(680,302093943761104212710314721328),(691,7969961828121889087628),(694,32342381650910976496230442),(695,113262583808078),(696,109412288162616967747461162),(697,623996742166823858302160109778),(698,891813343278653576),(700,1117024664621465800),(701,100617059295377),(702,9150634525731381903510),(703,1117024664621220008),(705,138554170359931),(707,1504313883555913742),(713,138554707230843),(718,1135043460169924701),(722,8966158069546546806927),(723,114852565098911132379742253),(726,70730683825120790760251596),(727,711652312129151006),(729,12765628834750780792858),(734,1860049874935595067),(735,810745250981281823),(736,1080994218401956012),(737,1135039063399170220),(741,127007485984943),(742,1711436585662898236),(744,1058458625931321514),(747,138554707361915),(748,3689727159996663791687),(750,100615985504398),(756,886402246951244012455650451494),(758,136352328040568),(764,105565331374143),(770,1058458625931436205),(774,131955220938833),(777,36574286196931021798768688),(778,36876037950893978760372238),(780,1121529913046393045),(785,1135043461982863572),(786,1135043461982863540),(787,1117027414004367540),(788,1135043461982617780),(792,36876591353218389204353050),(796,747786514375139103323181146126),(797,113260302106702),(798,1116992773347090489),(808,133056612221051),(809,12322934006825852985414),(812,8375664084311025746090),(813,75264598406563314047271062),(816,131957033476281),(817,101167351980185),(829,299601136580997818180438376462),(830,36573843430029008950460454),(838,128657491705979),(842,15369650290),(843,76473524203656097062863002),(846,126035018231867612016033842),(848,130870389230212330314612774),(850,12215238719),(851,1909593320134000702),(859,981890280138301504),(860,120407194837134),(861,14315123789751604543522),(862,1026942225639629000),(863,2312442300355490579888528234397714),(864,1823994135250616330),(865,302093943945630200243102924856),(866,1842008533760098314),(867,15089887040847405711394),(868,3449143),(869,2941239),(870,3514655),(871,3547451),(873,767575416430541658444316205106),(874,14499591230488700059682),(875,65894390214807172129456278),(876,1026926829993599151),(877,3547423),(878,1089973374606598168),(879,14794739135668052885538),(880,14499591248083033849922),(881,1945622117152964670),(882,3187043),(883,96218677321873),(884,1135026962529230864),(885,1094501713648107550),(886,1135026963468754974),(887,1053944577587634200),(888,12064621012759039246370),(889,3186987),(890,8855419025868774957083),(892,3350827),(893,3383599),(896,36876037806778790617366542),(898,1089990971020722319),(900,4237311749177439973278897065300328415385681986),(901,1117024664621359281),(902,8670987648569691291822),(904,3219811),(905,8412701700842472407194),(906,12886196380),(907,981886983012835344),(909,3547447),(911,594281947880267333963476230187),(912,61147023406922231373257586619848196130),(913,3350841),(914,2810231495336859307077132499622891697727848504),(916,1134993977985957913),(917,869295895300407453),(918,14429708430),(919,2028399435128454376716930002468892),(922,138553096355963),(923,136355885244595),(925,3547457),(926,302093036365578558460349792278),(927,1693419988264460376),(928,1117020815256895700),(930,1116992773615968284),(931,14942313105852063088706),(932,15052993570294320398402),(933,136355885326525),(935,11437526296992653131814),(936,15053106169082238533698),(937,8117414164280441520273),(938,623995229164667742869735792818),(939,6494015106405159256204),(940,4169378540207890579470),(941,1089999765570019392),(944,3481935),(945,3514703),(946,7674768884196946591880),(947,6789217056979600720008),(948,1040418382992457758),(949,3416411),(951,3514715),(953,11208482966),(956,9298240006267967209642),(958,302093036365713685692436430874),(961,869295894763380881),(962,1040451374918820039),(965,14429708433),(966,13245041493941697167374),(967,2941263),(968,118210788769875),(971,981890284366291008),(972,10604478529),(973,15237780787497827917898),(974,3416427),(975,105564324741183),(976,102816282927131),(978,1135039055748030576),(979,103916332564659),(980,2515288693821595292415957181939756),(984,9335147005211651268781),(987,1135043453794582643),(989,1094492919233421465),(990,8855473062466562695215),(991,3416435),(992,3449203),(993,128658095792295),(994,12416393279),(995,136349643374623),(996,9298212923638247186507),(997,1139531116342124698),(999,4243174508307478405146),(1000,869297544366366874),(1001,1040418383730794526),(1002,119857237147713),(1003,13356357034106503921771),(1005,100617260548239),(1006,15369502878),(1008,13208413754460270772294),(1009,126456723390566),(1010,443228175515393621087599657015),(1014,36876591353218939564212250),(1017,9298276039463033012434),(1018,1053945129088696474),(1019,1089999763288317982),(1020,309520677302469797786337919024),(1025,1094501717473976503),(1031,10470162497),(1079,8855477606204808044710),(1095,57493857441348989886204027413998338074),(1100,128658095661223),(1110,1080983769819603056),(1115,1135043461781430389),(1116,108203214755541698122162214),(1117,76171477310752275358351477),(1118,124806650757288),(1119,132504037064768),(1121,10201727041),(1122,1089973375009251358),(1127,1058445978594369566),(1131,133056343490679),(1140,118209782210623),(1183,856725236946700783730016108570),(1184,1080992568060108912),(1185,1135039062123438192),(1186,6973711525362110013470),(1188,16309248211),(1190,8855491110951476633678),(1214,9150666051479267909830),(1217,133056611958907),(1226,1094495120471548102),(1227,13429788191944845393964),(1228,102266795728959),(1229,76171292811814381706494158),(1230,1117019162029252638),(1231,1504246261309063238),(1232,1504264403250921542),(1233,12886179984),(1235,1094495670428688586),(1236,113813011112078),(1237,1026938926232289433),(1239,539769061058762446553242501160),(1240,114363102445719),(1241,3383655),(1242,19608222563471558072780125445514723366),(1243,131951999451201),(1244,118211594076249),(1245,14832607381),(1246,1135035763588415581),(1247,8486186887577791701081),(1248,136350046027841),(1250,15532703510497325678648),(1251,3449209),(1252,100067236364351),(1253,2535600817311215543840439949131810),(1254,1026940026280878283),(1255,1094503917638443206),(1256,14497276047),(1257,119859653574746),(1258,8412692695292820635790),(1260,1026940026482163865),(1261,1860053724232925246),(1262,105565331505215),(1263,128652524994625),(1264,7084400972808057208860),(1265,13872496542763753201752),(1266,309522188754919247798531194960),(1267,68915671633582329186009230),(1268,127007553347729),(1269,7969952822571901829256),(1270,13893034143),(1271,118208171548814),(1272,5111781311830805532666432163913928),(1273,1080950781651853342),(1274,3481959),(1275,14020088512500852293692),(1276,8707921672962785788108),(1277,302093943871829718097587798078),(1278,118211594543306),(1279,74962256293719262832951494),(1280,128655746596970),(1281,1026937277300465809),(1282,1058448728514674830),(1283,3023183),(1285,91277699689437103546294314),(1286,1094477526137757846),(1287,981884784928833599),(1288,1139513522210095258),(1289,968370137823649937),(1291,1080983767806247005),(1292,1927607718643482686),(1293,8855139778499468304443),(1294,8670739917045080899614),(1296,136354878374007),(1297,1040440377856114857),(1298,8634058125027915120782),(1299,13892837529),(1300,118211460325521),(1301,9150553451042148909206),(1302,127558852591791),(1303,968374535870169230),(1305,1094498968695120022),(1306,11806479192865622130736),(1307,1135043461982617785),(1308,14020088512500382261301),(1309,13577348635934796931113),(1310,118211527385238),(1311,118761685827751),(1312,102266998014131),(1313,7490080713748104462364),(1314,8523422700980246069390),(1315,1026919682966642856),(1316,851266649557827642),(1317,1026926830329102489),(1318,118208171557017),(1319,118211594150038),(1320,118211393175694),(1321,3514721),(1322,1906744597028558015456429025345550),(1323,1094478076094898346),(1324,3383643),(1325,1117021362663121002),(1330,1089971175985963038),(1331,1040449725382910154),(1332,1891578921624518718),(1333,3481903),(1334,3383607),(1335,886400735683243987683269599279),(1337,1117005969500332110),(1338,9150404784419448447030),(1339,134704604553426),(1340,118211392954527),(1341,3547439),(1342,102265185861690),(1343,9335079442422691348680),(1344,3416445),(1345,117659825176744),(1346,7969948288735704694920),(1348,1135006073687965820),(1349,1116992773750186014),(1350,133606032556210),(1351,16309330098),(1352,1139539913509134509),(1353,1062978718233223343),(1354,1116998272918937664),(1355,1139547611231699122),(1356,113643491687329515422146616),(1357,3383631),(1358,1134993977985957953),(1359,129205167063215),(1360,1616854393935183942),(1362,1044962120432017583),(1363,9298240006267967250602),(1365,105564794503231),(1366,108203325499062034197168166),(1368,1094498968963571890),(1369,8929278060856559296542),(1370,8966135553749580988598),(1373,8080597228530393317516),(1374,16309330130),(1375,85771571175455),(1376,128653330300959),(1377,100065759191064),(1378,3481969),(1379,4746623651377128717759546602799134),(1380,128653464928362),(1381,3383659),(1382,133056142106791),(1383,127007553347726),(1384,133605831188693),(1385,1116994424628682904),(1386,3383667),(1388,7933032294136094572686),(1389,8486484158686758821927),(1390,119859653509210),(1391,1099011914909573335),(1392,302093943945576157047574478904),(1393,981890284097585215),(1394,102816753819802),(1395,810742502202212376),(1397,247615514018881117783834509330),(1398,1117012566570098778),(1399,7140032168158544756798453321498703),(1400,1693419988129865753),(1401,9298275992726473170974),(1402,1053941280395296874),(1404,41210814522697958680111323961608355870),(1405,1117019165250478158),(1406,1053944579131490446),(1407,1135028616293875868),(1408,1117021362931589240),(1409,9150422825756194070571),(1410,113262583840846),(1411,125908511481958),(1412,8412692696942356586638),(1413,990912328639144095),(1414,1053944577990287390),(1416,111611974123661),(1417,1044962121573064870),(1418,108203214751035348977377327),(1420,3121467),(1421,13892837526),(1422,1058466322848465038),(1423,1058470170803519662),(1424,118761685704863),(1425,113259898847297),(1426,128107534688406),(1427,113262583742542),(1428,13060772240176380764199),(1429,7084261359569871495198),(1430,127005405601937),(1431,10604478608),(1432,916112505662629218849355423799),(1433,8855148803289835233310),(1434,264950301641537237743588327479),(1435,864791194482761756),(1436,911200037070355696843114283038),(1437,990912328102273181),(1438,128652524994591),(1439,138551351181436),(1440,11812593815),(1441,128655746220063),(1442,3481963),(1443,7121204400513036157064),(1444,138554170097787),(1445,9298276039463033053394),(1446,869290946491195534),(1447,119859653623898),(1449,121510465020114),(1450,138551351017503),(1451,14020088508102268911676),(1452,12215107647),(1453,76171182131347189529133243),(1454,13577366650333239574576),(1455,3449191),(1456,118209782210714),(1457,1040449725315760270),(1458,14430126247),(1459,1026942225639637192),(1460,118207567044679),(1461,128655746646122),(1462,864778549226750016),(1463,118761685573782),(1464,118211594494102),(1465,6899906536318096859289),(1466,15503999119),(1467,9150666052579047956630),(1468,8080646800015419990166),(1469,1116998273120706712),(1470,127008760971415),(1471,8412710711890890293448),(1472,1117019164310954048),(1473,15680281961188467228714),(1474,138549069578364),(1475,102265185116218),(1476,8855491099955487432747),(1477,69955552203332041823603197646649876518),(1478,1094477526070509718),(1479,1094477526070542490),(1480,101167352037535),(1482,927840490828922958),(1483,1094495120471548054),(1484,1139539913039519898),(1485,10671472667),(1486,1058466322915647686),(1487,8154384215269987958920),(1488,8966144560948835467414),(1489,1094498968359362743),(1490,37783396492988639521259576),(1491,1040450275608510671),(1492,35667259696244533498601534),(1493,4612217493216700219454),(1494,127007620407462),(1495,8634067138824709456076),(1496,10670530575),(1497,13356005721448725102666),(1498,1135043457754038391),(1499,264948790558054204299589271594),(1500,15237492540627860709402),(1501,1135035759562022942),(1502,1080963428250927248),(1503,1040449725517127830),(1504,1558314196654440474),(1505,1139539913509396685),(1506,8855364976073895190575),(1507,986402131606118542),(1508,10671538321),(1509,1099011914909311159),(1510,1657386792527913033),(1511,102815008792718),(1512,133055538471123),(1514,133604757151925),(1516,614091710584585833374241325254),(1517,1657386792527921231),(1518,8486430115490425069607),(1519,1873564523115036734),(1520,12282306713),(1521,864778000343957568),(1522,11179258390605535658022),(1523,309521886412797393246775640126),(1524,828746454143238289),(1525,15200680133768086650940),(1526,1634873742864400446),(1528,15571149026),(1530,118209782210702),(1531,8375664079363223412878),(1532,846779546229530781),(1533,837769597994262591),(1534,118208171557006),(1535,118761685901462),(1538,9297996781647895527547),(1540,10671562894),(1541,13960339658),(1542,14497276114),(1543,896342341883292443312474710090),(1544,10671562897),(1545,34156139369259239916372048),(1546,12214345782),(1547,1657393389933232205),(1548,130870573684138420438614038),(1549,1094477526137757874),(1551,2535600816102142132265419658395682),(1552,9298276040561604878514),(1553,986391685037965469),(1554,623995230898868868974619549850),(1555,13356171447),(1556,1058470170803527855),(1557,309521886338996906153726410832),(1558,138554706968699),(1559,1053929734247628816),(1560,113811198918822),(1561,1035933479626539127),(1563,102266259095598),(1564,1026938926433222798),(1565,14429708442),(1566,113260302041166),(1567,127008023134358),(1568,1135026962529476624),(1569,1135043461982617789),(1570,102266795712559),(1572,131954281480304),(1573,2941275),(1574,133055538217083),(1577,10604445761),(1578,76171182131347190535807180),(1580,981886983549706264),(1581,138549069316161),(1582,14430101663),(1583,1117024661198004336),(1584,10671472663),(1585,2535581007851665260734022372622370),(1586,309520677302469803284835729470),(1587,13577366650333239771215),(1588,118761685434451),(1590,856718282523955312747640217679),(1591,105565599817786),(1592,127558852821031),(1593,1089990966792642584),(1594,1058471821144867020),(1595,36876591438804926616690750),(1596,972895731106177177),(1597,1139536064882999453),(1598,827042477460491789297842208840),(1599,1094504467595583690),(1600,12215058486),(1601,931042135182654066981213962281),(1602,73450951463264434129682638),(1603,16980033590),(1604,133605361385687),(1606,8929206035155875692742),(1607,138553297944777),(1608,111834013685666696307564594),(1611,343042845542717638372336098454444555354167),(1612,10604478616),(1614,9187573052624927908041),(1615,10671571087),(1616,1139544311555875029),(1617,916113412504594915006008279122),(1618,1139544311555596466),(1619,7708226811039982191973114514636845),(1621,930968692939112474409955991640),(1622,105565330522143),(1623,1085496717980950733),(1625,1026942225773822109),(1626,127008090284182),(1627,1089973926376063130),(1628,127008090284191),(1629,118761685827743),(1630,118761685852319),(1631,105565331374134),(1632,38884584370721752690096279793951031326),(1633,120407194837142),(1634,1035926881885814886),(1636,981883686357368922),(1637,1089973376687325334),(1640,2535603294400219907206117262483518),(1641,133605831155925),(1642,8670987640872774353070),(1643,127008090284215),(1644,8929070911221921120426),(1646,302093037177474011576182390846),(1647,12214992950),(1648,10470228112),(1649,1058449279075893421),(1650,37783101309060160976257103),(1652,129207784546474),(1653,1094478076094898330),(1654,6494033123002691993736),(1655,9003105606939157643476),(1656,133603213639863),(1657,73450766910246507417010259),(1658,10604445840),(1659,6125881977415719326687508350492710),(1660,927828394320977935),(1661,100066161860662),(1662,1058449279075868826),(1663,1094503917571219669),(1664,105565330522141),(1665,119861331779735),(1666,113262583857230),(1667,100065759117343),(1668,1044962122311000233),(1669,8412701696994047139994),(1671,13577312602188029493265),(1672,302093036365578554061766344742),(1673,309521886412783873101641932862),(1674,7674768869354344947848),(1675,1094478076094881962),(1676,7121262966551994310710),(1677,7121294492848293650486),(1678,1121529913046163637),(1679,63145469517485875874361892038515589200),(1681,1040428282691272873),(1682,11812593834),(1683,869296444452053046),(1684,105562780467231),(1685,12886196368),(1687,1085496717980573866),(1688,7674710322558048206879),(1689,1504264403250921486),(1690,131951865561200),(1691,7600923336362504347663),(1692,1089970077414260850),(1693,837768498281513018),(1694,986391134678106271),(1695,121510666354899),(1696,11745353881),(1697,12802463769505168965646),(1698,12214329375),(1699,102816149790893),(1700,56523923687580202316316702),(1702,133055739748507),(1703,810742502202261534),(1704,8412557569709665771688),(1705,20771662187728113116816957907787022386),(1706,102816753819818),(1707,864790096045736000),(1708,100617260753049),(1710,9150620988537844391975),(1712,118209245339802),(1713,100615985512601),(1714,1094503917571063974),(1715,833262149740863630),(1717,1094503917638443174),(1718,1116978479696125980),(1719,846779545692659869),(1721,138553096110173),(1722,1909594969401442363),(1723,1117012564556595289),(1724,9298253512116429856951),(1725,118209782366383),(1726,6863008549519725232191),(1727,14429839519),(1728,7121294485151041167390),(1729,1040432681274704047),(1730,986391685037899935),(1731,118209245339793),(1732,981884786002575423),(1734,6936786505969716887692),(1735,6899875013320668069918),(1736,14430126223),(1737,828755250840305817),(1738,869293695673106552),(1739,8966176069101918019757),(1741,869297544769175709),(1742,73147133381172415805235314),(1744,96768768680081),(1745,56523923687580201645121566),(1747,13577348635934797389872),(1748,8892141388778314014750),(1749,7969898747490334834833),(1750,711654512695713822),(1752,8043649714780571410522),(1754,1094477526070509711),(1756,990912328639144093),(1757,9187397382547679944840),(1759,8966176086146227331247),(1760,1094503917571219657),(1763,711652309981462558),(1764,14698373279),(1765,972895729361428633),(1766,1058472916629209118),(1767,1117019163908300858),(1768,74962256293718159898493070),(1769,1117024664621260968),(1770,1302682),(1771,138548935098399),(1772,1026938926433222801),(1774,7969822201690302128264),(1775,9298276039463032750258),(1777,1135026965347803194),(1779,1117012018358452376),(1781,1089984369185931345),(1787,623987674079266906143974391953),(1788,9150666051479267508390),(1789,10603716655),(1791,133055269232695),(1792,8855301948225745174700),(1793,100617260679327),(1794,2028399433919380983149711151349784),(1795,9298276032309361516649),(1796,1040450275608486038),(1797,109412398870107956040917039),(1800,113261912113215),(1801,1099011913835569335),(1804,2474753588802491960462753829208120),(1805,96768768680078),(1807,227057339383870),(1808,824254949747793983),(1810,14942425704639981224002),(1811,1094477526137757847),(1812,69823878775441777262977166),(1816,930968692939112474409955729464),(1817,12550660253),(1818,2535600817311252396802238707204114),(1825,222109000056931),(1830,123617129618052973334986786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83663d84390fb9 0x1f407482f9197a 0x75c1ec87a886e3 0x129c5ed85d50a1e) (w 0x31dc2af87af0ede 0x24344ed8a19086e 0x23f443a89111702 0x46c33b803d120a)) (q (w 0x1f841cf89aa87b3 0x29a44fc8b5f0a36 0x222c4ce88870d26 0xad43f183d9026e) (w 0x137433b83711a0a 0x13ec2c08679007a 0x83418483b9072a 0x5cc07486ab05f2))) (q (q (w 0x2fa0b9c11b00fa 0x361c5908a3d08c2 0x2b745a7809b004a 0x1aac106817313a6) (w 0x3a603e82f901d2 0x3a20b9c8c306f9 0x1502074c07d0d52 0x1ab4074420d947e)) (q (w 0x76c4b240e980fa 0x274a0edc931157a 0x2192184c95313b2 0x31dc48683718282) (w 0x31b436b437d960a 0x17721ecc11b07c2 0x1dd452c83d90b4a 0x1294027860d0a32)))) (q (q (q (w 0xbe438a811b0142 0x19dc1be83fb160a 0x218a027c4a5007a 0xf8648583d98282) (w 0x1d640898a1b1219 0x48c6b1803f0192 0x46c0db83dd0142 0x13c61b83e10e2a)) (q (w 0x13741be83fb160a 0x130c25484a5007a 0x3a417c8489084a 0x592027c11b0cee) (w 0x1eec5f0859b0382 0x175432088688143 0x30dc112814106f2 0x1dec39d8ac50142))) (q (q (w 0xc7421b85190f02 0x28845c082b915f6 0x19dc02783df06fa 0x12a4252803d09ba) (w 0x10341cc84250986 0xbe403e84ff0802 0x105c08d80e90912 0x312463b856e809f)) (q (w 0x12940ed89d90143 0x14840a6858e8227 0x37406d87110006 0x31f42d983830e9a) (w 0x2a6c52c8acb1342 0xf7421b85190eea 0x296c5398c5f0a7e 0xe08d86771442))))) (q (q (q (q (w 0x2e042ba81371339 0xb3c62940db954a 0xfc5fa8d3681bb 0x242c48683dd0eb2) (w 0x15bc06d8c3701ba 0xf3c1e883c70006 0x179c26e84c30772 0x46c24484a505f2)) (q (w 0x1c4249897c8007 0xc4ec8537157a 0x3a401e84dd0226 0x1f402784fb0952) (w 0x129405040038cee 0x24c463b89688143 0x28625280a113b2 0x296428382cf1339))) (q (q (w 0x1464019877508b2 0xae457d84370152 0xe546e08a211702 0x122425284dd0986) (w 0x321403840338236 0x28401989d90a76 0xf426e86770006 0x13c27d84a901d2)) (q (w 0x13c27d830900fa 0x1f435680e900fa 0x121463685fe8007 0xce08d852709e6) (w 0xe03e86a90005 0x13e5e582691841 0x2f8c09081fb1049 0x1e743038c0e80e3)))) (q (q (q (w 0xf745ef816b1752 0x2865b78b8c80fb 0x1f206dc12b1225 0x325c470407d8236) (w 0x11c38040dd930e 0x242438088c881d3 0x3542089cdfb1a6e 0x284c403412184ce)) (q (w 0xefc09b814910e6 0xc520fdc00311c6 0x2cb2090c3170242 0x7ec7198d2b0482) (w 0x31bc43941fb8a02 0x341215cc8e3026e 0x38cc28042cf9c66 0x1b0c1fb8e348613))) (q (q (w 0x20460684a513b2 0x1dd422c85b30752 0x2f7c4ed8ba90ed6 0x21fc4388a8b058a) (w 0x4dc44688851116 0x37da18ec11b056a 0x183c05885cd0636 0x118c24d84a308e6)) (q (w 0x3240408431073e 0x16cc1d4841d0842 0x2a043ba876108b2 0x276c3538ba90ed6) (w 0x2a5469b83dd17be 0x244c48289111216 0xc2469582b5063a 0x13744ee841900f2)))))) (q (q (q (q (q (w 0x160c15c82cf0bce 0x46c28081fb0006 0x2c600182b91006 0x7ee4758e33169d) (w 0x140400186af0162 0x2b1c5d48b428163 0x86c6828a2108ba 0xc26e82b91c66)) (q (w 0x2b443f984590a02 0x196a058c0b10a4e 0xb3e5908269014e 0x4dc5a18b351191) (w 0x12ec60684591982 0x341455587e3056a 0xc76681865a8613 0x2932058c6af0161))) (q (q (w 0x274c5a7837d81be 0x2c40fd43b991d6 0x2c635985010006 0x1ebc3ef8d1f18cd) (w 0x16843d18acb14a6 0x1ad20fdc11b086e 0xdd45ae43cf8162 0x109621b8acb0f5e)) (q (w 0x2d740168bb90f5d 0x1e2437c82290372 0x10945d9858d0a42 0x168421b8329064e) (w 0x238c47a83dd095e 0x239c47988ed11f6 0xb60f8853f1126 0x197c2bb82971179)))) (q (q (q (w 0xedc51680f3037e 0x17dc2fe83150626 0x6142bb825e8373 0x6e419f834302ca) (w 0x179c0168c0d0a6e 0xedc516402d89ba 0xb6016865d0373 0x24f449a894d0b15)) (q (w 0xedc0c2855a8453 0x160c001802d064f 0xb628083cf0162 0x89421b84250655) (w 0x238c47a8c370322 0x46c47388f311f6 0x1c0378d2a8323 0x364425180a50653))) (q (q (w 0x12dc1fe840f076e 0xcae1e78537181a 0x32e465a89d10651 0x109606f82b48653) (w 0x103c19484bb062a 0x120c2fe84fd080e 0xb428d81910656 0xc0588501079e)) (q (w 0x5fc2ac432b89ba 0xd0c45e8577076e 0x146c0c8832b067e 0xf3c058800309ba) (w 0x6320c8c02d0a02 0x2d743d783bf0976 0x30dc1ee8225086e 0x23cc47d88e311ea))))) (q (q (q (q (w 0xca20c6c11b11ce 0x3632194c40f080e 0x12ec68e840f084a 0x9a418e8ba28657) (w 0x15dc0bf8556863b 0xcac1a183b702ca 0xe640c68d1d0652 0xb40c88ad109fa)) (q (w 0x140400184dd079e 0x20a016c0b10b06 0xb41dc417f95da 0x1f2016c5010006) (w 0x30dc4638c450c5e 0x23cc47d88f511f2 0xc9a0c6c11b11ce 0xf740fd8bb30a36))) (q (q (w 0x23cc47d88f511f2 0xe020c8c4dd11ce 0x15642bf82370352 0x64419d83b7030a) (w 0x30dc00d818c8323 0x2fb4114418d8236 0x132a114c11b14e6 0x14843b5878701a6)) (q (w 0x29cc43c822917be 0x6cc08d8915112e 0x129422c8519087e 0x27c1fb8cb50946) (w 0x183c31d8a3b1356 0x2f9c3ba87af0c22 0x253449b8a7313b6 0x225c49e89311276)))) (q (q (q (w 0x46c1db853f125e 0x1c0378cf48367 0x32d44e88407013e 0x296a114cc8f16fe) (w 0x1dac0d78bdf0ada 0x11642fe84cb0626 0x1224261809f0946 0x323c06480f70452)) (q (w 0x160c40181b3076e 0x46c28d84dd0bce 0x122404f84c28367 0x27fa114cc0d0946) (w 0x323c1db833b0366 0xc542fe89fe8367 0x272403c833b0366 0xc2c1818d1006))) (q (q (w 0x323c1db822909ba 0x120c27e83990236 0x6440c68e330452 0x2c40168501191e) (w 0xedc26e80030b06 0x8dc0d78d24831b 0x97c28d857f0b16 0x5fa0c8c185064e)) (q (w 0x64445a801b1b12 0x25742d08c8f03f6 0x24b44af895712b2 0x2c42c184dd031a) (w 0xb4358811b005a 0x1db45628c66805b 0x23c41ee855f0992 0x23cc47d88f511f2))))))) (q (q (q (q (q (q (w 0x5fe08d84dd11ce 0x35820c6c0df17f9 0xbb46cd419181be 0x99c36c8d8d0367) (w 0x132c06483150242 0x28845ac8bdf0ed6 0x46c19d85270436 0x2f7408b88cc83f7)) (q (w 0x25dc38088d8822f 0x94c08b8ba9008e 0x32418b8315035e 0x1dac3648a6b0996) (w 0x1e45ef8a690d4e 0x13c5108b59158e 0xf3c19d8e3303f6 0x5fc27e8399081e))) (q (q (w 0x160c280800309ba 0x2b443f984590162 0x45e08d802d0a4e 0x181c1be8bcb141d) (w 0x10dc6728c2b1aee 0x16842af862d0106 0x255c4ac895d12aa 0x45c496895f11d6)) (q (w 0x160c280800309ba 0x45e01685270162 0x34120bfc6b10571 0x31220fdc56f06fa) (w 0x1e6c18b407d80fa 0x14cc34280c90fbe 0x2bba12fc5a107ba 0xcc6818a590eea)))) (q (q (q (w 0x129429385830bfe 0x5943738d2a8067 0xd0c565858d035e 0x181c342825f0fbe) (w 0x1f429185a10066 0x1f62fc858307ba 0x31da12fc4f30541 0x25fc4c688e10c6a)) (q (w 0x129425d825f00fa 0x17e42938d1d0b06 0x173c2a187e280fb 0x10dc56287610836) (w 0x1324291876d0b42 0x46c2fc83dd1752 0x37422c8cc11686 0x6442fc807d181a))) (q (q (w 0x2b4427e81fb0732 0x45c001817f0a4e 0x14042c180b1005a 0x2ea4500407d89ba) (w 0x303422c8c3301bb 0x374019852284bf 0x97c32a85ff08b2 0x2774184852706fa)) (q (w 0x37609888408067 0x13740fd807d0065 0xc280811702fe 0x282019c0b1005a) (w 0x5fc019831d0152 0xb42938003022e 0x1c22019c1170d62 0x31dc6328a810ac2))))) (q (q (q (q (w 0x2b8c468863517be 0x10dc2d089511232 0xb3c5a7407d8236 0x137427e83f700fa) (w 0x24b431b8ad10bce 0x257c4aa800311d6 0xcc4ab89590d62 0x2c40168527022e)) (q (w 0xc637402d8b06 0xce00188e3170e 0x3504416407d8d66 0x361c058c807028a) (w 0x16ac383822e822f 0x173c2ea816d0dc2 0x2d7c25384ad0866 0x29a463b81350f5e))) (q (q (w 0x45c4398b5913b6 0x23ec47288ed118e 0x157c21b836d03e2 0x146c048811b11ea) (w 0x266c4f888f11b9e 0x137403e8033191e 0x1cd447388ef005a 0x1f608d800311f2)) (q (w 0x108a08bc48316a5 0xf9c253817f843a 0x23d421b8c770aa2 0x45c27e83f70d66) (w 0x1ebc3e68b5f0752 0x28644ed8a6914a6 0x373c00d88c7188a 0x30dc019899b11e2)))) (q (q (q (w 0x23ec39a88f900fa 0x224c47388ed11ca 0x46c016800309ba 0x10342008a9280fb) (w 0x7ec08b84fc83f7 0x2e2a12fc07d005a 0x1cc69542a1858a 0x18f2039c3790432)) (q (w 0x22f403982bf1b96 0x63418d833f0226 0x132c06489d1062a 0x137460684590bfa) (w 0x276c39c8bdf0ed6 0x1f8a039c11b1442 0x179410c8d1102de 0x44c1628ae10aba))) (q (q (w 0x44c60a89c10236 0x1cc25284c306fa 0x316a039c1171442 0x316a15cc9d1031a) (w 0xae426182cf86fa 0x6bc03986691226 0x1004302859b0b2e 0x13f4203840d081e)) (q (w 0x323c03e8501022e 0x266c12f89dd00f2 0x1ce359811b005a 0x125c05e42b98d6a) (w 0x8a42618a370016 0x132c22c8c0d0c06 0x137418a80c901e6 0x3ce08d81170676)))))) (q (q (q (q (q (w 0x1bc10c8cf90401 0x8a4261800b0366 0x17f40b28c0d1b22 0x27c4302859b035e) (w 0x103420381171c66 0x8a61338401081e 0x3ca184c135102d 0x1a9c3b58a6b0452)) (q (w 0x272403c8a2117be 0x14ba079c11b1c66 0x10741d48519012a 0x1b343b18a530232) (w 0x3240d782050e06 0x46c02383150626 0xca628d8be4863b 0x5bc18e89f10452))) (q (q (w 0x264c4468e07086e 0x25cc49e897f11c2 0x3cc3348943114e 0x323c26e811709fa) (w 0xb44cd80731442 0x38cc4e480790676 0x97c280807d0572 0xe6c27e40738236)) (q (w 0x1eec45e40f38732 0x2845c684c302f6 0x13c20086050152 0xb4647811709fa) (w 0x120c2478e12809f 0x3cc02780728143 0x1e84265404f80fa 0x2f7c53d876b0402)))) (q (q (q (w 0x3442039c11b0dc6 0x24dc2428bdd044a 0x37c61d407d8236 0x236c074888681e7) (w 0x68c67c40e992f2 0x1ce08d807900e6 0x8940398137119d 0x634089807d01d2)) (q (w 0x303422c85fd13a2 0x46c0d789dd00f2 0x3cc629811280e7 0x1e426e80730976) (w 0x1ce08d81af13ba 0x244c0a382cf108d 0x165c2cd80730cd2 0xcc0fd86af0c0a))) (q (q (w 0x1034203804f0a02 0x45c27e8401081e 0x13c358802d1336 0xb940548a0c80e7) (w 0x10042cb80330c0a 0x13c08b84fd081a 0x13c3588073005a 0x2f3c26189d0809f)) (q (w 0x323c5a7811706fa 0x13c00188eb0a02 0x11c3c6854a80e7 0x166c45a81af02de) (w 0x13f4206840103f6 0x255408b855f0a36 0x25644f8887d16b2 0x1acc7198c8f1336))))) (q (q (q (q (w 0x14044ae8aed00e6 0x23ac4968953005a 0x1ce02788d10006 0x13c00183b90a01) (w 0x1f4358807280fb 0x22d400d807c80e7 0x1cc05084fd03f6 0xc016804f11d6)) (q (w 0x1ab401940038236 0x76c4a9401b8006 0x13e09c883e805b 0x47a039c6ab0005) (w 0x16cc06486970fca 0x19cc22c8bdf0ed6 0xf6408d84dd1752 0x504434407d858a))) (q (q (w 0x28403e87d48143 0x31e4417407d8006 0x116463b84a50962 0x24444868ba90ce6) (w 0x137403e89031216 0x1cc00d8b0507f6 0x340442740738e2a 0x1ce00d820900e6)) (q (w 0x110a03ec3df0005 0x20241b0843b0086 0x27445cf40a1921a 0x208a089c4a10016) (w 0x51c0a0880f1822 0x29408941a38e2a 0xe3c28c8219094a 0x1e4c53d8a5303fe)))) (q (q (q (w 0x10dc050854b0f2a 0x2324486816f0abe 0x68c47f89091222 0x165c03c81af0a36) (w 0x13fc20081fb0b36 0x13743558693022e 0x1f4510801b0006 0x13fa03ec11b00e6)) (q (w 0x1f44ee81fb022e 0x33ca039c01b00e6 0x4dc15a8ac70972 0xb463d84dd0c5e) (w 0x13e427d84dd190a 0x33ec4e0862f0d26 0xc039801b1c66 0x116409b8af8805b))) (q (q (w 0x1f626e85270bfe 0x31ec050c3e50569 0x38cc016807d18ea 0x1cc00d84fb0d1e) (w 0xfc4549402d8006 0x28203ec4fb0d26 0xb44838c7b1c66 0xc039801b09f6)) (q (w 0x27740c885f8805b 0x6e00d8073005a 0x6a016c11b0ef9 0xc35480030d5a) (w 0xf746a184c88037 0x149a039c11b0ce6 0xcc3478bcb1006 0x2e32050c01b0006)))))))) (q (q (q (q (q (q (q (w 0xcc38a80a70ee6 0x1b469541138036 0x2e347008009001e 0x37c07b80a919e2) (w 0x44c1a3807d19d6 0x28401987b10d56 0x242019c0030036 0x6c019807d8236)) (q (w 0x36b2001c0030d52 0x18cc4c7401b957e 0x18ac46f40338c5e 0x27da048c03311ba) (w 0x462050c3051632 0x46c26640f78236 0x45e08d84c88227 0x133a08cc11b0a31))) (q (q (w 0x46c20e41918236 0x7ee08d841e83b7 0x2e92114c11b0841 0x46c39e425f8236) (w 0xb3e08d8c128573 0x1b8a18ec11b0d85 0x46c534432b8236 0xee608d8bde871f)) (q (w 0x1a9a1e7c11b1431 0x46c31843df8236 0xfee08d85bc87e3 0x2eda03cc11b00f1) (w 0x46c369440f8236 0x107608d8c648837 0x27ea20fc11b19b9 0x46c52a44218236)))) (q (q (q (w 0x109608d8be68847 0xc32218c11b186d 0x46c3f6430d8236 0x10e608d8d748867) (w 0xf8a0b8c11b02e1 0x46c3fc43e38236 0xd5e08d835688bb 0x3442230c11b1a3d)) (q (w 0x46c30a44638236 0x5e608d817888e7 0x1c92242c11b0f9d 0x46c70c448f8236) (w 0x5ae08d816a892f 0x143224dc11b19a1 0x46c57044a98236 0x130e08d888e895f))) (q (q (w 0x67a264c11b0aa1 0x46c16b419f8236 0xb5e3b783ce8237 0xca265c3d7022d) (w 0x3438244cd8d62 0x13ce358890e899f 0x12ec14c8cb911ad 0x299227cc0331bfe)) (q (w 0x133448784f9026e 0x51c27944cd8532 0xce26688430066 0x2ffa266c05500f1) (w 0x11c0fd44f98152 0x237403e890e89f7 0x1142019c4f30066 0x31ec08544f387fe))))) (q (q (q (q (w 0x210c608881c89fb 0x4dc0a381491112 0x462019c03309ff 0x34e2280c3cf14a6) (w 0xd2c1a480f5168e 0x124396894a8a0f 0x25c4218145103a 0x1e0c1248d388a1b)) (q (w 0x2b4057808700da 0x2be1748d38815b 0xff41218249018e 0x2b4037806d0216) (w 0x344c49c450f92da 0x10ac4c885930a33 0x131601984c50d5a 0xa5c24586ad0c45))) (q (q (w 0x13144ad80e304e2 0xba46dd80c7094a 0x92403489891a72 0x141c4448d45049a) (w 0x219c0778037006a 0x2be17680ae84e3 0x143c01a82710702 0x27400380150a0e)) (q (w 0x2074421890f001a 0x74c0a7427190ce 0xc1c089868b0056 0x296454080f7060a) (w 0x1dd43bb86db0d9e 0x36427081190f02 0x130424084d712b6 0x31c25284bd0796)))) (q (q (q (w 0x23746a28075085e 0x25b404e8007013e 0x62c047892512d6 0x3fc69c8991185a) (w 0xc6c1a480f9069e 0xdc6cd838111ee 0x252a015c035015e 0x19c69c8ddd13b2)) (q (w 0xdc057802b0492 0x219c444896d006a 0x34e412487568057 0x2b4080834b0692) (w 0x9c400688670056 0x4d40968843103a 0x243c28688890262 0x28f44a5402b89fe))) (q (q (w 0x2d403b8407073a 0x1e0c08381010922 0x25b412180350696 0x111428c895a815b) (w 0x30b41ce87131312 0xf2c4e6844f1322 0x1dc1a7803d094a 0x8c1c088f7018a)) (q (w 0x21c69c82490366 0x2bc019896d0112 0x8c6ce40ff815a 0x2bc07f80bd0202) (w 0x9bc69c40ff815a 0x2bc04380f903a7 0x19c3958d3884df 0x3fc13780bd0046)))))) (q (q (q (q (q (w 0x207443380ad015e 0x47c4448135025a 0x2b601584ff121e 0x3bc1c080670179) (w 0x351463b40ff81ea 0x10a40cf85931272 0x1ac26e8cb30d7a 0xe04085823d00c6)) (q (w 0x942528d390692 0x25b405e80c10046 0x1acc4c486ad0066 0x21c0e94063815e) (w 0x2bc07f806301e2 0x1b44e8894a80c7 0x1da035c0b50172 0x252a057c0bf07fa))) (q (q (w 0x353405780bb093e 0xd2c3c1806b0216 0x25b40318243006a 0x4d4096881d10ce) (w 0x2b401584ff121e 0x1294270850080c7 0xcc35680c51322 0x25ec2ae855880d7)) (q (w 0x89c3d784731a1e 0x237435989891c3e 0x24e46f5806b05be 0x3c002803d1182) (w 0x207402a80570022 0x304447b895b189a 0xfc01980df01c2 0x12440e406b8246)))) (q (q (q (w 0x48c0358867027e 0x243c05680631112 0x2072031c02b09fe 0x4c40a288891792) (w 0xae01580631086 0xcaa031c0690215 0xee2035c0f70db6 0x2dc03b40ad9502)) (q (w 0x387c21340ff8206 0x1a643548626833f 0x74e1a9815f0b6e 0x2e72137c1b707e1) (w 0x1362138c3cb078e 0x138408b430781ca 0xf1e0258d28822f 0x2022213ca250859))) (q (q (w 0x2a448044298252 0x1e7c15d44bd8bf2 0xaf225ec5f9097a 0x279a260c5f90f3e) (w 0x12f42608263055a 0xf44718aab0bf2 0x51441742ad920e 0x202425e87c50983)) (q (w 0xab655582ad0096 0xabc5558d7b1201 0xab625e85f9055a 0x822157ca0703b5) (w 0x238c156890111d2 0x3344f042ad807a 0xbac0b244bd81b2 0x39438a42eb85e2))))) (q (q (q (q (w 0x23c423988c685e3 0xd7415644c58c72 0x241c0a4881486bb 0x141e4ee807889ff) (w 0x14362cb83ff13f1 0xe3a287c2351a8d 0x14be2f785198f82 0x33a299cac507bd)) (q (w 0xd1c18940cf89ce 0x14d634e83b889cf 0x150625582671599 0x150e025801d00e9) (w 0x1da2a8cb8307bd 0xa5a226c037089a 0x57c12745578c36 0x2d141ef424f82b6))) (q (q (w 0x168470f8bea8ac3 0x614618456d8cce 0x32e11680ca8adf 0xe8a2bbc763079d) (w 0x134430143a39966 0x13460ad82670242 0x154633983dd0aa1 0x387a2c6c1c90625)) (q (w 0x82446345a58cce 0x1c7c1f445b3807a 0x240a2dbc203040a 0x9b22dec90f0cde) (w 0x29401745dd88d6 0xf43388e1e8bbf 0x9403384fc8bf3 0x19943048424804b)))) (q (q (q (w 0xb86170807c80cf 0x163a27ec6b100f9 0x13f410445618ac2 0x181660c832a8b1f) (w 0xfc6319825d07e1 0x24820ffc22503fd 0x16261c283890b12 0x174a1b3c3670061)) (q (w 0xffc3b242af855e 0x18560238d328c17 0x186e07081371189 0x4dc4714621989a) (w 0x18e600e80be8c63 0x412020c4650081 0x6e231dc7cb090e 0x2f0c0ad85290afe))) (q (q (w 0x166c3548627038e 0xfb43558699097e 0x13dc0e9839d0b6a 0x188431d41d391de) (w 0x260c0e986ad11c6 0xac3388c4d09ee 0x10602087ca83a7 0x313433c861b1491)) (q (w 0x19c40e98c4d0082 0x27c05e40418056 0x156436e81ab0352 0x2f0c294812f076e) (w 0x166c46281c702ee 0xfb407080f1097e 0x1041ce85b51732 0x74c1a98a4906a2))))))) (q (q (q (q (q (q (w 0x313427b89830cf2 0x106015867111de 0xe4447783e508dd 0xfbc4d441d38726) (w 0x19c4356863086a3 0x74c1df44bf8056 0x3843e580410d5a 0x19c462684bf118a)) (q (w 0xd1c6b740418056 0x12fe356859283a7 0x186e015866f169e 0x2f406083d116cd) (w 0x4f406f885a8183 0x25c0248811023e 0x12fc2de802b0cde 0x216a1e8cc4d0c36))) (q (q (w 0x18c609c86219c66 0x31ca31dc34717f1 0x16f430d83d10c62 0xac3378c4d097e) (w 0x49604b812487a3 0x16f21e8c3d11811 0x31342c986ad0c62 0xac33783d118e6)) (q (w 0x164e023822887a3 0x19bc25f83d1169d 0x34cc49e43d18056 0x136457f84da897f) (w 0x186e11a81648b7b 0x1582318c43708b9 0x4c441e463d87ba 0x319c446463f9106)))) (q (q (q (w 0x19064428879110e 0x190e42386651085 0xab232ac34700e1 0x196e1e7835b86b6) (w 0x13ca298c5a30a61 0x7142cc44f3879a 0x66c57281648cdf 0x1a161eb8bb28d03)) (q (w 0xeee1dd83bd0b9d 0x1ae086836700d5 0x2c6a1b3c2990411 0xf4058468f8026) (w 0x2c61ac82ad047a 0x16c058868f0429 0xa64708803106ce 0x2c410488aa8163))) (q (q (w 0x2c601e829906ca 0x22c401889ed1151 0x198c352468f8162 0x13f41ad46638f8a) (w 0x1a3e058868f0b66 0xc2058c0b10b65 0x140e058868f0a06 0x2c428182fd1255)) (q (w 0xd72058c0310d1e 0x2d64058810d09fa 0x10aa058c0b1021a 0xb4a281c42d07fe) (w 0x22f40c388570686 0x27416c82bd0282 0x9a45f08cf10436 0x1abc59184fd11fe))))) (q (q (q (q (w 0x1a3e35584fd11fe 0x156400685e1159d 0x1a4e0c383b5171a 0x16545f0894514ad) (w 0xa8c6058c530f32 0x34aa34bc1370896 0x51c34b87fb144e 0x27b469546978292)) (q (w 0xb642848d568d3b 0xa8c15a871517c2 0xa8e67886970d3a 0x142600b80151719) (w 0x86c34982a30a4d 0x13f434786ab0d5e 0x2eb432f857e8437 0x33aa151ca230ab2))) (q (q (w 0x18046bc84d30d22 0x9a41fa85271746 0xb9435a43f599e2 0xc6407383470686) (w 0x2c740c7859514ae 0x140c21682a307ea 0x2a4051800d0856 0x142467882690026)) (q (w 0xd0c58d80e68547 0x295c18c8d55117a 0x2c740bd8cf10b2a 0x142413482bd001e) (w 0x18040a98d7881cf 0x10b41fa858101ce 0xaf400781870a06 0x142467882690546)))) (q (q (q (w 0xa8e0078db481cf 0xb965c680a91255 0x6bc5e5832903fd 0x26d20ffcd55051e) (w 0xb4c6bc831b0a36 0x157c0ff8b950f62 0xafc058893b15f6 0x13f447f82251266)) (q (w 0x365c1a1885683ff 0x7fc16d8b950282 0x59c47f893719e2 0x61c0c0807902f6) (w 0x2c427e80e705ca 0x1a843ec417b8436 0x295c2af864b035e 0x195c348893b15f6))) (q (q (w 0x149c3008d790c0e 0x61c03c893302f6 0x23fc17281670302 0x33c415f80e7126e) (w 0x86c13484fd0162 0x5ee45e8a8c81cf 0x9a45c781dd0d02 0xaf4675828b0336)) (q (w 0x1d6a0ffc269056e 0xd1c431833d0282 0xac33689830bae 0x175c3568b428437) (w 0x1a62169c02b0cda 0xc5439b81c903c2 0x1fdc0728d851616 0x86c4c1865105a6)))))) (q (q (q (q (q (w 0x17020f0c5d70d52 0x6fc39b86990806 0xc5c18a84d709b2 0xbc2169c6a90d56) (w 0x19440f082d301c6 0x175c356821b1306 0x78427b83d883c3 0x175c356875b0ca2)) (q (w 0x17a20f0c02b0cda 0xba10dc9e30abe 0xa3c5e585271006 0x1fd2169c1e11836) (w 0xcf43aa42e5861e 0x2214678812b1216 0x2e3c07180e510c6 0x13a172c1e105ca))) (q (q (w 0x2bd44318cf105c6 0xcf41a283471216 0xb4c0f082e50b06 0xb9667881e0809f) (w 0x359c10781e315e9 0xc3c17282a30302 0x83e02782d303c2 0x2214485812f107d)) (q (w 0x2bd405182dd05c6 0x7fc5c781bf1c4e 0xb4c0f0804f041e 0x83e6bd8946809f) (w 0x2d0a16ec0e30b05 0x46c17b42f189fa 0x3942c186a916e6 0x33ac16982f1110a)))) (q (q (q (w 0x295c107858d02b2 0x78467881e1009e 0x253c19e8070809f 0xb72107c04f0cce) (w 0x274051820f068e 0x78452b8b8f0152 0x72470d8a88841f 0x199c4a742d38546)) (q (w 0x170216ec0a9009e 0x2a9434c85db1ba6 0x72429384d117ee 0x58c30f8ca505b6) (w 0x1424172815b02be 0x279a16dc1e10546 0x8540bdc1a102f6 0xa8c17282b10392))) (q (q (w 0xc3c16e82db03c2 0x2dea0e4c20f0152 0x27417281c909fa 0x19520e4c2dd0d52) (w 0x7740bd82d3067a 0x7246758ae50fea 0x784151809d0146 0xb94158804f0cce)) (q (w 0x36c5dd40a3841e 0x38c07282e110d6 0xb9402786670b06 0x36e0f080a303fe) (w 0x5ee1c68a9705ed 0x2e3444c8ab1005d 0x33220e4c1e10146 0x83e52b8d55068a))))) (q (q (q (q (w 0x13c33981c9169d 0x46c0bd41c989fa 0x83c44c8a9716e6 0x66c06d81c901ca) (w 0xb940518b8d03fe 0x13e0f0804f0ce6 0x28e47186751215 0x329206dc20b056d)) (q (w 0x13f40cd82f71132 0x36c02781e11692 0x2ae70180ab0c6e 0x2ac423584470a4d) (w 0x1bbc04c82bd005e 0x13c0f0868d0156 0x185c4a486028133 0x2d240f080991602))) (q (q (w 0x28a04cc04f0d1a 0x1aa45a440ab825e 0x1f405540db809e 0x1bbc04c8b0d01b6) (w 0xbec185407d809e 0x28a055c04f00fa 0x19d440c40db826e 0xb7c06d411b900e)) (q (w 0x1f404c8b0d0156 0x304408d404f809e 0x51c0a48b0d0dde 0x2d2435680a301b6) (w 0x924176838080fb 0x28e1a38c228133 0x1ab40518dc90e29 0x214c21488748147)))) (q (q (q (w 0x28c03e401b8036 0x105c33983e08147 0x2d3c3398b6a8157 0x1f435680ab0c76) (w 0x199c56040a38146 0x37240718bbb170a 0x28c03e8583062a 0x20fc6c98bba81b7)) (q (w 0x46e431813b025a 0x46c3338dc91709 0xcec1bd8ddf117a 0x1ac406d83370672) (w 0x28c2c1807d03c2 0x211c608882081b7 0x4ac09c813d111a 0x5ee64f86b88237))) (q (q (w 0x38c0bd81371775 0x1f4489811b10d6 0x46e06d80a30b06 0x38c0bd8b431775) (w 0x199c051858300fa 0x20fa03ec0db0236 0x4e409e8bbb185e 0x242c03e88630256)) (q (w 0x36c051811b0cce 0x28e3318dfa80fb 0x15c206dc3651415 0xe441f2411b8ce6) (w 0x4e631684968257 0x19a050c6710141 0x19a406740678c56 0x4f60e28212819f))))))))) (q (q (q (q (q (q (q (q (w 0x2ab2051c1f10145 0xe5409541c98c5a 0x7fe1b287008257 0x3a2105c63514dd) (w 0x18dc24740e99bf6 0x84e31a82a0841f 0x2392150c6b71215 0x142a158c9210cea)) (q (w 0x28b42e581a500b2 0x2cac43842b7876a 0x2214339887c85a7 0xb762358c3e85b7) (w 0xb7e65c83b712f9 0x28fa170ca031451 0x115c5ba83b11c52 0xbc619185a685cb))) (q (q (w 0x13e02782690d19 0xbde1ae84fd16b1 0x238217dc5c313f1 0xc2e4c9884715e2) (w 0xc6631782c90639 0xca668481a51a45 0x244a0e0c1c11a49 0x1da19ec9030cd2)) (q (w 0x1f244af4345806a 0x24fc31a82d686f7 0x21f444188710dda 0x12fa1cacb590b06) (w 0xdee49e898d06f6 0x192a1ecc1070e29 0xe3c4e3831d137e 0xb4e169888a87c3)))) (q (q (q (w 0xf964418a991115 0x1ffa1fac48b0c51 0x8b643a8887045a 0x18f2201c03713b1) (w 0x21e443e86eb1516 0x10a6270893c882f 0x2232223c7c71115 0x41222bc87d0cd2)) (q (w 0x10a4496448b81d6 0x8ee11d861a8853 0x2ac09b8e3305b5 0x160c35682a10d1a) (w 0x123e01b81068157 0x129c25683c90b99 0x7ec3c781c88793 0x48c0528900892f))) (q (q (w 0x13463548c2c897f 0x244a020c0411859 0x19ac41644f78cd6 0x51c27b4503908e) (w 0x23fa27bc503077e 0x330a285c90d086e 0x15c609b80c3012e 0x13de39a891309ee)) (q (w 0x19ac4718571077d 0x1ac4282873509ee 0xe4e35483930722 0x21ac35881411225) (w 0x1cd433589751966 0x238a1dfc6a90726 0x32cc42881410d62 0x1aa439a83bf11de))))) (q (q (q (q (w 0x58460243938726 0x20821dfc16302ba 0x12da27bc8070cd6 0x134401789a707da) (w 0xefc5a487350726 0xe4c644802e8727 0x21aa1c9c4d10e6a 0xe4a1dfc8510cd6)) (q (w 0x8e46a743938d52 0x14166d184d18466 0x2622b8c6ad0569 0xcec64c45a78566) (w 0x4e444545c1856a 0x371c35882bf110e 0xad462983810d66 0x220c2e080311776))) (q (q (w 0x29922e1cb2d0ae2 0x8f415a445f88be 0x1c6c19545c38b86 0xf440b382c3054a) (w 0x99c255887114ca 0xc4c43a825304c6 0x33f411e84d101c6 0x7c42e18a1d153e)) (q (w 0x170441282f90062 0xba46a442c39932 0xce46a745c18702 0x8f42d385c1066e) (w 0x14160ad85048b4f 0x170616185a70e29 0x13441898541154d 0x7c450e8a9f0482)))) (q (q (q (w 0x14545ab454185f2 0xa9c1bb837308ba 0x2a0436480bd011e 0x29941dc838f003a) (w 0x98c133828310e2 0x21c43a803104a6 0x2acc23f8882854f 0x15443ce88790b16)) (q (w 0xc4295845f0772 0x347435a4373910a 0xee43ce858b0a36 0x221416185a70062) (w 0x1504446847d1776 0xdde2e08505128a 0x356454582eb0aad 0x38c43e837306ee))) (q (q (w 0xa9c1898315035e 0x169c440888708fa 0x15045dd8885111a 0x21c0af8505128a) (w 0xe52153c2c30b82 0x150c10a844b0302 0x324071804b165a 0x2d0406041818482)) (q (w 0x4045728105006e 0x21c15382410302 0x25142a082c31102 0xa4a0c0c5050b82) (w 0xd40f7850f0096 0x6042688d4f037e 0x170428289450a82 0x117c169831c8303)))))) (q (q (q (q (q (w 0x181c30f84a5013a 0xc414b80c7017a 0x2acc0b641bf9116 0x37e42d188830666) (w 0x21fc436852b06e6 0x7be4458885110e 0x146c29382b7082d 0x1ce41bc81ef071a)) (q (w 0x2a2c1ef8e1f13ea 0x6fc15f82d910e2 0xc418981af040e 0x9cc33c887505f2) (w 0xb6c43e86a90432 0x7be04782b8837f 0x21c454582d3017a 0x6fc12982630506))) (q (q (w 0x3b401880e305b6 0x6fe4a286a9010e 0x18ac43882d303dd 0x7841298263017a) (w 0x4845088ae51112 0xc4354888b037e 0x6fe04389451102 0x355405e80130955)) (q (w 0x6fc17c81f1143a 0x169c4408241004a 0x12ba012c087128a 0x157c15f84a503c2) (w 0x267405e80bf071a 0x2cb45a08bf71106 0x222c692804b003a 0x21c01888870d52)))) (q (q (q (w 0x9601286ab153e 0x12c0dfc01d19d9 0x60401284d11a9e 0x9616185050b82) (w 0x76a0c0c04d1a55 0xa3405f41db87ba 0x4e448441ef818a 0x2182103c797121a)) (q (w 0x98e43288690842 0xb4442784fd10a5 0x52440f42938592 0xa4e1498822852f) (w 0xa9e0f0826700f9 0xb0e23384b5093d 0x14941d68dc10419 0x1ce414e8a34841b))) (q (q (w 0xa7c70f83e308c6 0x34aa168c31f036e 0x11ac6c842d380ae 0x2442175c90105b7) (w 0x110c2af831f8d52 0x24341b0816f0876 0xa8c48988bf1192 0x242401f87970cd2)) (q (w 0x240c5b6800f1aca 0x2024156805500f2 0xcce00882eb0092 0x240c15683d71755) (w 0x16c44d584c086e7 0x1aac48983730b36 0x7fc23981af06c2 0x2424483803f0c6a))))) (q (q (q (q (w 0xab403c800f1aca 0xbac024880900aa 0xccc6c884590022 0x2c7c5c083728667) (w 0x12ec26043738d5e 0xab41b982071222 0x81c18f4373894a 0xafc1b98913117e)) (q (w 0x2e343ed8b910bfa 0x129422c83331192 0x3415684a11b22 0xbac00780111aca) (w 0x2404024880900aa 0x36437b81bc840f 0x1ac0e780d701a6 0x238a069c1ff08e6))) (q (q (w 0x3dc46480d9171a 0x1b6c44a88fd01a6 0x21d2069c2ad0656 0x34a06bc207078e) (w 0x240c25e8669021e 0xad420183d881ef 0x214c07b81bd920e 0x160401f80c9019a)) (q (w 0x34250890310ea 0x81c02e82ad00f2 0x18d4480800301ae 0x359448482a31192) (w 0x34c207bc00f0022 0x157c28684430432 0x1a64486850b0bee 0xab41a385b50d56)))) (q (q (q (w 0xb2175c9111212 0xbac489866909c2 0xad44ec84bb006e 0x18d40b780f70e2a) (w 0x241c01f82a31192 0x240c43a8909000a 0x364422c800d0942 0x1e400780111aca)) (q (w 0x35c103805d055a 0x2baa07bc9010006 0x137c0c881fb0742 0x1ec3b587630a2a) (w 0xee41e780d3005a 0x12ec18d8b810866 0xab438a82b5037a 0x3644848895120a))) (q (q (w 0x238c3cb80eb10ea 0x23fc02e800301ee 0x240c1038581007e 0x364422c800d0942) (w 0x3c0088d651202 0x60415680d700f2 0x157c10540d3840e 0x3de19b8d1681af)) (q (w 0x6062a9865d12f9 0x6f667f8dc10739 0x22425a809f0c71 0x81e38a82b51202) (w 0x113c1038049097d 0x1e440164207920e 0x15642708b811202 0x3c00889030e6a))))))) (q (q (q (q (q (q (w 0x48c66180c901be 0x51441780971baa 0x81c4048d2b1346 0x244c35785e1055a) (w 0x138403942078d56 0xbae02481248417 0xad20bdc0e102f5 0x64218fc4fd13da)) (q (w 0x14cc2ea433381b2 0x13e02783d086e7 0x270411284c90fc5 0xd042cb4377936e) (w 0x100460543959622 0x12ec18f43a1880e 0x1d9a18fc02f09f2 0x7b434c43ad85b2))) (q (q (w 0x63a0f6c3530216 0x19a4423418f84d2 0x10ac42b43c7906e 0x5d4514885687b3) (w 0x1006432842f086e 0x215a201c1c50add 0x10bc21b817513d2 0x199c1e7440790ca)) (q (w 0x19a43338a42882f 0x118e0d1885288bf 0x269c42c44ab8d62 0x13a42538c76897b) (w 0x15a465583ba897f 0x3032260c3a9095a 0x1acc23144d19696 0x68e1b681a289bf)))) (q (q (q (w 0x216227cc01316f9 0x6146e84505876e 0x2c9442c450b96ea 0x13e442f850513fe) (w 0x13e65f884ab09be 0x19a463b8a851ad9 0x11ac42b885b1ae6 0x134461c8a330926)) (q (w 0x13f43a2885f005e 0x68c42986ad10d6 0x5425584df10ca 0x48c17b45058022) (w 0x5600a80110a0a 0x13f401e820910a1 0x143604f8c988a0b 0xf66217843707b1))) (q (q (w 0x6401780a50a19 0x35cc33485008a1b 0x128416d84a510b6 0x1434006886b0802) (w 0x12ac3a280150a0a 0x68c42986ad09fa 0x165a200c85909be 0x1dd42cf8a590996)) (q (w 0x339408c82cf10c6 0x129442d8d730cd2 0x128422c846b10ae 0xf6401784d11872) (w 0x54200800f0026 0x217c27c88610abe 0x137c43284ab10d2 0x68c42986ad10d6))))) (q (q (q (q (w 0x216c334849a802b 0x11ac42b84a5059f 0xbc2688c390942 0x1c2ad850510c2) (w 0x5400580050012 0x68c42986ad10d6 0x21a442f84df10ca 0x11ac16740158956)) (q (w 0x141425084a3094a 0x21842558869000e 0x27d42a2884c800f 0x117c2ca83df042e) (w 0x1c0588857085a 0x13f43a2884f0a36 0x21842af80150a4e 0x2c00284ab10d2))) (q (q (w 0xf4c0d5857e800f 0x6ac00585588357 0x1c43541ab8956 0x21940d584630d5a) (w 0x1e42c84df0012 0x10b4113804d0ff9 0xadc1da8b5d109a 0x2d145d983d7080e)) (q (w 0x149c70f83df0f5e 0x146c25585810cce 0x14c59741ab8b8a 0x175410c821500b6) (w 0xf6202dce1f0f5e 0x213402d817500a6 0x152c1cf816702de 0x146c1c78b5f0fc2)))) (q (q (q (w 0x171435a84fd109e 0x16e25588690abe 0x216c017846b13f9 0x218402d866908be) (w 0x215c0d588630a4a 0x279202dc679002a 0x269c26e8c89094a 0x19a442d84ab10d2)) (q (w 0xa4c1cf867c82eb 0x12944ec850d02de 0x322416d8b65109a 0x1c434885f1b7e) (w 0x12ac35a84fd109e 0x11ac00a852510c2 0x19a442d817507da 0x21842af8679077e))) (q (q (w 0x149401784ab10d2 0x171402d8437002a 0x16ac7268a9882eb 0x173c0b687491396) (w 0x1f345af84ad182e 0xe3c24d84bf0f5e 0x21842af81751c3e 0x2154425885d0a4a)) (q (w 0x213c00a851b10d2 0x171433c86b509fa 0x5b602d84370956 0x35cc5d983d70979) (w 0xf7c0418b4509ba 0x16c0b688630cce 0x5428d84ab10d2 0x1ab4231405b8cf2)))))) (q (q (q (q (q (w 0x15d202dc05b10d6 0xd6c1ae884d0a12 0x163c01e8851166e 0x1e003803d10a2) (w 0x335c1db886f0575 0x218405485251132 0x16c316874510b2 0x12ac43485c5000e)) (q (w 0x137c4324007802a 0x116429a4007800e 0x16e2558d6c802b 0x1f3413b8c8318c5) (w 0xc3403385350f5e 0x27c24f84591c3e 0x12b428b8513005e 0x138c4328665094e))) (q (q (w 0x214c35686b310d6 0x2154425805b0346 0x21a400388670c56 0xd720b6c4a50956) (w 0x28c282884d1c42 0xf4428805b0412 0x15ec0a1405b82da 0xd744268e211046)) (q (w 0x82427e885306b6 0x3932051c03d10a2 0x12fc3a88c1f194e 0x1ebc160843718ee) (w 0x1f3432485690fbe 0x171c03341439c3e 0x199470f87750232 0x101c2e9416d8c56)))) (q (q (q (w 0x307c726868703aa 0x15a40b684e90ea2 0x1ebc3e687df0c92 0x98c12f8e1f0582) (w 0x21ac27188650cca 0x13f435686b3109e 0x18ac02d80a308c6 0x12ac434800710ce)) (q (w 0x1e42a884b10ba 0x11dc06d80451c85 0x7fc290405b836e 0x1aec0ab86e5008a) (w 0x382c02d821d0442 0x1d2c3014045836e 0x29416e405b8f4e 0xbc31980331442))) (q (q (w 0x14945ba40a38532 0xa6451086330066 0xba019c02f0e5a 0x74c1fc41758e5a) (w 0x1ab408d8911035e 0xf74699875d0f3a 0x26140518aed1276 0x5d401f862f0066)) (q (w 0x68e0ba80570532 0x1e7408d80551605 0xfc0d18d330eba 0x5d402b893b07ba) (w 0x2bb43178033130a 0x108a08dc2990146 0x10ec11382af0b0a 0xc9c024881f00f2))))) (q (q (q (q (w 0xfc351811b0a36 0x5d402b893b07ba 0xcc4c2802f1442 0xa640518aed0c5e) (w 0x46c3558c5e8237 0x524488411b8532 0x5d4024881f0d66 0x1240ba41a38c5e)) (q (w 0xabc11384cc8357 0x16840d5881f0876 0x46c5da81a31316 0xfc02b893b07ba) (w 0x2bb4019898502ea 0x18bc351888b0146 0x304440b40338532 0x24243f18c330292))) (q (q (w 0x18d414c8a210d62 0x14dc02b8e288147 0x9ac3d381088237 0x5d658382e48213) (w 0x82417b82fd005d 0x2664474802e8347 0x68e15682f70346 0x141c17b88e91165)) (q (w 0x1a920d1c1a306b6 0x68a0d5c1a309fa 0xf5c20942098b1e 0x8245fd872c844f) (w 0x68c27e82f7005e 0xd1c52b41a38356 0x82629987208357 0x98e0e28aa7153d)))) (q (q (q (w 0x281213bc0e30fa1 0x1122149c013001a 0x8ea157c3ef0766 0x7d60fa8d8304ca) (w 0x13ba132c1a30841 0xb7601582cf88d6 0x15b217bc3250619 0xaa17ec62b0c12)) (q (w 0x1e2c41a43279aca 0xd5a1adc8c318a6 0xc040ff4357836e 0x23c02382ab00d6) (w 0xe7c58e84a31066 0x149441e816f0a9e 0x20ac16d8ab50a36 0xcac38d846b105a))) (q (q (w 0x140c27e83df13ea 0x95412d80448603 0xd5c53d8b4504ba 0x3222022c32b07be) (w 0x18544194255837a 0x146c58f870d07ae 0xe3c3b187c10bde 0xe0212dc829079e)) (q (w 0xd5e27e85bf05ea 0x1d842cd80470b0d 0x28a421c883f1066 0xd0441481c7008a) (w 0x18c4168503047a 0xa5413b83810216 0x209c0af8289051e 0x2b0c41588391062)))))))) (q (q (q (q (q (q (w 0xd06420884709fa 0x18a41aec46b14ed 0x211431783410c4a 0x13f441586b30d62) (w 0x20bc3c588250d5a 0xd74312434186b6 0xd041a486b11886 0xd061ad882f0d5a)) (q (w 0x20fa1aec6b10e95 0x140c414816b0602 0xa241c08277047a 0x18a451b86230c5e) (w 0x1acc42086b1108a 0xd0426e84f106ba 0x13f4561882b0c0e 0x1e2c41286ad108e))) (q (q (w 0x20ca144c35b105e 0x12942818c771452 0xf143018c0d04ce 0x137427e8ac308d6) (w 0x9c463b88328683 0x54606435d894a 0xac416825d002b 0x137441d8cb306ba)) (q (w 0xed641588450c5e 0x38c18a82530029 0x5ac41f835d076a 0xd0401586430c12) (w 0x1acc42088471586 0x13f441588450c5e 0x5641d8cb309ba 0x144c2538c1f08c1)))) (q (q (q (w 0x182412f864b0a2e 0x387c3ef87cd0eea 0xbe412e825a862b 0x76436f87310662) (w 0x5ac1868425107e 0x18bc0768839104e 0x182441784fd1056 0x1454274820883b3)) (q (w 0xe0410c823d03b2 0x209c18a82bf058e 0x21044238ac31062 0x13f4415862f0d66) (w 0x20bc35686430056 0xc045d741d986b6 0x8f451480371052 0xa1c1c0810b00c6))) (q (q (w 0x11ac3018db91482 0x2114317801503b2 0x1ab427e8ac31056 0x20bc144878b104a) (w 0x20bc358827306b6 0x36e4520401586b6 0xff416d807483b3 0x11ac3018c0d03b2)) (q (w 0x32442aa41d99076 0xf843e082570413 0x190c304838f062a 0x6a40d381d90056) (w 0x9241c082bf0336 0x1ac442283570c5e 0x209c3598841002a 0x13f4561882b1062))))) (q (q (q (q (w 0x1e2c41286ad108e 0x56144835b105e 0xc6c235805b059d 0x17c406482ca80b7) (w 0x182412e8485061a 0x1b3c3e0805b0056 0x2114317832b071e 0xcec41685030d62)) (q (w 0x20ac14480150636 0x1ab442384fd1586 0x33d200ac35b105e 0x338200ac01502f6) (w 0x5464c805b8f16 0x7663568846802b 0x13f4415862f02f9 0x23c24e84fa84b7))) (q (q (w 0x1ac22c8763094a 0x96c01683cf18ee 0x13f44158047086e 0x9ec35d425b904a) (w 0x53c1b58433054a 0x7fc11081cf036a 0x2efc41e809308e6 0x20c4413806b011e)) (q (w 0x24e195871b1072 0x10b41cf81c902f9 0xfc5b1883d02de 0x1dbc08983d70126) (w 0xb41e78b5f08b2 0x13f4561882b071e 0x20dc06c835b105e 0x2b0c12d8833002a)))) (q (q (q (w 0x3641ad882f09fa 0xb344128015106e 0x20ac35888450c5e 0x1e2c1ad882f09fa) (w 0x44e1e1802a8127 0xf020bec0d9090a 0x20f41f0822f0abe 0x115436a8d6b0e0e)) (q (w 0x209c0c581a90336 0x18bc70f87af1072 0x20a441784fd1056 0x2f54573422f857e) (w 0x2b4c18a802b045e 0xc8c1908381057e 0xb422c817d0636 0x2104356884709c2))) (q (q (w 0x209c414823d0d66 0x36417c805f1062 0x19dc1dc878b104a 0x21143178015106e) (w 0x13f4561882b0d62 0x76202fc35b105e 0x19dc02f809309c2 0xd6c4178015106e)) (q (w 0x222c09a881e80bf 0x5f61ad882e8127 0x76627285a90849 0x18cc12e81fd0c09) (w 0x222a117c36507e2 0x11ac015425b8b5e 0x99e133802a850f 0xaa144c6010055)))))) (q (q (w 0x180c01542cb8bfe 0xc06292802a859f 0x14aa1a0c5e70c4d 0x17f401543578bce) (w 0xed62fb802a86bb 0x11c2136c5e704d9 0x187401543c18bce 0x54e0a9802a8787)) (q (w 0x11ba1e9c4670055 0x17ec01543d98bce 0x9a6134802a87c3 0xaa1fcc5e70a51) (w 0x4018ae6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1094496220117393614),(3,1277980),(10,120410952892440),(13,105563720745104),(16,972888030699503764),(18,842269348190101534),(20,6126025544605040431963892701560870),(21,1982578),(22,36876591344228784283303962),(23,214),(24,10603716638),(25,136347428249630),(29,66498447197157976588845200),(30,516155),(32,133053390495867),(34,11419342047736844119066773673977670690109711990815),(39,128657491681403),(45,118208171573400),(47,968357492499636248),(49,66498631664601462463430801),(51,4612231017211466842174),(53,36876591177562608963338254),(56,105563720745112),(57,32342160285473544417697806),(60,11677450286),(62,15704932475),(63,114852565094406983399596124),(65,2535603294400404419689997725720638),(72,136355683680375),(73,136350046224504),(76,869298093518168209),(80,309521584070553912365539541018),(81,15436013623),(85,15705260155),(86,209465153339454),(87,4624936612328326437093035213947016),(88,639039),(96,68916926097749931902288020),(97,1135009371282956318),(101,13577366650333239451665),(103,8965680634653556826141),(105,8966176085594927652928),(107,886401642377635721902182293551),(109,11142297321521979711530),(110,131951596797983),(115,133603213631566),(116,4868347812306426689767446065569834),(121,118210050646173),(123,1094480824873951402),(127,4462667441651053929332178511077516),(132,66497783087353573571510412),(137,126035128894303908177338399),(139,12765709916036747903050),(140,193520221225040),(141,69823841881953629843873951),(142,87421510402193),(144,73450656103665879947215002),(146,87421510426766),(149,14430052505),(156,36876702119275416187813944),(158,1058448728581857422),(161,93547250088518151964174614189457179079458770274148386),(167,247607957310063223078939590666),(168,14351864159359312584731),(169,1139545409791606890),(171,14905419600110310195234),(181,309521886412797395996427124798),(182,309521584070648512698940850238),(184,37783285803524145505853482),(185,12886147216),(186,8523413693781327339622),(188,4501537011730468913178),(189,14698143901),(190,12886147096),(191,1349348908758004822155200623788803111046733858),(192,1080990919330308294),(198,968376734893449358),(199,8966135553199758074039),(200,12765696388194831515674),(203,102265185828922),(206,106113476198430),(207,36876591222615649949253680),(209,63),(213,9335146978823103660189),(217,7121285482350571135129),(220,127558852731055),(221,972895727683584150),(222,8966176092744169758924),(223,6494033123003228889230),(224,129204428857517),(228,13208413754460270542886),(229,8633913992795529773222),(233,1139513521471742109),(236,309521886412797395995353260094),(237,12322906976431257542670),(239,2535548816574497813501294384840738),(240,16242262139),(243,129206173704365),(244,9297969755651815989363),(246,9335151500564001693844),(247,972877035583225992),(250,73451135912689120964960431),(251,131951999451161),(252,13577348635934461386769),(253,1504246261309030414),(255,4501469454986473979918),(259,132505178472512),(260,7505066027350937424589376090693682),(261,37782879876061586990424078),(262,1094503917571203273),(263,41875590804629670293873445179901853752),(265,1042418959786412277015595376678),(269,62480977209098977348687172588777701414),(275,8707854109071897624651),(276,1504245711217672206),(277,810742502202245148),(278,8855301933380122583070),(279,302092128379910232181659844623),(285,1085492866602901679),(295,1080969475833340078),(298,73450914551760238799413452),(301,1116979579207753758),(303,4612231017210124419128),(304,96768768688143),(305,9298240006267967332527),(306,4501550553319300980824),(307,102816485367922),(308,102816619585650),(310,100067639189619),(311,36876591411765184360210458),(312,1058466323519627465),(314,11745296527),(315,986394433817034909),(318,1819518574713471015),(320,127243722429311588778786836),(322,972895728824606886),(323,120410953375858),(324,134155586650226),(329,129205167054999),(331,136349106503745),(333,66498926812511039862808716),(335,309520977762821076142776508458),(336,1053962172458033216),(337,133603213631631),(339,128655411290235),(342,12885426239),(343,1058466323385409711),(344,128655343706179),(345,869298644481982494),(346,12886196376),(347,1117024664487059631),(348,36876591209101552196665366),(353,1094492921246458006),(357,134155586912370),(358,106113073545240),(359,134154512908402),(360,2535603290167208466457010643533871),(361,113812339556495),(363,190773455667262),(365,133605361377423),(366,6369280796784796499743474813730875),(367,9150666051479267893407),(368,1026938926769234065),(370,8523422707028097401039),(373,87421510426769),(376,114852565098911132379734061),(379,37783396492987538264776733),(381,623994324019996184319509495980),(382,37783396492999086156791868),(384,129208120270962),(385,11585104750433446281258),(386,11585104750433446281242),(387,990912328102273183),(388,126453501706271),(389,113648325319781065383968884),(390,4612231017210392854588),(394,170161456641868702350659133168958136811554),(396,36876702132777966987829273),(398,36876702141800561150246968),(399,16711803063),(403,1058472919313989746),(404,1040455770481967273),(405,237502699847742),(409,104576584812092059776671775),(414,1135026965750702144),(416,1117027411990839411),(418,7674638263315883761800),(424,1058466322848489614),(427,15705333875),(429,10201079832),(430,124808731189362),(431,131951999778928),(432,1080969473349263407),(433,76171477315281164759933111),(435,12549873719),(436,7017998479299053705295269300813850),(437,117570471175457090184601610),(439,119857371873370),(440,131951865233473),(441,36876591438811523149447216),(443,41210936217147720801256805294567571503),(445,827020117424760862824603811854),(446,968376734893449369),(453,247607957310063223079140941863),(454,1139544311555645621),(455,230905630081086),(457,16711630971),(458,76171182131347187381174413),(464,14832754893),(465,71032804604059206840443037),(466,179227241021511),(467,8966104026902922125513),(468,1585333595462557769),(469,1058460275534569670),(470,6752323568832181616776),(474,134705409843314),(476,228706606825534),(477,1657386792527667271),(479,1135009371148738588),(480,119860996235379),(481,139104664330354),(482,1094495120404390089),(483,1135026963066347544),(484,4237311749011205341691789795334883080027832354),(487,235303676592190),(488,16242131067),(489,118211795902578),(490,65289669010057027776749704),(492,117661972979827),(495,233104653336638),(496,134704335839346),(497,4353913519544891490351),(498,7626800098751577958477521500962846),(499,4193041052453353184219531882097124371404881967),(500,8855274904080005603375),(504,4501523500381562552346),(505,1053962723422486682),(506,1135043461982658740),(508,15436898419),(509,227056869498939),(510,125359158403281),(512,623996741871657937073956601970),(513,1058472919918141615),(519,32342381650910976496189482),(523,1927609367911030846),(524,1892581),(525,93698170950976262201860146),(526,37783285803524145908678718),(527,36876591452328370553634878),(528,36876702132791713634910270),(531,1053962173465280654),(532,1135026966689980494),(536,12483674158),(538,4505254168279410255556399132841752717999538210),(540,233104854663227),(545,279805883901564223847603159054),(547,136350046290040),(550,8892253978219175354504),(551,1085492868750647441),(553,131955422773392),(555,1135026963469000734),(558,37783285803524144297918512),(564,8966171583096624423118),(566,869293696008462448),(569,4501469454986541129742),(570,1080977170870444062),(573,131954281529456),(574,8855491084563197567006),(575,127008761307311),(578,517946946456313882),(581,66498963705999737104867476),(582,9150562451642387767445),(583,8117490733720444027025),(587,299615645461855750389538013198),(589,309521886523464344140969009214),(596,1504245711217238030),(599,36876702141793964080480312),(603,1121521666105204940),(607,309521886523486867636462673982),(608,62481180600172760894609167833792847943),(609,7018293144695921616968264259731482),(610,6125867125761287662359525789655054),(611,32340979549718945017839630),(612,36876702119275415650943024),(615,133055538454671),(616,9298276039463033037010),(627,1139513522008703133),(633,1080992017700995275),(635,1135009370343432208),(638,1581239),(639,15369502864),(643,105565331505198),(645,1117024664487215279),(648,11437499272096421175334),(652,203967595200574),(655,194620672491619),(656,194621209362531),(657,1080990366620901488),(659,15705358563),(663,36876591452328370553471026),(664,18777556488058128429460754557214982154),(675,1121514516997619865),(688,36876591411786626447687722),(691,7969961828121889087628),(695,127007485976746),(696,16979837080),(699,184176385900606),(700,1117024664621465800),(702,9150634525731381903510),(703,1117024664621220008),(705,138554170359931),(708,1630431716156735555),(710,8633923006042299809964),(711,12953542719),(713,12322780866295170981919),(718,1135043460169924701),(722,1860055373500473406),(726,70730683825120790760251596),(729,12214329398),(731,6125881982250684735367682497757198),(734,9298145413631751454874),(741,127007485984943),(744,1058458625931321514),(748,3689727159996663791687),(750,8080642294215360282803),(751,1302679),(758,136352328040568),(764,227057070923835),(773,923349533773119624),(774,131955220938833),(777,36574286196931021798768688),(780,1121529913046393045),(784,981887533775011868),(788,1135043461982617780),(792,37783285803524144230809648),(799,126454441640038),(800,911200040096166714917453103134),(801,1135040157205880856),(809,12322934006825852985414),(812,8375664084311025746090),(813,1927646201819086895),(816,131957033476281),(823,1062978719843836079),(829,299601136580997818180438376462),(834,13356357008817132494946),(838,128657491705979),(842,15369650290),(861,14315123789751604543522),(862,1026942225639629000),(863,2312442300355490579888528234397714),(864,1823994135250616330),(866,1842008533760098314),(867,15089887040847405711394),(868,3449143),(869,2941239),(871,3547451),(876,1026926829993599151),(884,1135026962529230864),(886,1135026963468754974),(888,12064621012759039246370),(889,3186987),(890,8855419025868774957083),(893,3383599),(901,1117024664621359281),(902,8670987648569691291822),(905,8412701700842472407194),(906,12886196380),(907,981886983012835344),(909,3547447),(913,3350841),(916,1134993977985957913),(918,14429708430),(919,2028399435128454376716930002468892),(922,138553096355963),(927,1693419988264460376),(928,1117020815256895700),(931,14942313105852063088706),(932,15052993570294320398402),(935,11437526296992653131814),(937,8117414164280441520273),(944,3481935),(945,3514703),(947,6789217056979600720008),(948,1040418382992457758),(949,3416411),(951,3514715),(956,9298240006267967209642),(961,869295894763380881),(962,1040451374918820039),(965,14429708433),(971,981890284366291008),(974,3416427),(978,1135039055748030576),(979,103916332564659),(987,1135043453794582643),(990,8855473062466562695215),(991,3416435),(992,3449203),(993,128658095792295),(997,1139531116342124698),(1000,869297544366366874),(1001,1040418383730794526),(1003,13356357034106503921771),(1006,15369502878),(1008,13208413754460270772294),(1009,126456723390566),(1025,1094501717473976503),(1110,1080983769819603056),(1115,1135043461781430389),(1116,108203214755541698122162214),(1117,76171477310752275358351477),(1118,124806650757288),(1184,1080992568060108912),(1185,1135039062123438192),(1186,6973711525362110013470),(1214,9150666051479267909830),(1226,1094495120471548102),(1227,13429788191944845393964),(1230,1117019162029252638),(1231,1504246261309063238),(1232,1504264403250921542),(1233,12886179984),(1235,1094495670428688586),(1237,1026938926232289433),(1239,539769061058762446553242501160),(1240,114363102445719),(1241,3383655),(1243,131951999451201),(1244,118211594076249),(1245,14832607381),(1246,1135035763588415581),(1250,15532703510497325678648),(1251,3449209),(1254,1026940026280878283),(1255,1094503917638443206),(1256,14497276047),(1258,8412692695292820635790),(1260,1026940026482163865),(1262,105565331505215),(1263,128652524994625),(1265,13872496542763753201752),(1269,7969952822571901829256),(1271,118208171548814),(1273,1080950781651853342),(1274,3481959),(1278,118211594543306),(1279,74962256293719262832951494),(1281,1026937277300465809),(1291,1080983767806247005),(1294,8670739917045080899614),(1299,13892837529),(1300,118211460325521),(1301,9150553451042148909206),(1303,968374535870169230),(1306,11806479192865622130736),(1308,14020088512500382261301),(1309,13577348635934796931113),(1312,102266998014131),(1314,8523422700980246069390),(1315,1026919682966642856),(1316,851266649557827642),(1317,1026926830329102489),(1318,118208171557017),(1319,118211594150038),(1320,118211393175694),(1321,3514721),(1323,1094478076094898346),(1324,3383643),(1331,1040449725382910154),(1334,3383607),(1338,9150404784419448447030),(1340,118211392954527),(1341,3547439),(1342,102265185861690),(1343,9335079442422691348680),(1345,117659825176744),(1346,7969948288735704694920),(1348,1135006073687965820),(1349,1116992773750186014),(1351,16309330098),(1352,1139539913509134509),(1353,1062978718233223343),(1356,113643491687329515422146616),(1358,1134993977985957953),(1359,129205167063215),(1360,1616854393935183942),(1363,9298240006267967250602),(1370,8966135553749580988598),(1373,8080597228530393317516),(1380,128653464928362),(1381,3383659),(1385,1116994424628682904),(1386,3383667),(1388,7933032294136094572686),(1389,8486484158686758821927),(1391,1099011914909573335),(1394,102816753819802),(1395,810742502202212376),(1401,9298275992726473170974),(1406,1053944579131490446),(1411,125908511481958),(1412,8412692696942356586638),(1416,111611974123661),(1417,1044962121573064870),(1418,108203214751035348977377327),(1421,13892837526),(1422,1058466322848465038),(1423,1058470170803519662),(1427,113262583742542),(1428,13060772240176380764199),(1431,10604478608),(1432,916112505662629218849355423799),(1433,8855148803289835233310),(1436,911200037070355696843114283038),(1437,990912328102273181),(1438,128652524994591),(1439,138551351181436),(1440,11812593815),(1442,3481963),(1446,869290946491195534),(1447,119859653623898),(1450,138551351017503),(1451,14020088508102268911676),(1453,76171182131347189529133243),(1455,3449191),(1456,118209782210714),(1457,1040449725315760270),(1458,14430126247),(1460,118207567044679),(1461,128655746646122),(1464,118211594494102),(1466,15503999119),(1467,9150666052579047956630),(1468,8080646800015419990166),(1474,138549069578364),(1476,8855491099955487432747),(1483,1094495120471548054),(1484,1139539913039519898),(1485,10671472667),(1488,8966144560948835467414),(1491,1040450275608510671),(1492,35667259696244533498601534),(1493,4612217493216700219454),(1496,10670530575),(1497,13356005721448725102666),(1498,1135043457754038391),(1501,1135035759562022942),(1502,1080963428250927248),(1504,1558314196654440474),(1506,8855364976073895190575),(1507,986402131606118542),(1508,10671538321),(1510,1657386792527913033),(1512,133055538471123),(1516,614091710584585833374241325254),(1517,1657386792527921231),(1518,8486430115490425069607),(1520,12282306713),(1524,828746454143238289),(1528,15571149026),(1530,118209782210702),(1534,118208171557006),(1535,118761685901462),(1538,9297996781647895527547),(1542,14497276114),(1544,10671562897),(1547,1657393389933232205),(1551,2535600816102142132265419658395682),(1554,623995230898868868974619549850),(1555,13356171447),(1556,1058470170803527855),(1558,138554706968699),(1564,1026938926433222798),(1565,14429708442),(1566,113260302041166),(1568,1135026962529476624),(1572,131954281480304),(1573,2941275),(1578,76171182131347190535807180),(1580,981886983549706264),(1581,138549069316161),(1582,14430101663),(1583,1117024661198004336),(1584,10671472663),(1585,2535581007851665260734022372622370),(1588,118761685434451),(1592,127558852821031),(1595,36876591438804926616690750),(1597,1139536064882999453),(1599,1094504467595583690),(1600,12215058486),(1601,931042135182654066981213962281),(1603,16980033590),(1604,133605361385687),(1606,8929206035155875692742),(1612,10604478616),(1614,9187573052624927908041),(1616,1139544311555875029),(1617,916113412504594915006008279122),(1622,105565330522143),(1623,1085496717980950733),(1625,1026942225773822109),(1626,127008090284182),(1627,1089973926376063130),(1628,127008090284191),(1629,118761685827743),(1631,105565331374134),(1633,120407194837142),(1634,1035926881885814886),(1637,1089973376687325334),(1641,133605831155925),(1642,8670987640872774353070),(1643,127008090284215),(1644,8929070911221921120426),(1647,12214992950),(1649,1058449279075893421),(1652,129207784546474),(1654,6494033123002691993736),(1655,9003105606939157643476),(1656,133603213639863),(1658,10604445840),(1659,6125881977415719326687508350492710),(1660,927828394320977935),(1661,100066161860662),(1663,1094503917571219669),(1666,113262583857230),(1667,100065759117343),(1668,1044962122311000233),(1669,8412701696994047139994),(1674,7674768869354344947848),(1676,7121262966551994310710),(1677,7121294492848293650486),(1682,11812593834),(1683,869296444452053046),(1685,12886196368),(1687,1085496717980573866),(1689,1504264403250921486),(1690,131951865561200),(1691,7600923336362504347663),(1693,837768498281513018),(1694,986391134678106271),(1695,121510666354899),(1696,11745353881),(1700,56523923687580202316316702),(1703,810742502202261534),(1705,20771662187728113116816957907787022386),(1707,864790096045736000),(1710,9150620988537844391975),(1721,138553096110173),(1726,6863008549519725232191),(1727,14429839519),(1728,7121294485151041167390),(1735,6899875013320668069918),(1736,14430126223),(1738,869293695673106552),(1741,869297544769175709),(1744,96768768680081),(1747,13577348635934797389872),(1748,8892141388778314014750),(1749,7969898747490334834833),(1752,8043649714780571410522),(1766,1058472916629209118),(1767,1117019163908300858),(1771,138548935098399),(1772,1026938926433222801),(1775,9298276039463032750258),(1777,1135026965347803194),(1779,1117012018358452376),(1787,623987674079266906143974391953),(1792,8855301948225745174700),(1794,2028399433919380983149711151349784),(1795,9298276032309361516649),(1796,1040450275608486038),(1807,227057339383870),(1810,14942425704639981224002),(1816,930968692939112474409955729464),(1817,12550660253),(1830,123617129618052973334986786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa203c5e71919 0x273c01544239942 0x10ce30c802a884b 0xaa21dcc9d0055) (w 0x2654015444998fe 0x117e677802a88ab 0xaa230cbd90055 0xe9c015446399a6)) (q (w 0x119e67f802a874f 0x332a235cab50055 0xd8c015446f8bce 0x11c66ef802a86c7) (w 0xaa23bcc890055 0x179c45b449d95be 0x12f6678802a8957 0xaa265c5e71175))) (q (q (w 0xf1401544cd94ae 0x137e5d0802a878b 0x83a1c6c38d0055 0x179c616420f8bce) (w 0x1396612802a89c7 0x242267c5e7099d 0xc01540918bce 0x13be401802a8007)) (q (w 0xaa234c4690055 0x48401544f1934e 0x84e109802a8243 0x3362067c0cf0055) (w 0x39c01544f98bce 0x13ee2f38cb681cf 0xf42280c5e717a1 0x179c0f043d18bce)))) (q (q (q (w 0x140e2f3864283c3 0xaa151c2a30055 0x179c0204505951e 0x6ae0d5802a8083) (w 0xaa106c20d0055 0x6f401540f781ee 0x34e069802a837b 0xaa284cb970055)) (q (w 0x134401542c38586 0x63e0c7802a89a3 0xaa16dc2db0055 0x95401541f583ea) (w 0x9561ac82ac8057 0x174a156c5e30e15 0x41a1acc88713e6 0x51440d450d81d6))) (q (q (w 0x355c0a3835a8a1f 0x21c43c5880486b7 0x144e427812d027e 0xbda292c3911bcd) (w 0x1ab447042f789da 0x144e289802e8a53 0xf6409889d91055 0x38cc3e588710902)) (q (w 0x78407188e11732 0x235402083d10cca 0xcec65643d98a26 0x13d46858405020e) (w 0x38c46a89d90972 0x10160178d070a26 0x1922240c4e10a51 0x12042948a7502da))))) (q (q (q (q (w 0x4dc46486b311b6 0x24446f85b3094a 0x12ec0488e1f0f9a 0x234443885b3005e) (w 0x21c41ec84051a0e 0xc8c1908e0482db 0x97c1868649032a 0x129444888d314ea)) (q (w 0x4c4294809111be 0x16cc0488e1f0f9a 0x168421a44059192 0xb540aa8a3904b2) (w 0x15a43a487470e46 0x4c435988db0842 0x13ac2748649032a 0x1ab44708a7504be))) (q (q (w 0x224446988c9080a 0x1f3446f84a51196 0xe3c3e08e1f0fbe 0xf6409b85b30122) (w 0x2460b688c710e2 0xf141ff86ab08a1 0x2764017415589e2 0xe5c24880c082db)) (q (w 0x5b60b680c68183 0x49465f419591aa 0x65404380ef1a32 0x144c0378075006e) (w 0x23241758cfa824b 0x144c07c80ef0702 0x102c46a816d032b 0xd2468c406980d2)))) (q (q (q (w 0x232404b8cfa82db 0xff4031816d04b3 0x144c46a80c7017a 0x23246088cfa80c7) (w 0x1b403180871a32 0x18e289812500d2 0x234422c820b11b1 0x15e427884a308c2)) (q (w 0xf3427987410122 0x4400681ad018a 0x321c47088d5001e 0x346c466842f007e) (w 0x33ec46483810a26 0x23241c086b101fa 0x280c227804919f6 0x144c03180650112))) (q (q (w 0x3405e406991aa 0x1a603180690123 0x32fa048c09100c5 0x65403b40c79a32) (w 0x124063809100d2 0x144c0318091010e 0x346c057810a80c7 0x235417482ed1a32)) (q (w 0x1a605c80b30a26 0x18c0598bc919f5 0xd403440919192 0x18c28980911a4e) (w 0x2fc07782ea80d3 0x2462898069012e 0x33ea04bc09f005d 0xd469388c90122)))))) (q (q (q (q (q (w 0x1b2048c0630a26 0x9641748d19001a 0x33ea031c09100c6 0x33ea057c0630246) (w 0xba057c0af0092 0x232468c806d13a2 0x18c04881ef015e 0xbca031c01d00d2)) (q (w 0x18c66f40698516 0x24612982ce80c7 0x13c2031c0631901 0xfb459d40af87da) (w 0x31e18082628167 0x1c5a077c2971221 0x1afa07ec7970292 0xa94154807b04f2))) (q (q (w 0x496123834480f7 0x526319822f00d5 0x1aec0b482210405 0x8020b6c11506d6) (w 0xbfc13d833503aa 0x147c13e85ee832b 0x65418183e30362 0x5bc36087870e66)) (q (w 0xaac06a811101a2 0x29ec12e81490572 0x1f0419586cf0e36 0x3463388633071e) (w 0x144406acb290bdd 0x5b43c3827b04fe 0xfc40d881b50d82 0x254087826f090a)))) (q (q (q (w 0x29ec38d87c101a2 0x19c4319832b071e 0x34c150409584ba 0x181c24e40d187a2) (w 0x181c048410f8a36 0x7e00f80bc8123 0x2a0a056c0ad16ad 0x6560b1815d02c2)) (q (w 0x165a105c49d1505 0x88629d853707de 0x13fc1ad8c110fb9 0x91e0b1816102ba) (w 0x9660b1826b0a09 0x154c498839f0ca5 0x14e429b8961160e 0x9e6356824684df))) (q (q (w 0x9ee3a48e4d07cd 0x1a544a985dd1505 0x7a60f486690a0a 0x7543a387330661) (w 0x369c5e683db019a 0x9bc5d5802d1a9e 0x1a5422f84591afe 0x2b403f86110c1e)) (q (w 0x14dc4a984e102d6 0x2474296839b0a7a 0x1ac44b882f906da 0x387c3ef87af048e) (w 0x2a242d083df0ec2 0x58c0b0815d04f2 0x14dc03f820a819b 0x57413c8a890a7a))))) (q (q (q (q (w 0x1ac44b8816302c2 0x82e70f87df048e 0x38c59d87d7062d 0x1374276885f0676) (w 0xee43ce82470416 0x57413c8a890b42 0xa92105c16302c2 0x2f341298c1702fe)) (q (w 0x14142af816f1b4e 0x5ac03f8cc50c1e 0x334270807917e2 0x14dc2d0820b12a6) (w 0x247444e85390a5a 0x9e454484fd11aa 0x25c40b1816102ba 0x1f7c3d782470d62))) (q (q (w 0x336195871b1c3e 0x46422d84ad0e91 0x9c21782cb0d8a 0x2f0421584590102) (w 0x254c17d84e11756 0x14b41cc853d0a6e 0x9e4544891d113a 0xfc0b1816102ba)) (q (w 0x12fc260827a804f 0x9c1108931086e 0x87460b81c9073e 0x7fc06d855f02de) (w 0x10640d783d7198a 0x19bc2cc859700f2 0x2d7c3b580cd12ca 0x1dd43d787cd14f6)))) (q (q (q (w 0x387c195838f0772 0x227429d852d0a6e 0x2a2427e88d5123a 0x58c0b0815d04f2) (w 0x91c4b486b112e2 0x2a2412384fd03d2 0x58c0b0815d04f2 0x2062c78246804f)) (q (w 0x235431786b112e1 0x9a066c24709fa 0x132a013c0cd0102 0x2c1c28e85ef0d62) (w 0x23bc46a825904ba 0x9e4602838f0f82 0x5840138d7d019a 0x5740b1824709fa))) (q (q (w 0x15a417881de8103 0x25c425580831472 0x301448e889d0a5a 0x35f431881930fbe) (w 0x654040893117b6 0x33447785f90f5e 0x91c27e802704b2 0x57413c8a890b42)) (q (w 0x1ac44b4816302c2 0x1ac41234081848e 0x192c16383c882ff 0x108403387cd0fbe) (w 0x227458383fb0abe 0x25a406688d5123a 0x25c46028d7d11de 0x9c12c817f0956))))))) (q (q (q (q (q (q (w 0x254c270824709fa 0xe64040896518aa 0x57413c8a890a6e 0x584541816302c2) (w 0x97a040c15d02c6 0x247444e852d0286 0x35f40668a8911aa 0x5740b18161180a)) (q (w 0x9e40bf84ab12e2 0x91c27e802704b2 0x50e4b480811262 0xb043238c6317b5) (w 0x12fc46a891d113a 0x5846be8a89180a 0x1f34641815d02c6 0x12ac47785f90f5e))) (q (q (w 0x13f4013825904f2 0x2044988437048e 0x50c2568969019a 0x2582040c17f12e2) (w 0x20454c851118e2 0x17e419587cd0e36 0x9640bf89710956 0x9c4778d7d180a)) (q (w 0x14dc0b18969019a 0x235429c816102ba 0x1acc13c824709fa 0x13f415a4027848e) (w 0x13f404e82b48103 0xbc1e982e0813b 0x25c67a40cd804e 0x15c2066c0cd0287)))) (q (q (q (w 0x364242415d813e 0x5845d5888c82c3 0x122a0b0c3d70c66 0x326417c81610636) (w 0xb5c0c8416186de 0x65c19d81050192 0x2c464c836f02c2 0x18cc24383d1082a)) (q (w 0x3421683d7056a 0x18c241815d012e 0x125424c8407013a 0x25e22c802f019a) (w 0x126404b800d1639 0x4d440d4097805e 0x50c50189b0813b 0x9c01784650932))) (q (q (w 0x12640068426819b 0x3604b802f019a 0x200440c80451041 0x116403880b1026) (w 0xa006c5df0019 0x2f7410140978782 0xcac3b18a7b03f6 0x93422640cd879e)) (q (w 0xe5c27a80968287 0x78465783d082bb 0x58e013839c82c3 0x27620bfc0271399) (w 0x9c4d54193804e 0x65e01389fe832b 0x10020efc02713a9 0x9c0b241e9804e))))) (q (q (q (q (w 0x7fe01384b682cb 0x32ca105c02707f9 0x9c2304221804e 0x9360138c7a848f) (w 0x291212cc0271871 0x9c389426f804e 0x9ee0138a7e84f3 0x2c2213ec0270db1)) (q (w 0x9c35e4297804e 0xb2e01384de8543 0x48216ac0271a15 0x9c2274121804e) (w 0xbc601383a285d7 0x280a17dc027148d 0x9c17042ff804e 0xc0e0138dd885c3))) (q (q (w 0x292a172c02705c9 0x9c11d4331804e 0x6f601381bc8477 0x7d2015c0270055) (w 0x9c06041f5804e 0x30663082a8804f 0x2bcc33282530a5d 0x98c07b83130a36)) (q (w 0x223422e8885143a 0x13f4545803103e2 0x1ab44398337110e 0x8f411889f31a9e) (w 0x1ac410c823f046e 0x146c6848882847f 0x19042c5855d0abe 0x2214446888708fa)))) (q (q (q (w 0xee43ce8e1f0f5e 0x6bc35980311776 0x2a7c6c78d4f1a4a 0x75417e8120866b) (w 0x21240ab894501c6 0x15ac27686ed1c4a 0x107422e80830ad2 0x21dc43f803110da)) (q (w 0x56c5dd8885111a 0x94116412184e6 0x221422e8121066a 0x221c44688790062) (w 0xe24651402588ea 0x6dc2b04031870e 0xac41c483850862 0x486472803d0b02))) (q (q (w 0x365d3800d1c11 0x1d8c0d782610451 0xe141c183cf0ac2 0x1abc49341d58712) (w 0x24a2130c62f045b 0xd1633383358d56 0x1acc12a826103aa 0x8a4030899e83ab)) (q (w 0xe141c183cf0ec6 0x8ea030c6b304aa 0x98403082b1054e 0x16040ea82411016) (w 0x7560a3883080c3 0x1abc49382c50181 0x8a443b803f03fa 0x15843b1871b0b26)))))) (q (q (q (q (q (w 0xe141c1865b0656 0x141c12a88fd0712 0x98435980610532 0x245a030c345122a) (w 0x1c6c3a781671626 0x30612a88fd0656 0xde20fec23b0b95 0x3040f9855d1c62)) (q (w 0x249c3a78589058a 0x1ce43e6871b0f3a 0xcac1dc85610d5e 0xe241c282610b4a) (w 0x18412a88fd0b02 0x1acc14c8507068a 0x129400689168183 0x24a40fe80c083e7))) (q (q (w 0x18412982670d56 0x7f609b88768183 0x906359823b91fa 0xd6e4948bab1231) (w 0x6bc12086ab1a7a 0xe1c1c483850ac2 0x9841a286b304aa 0x7cc32640c18182)) (q (w 0x18240188ad50f9a 0x1aac4938929058a 0xd1435988fd0d5e 0xc6060806104c2) (w 0x1acc060c13711f9 0x90653c887683e7 0xc4090891703e6 0x20c2018c06104c2)))) (q (q (q (w 0x19c459840618262 0x164a1a2c3870712 0xe14199436f8aee 0x32bc0154333870e) (w 0xe0c1b7402b8602 0x19a419a436f870a 0xde601583359232 0x1acc13089dd06b5)) (q (w 0x245c6bf802b0d56 0x21dc14c8387070a 0xae018892103e6 0xc63328609083d) (w 0x1aac12a89271252 0xac31986b30d5e 0x45a015c3870712 0x20c208bc387070a))) (q (q (w 0x21dc0a380e1149a 0xe145d58919026e 0x24a40a08855070e 0x245c35586b311fa) (w 0x247c31a86b304aa 0x19dc199402b8056 0xe241c18b1483e7 0x38cc3c589a284ab)) (q (w 0x24a2130c9170476 0xe2401843338d52 0xa1c4fe4031870e 0x19a4490891907de) (w 0xc021ccc6670cca 0x1ac40c089270062 0x247c490800d0762 0x2d7c5a282551766))))) (q (q (q (q (w 0xe241c2838f07be 0xe64015892306ca 0x249a1ccc6ad1252 0xe641cdc62f0d62) (w 0xe6613088af122e 0x21dc1148bb10321 0xf3c1b787610ede 0xe0c334836f87be)) (q (w 0x24a21cec387070a 0xe7648c839d0d5a 0x248448f830109a1 0x1d8c5af841704aa) (w 0xc414389a10ebe 0x1ac449386ad1252 0xd941c28383073a 0x245c1cd802b1246))) (q (q (w 0x22bc1308399122a 0xd9416883328063 0x22bc112803111ca 0x33a2130c02b1246) (w 0x10cc14f8163035e 0x1aa421d83011252 0x23f411282611242 0x18cc31789270736)) (q (w 0xac491869b0146 0x89601888e5115e 0xe0c48c867706dd 0x952130c387070a) (w 0x11ac180891f1542 0xa641c2838304c2 0xac49188af06ca 0x894090892111ca)))) (q (q (q (w 0x19c428c42618062 0x894130829f868a 0xc447288af06ca 0x22bc1b2829e844b) (w 0x245a130c03111ca 0x1c341ad4225844a 0x95448f83010d52 0xe141c9838f16be)) (q (w 0x24544578365070e 0x4844908261044a 0xc0416f42d18062 0xfbc1a8827a85bf) (w 0x202c48c8051050e 0x10e40fc86771252 0x26cc4fa87af07be 0x245c16f891f04aa))) (q (q (w 0x98449082d1124e 0x248c45783650242 0x245401888e50056 0x46c0ba4051844a) (w 0xcc48b800d0966 0x43402880a30c6a 0x182028c225122a 0x249c48b800d0976)) (q (w 0x89448a80a30c5e 0xb92030c05110ee 0x28e180800d08c6 0xfbc13d8271074d) (w 0x7cc4948919050e 0x1e4c4fa876f0872 0x245c051891f04aa 0x18409082611242)))))))) (q (q (q (q (q (q (q (w 0x89448a805110ee 0xc6457803111ca 0x14633b82d703e5 0x2c447284771232) (w 0xa4c5ff4061882a 0x109a030c03100c2 0x1844e883b308ee 0x1641d981de80c3)) (q (w 0x184018852708c6 0x16602c825880c3 0x246208dc0310526 0x46c4728051055e) (w 0x1054058803100c2 0x14648b80310482 0x7841e883ef1851 0x46e354826280c3))) (q (q (w 0x24842c485310ac1 0x249c2b182570236 0x2d143f085490bea 0xe3c1ef8b5f0f82) (w 0xe141c182f900c2 0xe1c000891b0712 0xac491803103e2 0x2392000c4150162)) (q (w 0x1441fc8001053e 0x648f84150162 0x2682028c03d053d 0x2a843f040618ec2) (w 0x249c358823a8163 0x26843af8b5f0fc2 0xe241c283831afe 0xac491891f0062)))) (q (q (q (w 0x2152000c001122a 0x448b411b8282 0x35fc356823a8003 0xc43328929122e) (w 0x2a4419481648243 0xc0406381c5071a 0x24642358916818f 0x31c47286770283)) (q (w 0xc401582990602 0x7c635482b682eb 0x844025827d1a55 0xfcc0728311042e) (w 0x7c40c2850b06ba 0x24a4354802b0062 0xa9c33986671232 0x5d449082b100fa))) (q (q (w 0x245203ec0010242 0x2392090c9a10ade 0xf3c01ec03d06ce 0x6bc2b7417580fa) (w 0xe1420189210ac2 0x1f4000803d0712 0x14447241858062 0x268448a4051830a)) (q (w 0x248c1c2838300a2 0x1460ba87630056 0x7cc0c88b9b10ed 0x1f40a08387070a) (w 0x239418081750ede 0xc40008051018e 0xc20a0c2990056 0x4028830108fe))))) (q (q (q (q (w 0x8a401f814080a3 0xe141c18051122a 0x482028c1750ec6 0x1444908561035e) (w 0x403e81750ec6 0x248c1c483850706 0x601e80310056 0x341d883010301)) (q (w 0x26845d989151242 0x45c3b68761168a 0xe141c186a91252 0x1a6c01589230712) (w 0x245c31789270c66 0xf60008635123e 0x14618080c708d5 0x340298bc703fd))) (q (q (w 0x268406589151016 0x1e8c56587630f5e 0x23f402889211766 0x246435486b11252) (w 0xe241c28383007a 0x18cc01589230532 0x247c48b862f124e 0x601880010c6a)) (q (w 0x446584fd0475 0xac0538a4e8057 0x245c00088cb050e 0x23941bc818e8057) (w 0x232c02786770602 0xc601589190002 0x245c0008cd71195 0x1e140c38326807b)))) (q (q (q (w 0x232c23386af03d2 0xf601e802b0002 0xe241c284e1081d 0xac48c8929070e) (w 0x6bc028c03d1242 0x31e32c836280fb 0x28d439c8a59022d 0x86411a80c711ca)) (q (w 0x60c0fa8211057e 0x446584fd11fa 0x24a4018802b1232 0x31e27789168063) (w 0x22bc02881b711ca 0x4465807d0062 0x1aac357803d1242 0x247c31683b88063))) (q (q (w 0x68c08b876b045a 0xac48c86ab1252 0xac19a40318062 0x151c0ea40318062) (w 0x232c13484fd11fa 0x232a01ec9170002 0x247a028c001018e 0xe141c180510162)) (q (w 0x248c01e89270712 0x446580e70062 0x232c5fa8916807b 0xc7c46540518002) (w 0x30203ec9150002 0x2c600088cb09fa 0x2454058805710ed 0x64462587e08163)))))) (q (q (q (q (q (w 0x28bc13780c9123e 0xe241c28383014e 0x248c00088cb070e 0xf447286770062) (w 0x245c48a802b1232 0x306058807d124e 0x1f8448f80a904dd 0x21dc0f9876d13ea)) (q (w 0x1f449380b10182 0xe241c18915122e 0xac48c80011196 0xf447280311246) (w 0x7cc030876c80fb 0xac48c83850706 0x248c03e803d11ca 0x14443b40318062))) (q (q (w 0x29c48b40318062 0x19dc0c880c9023e 0x1dac0f98877070e 0xc401f82290eba) (w 0x24641c2838300fa 0x232c01e88e50056 0x1404250402b8002 0x37c2378b65002e)) (q (w 0x232c053802b01c2 0x232c053811f0002 0x23f408d89170002 0xae00088cb09fa) (w 0xc6006820b14cd 0x13f447e802b03f9 0x592000c0011196 0x12f40408be105b2)))) (q (q (q (w 0xae1e8804f0386 0x1b462081330679 0xa8c25e81a1034e 0xcfc1a1845702ca) (w 0xac26681ab01ea 0x13f406f80e307a2 0xf6098888c8057 0x32d404f85030cca)) (q (w 0x140a027c4a51972 0x27c44680518262 0x6ea030c665014a 0xb545c2407d894a) (w 0x12841d7816307da 0x26e423284a500fa 0x1841e8866503c2 0x208400e8a8480fb))) (q (q (w 0x21ac0938129108e 0x199425283970103 0x78402783f916b6 0x38c2528b7909c6) (w 0xf4427180e5111a 0x1ca428140a78cca 0x39405380a9813e 0x138c1e8807d01c6)) (q (w 0x3945c2407d8cca 0xf4433284e301c6 0x2c625284a0814f 0x119426b82211bad) (w 0x32bc05883af02c6 0x784053804f07f2 0x2232027c66507a2 0x29c332804f023e))))) (q (q (q (q (w 0x4bc3598912809f 0x27c0528503111a 0x13e03e8665009e 0xf4401580e51539) (w 0x199427e891309c6 0x199427e8b548057 0x1f45b0888c80fb 0x138a015c02b0cca)) (q (w 0x2e1203ec02b09f6 0x1f407180e50cca 0x1ca203ec3d109c6 0x19941e880e301ca) (w 0x51c48940a789c6 0x3060728c3a8163 0xf440728e330b79 0x4ac02840c789c6))) (q (q (w 0xf4426d846502c6 0x14633280c7111a 0x4ac606846502c5 0x14405388470326) (w 0x2a2028c66507a2 0x1441cb80810cca 0xf440718665111a 0xf4426c830709c6)) (q (w 0xfe42cb408189c6 0x10340f08061196a 0x2c2030c0510102 0x12ec28186650d62) (w 0x86c3d2406180c2 0x1a6c29f83f902c2 0x1eaa040cb5f138e 0x17540eb89971c9a)))) (q (q (q (w 0x2cba053c43717b6 0x77c17082f100ae 0x1284053893d0153 0xa941558645011e) (w 0x229c336869b0bd6 0x1a7c01588e112e6 0x1b241fb83970722 0x25fc1db86fb0f5e)) (q (w 0x1843db86ff0102 0x138c1e8804f00a2 0x375a058c66503c2 0x17cc446825304ee) (w 0x128c007845913de 0xc2c2ae809f0ab2 0x65c28d80b10c92 0x25fc1db86b30f4a))) (q (q (w 0xac027869b0102 0x1441c8866507a2 0x1efc27180610f6e 0x20637f89c70dfa) (w 0x29c49e80a90019 0x1acc2ae87a50c9e 0x5bc4bf83b70ab2 0x271c3d7808102ce)) (q (w 0x19b434d86ff0df6 0x23840278973114e 0x1a7c0e280790056 0x1f40f0866507a2) (w 0x1441fb83970722 0x20627180610f6e 0x9b413b80c11709 0x1564359857f02b6))))))) (q (q (q (q (q (q (w 0x59c0b7897f076e 0x71403c802b11c2 0x78433283d10d3e 0x184028839100fa) (w 0x1e2c44640a989c6 0x24f402180471042 0x2a4102803f14a2 0x71403c81af0102)) (q (w 0x78427186650d3e 0x3041e8404380fa 0x17ac4e2408189c6 0x1a7c102867b0dfe) (w 0x2232054c2c50d36 0x2a402380818102 0x6bc01588e1009e 0x138c03e81c500f2))) (q (q (w 0x1843db869f03c2 0x2a633280431226 0x11c44680e517f9 0x29408e40b1807e) (w 0x88c4108c5b01ca 0x1f6453d80b10402 0xedc2ac855d0c9e 0x2a40b3816f12fe)) (q (w 0x1e40d7804f0d36 0x138c1e8869f038a 0x244c162807d03c2 0x199401588e10086) (w 0xb4a027c0610f6e 0x24f41d9842d05c2 0x1441cb8043009e 0x4d441040438cca)))) (q (q (q (w 0x7bc136404f8cca 0x1f440c9809f003a 0x375c423891301c6 0x19942718131026e) (w 0xf4402183ed0056 0x1994040804f03c2 0x164421181628057 0x1ab448640438b6a)) (q (w 0x21044a1812f009f 0x14609580a5110e 0x143a030c12b06bd 0x210403081230092) (w 0x1c52028c0510256 0x1861a3830f1876 0xdf40c6852513a1 0xf0c0b1890d06e2))) (q (q (w 0x1ab435480610d32 0xf444a180430006 0x1ab448689b700a2 0x54c34c40619286) (w 0x24341b88347049a 0x14402180610d5a 0x10e1e885811286 0x28aa028c44b1451)) (q (w 0x11c2030c49f0912 0x4ec435407d8602 0xf407987348103 0x48c69540818102) (w 0x16c422486b30c16 0xc9c004865d048e 0x2dd410681bd084a 0x2a61808cb5076e))))) (q (q (q (q (w 0xedc0c0835d0945 0xedc19340b1996a 0x250c0e983708183 0x250c02789410086) (w 0x250c356847a8087 0x4c06040438086 0x2941af404f8152 0x38cc0fb40c1813e)) (q (w 0x12ec063cd351082 0x32e0d18bab18be 0x158450b81af09cd 0x26343548c5f1752) (w 0x68c4ac83dd0196 0x10c05881810a36 0x32d4027898109de 0xedc06084a308b2))) (q (q (w 0x27604e88868197 0x24dc13782e100ae 0x30425183d30196 0x11b403b40cb876e) (w 0xa06fc48d016e 0x40408580c906d2 0x219419d803701be 0x10bc6088887025a)) (q (w 0x263427083a90232 0x25644b388a30d5a 0x64c25c8415094a 0x219206fc4bb1316) (w 0x4d409f888706fa 0x294c06f80e79036 0x317c0d183cf0ede 0x37e02184fd0976)))) (q (q (q (w 0x3ce1a181c309f1 0x3d6432812d110d 0x80a021c0431159 0x68c10041178346) (w 0x4760d182048237 0xa92090c1a30551 0x68c12f41278346 0x4be0d182b88253)) (q (w 0xc72099c1a31c3d 0x68c63b413f8346 0x51e0d1832a8283 0xee20a9c1a3071d) (w 0x68c1e741618346 0x6060d183de82eb 0x318a0c1c0010e8d 0x68c03c41858002))) (q (q (w 0x61e0008c1e80f3 0xa20c6c1a30835 0x471240298346 0x6460d1830c831f) (w 0xdaa0cbc1a308b9 0x40a741a78002 0x5460008150829f 0x33da0d5c0010715)) (q (w 0x68c10741b78346 0x4e60d181388377 0x126a0b5c1a302d5 0x68c25741bd8346) (w 0x74e0d184c8838b 0x20a016c1a30059 0x68c22140838346 0x75e0d185b683ab)))))) (q (q (q (q (q (w 0x1692033c1a300cd 0x68c18c41e18346 0x7c60d1837683d3 0xdca0f9c1a3097d) (w 0x68c31841f58346 0x7660d181d883ef 0x7f600081a30629 0x3320ffc1a305f9)) (q (w 0x68c17b40cd8346 0x2b60d180ac8403 0x5b203dc1a300f5 0x67a0b6c0010346) (w 0x68c04a419f8346 0x68c02240018002 0x2567198d34808b 0x256437a8a170059))) (q (q (w 0x80e08680f48347 0xb2102c09f01b9 0xc0c49b80df18d2 0x39c356898d09c2) (w 0x32c291804312b2 0x38c10280dd09fa 0x221a06ec0c90406 0x24da04ac0dd012a)) (q (w 0x27bc51389d101be 0x37444380e5012a 0x77c02680e6812b 0xb0c06f89370766) (w 0x123c07340dd813e 0x116400181a30676 0x374250849f0766 0x27c44382c302c6)))) (q (q (q (w 0x10c04a812b149a 0x31c27e80cb0a46 0x31c06082ca818f 0xdf44434095812a) (w 0x24341b88c49026e 0x4ba063c0950183 0x81a048c13f0122 0x18b454c40cb8d66)) (q (w 0x25e04b8d3e81bb 0xf9206fc15f01e5 0x18ac0dd40f3933a 0x68e2178196825f) (w 0x6ee47184851191 0x11640d80450ffd 0x1ffc44181f91115 0x27cc59c41f9910e))) (q (q (w 0x4d444388851666 0x13dc09a80c28407 0x18b42b288b8840b 0x8361ab8b74840f) (w 0x13c4107c01d0c15 0x2e1409a82211042 0xb6c2848b710326 0xf4423888d050e)) (q (w 0x2a2419887668437 0xdc03682490486 0x4dc4108913003a 0x8964468b85026a) (w 0x211c161812b02c6 0x1d8c0ba4229807a 0x29a116c58306f6 0x29e09981390f5e))))) (q (q (q (q (w 0x1cd4524829b1b35 0x75410c80a70cee 0x13c4bf8e0702de 0x263421b822d0b02) (w 0x24f400188e1176a 0x13427e814300f2 0x2084489804b006e 0x2e144c98135026e)) (q (w 0x12940c984bb07ee 0x8a401f89d1000a 0xf4423821b12be 0x29e44688a712e6) (w 0xe7c05983c10945 0x40fd84dd11f6 0x229c4b984370282 0x6043b08047072e))) (q (q (w 0x75609b812d0056 0x10dc0ea8b6903f5 0x4dc48986b3131a 0x1d844468047170a) (w 0x264c315802b0302 0x4c4112884683ab 0x1e4025821b911a 0x223409a882103aa)) (q (w 0x35c4c641d5814e 0x14106814312fe 0x2e1410d804b00f2 0x2d7c4c381351042) (w 0x13f447081d502a6 0x24f444681371226 0x29c4c9862b0056 0x2084026821a814f)))) (q (q (q (w 0x29a06bc88d026a 0x4dc48980d70d62 0xebc0b140a7911a 0x2c05f40d78112) (w 0x64c5c284a101ae 0x29e01e8847014e 0x23c0e486cb0241 0x18b422a8509073e)) (q (w 0x18bc0a082cc81af 0xf1c0be8063108a 0x50e423883709c2 0x48c67a805f005d) (w 0x9d409e882d1682 0xd41a9810a827b 0x726064802c82fb 0x34aa0eac4e100cd))) (q (q (w 0x7ba106c2330462 0xf20f7c09f003a 0xb24094803d8d5a 0x11a210dc4fd00c6) (w 0x28ac030863f08ce 0x94c606808f031a 0x18c14382cf0122 0x21ca030c1470e36)) (q (w 0xb740308219004a 0x1a0c37685d31b9a 0x18440c3863f09ba 0x7cc3d786cf0c0e) (w 0x7a40e281bd0282 0x21e40198133028e 0x111c164825b10da 0x223423a888700c6))))))))) (q (q (q (q (q (q (q (q (w 0x165426840258262 0x38c18b828709ca 0x30c22b8bbb04ee 0x326435986ad004a) (w 0x4c4223825b0436 0x1acc012406189fa 0x18419d834f0186 0x3264223825b0436)) (q (w 0x1832012c4fd0262 0x1ba2030c1190f16 0x1e2c40f40918f16 0x1acc04880610962) (w 0x4cc3ba8025028a 0x13f403181310066 0x16e0bd805a80c3 0x20439a86690c41))) (q (q (w 0x9409d805b00c2 0x4e40ce40258d5a 0x31741818cf480b7 0x2d3403c4061804a) (w 0x1f6438d812102de 0xf2040c55f0c9e 0x221c040863f0fa6 0x33d402680510026)) (q (w 0x23c27e80630592 0x4840b38b128027 0x16c38d855d0c7e 0x23c0098147038a) (w 0x4c412d803300c2 0x9462e84470592 0x4e35884fd00c6 0x29ec19081b502d9)))) (q (q (q (w 0x5240a3848507e2 0x18c319836d0002 0xc8c242402589fa 0x18c1b68001004a) (w 0x1e0a000c0d909fa 0x582012c4fd15a6 0xc6c1a788470226 0x366c1c0882d18b2)) (q (w 0xb201ec8370492 0x176408889e308f2 0x145c28a8437087a 0x74c2a68473040e) (w 0x4cc3e6816f0abe 0x146317815316be 0x149442381a30b59 0x28c006883f0d5a))) (q (q (w 0x112441f400d9082 0x174c0ed83d70b3e 0x20cc02384371a66 0x1d8c028883d001a) (w 0x20e409981750f5e 0x8f403c8219106e 0xd2435988410702 0x2114317803d15ce)) (q (w 0x5441284fd00c6 0x326467a86b1004a 0x1ab41e3400d8026 0x4c00a800d007b) (w 0x4c00a803c801b 0xa3c14182ce807b 0x16e02f882c808f 0x1ea02fc01319ea))))) (q (q (q (q (w 0x5bc02880dd043a 0x6a40cd8b13107a 0x20dc41388390316 0x14615f862f002a) (w 0x2b94030c4590391 0x31c02882f5008e 0x1c6c02f82f90d66 0x1e409981470f9a)) (q (w 0x1ac4422862f104a 0xf400684fd00c6 0x20dc356884709c2 0x109a028c013002a) (w 0xa0c09e82890f86 0x8540cd82f5051e 0x13f4028823d00a6 0x1ac467a8013002a))) (q (q (w 0x1840824051801a 0x37da023c28d008e 0xf4c045802d0192 0x12940238c0d08b2) (w 0x14441980030286 0x13f403188450c5e 0x3467a8c990d62 0x1ab442384e1007a)) (q (w 0x360098015106e 0x4c006833b00b5 0x282006ccf51932 0x211c06c825d09c2) (w 0xc6c19d834f105a 0x3740c18434807b 0x16ac12b84ad094e 0x76409487cd0f82)))) (q (q (q (w 0x4cc0a981d503fa 0x211c270860902d6 0xafc35986ad1082 0xf4431788271072) (w 0x5441b8845001a 0x2b9c0c584fd00c6 0x4c64c86b1004a 0x2b9c124838119ea)) (q (w 0x3401e8cf5004a 0x326441286b1108a 0x18c0098015106e 0x16ac397402589fa) (w 0x7f40c881d5058e 0xdb4356884709c2 0x18bc07688271072 0x18c64c86b31082))) (q (q (w 0x210403c800109fa 0x20e41c086b3047a 0xf40768cf5104e 0x13f40318c99104a) (w 0x1ab40fe88468003 0x13f4031862f104e 0xf441398001057e 0x20dc3588845001a)) (q (w 0x1acc4208025002a 0x12944e840018026 0x20cc35886ad0286 0x54000872d00ae) (w 0x13a000c4fd0026 0x1ab41aa400d899e 0x6c40da814e8027 0x51c367830502f2)))))) (q (q (q (q (q (w 0x960758df6802b 0x1dc1ff8279099d 0x12e40c9803700da 0x44c3bb403d8046) (w 0x264c4ae88f90232 0x1aa023c88b0b3a 0x1384053404f834e 0x28e41dd89ae80a3)) (q (w 0x7dc2d08171039e 0x6f44aa8449137a 0x1444af895909d2 0x18bc09987df0f5e) (w 0x46421481fb1bc6 0x4cc0ba87750ec6 0xa2428d80470c5e 0xfc01e83f50e6a))) (q (q (w 0xffc175827907ee 0x1b421784450812 0x129425d84b90326 0x2244dd80f901fe) (w 0x27c05e80f1018a 0x6cc18d834f04d6 0x92404c802305da 0x18c000815b0316)) (q (w 0xd2c544402389fa 0x2e44e8403d8692 0xcc4023c0350216 0xcc400040518702) (w 0xe0426e8051037e 0xd2c0b240518002 0x8c02880538692 0x14e011805280a3)))) (q (q (q (w 0xe04174802302c9 0x11a02dc00100a6 0x740958ced0442 0xe04000805b00bf) (w 0x934012405380a6 0x122c24f8dab0906 0x2ec1058d14804b 0x9624580250326)) (q (w 0x3ec04b82ff00ed 0x3ac3a988bc80b7 0xf0402d86ad08e2 0x22405c80b5093e) (w 0xba452082ef004a 0x404f84fd0702 0x3652012c0530046 0x16e06c825d0142))) (q (q (w 0x22f402d86b108e1 0x36c43d3803d1a76 0xd3c1a4834b1b02 0x14402980250636) (w 0x9601184fd00c6 0xf600e84cf19d9 0xc0c6768003008d 0x366c01e809f003a)) (q (w 0xba40b2805f0676 0x40128d9b0676 0x90c0b240258046 0x11e04f8be8807b) (w 0x8c01e82e9010e 0x353a011c001004a 0x127a012c22b025a 0x1a01eca8513d6))))) (q (q (q (q (w 0x2212028c12d0046 0x30c19280ad0382 0x21242768d4914fa 0x21f425280d680a7) (w 0x16e33580cf0272 0x152c079810f08ad 0x1c6c4fa87cd028e 0x94c093871914da)) (q (w 0x16c43981c30626 0x3734441816f0abe 0x64202fc88b0066 0x13b401581fd065a) (w 0x220c3428b6280c3 0x1e240b7804d0a42 0x2d1451d86c700f6 0x1ebc43c83250e36))) (q (q (w 0x2b40a381810c22 0x11f40b581e10106 0x18402f8ac91776 0x2e14276805300f2) (w 0x73435986ad110e 0x2124436887f057e 0x222c27e80630066 0x144121838105de)) (q (w 0x8c0008099004a 0x220c0b7805a804b 0xc9433580ad0ed2 0x21b433c84ed00c2) (w 0x222c5798d5280a7 0x146c2cc888480b7 0x1ac4443805b015a 0x16e319825d0d66)))) (q (q (q (w 0xa1c30387a7059d 0x33c3ef887d0d12 0xca02fc31b0266 0x13b402d805f0d62) (w 0x7ac5c280c314fa 0x18c1a6833903ba 0x2124012831b09fa 0xacc009405b8046)) (q (w 0x14402d80250046 0xb1c21f81848027 0x220c307805303a6 0x1f7c3b4868b0d12) (w 0x222c09980ad0402 0x13b4192886d0066 0x14614a8046804b 0x1e2029c2011115))) (q (q (w 0xe0410c823d004a 0xcc276805300be 0x9cc27e806310e6 0x3d4000801305d2) (w 0x2e1435880070d66 0x1c09680230d5a 0x4b406140258046 0x8c01286ad077e)) (q (w 0xa1c02882ce804b 0x1ab4015845704ce 0x36c441405185d2 0x3dc2c681af1b9a) (w 0x1e419b815f04ce 0xa414e80d480a7 0x393435d87890de6 0x7f403f832f058e))))))) (q (q (q (q (q (q (w 0x1f0402986090322 0x51c0a987df14f6 0x222c27680510266 0x18c43f886d0066) (w 0x1ac417c827309fa 0x1c10c86ad170a 0xcdc1c0823d00f2 0xba401286b301ea)) (q (w 0x4b401180010026 0x13a003c023000e 0x6c40b486bb02a2 0x29ec08d8117036a) (w 0x1acc1284013828e 0xd241c0815f02b6 0x40038b2f05d2 0x25c00584a28047))) (q (q (w 0x16405e80270442 0x2cf2012c09f0256 0x39c549823f032e 0x18bc1c0821905f2) (w 0x13f403186b10126 0x16430686ad014e 0x104458886b3013e 0x8c012803b0216)) (q (w 0x57c000808705d2 0x9e0038b2f0692 0x2bf427883f90729 0x6e4588802701d6) (w 0x4140858009000a 0x4ac01280bd0afe 0x1acc35886ad013e 0xba404383490046)))) (q (q (q (w 0x2cbc000815b02be 0x7c0b24009800e 0x128200fc09f0662 0x64c05f800b8016) (w 0x42c04f801f0072 0x240038b2f0002 0x8c1a5801e8047 0x240038b2f0002)) (q (w 0x12e404f80208047 0x2cbc00082210043 0x11f2012c023000e 0x19c06f8197167a) (w 0x137459780030c1a 0x2552013c0630c5e 0x2ac15f8139005a 0x10ac00283ab017a))) (q (q (w 0x128425280c909ba 0x1164105809f0766 0x64c15080310946 0x8404f83b30942) (w 0x39c049862f004e 0x91408080eb0d62 0x13f4031821903ca 0x2400f834b004a)) (q (w 0x8c010824d014e 0x404f8007165e 0xe840c984a0804f 0xc22014c09f0766) (w 0x1f3465a80f301ba 0x30f40a08133094a 0x18bc15f84dd013a 0x18241e884fd00c6))))) (q (q (q (q (w 0x29c01280290006 0x27c0118021049a 0x9c1c082ef0126 0x2cbc004801f0696) (w 0x8635980070002 0x8e41081351119 0x312012c09f0001 0x2e01280010016)) (q (w 0x9e30883210501 0x17426283eb03cd 0x45c0b380190ab2 0x30f2014c14714f6) (w 0x38c4aa8adb092e 0x19a41028095062e 0x183467c80cd0056 0x2cbc1cf83b70766))) (q (q (w 0x1ac4049862f0d66 0x19e427e8063000e 0x80c40b403180f2 0x4cc01f87af08e6) (w 0x2a9c0c480ab0032 0xc4c071835d0162 0x18bc359831709f2 0x13f403186b10126)) (q (w 0xbec10c834b004a 0x2cbc0b2820d00f2 0x33e201dc0070012 0x814014803f03be) (w 0x22401884a30076 0x13f403180930c5e 0x2dc0c98679004a 0x1acc00584b90afe)))) (q (q (q (w 0x1e417d82190d62 0x5941a58381041a 0x1c59780090042 0x80c02240298002) (w 0xb3c11788068063 0xa5c09a81150222 0xfc67c8b1303f2 0x6ac16080268077)) (q (w 0x54c3ff88070026 0x29ec08d814d022e 0x822009c62f028e 0x4640d58dcd0cfe) (w 0x1104439888306b2 0x46c08b8013026a 0x274018803b08e6 0x1f3453d87c10e7e))) (q (q (w 0x51c0a987750f5e 0x8640d281990266 0x81425280930c5e 0x15740fa40278cf2) (w 0x4c0b38441035a 0x1f3453d873f022e 0x18bc04e8133028e 0x19e410284fd00c6)) (q (w 0x1924304807c8027 0xc633c855d16ee 0x152c30480a90f79 0x63c0ab403b8c92) (w 0x15a42e48a390d16 0x6bc3bc851b0076 0xc40d68167023a 0x1f343ef8a7b16be)))))) (q (q (q (q (q (w 0x8744098801008a 0x4d4099814702a6 0x96467c4031813a 0xc41f4403b807e) (w 0xc6c01d80131666 0x9ac10280270702 0x24c31786b3010a 0x18a401284fd00c6)) (q (w 0x19e459780890d62 0x2dc00384a50012 0x56401080010016 0x7e2009c0290316) (w 0xc4c0588817026a 0x29ec08d81af09f2 0x4cc0a384730f5e 0x1ac4049862f0012))) (q (q (w 0xcec01284fd00c6 0x263598007165e 0x115c013c221015d 0x2062018c02b1776) (w 0xc409a8c41004e 0x9e33c802b0cce 0xc601f8ad919f1 0x86425c80270011)) (q (w 0xa40098d9b0062 0x4012800b0326 0xb52004c007165e 0x2ddc5ba800d0b2a) (w 0x2cbc0d68211042a 0x366c07881770396 0x2403c82370702 0x12e405b802902b2)))) (q (q (q (w 0x2cbc00080210016 0x9435886b3000e 0x1d8c0fd8bc48013 0x33e40138175019a) (w 0x4ac1d981630c1a 0x1acc5978089196a 0x18c35880930c5e 0x12841cf800709fa)) (q (w 0x401080090172 0x2e41428079004a 0x241bf80010042 0x2e401284a1002e) (w 0x2600080210012 0x1c00486ad0045 0xe16d8002800f 0x25544bf84e10231))) (q (q (w 0x4cc23985590eea 0xe0439a8219034a 0x59404680f106fa 0xcc01f801f0662) (w 0xb6c008800f021a 0x2c6c306805500f2 0x2744252878b0d66 0x293404d86b10586)) (q (w 0x89c254400993de 0x35cc04884290072 0x5d43ba87630232 0x2e30684530266) (w 0x2c39a833919c5 0x2e23885270b72 0xb453d8adb036d 0x35cc67480ab028e))))) (q (q (q (q (w 0x9ac1ae837d0622 0x5642bf85590016 0xc25284590012 0x27440ca8d9100f2) (w 0x3c00882db0256 0x1ac401980551636 0xfc08684fd0d66 0x1e2c52680c913de)) (q (w 0x1ab427e80630136 0xe02001c001000e 0x265de80bd0522 0x1acc3c58055000a) (w 0x26c4f7800305d2 0x22001c001000e 0x35740eb400985d2 0x15641fc812f163e))) (q (q (w 0x23405e82bf0cc2 0x134c0a38a7b0012 0x129425a80e501c2 0x27442678d9100f2) (w 0x154002800f0022 0xfc04d84fd0f16 0x1acc0158a4d13de 0x18cc00080070d62)) (q (w 0x1ab400184fd00c6 0x5941f081ec8003 0x34c26140038172 0x2625d89d0800f) (w 0x9fc0e886f10749 0x71409f819f077a 0x46c162814b02d2 0x7ec003873f022e)))) (q (q (q (w 0x1d8c3b787cd14f6 0x11cc32d8133028e 0xaea005c03f0066 0x2f841d682bd0006) (w 0xd84306800b00c6 0x2c9c00780050d56 0x116425280ef1346 0x131c6e7819e8007)) (q (w 0x1ba403988108017 0x32c4ef800b0446 0x7742f28d2f085e 0x42c2be831b03c6) (w 0x2e401c85bb16ea 0xaec0b2835d057e 0xfc5f083ad057a 0x268c0ca800f000a))) (q (q (w 0x133c07e8d9108b2 0x400880090d6a 0xdd400a8806800b 0x23c2005c223043e) (w 0x15640058473146a 0x1cfc16281c50aba 0x1dbc39c87cd000e 0x18c019865b0266)) (q (w 0x133c0018b3f000a 0x574661837d01fa 0x268c07784a508b2 0x32ec0ca8d91164e) (w 0x434000811f0192 0xfc6a08079014a 0x15c008800f0092 0x102c03640038012)))))))) (q (q (q (q (q (w 0xc091400580ea 0x1240b94003814a 0x29400180010246 0x34ac10781928007) (w 0xc00084f1056a 0xad2003c2db08ee 0x11dc00382210972 0x1e00180010e2a)) (q (w 0xad438a812b0441 0x3352004c0030002 0x156426984c507f2 0x3c01f8d9108de) (w 0x29ec04f80790022 0x12ec2f6862b028e 0x12c07180070082 0xdc03b806f0432))) (q (q (w 0xad400e87150326 0x2e00080031a56 0x104c00585db0e15 0x12ec0048d9109a6) (w 0x64c01b806f00ee 0x34ac15a801d0e2a 0x29a005c0030002 0xd1c0608b6b03fe)) (q (w 0xad404f87150166 0x3618d80010006 0xb541eb8d3308f5 0x3402081750ec6) (w 0x21c0f181650496 0x34140058abb020e 0x1bc03b803f009a 0x64c2f680370c56)))) (q (q (q (w 0x2400384bb0972 0xad4695801d0e2a 0x592003c0010006 0x1dc08381a103c6) (w 0x5941d783d48013 0x2e01b803502c6 0x22400589d100dd 0x1c0f780bf018a)) (q (w 0x1c54695809f003a 0x1e0018001056a 0xc00085671a55 0x360018001056a) (w 0x4e00180010569 0x31405f80890015 0x27c695801d03de 0xc000800d0026))) (q (q (w 0x27c00e803c8017 0x400580710036 0x157c021400b8006 0x4dc37f8da90426) (w 0x11cc0b780d1022e 0x1e410c803f0fc6 0xc0008d2b0096 0x1a4085400d899e)) (q (w 0x59404383ad008e 0x12ec04f81250496 0x64c01b801d00ee 0xc0058d2b0e2a) (w 0x3ac00440138002 0x3403182a30576 0x17b404f82ad0ab2 0x133c008800f0976))))) (q (q (q (w 0x574009824f000e 0x12c03b804d1b22 0x64c01b801d00de 0xc0058d2b0e2a) (w 0xc00082b50002 0xc0008d2a800f 0x2400e82b48013 0xbea004c0030002)) (q (w 0x2e10a82170342 0x18d42f682e700c5 0xad4333819703a6 0xf8415e82f2801b) (w 0x3e34c86a90682 0x340608b8901d1 0x1ad405382e70cce 0x78c2e88b6b001e))) (q (q (w 0x68403c8e0105f6 0x1024002800b0432 0x58c0ae860b002e 0x4ac60689d10942) (w 0x22417582ff1a0a 0x32d406280bf0fc6 0x24003842f03de 0xad404f8d2b0e2a)) (w 0x5c0010006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1761473),(1,1761439),(2,923334690366144648),(3,1761488),(4,1761417),(5,1769687),(23,214),(32,102265118482547),(49,1490998),(60,1425454),(85,15705260155),(96,1080982120955338864),(132,66497783087353573571510412),(170,76472675644424257424441458),(178,12081004712),(186,28723593334),(190,9335043388333347733649),(191,119311240405195),(201,119311441690777),(221,58035302350015978734583834),(237,12322906976431257542670),(248,5030631862444790136872168615059503),(261,14832836817),(306,4501550553319300980824),(316,986403230916870298),(323,120410953375858),(346,12886196376),(359,134154512908402),(373,132505379938449),(383,116562259992721),(416,1117027411990839411),(474,134705409843314),(569,4501469454986541129742),(646,66498963705999737104867468),(758,136352328040568),(777,36574286196931021798768688),(816,131957033476281),(838,128657491705979),(906,12886196380),(945,3514703),(1009,126456723390566),(1214,9150666051479267909830),(1447,119859653623898),(1461,128655746646122),(1520,12282306713),(1555,13356171447),(1666,113262583857230),(1685,12886196368),(1691,7600923336362504347663),(1736,14430126223),(1744,96768768680081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2242575 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x10403c81f10375 0x66c0aa8da10ab2 0x59407582e30342 0x32418d828b068e) (w 0x19840be81030216 0x82c38a842f0172 0x1ad40c9840b05fe 0x1c69584b505d6)) (q (w 0xc15a800b0976 0x76c5a7400d8002 0x2dac34681750ec6 0x140e3803f0b36) (w 0x18bc6828d2b1b42 0x17b415a8be100c6 0x1940cc8018801f 0xd4c13c8165001e))) (q (q (w 0xbfc21780f1068e 0x34ac17586b50812 0xad438a80bd010e 0x2ac13280c0801f) (w 0x25f42cb850d0fc6 0x181c1a083b5050e 0x2f4043800f0d32 0x1c540048493001a)) (q (w 0xf2c10584a5013e 0x1024205817f0bda 0x12d417586b50326 0x2c25d80071a56) (w 0x360008003056a 0x143430386130181 0x129438a842f0d32 0x1ad4204840b0bda)))) (q (q (q (w 0x5fc10584d50976 0x246c880050432 0x128c1db87e30326 0x12d4175809f001a) (w 0xc69582b50016 0x34da007c0070002 0x10403c847303e2 0x4240b282cf0472)) (q (w 0x2f4031808701e2 0x34ac38a82b5184e 0x592008c7e30432 0xd4c008828b0342) (w 0xedc0078691068e 0x346c884a3000a 0x1c54004842f0d6a 0xbac25d820b013e))) (q (w 0x102c69584b505fe 0xc15a800b0326 0x1780070002 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h16 h43 h48 h55 h67 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3898,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1153 u55 55),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z3974,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1311,(R u98 Z2145 98),Z3195⟩,⟨⟨(R Z718 u80 80),(R Z4068 u43 43),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1464,(R Z2378 u112 112),Z3540⟩,⟨⟨(R u67 Z960 67),Z4158,(R u67 Z960 67),(R u67 Z960 67)⟩,(R (R Z1653 u80 80) u95 95),Z2700,Z3764⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3917,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1189,(R Z1984 u55 55),Z3001⟩,⟨⟨Z548,Z4007,Z548,Z548⟩,Z1350,(R (R Z2221 u111 111) u123 123),(R u63 Z3242 63)⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z4093,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,Z1507,Z2512,Z3586⟩,⟨(R u82 Z1007 82),Z1752,Z2755,Z3806⟩⟩,⟨⟨⟨Z308,Z3936,Z308,Z308⟩,Z1218,(R u48 Z2031 48),Z3080⟩,⟨⟨(R Z614 u80 80),Z4031,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1398,(R Z2270 u112 112),Z3325⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R Z4116 u43 43),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,Z1533,Z2597,Z3633⟩,⟨Z1053,(R u34 Z1811 34),Z2802,Z3837⟩⟩,⟨⟨⟨(R u16 Z362 16),Z3955,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1260,(R Z2086 u43 43),Z3117⟩,⟨⟨Z648,Z4049,Z648,Z648⟩,Z1427,(R u48 Z2332 48),Z3491⟩,⟨⟨(R u82 Z912 82),Z4142,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u63 Z1568 63),Z2653,Z3684⟩,⟨(R u82 Z1109 82),Z1872,(R u128 Z2902 128),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3903,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1158,(R u98 Z1943 98),Z2966⟩,⟨⟨Z498,Z3978,Z498,Z498⟩,(R u82 Z1323 82),(R u98 Z2154 98),(R Z3200 u64 64)⟩,⟨⟨Z722,Z4073,Z722,Z722⟩,Z1473,(R u63 (R u48 Z2390 48) 63),Z3551⟩,⟨⟨(R Z965 u81 81),Z4162,(R Z965 u81 81),(R Z965 u81 81)⟩,(R u34 (R u1 Z1669 1) 34),(R Z2721 u55 55),Z3774⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3922,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1197,(R (R Z2008 u111 111) u119 119),Z3017⟩,⟨⟨(R u67 Z558 67),Z4017,(R u67 Z558 67),(R u67 Z558 67)⟩,Z1366,(R u48 Z2236 48),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u16 Z779 16),Z4101,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1515,(R (R Z2538 u81 81) u97 97),Z3594⟩,⟨(R u82 Z1011 82),Z1778,Z2767,Z3813⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3940,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1225,Z2044,(R Z3092 u64 64)⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1404,Z2297,Z3333⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z4120 u43 43),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,Z1538,(R Z2615 u55 55),Z3641⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1828 98),Z2872,Z3849⟩⟩,⟨⟨⟨Z395,Z3959,Z395,Z395⟩,Z1274,Z2096,(R u63 Z3127 63)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z4054 u43 43),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1432,(R u48 Z2341 48),Z3498⟩,⟨⟨Z922,Z4146,Z922,Z922⟩,(R u63 Z1573 63),Z2664,Z3733⟩,⟨(R u82 Z1119 82),Z1880,Z2917,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3908,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1950 98),Z2978⟩,⟨⟨Z515,Z3983,Z515,Z515⟩,(R u82 Z1331 82),(R u98 Z2161 98),(R u128 Z3216 128)⟩,⟨⟨(R u16 Z726 16),Z4077,(R u16 Z726 16),(R u16 Z726 16)⟩,Z1490,(R u48 Z2446 48),Z3566⟩,⟨⟨(R u18 Z981 18),Z4166,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u98 Z1735 98),Z2733,Z3789⟩⟩,⟨⟨⟨Z218,Z3926,Z218,Z218⟩,Z1210,(R u48 Z2013 48),(R u63 Z3029 63)⟩,⟨⟨Z595,Z4022,Z595,Z595⟩,Z1375,(R u48 Z2242 48),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4107,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,Z1521,(R u34 (R u18 Z2557 18) 34),Z3602⟩,⟨Z1025,Z1789,Z2782,Z3827⟩⟩,⟨⟨⟨Z335,Z3945,Z335,Z335⟩,Z1231,(R Z2058 u112 112),(R Z3097 u64 64)⟩,⟨⟨Z630,Z4040,Z630,Z630⟩,Z1413,Z2309,Z3341⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4125,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1545,Z2636,Z3649⟩,⟨(R u18 Z1081 18),(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64),Z3860⟩⟩,⟨⟨⟨Z402,Z3964,Z402,Z402⟩,(R (R Z1287 u73 73) u81 81),(R (R Z2115 u73 73) u97 97),(R u63 Z3137 63)⟩,⟨⟨Z703,Z4059,Z703,Z703⟩,Z1440,Z2362,Z3510⟩,⟨⟨(R Z938 u3 3),Z4150,(R Z938 u3 3),(R Z938 u3 3)⟩,(R u16 Z1612 16),Z2679,Z3741⟩,⟨Z1129,(R (R Z1900 u69 69) u97 97),Z2935,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3913,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1182,Z1962,Z2994⟩,⟨⟨Z544,(R Z3995 u43 43),Z544,Z544⟩,Z1341,Z2211,(R Z3228 u125 125)⟩,⟨⟨Z750,Z4083,Z750,Z750⟩,(R (R Z1499 u95 95) u125 125),(R (R u48 Z2456 48) u64 64),Z3577⟩,⟨(R u82 Z997 82),(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z3800⟩⟩,⟨⟨⟨Z293,Z3932,Z293,Z293⟩,Z1214,(R u48 Z2020 48),Z3073⟩,⟨⟨Z607,Z4027,Z607,Z607⟩,(R Z1391 u123 123),Z2258,Z3318⟩,⟨⟨(R u16 Z789 16),Z4111,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1528,(R u98 (R u82 Z2583 82) 98),Z3614⟩,⟨Z1044,Z1799,Z2789,Z3831⟩⟩,⟨⟨⟨(R u67 Z345 67),(R Z3950 u43 43),(R u67 Z345 67),(R u67 Z345 67)⟩,Z1242,Z2064,Z3111⟩,⟨⟨Z634,Z4045,Z634,Z634⟩,Z1423,(R (R Z2326 u111 111) u125 125),Z3465⟩,⟨⟨(R u82 Z906 82),Z4129,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u63 Z1560 63),(R (R Z2645 u119 119) u123 123),Z3668⟩,⟨(R u18 Z1094 18),Z1854,(R u128 Z2896 128),Z3864⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3969,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),(R u34 Z2125 34),Z3177⟩,⟨⟨Z714,Z4063,Z714,Z714⟩,Z1447,Z2374,Z3525⟩,⟨⟨Z950,Z4154,Z950,Z950⟩,(R Z1628 u64 64),Z2694,Z3760⟩,⟨Z1135,(R u34 Z1906 34),Z2947,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3900,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R Z1154 u55 55),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z3975,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),(R u98 Z2148 98),Z3196⟩,⟨⟨(R Z719 u80 80),Z4069,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1469,(R Z2379 u112 112),Z3542⟩,⟨⟨Z961,Z4159,Z961,Z961⟩,(R u34 (R u1 Z1663 1) 34),Z2706,Z3765⟩⟩,⟨⟨⟨Z184,Z3918,Z184,Z184⟩,Z1190,Z1985,Z3012⟩,⟨⟨(R u67 Z555 67),Z4009,(R u67 Z555 67),(R u67 Z555 67)⟩,Z1356,(R (R Z2222 u111 111) u123 123),(R u63 Z3243 63)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z4095,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,Z1509,Z2513,Z3587⟩,⟨(R u82 Z1008 82),(R (R Z1768 u3 3) u43 43),Z2757,Z3808⟩⟩,⟨⟨⟨Z310,Z3937,Z310,Z310⟩,Z1222,Z2040,Z3085⟩,⟨⟨Z615,Z4032,Z615,Z615⟩,Z1400,(R Z2275 u112 112),Z3326⟩,⟨⟨(R u16 Z794 16),(R Z4117 u43 43),(R u16 Z794 16),(R u16 Z794 16)⟩,Z1534,Z2602,Z3635⟩,⟨Z1058,(R u34 Z1813 34),Z2805,Z3839⟩⟩,⟨⟨⟨Z385,Z3956,Z385,Z385⟩,Z1262,(R Z2088 u43 43),(R Z3121 u123 123)⟩,⟨⟨Z654,Z4050,Z654,Z654⟩,Z1428,(R u48 Z2333 48),Z3493⟩,⟨⟨(R u82 Z914 82),Z4143,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u63 Z1569 63),Z2654,Z3686⟩,⟨(R u82 Z1113 82),Z1874,(R u128 Z2903 128),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3904,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1161,(R u98 Z1944 98),Z2968⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3979,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1325 82),(R u98 Z2157 98),(R Z3201 u64 64)⟩,⟨⟨(R Z723 u80 80),Z4074,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1478,(R u63 (R u48 Z2392 48) 63),Z3553⟩,⟨⟨Z970,Z4163,Z970,Z970⟩,(R u34 Z1720 34),(R Z2722 u55 55),Z3784⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3923,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1200,(R (R Z2009 u111 111) u119 119),(R u63 Z3019 63)⟩,⟨⟨Z565,Z4018,Z565,Z565⟩,Z1367,Z2239,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u16 Z780 16),(R Z4103 u43 43),(R u16 Z780 16),(R u16 Z780 16)⟩,Z1516,(R (R Z2539 u81 81) u97 97),Z3595⟩,⟨(R u82 Z1012 82),(R u67 Z1779 67),Z2768,Z3817⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3941,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1227,Z2047,(R Z3093 u64 64)⟩,⟨⟨Z621,Z4036,Z621,Z621⟩,Z1407,Z2299,Z3335⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4121 u43 43),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1540,(R Z2616 u55 55),Z3642⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z1836 98),Z2875,Z3854⟩⟩,⟨⟨⟨Z398,Z3960,Z398,Z398⟩,(R (R Z1282 u73 73) u81 81),Z2102,(R u63 Z3128 63)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4055,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1436,(R u48 Z2343 48),Z3500⟩,⟨⟨Z924,Z4147,Z924,Z924⟩,Z1574,Z2665,Z3735⟩,⟨(R u82 Z1120 82),Z1881,Z2919,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3910,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1179 u95 95) u119 119),Z1955,Z2989⟩,⟨⟨Z518,Z3985,Z518,Z518⟩,(R u82 Z1332 82),Z2198,(R u128 Z3217 128)⟩,⟨⟨(R u16 Z727 16),Z4078,(R u16 Z727 16),(R u16 Z727 16)⟩,(R (R Z1495 u95 95) u125 125),(R u48 (R u16 Z2448 16) 48),Z3572⟩,⟨⟨(R u18 Z983 18),Z4167,(R u18 Z983 18),(R u18 Z983 18)⟩,(R u98 Z1736 98),Z2736,Z3791⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3928,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1211,Z2014,(R u63 Z3031 63)⟩,⟨⟨Z601,(R Z4023 u43 43),Z601,Z601⟩,Z1381,Z2252,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u16 Z785 16),Z4108,(R u16 Z785 16),(R u16 Z785 16)⟩,Z1525,(R u34 (R u18 Z2560 18) 34),Z3603⟩,⟨Z1027,(R u67 Z1790 67),Z2783,Z3828⟩⟩,⟨⟨⟨Z336,Z3946,Z336,Z336⟩,Z1235,(R Z2061 u112 112),(R u128 Z3108 128)⟩,⟨⟨Z631,Z4042,Z631,Z631⟩,Z1414,Z2320,Z3352⟩,⟨⟨(R u18 Z890 18),Z4126,(R u18 Z890 18),(R u18 Z890 18)⟩,Z1546,(R (R Z2641 u119 119) u123 123),Z3651⟩,⟨(R u18 Z1083 18),(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),Z3861⟩⟩,⟨⟨⟨(R Z403 u80 80),Z3965,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1288,Z2117,(R u63 Z3138 63)⟩,⟨⟨Z704,Z4060,Z704,Z704⟩,Z1442,Z2363,Z3517⟩,⟨⟨(R Z941 u3 3),Z4151,(R Z941 u3 3),(R Z941 u3 3)⟩,(R u16 Z1618 16),Z2680,Z3756⟩,⟨Z1130,(R (R Z1901 u69 69) u97 97),Z2936,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3914,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1184,(R Z1979 u55 55),Z2995⟩,⟨⟨Z545,Z3997,Z545,Z545⟩,Z1342,(R (R Z2217 u111 111) u123 123),(R u63 Z3237 63)⟩,⟨⟨Z761,Z4087,Z761,Z761⟩,Z1500,Z2488,Z3579⟩,⟨(R u82 Z998 82),(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3801⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3933,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1215,Z2021,Z3074⟩,⟨⟨Z611,Z4028,Z611,Z611⟩,(R (R Z1392 u95 95) u123 123),Z2259,Z3319⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z4112,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,Z1529,(R u98 (R u82 Z2586 82) 98),Z3619⟩,⟨Z1046,(R u34 Z1800 34),Z2795,Z3832⟩⟩,⟨⟨⟨Z346,Z3951,Z346,Z346⟩,Z1247,Z2070,Z3113⟩,⟨⟨Z637,Z4046,Z637,Z637⟩,Z1424,(R (R Z2328 u111 111) u125 125),Z3467⟩,⟨⟨(R u82 Z907 82),Z4130,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u63 Z1562 63),(R (R Z2646 u119 119) u123 123),Z3680⟩,⟨(R u82 Z1103 82),Z1860,Z2898,Z3866⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z3970 u43 43),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),(R u34 Z2128 34),Z3182⟩,⟨⟨Z715,Z4064,Z715,Z715⟩,Z1448,Z2375,Z3536⟩,⟨⟨(R u67 Z951 67),Z4155,(R u67 Z951 67),(R u67 Z951 67)⟩,(R u128 Z1645 128),Z2696,Z3761⟩,⟨Z1137,(R u34 Z1916 34),Z2948,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3901,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R Z1155 u55 55),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,(R u82 Z1319 82),(R u98 Z2151 98),(R Z3198 u64 64)⟩,⟨⟨(R Z720 u80 80),Z4071,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1470,(R Z2381 u112 112),Z3543⟩,⟨⟨(R u67 Z962 67),Z4160,(R u67 Z962 67),(R u67 Z962 67)⟩,(R u34 (R u1 Z1666 1) 34),Z2707,Z3767⟩⟩,⟨⟨⟨Z185,Z3919,Z185,Z185⟩,Z1191,Z1997,Z3013⟩,⟨⟨(R u67 Z556 67),Z4013,(R u67 Z556 67),(R u67 Z556 67)⟩,Z1363,Z2223,(R u63 Z3246 63)⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4097,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1510,Z2525,Z3589⟩,⟨(R u82 Z1009 82),(R (R Z1770 u3 3) u43 43),Z2761,Z3809⟩⟩,⟨⟨⟨Z314,Z3938,Z314,Z314⟩,Z1223,Z2041,Z3086⟩,⟨⟨(R Z616 u80 80),Z4033,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1401,Z2276,Z3327⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z4118 u43 43),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,Z1535,Z2603,Z3637⟩,⟨Z1064,(R u98 Z1826 98),Z2859,Z3840⟩⟩,⟨⟨⟨Z389,Z3957,Z389,Z389⟩,Z1265,Z2091,(R u63 Z3125 63)⟩,⟨⟨Z660,Z4051,Z660,Z660⟩,Z1429,Z2337,Z3495⟩,⟨⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z4144,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,(R u63 Z1571 63),Z2655,Z3697⟩,⟨(R u82 Z1114 82),Z1875,(R Z2908 u119 119),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3906,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1167,(R u98 Z1948 98),Z2969⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3980,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u82 Z1328 82),(R u98 Z2158 98),(R u128 Z3214 128)⟩,⟨⟨Z724,Z4075,Z724,Z724⟩,Z1479,(R u63 Z2396 63),Z3559⟩,⟨⟨(R u18 Z971 18),Z4164,(R u18 Z971 18),(R u18 Z971 18)⟩,(R u34 Z1723 34),(R Z2724 u55 55),Z3786⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3924,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1202,(R (R Z2010 u111 111) u119 119),(R u63 Z3023 63)⟩,⟨⟨Z593,Z4019,Z593,Z593⟩,Z1369,(R u48 Z2240 48),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z4104,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,Z1519,Z2541,Z3596⟩,⟨Z1021,Z1780,Z2778,Z3823⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3943,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1228,Z2053,(R Z3094 u64 64)⟩,⟨⟨Z622,Z4038,Z622,Z622⟩,Z1410,Z2300,Z3337⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R Z4122 u43 43),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1541,(R Z2619 u55 55),Z3644⟩,⟨Z1076,(R u98 Z1837 98),Z2878,Z3858⟩⟩,⟨⟨⟨(R Z400 u80 80),Z3961,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1285 u73 73) u81 81),(R (R Z2112 u73 73) u97 97),(R u63 Z3135 63)⟩,⟨⟨Z671,Z4057,Z671,Z671⟩,Z1437,(R u48 Z2345 48),Z3505⟩,⟨⟨Z926,Z4148,Z926,Z926⟩,Z1606,Z2670,Z3738⟩,⟨(R u82 Z1121 82),Z1886,Z2933,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3911,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1180 u95 95) u119 119),Z1958,Z2990⟩,⟨⟨Z524,Z3987,Z524,Z524⟩,(R u82 Z1334 82),Z2200,(R u128 Z3218 128)⟩,⟨⟨(R u16 Z729 16),Z4079,(R u16 Z729 16),(R u16 Z729 16)⟩,(R (R Z1496 u95 95) u125 125),(R u48 (R u16 Z2450 16) 48),Z3574⟩,⟨(R u18 Z985 18),(R u98 Z1737 98),Z2745,Z3792⟩⟩,⟨⟨⟨Z287,(R Z3929 u43 43),Z287,Z287⟩,Z1212,(R u48 Z2016 48),(R u63 Z3036 63)⟩,⟨⟨Z605,Z4024,Z605,Z605⟩,(R (R Z1389 u95 95) u123 123),Z2253,(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4109,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,Z1526,(R u34 (R u18 Z2561 18) 34),Z3609⟩,⟨Z1037,(R u67 Z1791 67),Z2787,Z3829⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3947,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1236,(R Z2062 u112 112),(R u128 Z3109 128)⟩,⟨⟨Z632,Z4043,Z632,Z632⟩,Z1415,(R (R Z2323 u111 111) u125 125),Z3368⟩,⟨⟨(R u18 Z894 18),Z4127,(R u18 Z894 18),(R u18 Z894 18)⟩,Z1551,(R (R Z2642 u119 119) u123 123),Z3661⟩,⟨(R u18 Z1087 18),Z1850,(R (R Z2884 u55 55) u64 64),Z3862⟩⟩,⟨⟨⟨(R Z404 u80 80),Z3966,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u18 Z1290 18),(R u34 Z2119 34),(R u63 Z3139 63)⟩,⟨⟨Z705,Z4061,Z705,Z705⟩,Z1444,Z2364,Z3521⟩,⟨⟨Z948,Z4152,Z948,Z948⟩,(R u16 Z1620 16),Z2681,Z3758⟩,⟨Z1131,(R (R Z1903 u69 69) u97 97),Z2938,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3915,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1186,(R Z1982 u55 55),Z2997⟩,⟨⟨(R u67 Z546 67),Z4002,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1343,(R Z2218 u111 111),(R u63 Z3239 63)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4088,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1503,Z2499,Z3582⟩,⟨(R u82 Z999 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3803⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3934,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1216,(R u48 Z2025 48),Z3075⟩,⟨⟨(R Z612 u80 80),Z4029,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1393 u95 95) u123 123),Z2265,Z3320⟩,⟨⟨(R u16 Z791 16),Z4113,(R u16 Z791 16),(R u16 Z791 16)⟩,Z1530,(R u98 (R u82 Z2587 82) 98),Z3620⟩,⟨Z1048,(R u34 Z1802 34),Z2800,Z3833⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3953,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1248,Z2074,(R u128 Z3114 128)⟩,⟨⟨Z638,Z4047,Z638,Z638⟩,Z1425,Z2329,Z3488⟩,⟨⟨(R u82 Z909 82),Z4131,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u63 Z1563 63),Z2647,Z3682⟩,⟨(R u82 Z1107 82),Z1866,(R u128 Z2899 128),Z3868⟩⟩,⟨⟨⟨(R u1 Z421 1),Z3971,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),(R u34 Z2131 34),Z3185⟩,⟨⟨Z716,Z4065,Z716,Z716⟩,Z1449,(R Z2376 u112 112),Z3538⟩,⟨⟨Z952,Z4156,Z952,Z952⟩,(R u128 Z1647 128),Z2697,Z3762⟩,⟨Z1141,(R u34 Z1917 34),Z2958,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3902,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1156,(R u98 Z1942 98),Z2965⟩,⟨⟨Z497,Z3977,Z497,Z497⟩,(R u82 Z1322 82),(R u98 Z2152 98),(R Z3199 u64 64)⟩,⟨⟨(R Z721 u80 80),Z4072,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1471,(R u63 (R u48 Z2385 48) 63),Z3546⟩,⟨⟨(R u67 Z963 67),Z4161,(R u67 Z963 67),(R u67 Z963 67)⟩,(R u34 (R u1 Z1668 1) 34),Z2719,Z3773⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3920,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1192,(R (R Z2005 u111 111) u119 119),Z3015⟩,⟨⟨Z557,Z4015,Z557,Z557⟩,Z1364,(R u48 Z2235 48),(R (R u63 (R Z3247 u55 55) 63) u64 64)⟩,⟨⟨(R u16 Z778 16),Z4099,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1513,(R (R Z2537 u81 81) u97 97),Z3591⟩,⟨(R u82 Z1010 82),Z1777,Z2762,Z3810⟩⟩,⟨⟨⟨Z320,Z3939,Z320,Z320⟩,Z1224,Z2043,Z3091⟩,⟨⟨(R Z617 u80 80),Z4034,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1403,Z2284,Z3328⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z4119 u43 43),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,Z1536,Z2608,Z3639⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1827 98),Z2871,Z3848⟩⟩,⟨⟨⟨Z391,Z3958,Z391,Z391⟩,Z1268,Z2093,(R u63 Z3126 63)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4053,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1430,Z2339,Z3496⟩,⟨⟨Z917,Z4145,Z917,Z917⟩,(R u63 Z1572 63),Z2656,Z3706⟩,⟨(R u82 Z1115 82),Z1877,Z2912,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z3907 u43 43),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R Z1176 u95 95),(R u98 Z1949 98),Z2977⟩,⟨⟨Z512,Z3981,Z512,Z512⟩,(R u82 Z1329 82),(R u98 Z2160 98),(R u128 Z3215 128)⟩,⟨⟨(R u16 Z725 16),Z4076,(R u16 Z725 16),(R u16 Z725 16)⟩,Z1481,(R u63 Z2398 63),Z3561⟩,⟨⟨(R u18 Z972 18),Z4165,(R u18 Z972 18),(R u18 Z972 18)⟩,(R u34 (R Z1729 u2 2) 34),(R Z2726 u55 55),Z3787⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3925,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1203,Z2011,(R u63 Z3025 63)⟩,⟨⟨Z594,Z4020,Z594,Z594⟩,Z1370,(R u48 Z2241 48),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u16 Z783 16),Z4106,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1520,(R u34 (R u18 Z2551 18) 34),Z3601⟩,⟨Z1023,(R u67 Z1781 67),Z2781,Z3826⟩⟩,⟨⟨⟨Z334,Z3944,Z334,Z334⟩,Z1230,Z2056,(R Z3096 u64 64)⟩,⟨⟨Z628,(R Z4039 u43 43),Z628,Z628⟩,Z1412,Z2302,Z3339⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R Z4123 u43 43),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1542,(R Z2620 u55 55),Z3645⟩,⟨(R u18 Z1077 18),(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z3859⟩⟩,⟨⟨⟨(R Z401 u80 80),Z3963,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2114 u73 73) u97 97),(R u63 Z3136 63)⟩,⟨⟨Z702,Z4058,Z702,Z702⟩,Z1439,Z2361,Z3506⟩,⟨⟨Z935,Z4149,Z935,Z935⟩,Z1611,Z2671,Z3739⟩,⟨Z1126,Z1892,Z2934,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3912,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1181 u95 95) u119 119),Z1959,Z2992⟩,⟨⟨(R u67 Z543 67),Z3993,(R u67 Z543 67),(R u67 Z543 67)⟩,Z1337,Z2205,Z3222⟩,⟨⟨Z735,(R Z4081 u43 43),Z735,Z735⟩,(R (R Z1497 u95 95) u125 125),(R u48 (R u16 Z2453 16) 48),Z3575⟩,⟨Z995,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3794⟩⟩,⟨⟨⟨Z288,Z3930,Z288,Z288⟩,Z1213,(R u48 Z2019 48),Z3071⟩,⟨⟨Z606,Z4026,Z606,Z606⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3317⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4110,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,Z1527,(R u98 (R u82 Z2577 82) 98),Z3613⟩,⟨Z1038,(R u67 Z1792 67),Z2788,Z3830⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3949,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1239,(R Z2063 u112 112),(R u128 Z3110 128)⟩,⟨⟨Z633,Z4044,Z633,Z633⟩,Z1421,(R (R Z2325 u111 111) u125 125),Z3380⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4128,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u63 Z1557 63),(R Z2644 u123 123),Z3665⟩,⟨(R u18 Z1089 18),Z1852,(R Z2885 u64 64),Z3863⟩⟩,⟨⟨⟨(R Z405 u80 80),Z3967,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u18 Z1293 18),(R u34 Z2122 34),(R u63 Z3140 63)⟩,⟨⟨Z706,Z4062,Z706,Z706⟩,Z1446,Z2365,Z3524⟩,⟨⟨(R u67 Z949 67),Z4153,(R u67 Z949 67),(R u67 Z949 67)⟩,(R u16 Z1623 16),Z2682,Z3759⟩,⟨Z1134,Z1905,Z2946,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z3916,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1187,(R Z1983 u55 55),Z2998⟩,⟨⟨(R u67 Z547 67),Z4005,(R u67 Z547 67),(R u67 Z547 67)⟩,Z1345,(R (R Z2219 u111 111) u123 123),(R u63 Z3240 63)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z4091,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,Z1504,Z2511,Z3585⟩,⟨(R u82 Z1000 82),Z1746,Z2753,Z3805⟩⟩,⟨⟨⟨Z300,Z3935,Z300,Z300⟩,Z1217,(R u48 Z2028 48),Z3079⟩,⟨⟨(R Z613 u80 80),Z4030,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1394,Z2269,Z3324⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R Z4114 u43 43),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,Z1532,Z2594,Z3632⟩,⟨Z1051,(R u34 Z1810 34),Z2801,Z3835⟩⟩,⟨⟨⟨Z353,Z3954,Z353,Z353⟩,Z1256,Z2083,(R u128 Z3115 128)⟩,⟨⟨Z647,Z4048,Z647,Z647⟩,Z1426,(R u48 Z2330 48),Z3489⟩,⟨⟨(R u82 Z910 82),Z4132,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u63 Z1566 63),Z2652,Z3683⟩,⟨(R u82 Z1108 82),Z1867,(R u128 Z2900 128),Z3873⟩⟩,⟨⟨⟨(R u1 Z423 1),Z3973,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),(R u34 Z2134 34),Z3194⟩,⟨⟨Z717,Z4067,Z717,Z717⟩,Z1455,(R Z2377 u112 112),Z3539⟩,⟨⟨(R u67 Z953 67),Z4157,(R u67 Z953 67),(R u67 Z953 67)⟩,(R u128 Z1650 128),Z2699,Z3763⟩,⟨(R Z1151 u55 55),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
