import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2400953 : Store4 := (node (node (node (node (node (lf 11275468937) (lf 70376529690716) (lf 11275468937) (lf 11275468937)) (node (lf 15637749927) (lf 113262583201856) (lf 15637749927) (lf 15637749927)) (lf 106115288703129) (lf 6510338127)) (node (node (lf 118208171548823) (lf 1056833) (lf 118208171548823) (lf 118208171548823)) (node (lf 96218744414351) (lf 131955757547606) (lf 96218744414351) (lf 96218744414351)) (lf 4362592287) (lf 1900775)) (node (node (lf 10671538318) (lf 86871619387416) (lf 10671538318) (lf 10671538318)) (lf 132504104607917) (lf 13960339598) (lf 7584210991)) (node (node (lf 53330676293657) (lf 113260301500446) (lf 53330676293657) (lf 53330676293657)) (lf 4353710855362368126998) (lf 66526963769431) (lf 991351))) (node (node (node (lf 96217938927759) (lf 1056863) (lf 96217938927759) (lf 96217938927759)) (node (lf 385067) (lf 1687630) (lf 385067) (lf 385067)) (lf 136902151184537) (lf 6375989279)) (node (node (lf 1253401) (lf 8657969217) (lf 1253401) (lf 1253401)) (node (lf 96218677297294) (lf 136354475212896) (lf 96218677297294) (lf 96218677297294)) (lf 4228309023) (lf 66528037642343)) (node (node (lf 18144022437905) (lf 123155503644696) (lf 18144022437905) (lf 18144022437905)) (lf 132504104607889) (lf 53331750412305) (lf 7449927759)) (node (node (lf 1482925) (lf 136350046027806) (lf 1482925) (lf 1482925)) (lf 100617327796375) (lf 136904298930391) (lf 974951))) (node (node (node (lf 95668115996815) (lf 974911) (lf 95668115996815) (lf 95668115996815)) (node (lf 12684992683) (lf 1966192) (lf 12684992683) (lf 12684992683)) (lf 34088216248346) (lf 123709890961617)) (node (node (lf 2080612379) (lf 100065222246416) (lf 2080612379) (lf 2080612379)) (lf 62126769446929) (lf 106115490054320) (lf 136355080093864)) (node (node (lf 53328528793617) (lf 105563585773596) (lf 53328528793617) (lf 53328528793617)) (lf 1474739) (lf 123709085573265) (lf 4722875450107926020144)) (node (node (lf 100617059377319) (lf 105565330604086) (lf 100617059377319) (lf 100617059377319)) (lf 1515577) (lf 136354476007638) (lf 7986667575))) (node (node (node (lf 936845489248256140) (lf 576525630872207422) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 15906349229) (lf 131955220676686) (lf 15906349229) (lf 15906349229)) (lf 106115557138589) (lf 15101264080)) (node (node (lf 3468267126628559273998) (lf 117657408552976) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 106114751783057) (lf 56630687948871) (lf 1941676)) (node (node (lf 53328528777233) (lf 131951865233436) (lf 53328528777233) (lf 53328528777233)) (lf 12685090997) (lf 1769687) (lf 132506990543024)) (node (node (lf 126455515512999) (lf 126456051843126) (lf 126455515512999) (lf 126455515512999)) (lf 106115288719529) (lf 1810525) (lf 136905574121688)))) (node (node (node (node (lf 11275534473) (lf 70376529690684) (lf 11275534473) (lf 11275534473)) (node (lf 15637815465) (lf 123158187999296) (lf 15637815465) (lf 15637815465)) (lf 136902151184565) (lf 6510338079)) (node (node (lf 118209782161559) (lf 8658034801) (lf 118209782161559) (lf 118209782161559)) (node (lf 96768768688294) (lf 136353804124246) (lf 96768768688294) (lf 96768768688294)) (lf 516151) (lf 15571148966)) (node (node (lf 87421510402190) (lf 1245208) (lf 87421510402190) (lf 87421510402190)) (lf 132503030833297) (lf 13960339598) (lf 909415)) (node (node (lf 53330676293649) (lf 123155906297886) (lf 53330676293649) (lf 53330676293649)) (lf 4353710855362368028694) (lf 53332287348761) (lf 8121147495))) (node (node (node (lf 113810124972175) (lf 1056831) (lf 113810124972175) (lf 113810124972175)) (node (lf 1409195) (lf 1753174) (lf 1409195) (lf 1409195)) (lf 9150418326558640242840) (lf 1843297)) (node (node (lf 972878684850667668) (lf 83572547584016) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (lf 4722659250934311747616) (lf 136905372803303)) (node (node (lf 35736342749209) (lf 126454038577176) (lf 35736342749209) (lf 35736342749209)) (lf 8855234388183685070992) (lf 62127843434513) (lf 7449927727)) (node (node (lf 12081004712) (lf 1425454) (lf 12081004712) (lf 12081004712)) (lf 101167352135846) (lf 123709622509721) (lf 974935))) (node (node (node (lf 113261375783055) (lf 909407) (lf 113261375783055) (lf 113261375783055)) (node (lf 11611234445) (lf 2031736) (lf 11611234445) (lf 11611234445)) (lf 4362575901) (lf 123709823844560)) (node (node (lf 10671595675) (lf 105562780467216) (lf 10671595675) (lf 10671595675)) (lf 106114751783085) (lf 12953551032) (lf 136355549880488)) (node (node (lf 53330676293663) (lf 1277980) (lf 53330676293663) (lf 53330676293663)) (lf 12685058227) (lf 132505178595473) (lf 4722875450107657584688)) (node (node (lf 127005875314855) (lf 1490998) (lf 127005875314855) (lf 127005875314855)) (lf 66524816023607) (lf 136354006220952) (lf 4722911483303528562776))) (node (node (node (lf 1237015) (lf 1056889) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 136353267253326) (lf 1433647) (lf 1433647)) (lf 106115557073053) (lf 843875)) (node (node (lf 87421510402190) (lf 123154966773776) (lf 87421510402190) (lf 87421510402190)) (lf 132504104607919) (lf 1695823) (lf 925807)) (node (node (lf 53330676293661) (lf 100066161770526) (lf 53330676293661) (lf 53330676293661)) (lf 16443187381) (lf 14497276054) (lf 132506722107568)) (node (node (lf 126456052383911) (lf 131953610063926) (lf 126456052383911) (lf 126456052383911)) (lf 106115288719513) (lf 6510321693) (lf 136905574121656)))) (node (node (node (node (lf 95118293082253) (lf 1056887) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637881001) (lf 126456722931776) (lf 15637881001) (lf 15637881001)) (lf 106115288604825) (lf 6376054863)) (node (node (lf 118209782210711) (lf 8658034785) (lf 118209782210711) (lf 118209782210711)) (node (lf 96768768688270) (lf 126458870415456) (lf 96768768688270) (lf 96768768688270)) (lf 516143) (lf 1892518)) (node (node (lf 35736342749213) (lf 113259898847256) (lf 35736342749213) (lf 35736342749213)) (lf 106114751733905) (lf 1695886) (lf 909391)) (node (node (lf 1417385) (lf 126454441230366) (lf 1417385) (lf 1417385)) (lf 4353710854812276670486) (lf 66526426882073) (lf 8121147479))) (node (node (node (lf 113811198713999) (lf 974959) (lf 113811198713999) (lf 113811198713999)) (node (lf 1425579) (lf 1835104) (lf 1425579) (lf 1425579)) (lf 34088887402522) (lf 4722803383716721393696)) (node (node (lf 972878684850667656) (lf 85771570872336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 62126769446959) (lf 136354877866086) (lf 62126769446959) (lf 62126769446959)) (lf 4722659250934311682080) (lf 136905372803241)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 1466419) (lf 62128917192721) (lf 7449731119)) (node (node (lf 1368103) (lf 126455514972206) (lf 1368103) (lf 1368103)) (lf 101167352135830) (lf 136903762043033) (lf 974903))) (node (node (node (lf 114910844559503) (lf 909375) (lf 114910844559503) (lf 114910844559503)) (node (lf 15906218155) (lf 123159127523406) (lf 15906218155) (lf 15906218155)) (lf 532541) (lf 15101296856)) (node (node (lf 1302559) (lf 1179664) (lf 1302559) (lf 1302559)) (lf 97318524526737) (lf 12953551024) (lf 1941613)) (node (node (lf 35736342732825) (lf 113260167282716) (lf 35736342732825) (lf 35736342732825)) (lf 12148170901) (lf 132506252353681) (lf 132506789224625)) (node (node (lf 127005875364007) (lf 113261912113206) (lf 127005875364007) (lf 127005875364007)) (lf 66524279136281) (lf 1810587) (lf 4722911483302723125304))) (node (node (node (lf 47832447049751) (lf 1056881) (lf 47832447049751) (lf 47832447049751)) (node (lf 4058562945784431820814) (lf 123159664394326) (lf 4058562945784431820814) (lf 4058562945784431820814)) (lf 103915929829532) (lf 4353927054535982596166)) (node (node (lf 10671571094) (lf 126453501706256) (lf 10671571094) (lf 10671571094)) (lf 132503030849681) (lf 4058707078566841466894) (lf 7584211047)) (node (node (lf 35736342700049) (lf 105563719991326) (lf 35736342700049) (lf 35736342700049)) (lf 16443220149) (lf 1761430) (lf 991349)) (node (node (lf 11879653543) (lf 136351656640566) (lf 11879653543) (lf 11879653543)) (lf 136902151184567) (lf 15101304989) (lf 136905573990584)))) (node (node (node (node (lf 1171471) (lf 1056879) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (lf 136902151184553) (lf 6376054815)) (node (node (lf 100066162573463) (lf 8658034753) (lf 100066162573463) (lf 100066162573463)) (node (lf 96768768655502) (lf 131956428636256) (lf 96768768655502) (lf 96768768655502)) (lf 516127) (lf 1908841)) (node (node (lf 53328528793629) (lf 117657945423896) (lf 53328528793629) (lf 53328528793629)) (lf 132504104607913) (lf 1712209) (lf 909359)) (node (node (lf 1482921) (lf 131951999451166) (lf 1482921) (lf 1482921)) (lf 101717107859607) (lf 66526963769369) (lf 8121147447))) (node (node (node (lf 113811198828687) (lf 974943) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686315) (lf 1884262) (lf 11879686315) (lf 11879686315)) (lf 34088887336986) (lf 4722803383716452892704)) (node (node (lf 1269787) (lf 86871082516496) (lf 1269787) (lf 1269787)) (node (lf 62125695688721) (lf 136355548954736) (lf 62125695688721) (lf 62125695688721)) (lf 106115490054320) (lf 131957033582760)) (node (node (lf 35736342749201) (lf 86871887822876) (lf 35736342749201) (lf 35736342749201)) (lf 450611) (lf 132506252353743) (lf 4722875450107926216784)) (node (node (lf 56628540203047) (lf 131953073193006) (lf 56628540203047) (lf 56628540203047)) (lf 101167352037526) (lf 136904298930329) (lf 7986798679))) (node (node (node (lf 792713258540826760) (lf 778303) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685025453) (lf 126457662455886) (lf 12685025453) (lf 12685025453)) (lf 499741) (lf 15101296848)) (node (node (lf 2287540397372235497486) (lf 113259361976336) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 106114751783081) (lf 12953518256) (lf 925805)) (node (node (lf 53328528777241) (lf 123155772080156) (lf 53328528777241) (lf 53328528777241)) (lf 16443154611) (lf 131955422773392) (lf 132506990739632)) (node (node (lf 100067236446375) (lf 123157516910646) (lf 100067236446375) (lf 100067236446375)) (lf 106115288719541) (lf 1802394) (lf 136904835801273))) (node (node (node (lf 100615985504407) (lf 1056865) (lf 100615985504407) (lf 100615985504407)) (node (lf 4058562945234340462606) (lf 126458199326806) (lf 4058562945234340462606) (lf 4058562945234340462606)) (lf 532543) (lf 4353927053985891008550)) (node (node (lf 10671571086) (lf 85772107743256) (lf 10671571086) (lf 10671571086)) (lf 106114751766673) (lf 1704143) (lf 7584211023)) (node (node (lf 53328528744465) (lf 1294366) (lf 53328528744465) (lf 53328528744465)) (lf 1499191) (lf 1777753) (lf 2007220)) (node (node (lf 12416524455) (lf 1572928) (lf 12416524455) (lf 12416524455)) (lf 136901614297241) (lf 6510338135) (lf 136904768684216)))))
set_option maxRecDepth 65536 in
private def p2400953 : Prog := (q (q (q (q (q (q (q (q (w 0xac615581c104d9 0xac40de81cb04dd 0x67e037819e837b 0xab415281670495) (w 0xace04081b28563 0xaaa15ac147031d 0x8ea15bc1bb0386 0x7d211dc053009e)) (q (w 0x45409542b98352 0x68a15dc21f00a6 0x8401e42bd80ea 0x4b608f812c857f) (w 0xa2a160c0c7026d 0xaa20bfc28d02fe 0x9de13b828301e6 0xaa2161c1e1050d))) (q (q (w 0x9ba162c21f0436 0xa2a136c26d0356 0x982163c25f030e 0x62414d4261838a) (w 0x6c40eb42c984d2 0x6ec0e3826e8597 0x45c044810e84df 0xb36067810c821f)) (q (w 0x802167c1b903ad 0x2bc0e84201836e 0x23e047808a85a3 0x4c2169c06d01c5) (w 0x19c06382d5823a 0x1bc04f42d780ca 0xb66079825c80df 0xb6e13f80f30525)))) (q (q (q (w 0x60614681810511 0x1be10b821300dd 0xb7607a80cf01c1 0x74216fc00f04d5) (w 0x36c0ef42e1836e 0xb4206dc1f903fe 0xa440a282df036e 0x51c0a8814f046a)) (q (w 0x7e61098209027e 0x4fa168c00f0289 0x36409a42e3829e 0x61414542e5826e) (w 0x1d40d242e78512 0xbae0f0821885d3 0x7d2113c2270255 0x672176c1a902ce))) (q (q (w 0x5ec0c6419d834e 0x636078813682f7 0x8620e7c147039d 0x1e407541ef83de) (w 0xbc603981a285df 0xace0d082b30349 0x8620c9c1cf0325 0x2040d741cf837a)) (q (w 0x78c11181f285e7 0x87410c42f58352 0xbe607e81fc85ef 0x392090c1210575) (w 0x89417642bb8246 0x43e092810e85db 0x862176c1e305d9 0x45409642fb8386))))) (q (q (q (q (w 0xbf608d8134825b 0xbd201cc01d0071 0x25c06542f583ba 0x86217fc1370266) (w 0x7a410c430183d6 0x7fe07e81fe8607 0x4da100c1dd0401 0x3f409840c98192)) (q (w 0xc1e019803c860b 0x9b2084c109026d 0x4ca136c1c9037e 0x26409a430981fa) (w 0xbee0f482fa8617 0x682186c0cf0575 0x77c0fd430f8356 0xc4e06e81fa8623))) (q (q (w 0x74218ac0d101d5 0x1020e8c2150416 0x2c0204215803e 0xc660e28274862f) (w 0x292170c1bb05c1 0x23c054431b817a 0x41409b408f814e 0x40409940a7818a)) (q (w 0x2fc17e40a98232 0x41608c81328203 0xa32169c2d30349 0x4b20c1c25f0306) (w 0x1b407240b18162 0x60c168818081cb 0x694040807685fb 0x940bf40778342)))) (q (q (q (w 0x1dc147431d8306 0xbf418e827300de 0x60c16f8089000e 0x1be0c0817f02ba) (w 0x1be03781450301 0x19c032807d05a9 0x8ca0bfc0eb00f2 0x606141825d00a2)) (q (w 0x3ec0c1c12304e5 0xb7e09182708467 0x1e6020800f00f1 0x8ce08f823304fd) (w 0xb7a17ec02502b9 0xbf40c142df823e 0xc7e0048234863b 0x7ea190c107026d))) (q (q (w 0xc8e0ef82f385e6 0x5020e9c1c103a5 0x3f40754325801a 0xca6119802a864f) (w 0xfa195c2fd0515 0xfe0af819502ea 0x3f412181650525 0x240ab80bb026e)) (q (w 0x57c0cc803f001e 0x49c12f81830656 0x5d604b806a807f 0x7f4099813701ba) (w 0x594124432d81fa 0x58c154416582c2 0xa8a0b1c165049a 0x91a0b2c26905fa)))))) (q (q (q (q (q (w 0x902123c29d02ce 0x91c17e826302ce 0xfc196816302ca 0xfe0c1812702be) (w 0x2dc0b2c0f9026d 0x9fc0c1803f0483 0x91c151403f823e 0x940ad416382c6)) (q (w 0x49401f826a804b 0x1040048000807f 0x3bc0388233005a 0x8cc0af82df003e) (w 0x3b406a806a8003 0x2dc0af801f0652 0x9cc11981370166 0x48c092826b0002))) (q (q (w 0x49c12f4001807e 0x18c13140018002 0x43a016c23b045e 0x71c10c40318062) (w 0x2ce0fc806e807f 0x60205bc1cd04d9 0x884096402d805a 0x48e10e82e0821f)) (q (w 0x2c201cc1870071 0x86c17540b18452 0x606112818e825b 0xe20c3c1e705a5) (w 0x88c10040398252 0x8b40a482548253 0x28c04a808a8293 0x3e407b806a8117)))) (q (q (q (w 0x79e08f827e812b 0x3f409b41f985ca 0x75c03a81b10403 0x60c04880990146) (w 0x4d40f381f900d6 0x79c0c1816503ce 0x7e6092826a8363 0x24409a41b18362)) (q (w 0x88e03a82f28123 0x8a60c1820103cd 0xae20d1c1b30345 0x600082110416) (w 0x254051809103cd 0x4ba048c1e70306 0x244075831501a6 0x9a2048c1e70306))) (q (q (w 0x6c413382290002 0x60c048807504ca 0x60f3818d024e 0x90a04ac13703cd) (w 0xa44147829305da 0x55c0b981988147 0x28c0208009051a 0x3c4119831d00f2)) (q (w 0x6c4114807100ea 0x60c048809501ce 0xa22000c1f90002 0x7e411a814b05a2) (w 0x1e405c827e80f3 0x1e60fc8001023e 0x97a048c0090081 0x74203cc12700f2))))) (q (q (q (q (w 0x403c80ab036e 0x25603a81a280f3 0x4ca051c0670629 0x2ec14840e781a6) (w 0x1e400081f903ce 0x1e609c819c8003 0x38606781ed01c1 0x15e02c80570455)) (q (w 0x43202cc00105ed 0x2418d410d8002 0x4e40e4813c823f 0x1660dd8058824f) (w 0x4aa09ec0ab021d 0x4ae08a82210002 0x1aa0abc0010431 0x6c15d41738236))) (q (q (w 0x43608b810c8307 0x43a0c6c0010599 0x45c0c6410f815a 0xfe000803e822f) (w 0x620aac155032d 0x72c1814005800a 0x65e00083028033 0x3aa042c08505e1)) (q (w 0xbea0ccc0d301b2 0x2ec177419d8002 0x67a0d1c0fd0356 0x6ec14c41398272) (w 0x874153419f838a 0x6ce03983148363 0xa8a002c0c30009 0x4e2061c1eb03c2)))) (q (q (q (w 0x7ac14f413983e2 0x11c12841d183d2 0x26604c81d683cf 0x7e60f681e904f1) (w 0x5260c7817b0291 0x32a105c0c30431 0xa42034c06700d2 0x59c14d40cb8382)) (q (w 0x17c1164167848a 0xb0202bc057047e 0x66418a421181f2 0x2fe05f812e8453) (w 0x534057c0af0245 0x2fe08d80be8247 0x2fc099811900d5 0x46607e82fe817f))) (q (q (w 0x2fc018c03104a5 0x26c177830f0232 0x34c18440bf81fa 0x2fe05f811b81a2) (w 0x71c092812d0525 0x82e0e3820a825f 0x16205fc0bf025d 0x664099405983d2)) (q (w 0xab402c82ae825f 0x19c0d9405985d6 0x20415a81da8333 0x31c033804d062a) (w 0x1620d9c0bf01f2 0x6cc0de81250646 0x19c18a809b0332 0xac202cc0bf01f2))))))) (q (q (q (q (q (q (w 0xc5404081ff0032 0x3e40cc805902be 0x4940c580bf00ce 0x7a415640198052) (w 0x20610c805983c2 0x3ac177807d0261 0x6600c825e817f 0x8d2075c0a902e5)) (q (w 0x374184405180a2 0x6ce0e382ea82e7 0x3ac09941db8526 0x64121803101d7) (w 0x4940ed40318332 0x4940d9824c8267 0x37418241b38032 0x48c150406980d2))) (q (q (w 0x20c08441db8472 0x3ae054831101d6 0xb52084c3230629 0x7fe0338065018a) (w 0x92a115c0d105dd 0x71c00c81250606 0x48c11e40198062 0x7bc0ed41238556)) (q (w 0x1f409180ef0046 0x4740e38131018e 0x20208ec06700ca 0xc40e3812501d6) (w 0x39c11541238032 0x26c08e80e785de 0x48c00c8031024a 0x34c18480808033)))) (q (q (q (w 0x640ff82ef0456 0x71c092809b0246 0x6ca00cc25f0062 0x6600c80fd01f6) (w 0x6417e830f0415 0x31c11540318002 0x52207dc105026e 0x7ec0af81d5027e)) (q (w 0x34c09880d705f2 0x3ec0bf82d70456 0x4040411d8136 0x26c07d8057023a) (w 0x962018c031038e 0x63c0bd822d029a 0x26c02c81ce8103 0xbfc0cc81090002))) (q (q (w 0x3ee018809b020a 0x57c0fe806903bd 0x3ec02b809b0102 0x15c04040698062) (w 0x57c012816280af 0x640c5806900ae 0xa2a012c03101f6 0x70400082fd0602)) (q (w 0x6401280c90522 0x3540b8802a804b 0x7c07682fd01a2 0x334086402b81d6) (w 0xf401780ed04a6 0x62c012801f0056 0x26409a40258032 0xc00b402b8182))))) (q (q (q (q (w 0x5e000812c8007 0x9407e80010415 0x90a00cc01905fa 0x7c12140258042) (w 0x15e00081108063 0x68a034c185024d 0x72409c4081835a 0x32607e83108133)) (q (w 0x592066c00101c1 0x20c06440c5818a 0x2040fd408380ce 0x20607e80d301ba) (w 0x55a034c14b00d1 0xb9403540c9856e 0x346108826b0176 0x55a064c0590191))) (q (q (w 0x9bc00b40d383c6 0x5c17480c8802f 0xb8c14440178526 0x356099826a8193) (w 0x342070c1c5052d 0x26c12082cb0616 0xba400b80d50176 0x440a2401781aa)) (q (w 0x29404980028023 0x9fc031831e8007 0x5840ad828a8127 0x79c12e40a582be) (w 0x16c029824e81a3 0x14c12f40d181a2 0x70c14240d584fe 0x3ee0e1828e81d7)))) (q (q (q (w 0x382069c28f01a6 0x16c12940e18386 0x9940c4829680b7 0x99c0c48298820b) (w 0x97c0c48288821b 0x4760af82f48223 0x124003802f006d 0x5140bb82350036)) (q (w 0x5440ae825f0486 0x1bc0b58217027e 0xdc0c8813e806f 0xb1c0ac82c700de) (w 0x5e408e8192806f 0xb240d48129036e 0x82401b8105021a 0x56201bc06f0426))) (q (q (w 0x1bc163804982d2 0xb9c0598037806e 0x1ba01bc03705fa 0xb9c01bc03705c6) (w 0xbf401b8110820b 0x4fc1734037820a 0xbf409f8110820b 0x53c0884105820a)) (q (w 0xaca086c10500de 0xdc086806f0092 0xb9c17e8037858e 0x9ac0578234821b) (w 0x53c0a382d10522 0xdc082806f02a2 0x2140cc4037821a 0x2be07880cc810b)))))) (q (q (q (q (q (w 0x5ac01b802702b9 0x5a414940cd80de 0xb1c066815881e3 0x2c60588230819b) (w 0x92059c0b30199 0x574139801b05ba 0xdc10782170526 0x1240374037819a)) (q (w 0xde05982e7006e 0x87415740498432 0x3d40c3406f8436 0x336025827e8167) (w 0xc8207ac13d03b1 0x7141404105818e 0x44601b8156821b 0xa0c12b804504c5))) (q (q (w 0x71414a40d181a2 0x48e10f81b0823b 0x9a2092c14703a5 0x9f2093c2a900a6) (w 0xa6a094c1ed03c2 0xdc0964131838a 0x4ce01b8196825b 0xc0209ac0370301)) (q (w 0xdc01f4139806e 0x4f601b819c807f 0x5a00cc0370031 0xdc0694017806e) (w 0x34e110827e806f 0xa22081c10300d5 0x9cc171819b0132 0x56404cc28b051e)))) (q (q (q (w 0x5240b480988293 0x39a04cc26b061e 0x3f408280e7861e 0x66c03c40998132) (w 0xa2c144828f01b6 0xb8c103820502b2 0x36e05d820080f3 0x22c0eb81f7026d)) (q (w 0x1e406d807b0176 0xb3a03cc099020a 0x2ec03c81ab0056 0x41c081402b8132) (w 0x1ee10e829080f3 0x422045c17d0329 0x734024409981fa 0x40e0a3813481b7))) (q (q (w 0x63202bc02f00ad 0x54c0ec41058226 0x44e10d8016820f 0x88a06cc0d90625) (w 0x6ba09ac10902e6 0x51e08481fb00ce 0xa22092c1250285 0xc3c1484143827e)) (q (w 0x3f403a81348293 0xc2209ac01700eb 0x3f409a814b8452 0x25c1844135802e) (w 0x53600b807d00d6 0x5360a68201002d 0x19e0338119002d 0x36405581a70249))))) (q (q (q (q (w 0x2ae00b830905ca 0x2ac15381510281 0x9ac00c814d00ce 0x3f403982fe80cf) (w 0xbcc06e809880e7 0x3a407e8073017e 0xb9400a813e80e7 0x5600b806700e6)) (q (w 0x540628175026d 0x5c07e80730612 0x5c07e814a802b 0x46c0764015802a) (w 0x5600a801701fa 0x19e09b807d05fd 0xa22039c151027d 0xa6200ac135002a))) (q (q (w 0x1cc091407d843a 0x19a039c01500fa 0x1cc05180f900e2 0x1bc00a406781f2) (w 0x3f40b982f2802b 0xc9c06b814680df 0xba407e809900de 0x19c00a80fd05fe)) (q (w 0x3dc097401580e6 0xb140a7814280cf 0x1c607e80e680df 0x54038806f002d) (w 0x1be14480150422 0x3f400b82e30589 0x1bc05d8289026e 0xac0694015802a)))) (q (q (q (w 0xae1128036802f 0xe05a80650005 0xa4a01bc2d904b5 0x86c14940658226) (w 0x1ec09c828a80df 0x88c0b48015016e 0x37417c80d900ce 0x3f409b809700d6)) (q (w 0x20c00080650612 0x5603280fd026e 0x1ec13580190519 0x6bc0fd4015802a) (w 0x3f4084824101ae 0x194193801505d2 0x6403a80648033 0x8040324015802a))) (q (q (w 0x1ac04083088033 0x19400c80c1018e 0x49c1434015802a 0xde01b82688033) (w 0x9fa032c0a700d5 0x8d2022c253008a 0x40a027c27f009e 0x184018406782c2)) (q (w 0xa44087827e8063 0x1c610f828c80d7 0x1c2039c0af026d 0x5e03d806f002e) (w 0x11412f40498092 0x1be00b80da808b 0x7d2038c0170221 0x5c0f94075802e)))))))) (q (q (q (q (q (q (w 0x1f600b820280f7 0xfa040c0170265 0x5c09e403f802e 0x20e0e182a4802f) (w 0xa4a04bc1f90091 0xa2405981bf0292 0x28e0e3826a8133 0x1f2053c26f0091)) (q (w 0x4a4038407d836a 0x2ce0fc80708157 0x9e400081c3012d 0x2d60dc8106812f) (w 0x9fc12980550485 0x1d60d3807480ab 0xa3205bc0d50519 0x2b413f405180a2))) (q (q (w 0x24e049828c815b 0x9fa05fc1bf04f5 0x18c13f405b80b6 0x97a060c235051a) (w 0x3ec024405180a2 0x3160f680708093 0x90a063c1eb00e1 0x29a066c25f019a)) (q (w 0x43403840a78136 0x3560f8807081a7 0x1c203ac15f00e9 0x39404740d78396) (w 0x366067801d0002 0xea06dc19f00e1 0x404e400b8016 0x276000809e8077)))) (q (q (q (w 0x89a04fc00101c5 0x409640dd8002 0x1be000806e81c7 0x262024c0010091) (w 0x405340998002 0x29e0f6803e8003 0x1c2072c1e500e1 0x31c14540e7838a)) (q (w 0x3a60e88070818f 0x9c202cc05900e1 0x8da058c27b0162 0x8d2007c009001e) (w 0x1e408540ed80be 0xc09b82e500fe 0x9fc00480150172 0xe030802901da))) (q (q (w 0xc02f800f011d 0x28c026825f038a 0x2616880a28007 0x6c00e804304bd) (w 0x21c03682bb00ae 0x9cc0d280cf03da 0x3c05081a4801f 0x60c0ae400f81be)) (q (w 0x3c14581a500da 0x3e0f680cf011a 0x3c13982e90119 0xa60648290801f) (w 0xa2021c06f0511 0x9a014c1bb038a 0x1360ae815902d6 0xa3a02bc00f01f5))))) (q (q (q (q (w 0x15c007805f8102 0x15e0f4828e801f 0x1c2037c11501b9 0x5413981ed0006) (w 0x1e606282728007 0xe14680030485 0x1fe00a80a704e5 0x3c2043c09b0145)) (q (w 0x236001815901c6 0x2340e48099051d 0xb44144815d0036 0x9ac121801504e6) (w 0x134001407f80fe 0x22a001c07f002a 0x5ac0ac404d82d6 0x404032407f8006))) (q (q (w 0xa32032c0030152 0x194129825f008e 0x11e03f805100fe 0xc1c017811704a5) (w 0x8415f801504e6 0x9aa001c003008e 0xc05b4047811e 0x12c026824280cb)) (q (w 0x194001827f04be 0x5da025c003008a 0x8402a804d82fa 0x9ca010c003007a) (w 0xbf413f8253020a 0xc010802f0066 0x2c021826a8043 0x8d401281ed0122)))) (q (q (q (w 0xbf4031806104e6 0x84001828d04fe 0x16c146400b8096 0x12c010800b0066) (w 0x47c13540038006 0xa2400781cd033e 0x7b406b828e8017 0x9cc168807704d6)) (q (w 0x3c0058078801f 0x30c038400b85fa 0x86035826a801f 0x252012c06d013d) (w 0x70c156402f810a 0x10e044809c807b 0x292007c003001d 0x8e14d81670046))) (q (q (w 0x4609f81530021 0x1f407a404b85d2 0x68202dc1dd022a 0x2d2031c15900ea) (w 0x54c00680bd000a 0x584011828a800b 0x2fc13a400d8536 0x13e0aa804e8047)) (q (w 0xa4a032c2e904d5 0x3403d406b81c6 0xaf40d381dd038a 0x71c1358131041a) (w 0xc640798120801b 0x1ac098811d001a 0x3416180d2801b 0x9cc0798062801b)))))) (q (q (q (q (q (w 0xd4025406383c2 0x12c017826e8097 0x9dc033805a805f 0x1ac01780630516) (w 0xa4c037800d0526 0x12e0dd8290805f 0x28a017c06b005e 0x340a9800f064a)) (q (w 0x360178035005a 0x3415381bb01c5 0xd4017801900a6 0x784149400d84fe) (w 0x1ac0e38064801f 0xa240e280aa8033 0x32400640198032 0x3615980190276))) (q (q (w 0xf4040401980b2 0xac017c00d055a 0x5c152402b801a 0x16a00bc00d0056) (w 0xbc00c80e1029e 0x6200bc017001a 0x5e0068017056e 0x3400b80eb0031)) (q (w 0x5f402782b6802f 0x14c00c8083008a 0x9fc00b800d006a 0x8200bc30f001b) (w 0x5e02f801705d2 0x5740ac816d004d 0x31c01a800d002e 0x8600a80788033)))) (q (q (q (w 0x28a013c01504e5 0x9a015c20d01b2 0x9a017c28b0072 0xa2c00380210056) (w 0x6c1864027805e 0x8340d2806d02ba 0x8400a802704e6 0x860258020804f)) (q (w 0xae09b80b900a1 0xa2c00a80d504e5 0x9c051802f8006 0xe4057802a8073) (w 0x54139801d006a 0xae01380030516 0x73413580bb00e5 0x9cc00e802f0192))) (q (q (w 0x9c001828b002a 0x2ca00ec02b0042 0xa3a010c01d002a 0x97c01081c3003a) (w 0x260f680710012 0x7b400480e70511 0x4e04d80128013 0x9aa00ec09b0379)) (q (w 0x244135402185a2 0xae049826a804f 0x9aa008c09b0021 0xc1454005800a) (w 0x5400482728007 0x31200ac27f0013 0x94023402f8096 0x2401580410036))))) (q (q (q (q (w 0x9607d80c48037 0x7b400482db0035 0x3cc01081308037 0x31406f812b006e) (w 0x71c00a8009001a 0x141304015818a 0x6c043802d01a2 0x3140178015010e)) (q (w 0x3140148009001a 0x141878024800b 0x1941398005805e 0x1400480b0802b) (w 0x8600280968037 0x54012c0570091 0x3e007803f002b 0x82000c0010029))) (q (q (w 0x2041424021861e 0x43c00a801d0012 0x10a00ec291002a 0x6940a2806d000e) (w 0x7600e80150196 0x7400181eb0001 0x4600a80110003 0x8600780210039)) (q (w 0x71c07482fd0021 0x741878021002a 0xc418b400f801e 0x5613f80c1051a) (w 0x9cc00a80c90001 0x2409d8011001e 0x8c00c4001800a 0x4002800904b6)))) (q (q (q (w 0x67c00b825e801f 0x3e00780090002 0x31c007800b0035 0x2e00080050046) (w 0x2e00582fd001d 0x31a007c01f004d 0x2e000819f0016 0x334006816f0115)) (q (w 0x2405b825f008a 0x79406d40118016 0x2c00080030526 0x1a4032828e802b) (w 0x90c10a80070026 0xa24001823500ba 0x1c036803a8007 0x3c10a80ad01de))) (q (q (w 0x132003c0ff003e 0x90c030828d0066 0x440018015000e 0x9cc1488001033e) (w 0x2c004827f000a 0xc00a800700aa 0x9fc148819f0022 0x14004800b04e6)) (q (w 0x39419540038002 0x3414981cd04be 0xa24012830f00ca 0x14000800304e6) (w 0x12 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2400953 : (runProg 5 (evenMask 217) (s2400953,get4 s2400953 0) p2400953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h80 h95 h97 h109 h125 h128 h136
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u82 := Z884
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u81 := (R u97 Z3992 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u29 := (R u97 (R Z4052 u93 93) 97)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have u57 := (R (R u97 Z4098 97) u121 121)
  have u62 := (R (R u97 Z4102 97) u126 126)
  have good : Claims4 f s2400953 := ⟨⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R u62 (R Z3198 u61 61) 62) u190 190),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u82 Z1000 82),Z4067,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1432,(R u63 Z2390 63)⟩,⟨⟨Z545,(R u63 (R u62 Z3268 62) 63),Z545,Z545⟩,⟨Z1167,Z4120,Z1167,Z1167⟩,(R u63 Z1563 63),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z3919,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,Z1223,(R (R (R Z2008 u101 101) u111 111) u119 119),(R u63 Z2815 63)⟩,⟨⟨Z796,Z3969,Z796,Z796⟩,(R Z1364 u155 155),Z2229,(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨⟨Z334,(R u63 Z3235 63),Z334,Z334⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u97 Z4080 97),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z1439,(R u63 Z2402 63)⟩,⟨⟨Z565,(R u63 Z3273 63),Z565,Z565⟩,⟨(R (R Z1181 u95 95) u119 119),Z4139,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u63 Z1572 63),Z2652⟩,⟨⟨Z782,Z3931,Z782,Z782⟩,Z1228,Z2020,(R u63 Z2823 63)⟩,⟨⟨(R u82 Z910 82),Z3979,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1381,Z2255,(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u63 Z3243 63),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u82 Z1107 82),(R u97 Z4096 97),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R (R (R u29 Z1473 29) u61 61) u157 157),Z2472⟩,⟨⟨(R u29 Z621 29),Z3901,(R u29 Z621 29),(R u29 Z621 29)⟩,Z1202,(R (R Z1654 u95 95) u128 128),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z786,Z3946,Z786,Z786⟩,(R (R (R (R Z1286 u73 73) u81 81) u93 93) u121 121),Z2046,(R Z2883 u184 184)⟩,⟨⟨Z948,Z4035,Z948,Z948⟩,Z1394,(R (R Z2270 u100 100) u106 106),(R u63 Z3037 63)⟩⟩,⟨⟨⟨(R Z403 u80 80),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u82 Z1120 82),Z4110,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z1538,(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨⟨(R Z749 u143 143),Z3907,(R Z749 u143 143),(R Z749 u143 143)⟩,Z1216,Z1763,(R (R (R (R Z2804 u102 102) u114 114) u117 117) u126 126)⟩,⟨⟨Z792,Z3957,Z792,Z792⟩,(R u82 Z1325 82),(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z4044,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,Z1425,Z2329,(R (R Z3118 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R u62 (R Z3199 u61 61) 62) u190 190),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u82 Z1009 82),Z4070,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z1433,(R u63 Z2392 63)⟩,⟨⟨Z548,(R u63 Z3269 63),Z548,Z548⟩,⟨(R (R Z1177 u95 95) u119 119),Z4122,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u63 (R u29 Z1566 29) 63),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R u97 Z3927 97),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1224,(R (R (R Z2009 u99 99) u111 111) u119 119),(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨Z797,Z3972,Z797,Z797⟩,(R Z1366 u155 155),Z2230,(R u63 Z3023 63)⟩⟩,⟨⟨⟨Z335,(R u63 Z3236 63),Z335,Z335⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),(R u97 Z4082 97),(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u93 93) u117 117)⟩,Z1444,Z2435⟩,⟨⟨(R Z614 u80 80),Z3895,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1182,Z4154,Z1182,Z1182⟩,(R Z1629 u160 160),Z2678⟩,⟨⟨Z783,Z3934,Z783,Z783⟩,Z1231,Z2021,(R u63 Z2824 63)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u97 Z4021 97),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R (R Z1389 u95 95) u123 123),Z2256,(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u63 Z3244 63),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u82 Z1108 82),(R u97 Z4100 97),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u29 Z1503 29),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R u109 Z648 109),Z3903,(R u109 Z648 109),(R u109 Z648 109)⟩,Z1210,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z787,(R u97 Z3948 97),Z787,Z787⟩,(R u82 Z1319 82),Z2047,(R Z2884 u184 184)⟩,⟨⟨Z952,(R u97 Z4037 97),Z952,Z952⟩,Z1401,(R (R Z2273 u100 100) u106 106),(R Z3092 u188 188)⟩⟩,⟨⟨⟨Z512,(R u63 (R u62 Z3265 62) 63),Z512,Z512⟩,⟨Z1129,Z4112,Z1129,Z1129⟩,Z1540,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3909,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1217,Z1958,(R u63 (R u53 Z2808 53) 63)⟩,⟨⟨Z793,Z3964,Z793,Z793⟩,(R u82 Z1329 82),(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z4046,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,Z1426,(R u62 Z2345 62),(R (R Z3119 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z287,(R u63 Z3233 63),Z287,Z287⟩,⟨(R u82 Z1011 82),Z4073,(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z1437,(R u63 Z2399 63)⟩,⟨⟨Z557,(R u63 Z3270 63),Z557,Z557⟩,⟨(R (R Z1179 u95 95) u119 119),Z4135,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u63 (R u29 Z1568 29) 63),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨Z780,Z3928,Z780,Z780⟩,Z1225,(R (R (R (R Z2010 u99 99) u101 101) u111 111) u119 119),(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨(R u82 Z906 82),Z3975,(R u82 Z906 82),(R u82 Z906 82)⟩,(R Z1367 u155 155),Z2233,(R u63 Z3024 63)⟩⟩,⟨⟨⟨Z336,(R u63 Z3241 63),Z336,Z336⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R u97 Z4086 97),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u81 81) u93 93) u117 117)⟩,(R (R (R u29 Z1470 29) u61 61) u157 157),(R Z2458 u176 176)⟩,⟨⟨(R Z616 u80 80),Z3896,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1191,Z4156,Z1191,Z1191⟩,(R Z1630 u160 160),Z2691⟩,⟨⟨Z784,Z3938,Z784,Z784⟩,Z1235,Z2031,(R u63 Z2826 63)⟩,⟨⟨Z917,Z4028,Z917,Z917⟩,(R (R Z1390 u95 95) u123 123),Z2259,(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨⟨Z389,(R u63 Z3245 63),Z389,Z389⟩,⟨(R u82 Z1109 82),Z4105,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u62 (R u29 Z1504 29) 62),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨⟨Z724,(R u97 Z3905 97),Z724,Z724⟩,Z1211,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2753⟩,⟨⟨Z789,Z3949,Z789,Z789⟩,(R u82 Z1322 82),Z2057,Z2904⟩,⟨⟨Z961,Z4038,Z961,Z961⟩,Z1404,(R u125 (R u109 Z2312 109) 125),(R Z3096 u188 188)⟩⟩,⟨⟨⟨Z531,(R u63 (R u62 Z3266 62) 63),Z531,Z531⟩,⟨(R Z1154 u151 151),Z4115,(R Z1154 u151 151),(R Z1154 u151 151)⟩,(R (R Z1551 u93 93) u126 126),(R Z2615 u179 179)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z3912,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,Z1218,(R Z1983 u167 167),(R u63 Z2811 63)⟩,⟨⟨Z794,Z3966,Z794,Z794⟩,(R u82 Z1332 82),(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u82 Z997 82),Z4048,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1427,(R u109 Z2359 109),(R (R Z3120 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z300,(R u63 Z3234 63),Z300,Z300⟩,⟨Z1023,Z4077,Z1023,Z1023⟩,Z1438,(R u63 Z2401 63)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u63 Z3271 63),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1180 u95 95) u119 119),Z4137,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u63 (R u29 Z1569 29) 63),Z2647⟩,⟨⟨Z781,Z3929,Z781,Z781⟩,Z1226,Z2011,(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨(R u82 Z907 82),Z3977,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1375,Z2242,(R u63 Z3025 63)⟩⟩,⟨⟨⟨Z346,(R u63 Z3242 63),Z346,Z346⟩,⟨(R u82 Z1103 82),(R u97 Z4092 97),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R (R (R u29 Z1471 29) u61 61) u157 157),(R Z2460 u176 176)⟩,⟨⟨Z618,Z3897,Z618,Z618⟩,⟨Z1192,Z4163,Z1192,Z1192⟩,(R (R Z1653 u80 80) u95 95),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z785,Z3940,Z785,Z785⟩,(R u57 (R u29 Z1248 29) 57),Z2045,(R Z2880 u184 184)⟩,⟨⟨Z935,Z4030,Z935,Z935⟩,(R (R Z1392 u95 95) u123 123),Z2268,(R u63 Z3035 63)⟩⟩,⟨⟨⟨(R Z400 u80 80),(R u63 Z3246 63),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u82 Z1113 82),Z4108,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u62 (R u29 Z1510 29) 62),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨⟨(R Z745 u143 143),Z3906,(R Z745 u143 143),(R Z745 u143 143)⟩,Z1213,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u62 (R u53 Z2755 53) 62)⟩,⟨⟨Z790,Z3952,Z790,Z790⟩,(R u82 Z1323 82),(R (R Z2060 u100 100) u102 102),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z4041,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,Z1421,(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),Z3117⟩⟩,⟨⟨⟨Z544,(R u63 (R u62 Z3267 62) 63),Z544,Z544⟩,⟨(R Z1155 u151 151),Z4118,(R Z1155 u151 151),(R Z1155 u151 151)⟩,(R u63 (R u29 Z1557 29) 63),(R Z2620 u179 179)⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z3918,(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,Z1222,(R (R (R (R Z2005 u99 99) u101 101) u111 111) u119 119),(R u63 Z2814 63)⟩,⟨⟨Z795,(R u97 Z3968 97),Z795,Z795⟩,Z1341,Z2223,(R (R (R (R Z3016 u106 106) u114 114) u121 121) u126 126)⟩,⟨⟨(R u82 Z998 82),(R u97 Z4066 97),(R u82 Z998 82),(R u82 Z998 82)⟩,Z1430,(R u63 Z2388 63),(R (R Z3122 u123 123) u128 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400953 ok2400953)
