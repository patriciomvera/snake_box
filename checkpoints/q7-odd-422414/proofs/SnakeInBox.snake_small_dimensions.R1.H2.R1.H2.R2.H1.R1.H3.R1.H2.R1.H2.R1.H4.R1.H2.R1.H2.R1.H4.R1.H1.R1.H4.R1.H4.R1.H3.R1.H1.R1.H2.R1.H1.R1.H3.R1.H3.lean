import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 4353927054535982596134) (lf 16644333688)) (node (lf 12013756563) (lf 1531963) (lf 576522882093252712) (lf 133055269191766)) (node (lf 8043492070650799079562) (lf 1630279) (lf 16443613373) (lf 8043492070650799079562)) (node (lf 11879653513) (lf 63228026216531) (lf 10939990040) (lf 11879653513))) (node (node (lf 13356032135) (lf 12416622771) (lf 132506789404841) (lf 113261912113206)) (node (lf 30238650327047) (lf 12550824091) (lf 133605898215603) (lf 136355146301546)) (node (lf 1302679) (lf 15638012103) (lf 576527830432464990) (lf 1302679)) (node (lf 6862972516324592599178) (lf 1744981) (lf 95667980976156) (lf 6862972516324592599178))) (node (node (lf 95118293049483) (lf 12416639155) (lf 4501501008774590709802) (lf 131953878499386)) (node (lf 7896026205551489900690) (lf 12685058205) (lf 1117027414004367540) (lf 7896026205551489900690)) (node (lf 417827) (lf 1053962173263995018) (lf 3309863) (lf 417827)) (node (lf 61026184060943) (lf 14430126230) (lf 100066161770526) (lf 61026184060943))) (node (node (lf 113811198697611) (lf 66524816023577) (lf 130307900154029) (lf 15704342595)) (node (lf 50031738740763) (lf 35738154893360) (lf 4722911483303528562776) (lf 50031738740763)) (node (lf 88859811084653856798556166) (lf 13893214353) (lf 10939924496) (lf 88859811084653856798556166)) (node (lf 62126769446957) (lf 6376054815) (lf 12482723875) (lf 62126769446957)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 128108608643239) (lf 11677491246)) (node (lf 117108257235091) (lf 67623924883483) (lf 16175177961) (lf 128657491050586)) (node (lf 1286173) (lf 113812943986823) (lf 1933500) (lf 1286173)) (node (lf 8560118009301034123400) (lf 118211795902611) (lf 105563317338136) (lf 8560118009301034123400))) (node (node (lf 110511187435657) (lf 12685090997) (lf 136905372803241) (lf 128655075131446)) (node (lf 100615985504407) (lf 35738222026805) (lf 1099011914909499570) (lf 100615985504407)) (node (lf 1581215) (lf 58829979639883) (lf 3162371) (lf 1581215)) (node (lf 3288703019) (lf 16443416725) (lf 10469531676) (lf 3288703019))) (node (node (lf 43432789811215) (lf 12282388647) (lf 129207851638955) (lf 113262583201856)) (node (lf 10268893333) (lf 1581239) (lf 8121147447) (lf 10268893333)) (node (lf 1466531) (lf 1941709) (lf 3350935) (lf 1466531)) (node (lf 495421800352890894) (lf 1794139) (lf 113260301500446) (lf 495421800352890894))) (node (node (lf 113811198828687) (lf 136902151184567) (lf 1080994218401956012) (lf 117661569302606)) (node (lf 120407060603027) (lf 70373106712624) (lf 136905641238713) (lf 120407060603027)) (node (lf 127005875364007) (lf 1974479) (lf 105562780467216) (lf 127005875364007)) (node (lf 132503030849709) (lf 106993846205060452603936802) (lf 1335363) (lf 132503030849709)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 127558852821158) (lf 126455514972206)) (node (lf 1237015) (lf 549472143847800858) (lf 67627817787443) (lf 16107044965)) (node (lf 1302559) (lf 127008023109831) (lf 1056879) (lf 1302559)) (node (lf 90068884532266470469812234) (lf 133605361377491) (lf 119856968712216) (lf 90068884532266470469812234))) (node (node (lf 2885804043) (lf 1499191) (lf 1117020816129196200) (lf 105565599039546)) (node (lf 118209782161559) (lf 35738221912093) (lf 16712114419) (lf 118209782161559)) (node (lf 1581213) (lf 129207314784459) (lf 3326211) (lf 1581213)) (node (lf 12684992683) (lf 52232641470487) (lf 126454307012636) (lf 12684992683))) (node (node (lf 25840603750407) (lf 1515577) (lf 1062978719843958954) (lf 128655746220096)) (node (lf 17044376608787) (lf 1532079) (lf 7986798679) (lf 17044376608787)) (node (lf 1417379) (lf 495447641359466510) (lf 3342691) (lf 1417379)) (node (lf 792729753094504590) (lf 120410617757850) (lf 126454441230366) (lf 792729753094504590))) (node (node (lf 1187983) (lf 136902151184565) (lf 7584210991) (lf 128656685744206)) (node (lf 102815008776339) (lf 581699) (lf 16712007864) (lf 102815008776339)) (node (lf 8486322024707362447522) (lf 1679505) (lf 119856431841296) (lf 8486322024707362447522)) (node (lf 132503030833297) (lf 133056343859362) (lf 14630469667) (lf 132503030833297)))) (node (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 1908841) (lf 136351119769646)) (node (lf 47830836387863) (lf 12685107355) (lf 4501537042520552914994) (lf 133056342933606)) (node (lf 51679127060494) (lf 963883583378350214) (lf 1007711) (lf 51679127060494)) (node (lf 129204227498123) (lf 981902380739747986) (lf 133051108442136) (lf 129204227498123))) (node (node (lf 13624270987) (lf 531455546046693414) (lf 67627146371115) (lf 119859250413626)) (node (lf 118209782210711) (lf 12685107357) (lf 16443662517) (lf 118209782210711)) (node (lf 1581201) (lf 129206509461643) (lf 3260709) (lf 1581201)) (node (lf 15906349229) (lf 4353854987594686316566) (lf 136349911810076) (lf 15906349229))) (node (node (lf 113809185431691) (lf 66524816023607) (lf 132507057873101) (lf 13825065027)) (node (lf 32437673615379) (lf 1433759) (lf 2039929) (lf 32437673615379)) (node (lf 1482925) (lf 13893197967) (lf 3219847) (lf 1482925)) (node (lf 35737416622097) (lf 6376087639) (lf 136350046027806) (lf 35737416622097))) (node (node (lf 14161191059) (lf 136901614182553) (lf 7449927759) (lf 119861129461846)) (node (lf 120409073901723) (lf 1679561) (lf 8255332411) (lf 120409073901723)) (node (lf 11879653543) (lf 16174882961) (lf 133050571571216) (lf 11879653543)) (node (lf 8855301943827497320592) (lf 958565) (lf 16107044899) (lf 8855301943827497320592))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 4353927054535982366758) (lf 100067235512366)) (node (lf 14161240211) (lf 67624059232307) (lf 4722875450107926216752) (lf 136353804124246)) (node (lf 8043618172539944263826) (lf 56630687948871) (lf 1999084) (lf 8043618172539944263826)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 95667712540696) (lf 15637815465))) (node (node (lf 7305658333200028598407) (lf 12685058227) (lf 136904835915977) (lf 117659958689846)) (node (lf 47832447049751) (lf 12550758555) (lf 134156727894226) (lf 133057014022256)) (node (lf 1302685) (lf 1908937) (lf 8658034801) (lf 1302685)) (node (lf 8633859947400709554314) (lf 5973385299) (lf 100066027552796) (lf 8633859947400709554314))) (node (node (lf 1171471) (lf 12416639143) (lf 130307900334283) (lf 133053390143546)) (node (lf 7896026205551489900678) (lf 12684992669) (lf 8121147507) (lf 7896026205551489900678)) (node (lf 811043) (lf 1053962173398212746) (lf 3162411) (lf 811043)) (node (lf 495422350444281894) (lf 14430027926) (lf 102265185058846) (lf 495422350444281894))) (node (node (lf 96217938911367) (lf 101717107974297) (lf 16175177933) (lf 16107044931)) (node (lf 87421711769739) (lf 576496490458316848) (lf 4722911483303528562744) (lf 87421711769739)) (node (lf 127005338443943) (lf 1695945) (lf 95667175669776) (lf 127005338443943)) (node (lf 35737416572945) (lf 6375989279) (lf 12483584058) (lf 35737416572945)))) (node (node (node (lf 1335435) (lf 133603213615283) (lf 128108608413863) (lf 113261375242286)) (node (lf 810733705035423890) (lf 270248416591036442) (lf 16175177905) (lf 131956025983066)) (node (lf 12684861595) (lf 127008023060679) (lf 16376496316) (lf 12684861595)) (node (lf 1400875) (lf 133605361361107) (lf 10201096216) (lf 1400875))) (node (node (lf 900812294115631238) (lf 16443187381) (lf 132506789159081) (lf 131953610063926)) (node (lf 118208171548823) (lf 35738222026797) (lf 133605831098546) (lf 118208171548823)) (node (lf 10537345169) (lf 120410416455883) (lf 3187075) (lf 10537345169)) (node (lf 4094009387) (lf 134154714497172) (lf 113260167282716) (lf 4094009387))) (node (node (lf 43433863553039) (lf 12282388631) (lf 129758144512202) (lf 117660629778496)) (node (lf 12416393367) (lf 1581231) (lf 7986896999) (lf 12416393367)) (node (lf 1859747) (lf 1679501) (lf 3342675) (lf 1859747)) (node (lf 11879702699) (lf 4501428942383386017818) (lf 117658348077086) (lf 11879702699))) (node (node (lf 6420178585566483398790) (lf 101717107875993) (lf 7584211051) (lf 119860592590926)) (node (lf 102814874558603) (lf 1581245) (lf 16712106216) (lf 102814874558603)) (node (lf 127005338427527) (lf 1695889) (lf 9664225296) (lf 127005338427527)) (node (lf 132503030849705) (lf 106994141370980030466244642) (lf 13825064995) (lf 132503030849705)))) (node (node (node (lf 2617368583) (lf 133603213598867) (lf 1044962122311188646) (lf 128654538260526)) (node (lf 17044108140563) (lf 549471593488007194) (lf 67627683438643) (lf 16241279077)) (node (lf 17044175241230) (lf 118211393151111) (lf 1056863) (lf 17044175241230)) (node (lf 129204361732267) (lf 120410953375891) (lf 126454038577176) (lf 129204361732267))) (node (node (lf 5033517067) (lf 31339772698647) (lf 1117024664621220008) (lf 12482797626)) (node (lf 118208171532435) (lf 12953559227) (lf 136905641320661) (lf 118208171532435)) (node (lf 12953264273) (lf 120410282221707) (lf 3350935) (lf 12953264273)) (node (lf 15906218155) (lf 4353854988144777773126) (lf 128653330300956) (lf 15906218155))) (node (node (lf 43432789794823) (lf 35737953558581) (lf 129207784521898) (lf 131954281152576)) (node (lf 32437673631771) (lf 1532063) (lf 7986798647) (lf 32437673631771)) (node (lf 1482915) (lf 495447641359433742) (lf 3342709) (lf 1482915)) (node (lf 1450033) (lf 14698561690) (lf 128653464518686) (lf 1450033))) (node (node (lf 1204243) (lf 136901614280857) (lf 7449960551) (lf 131955220676686)) (node (lf 120407194820755) (lf 614467) (lf 136905574121656) (lf 120407194820755)) (node (lf 8486285992611741450374) (lf 16174915729) (lf 126453501706256) (lf 8486285992611741450374)) (node (lf 132504104607913) (lf 133056612294818) (lf 14631067738) (lf 132504104607913)))) (node (node (node (lf 13355835527) (lf 8929061900174174208146) (lf 66528037642343) (lf 102266795671606)) (node (lf 47832447000599) (lf 103916399648939) (lf 4501537041969656250418) (lf 136354877866086)) (node (lf 423355409148067854) (lf 1035941177416278150) (lf 974959) (lf 423355409148067854)) (node (lf 129205167055019) (lf 1089988771796639890) (lf 136349643374616) (lf 129205167055019))) (node (node (lf 11476885643) (lf 531455546046693398) (lf 4501501009324950700106) (lf 12483076154)) (node (lf 118209782145159) (lf 12953559221) (lf 16712114389) (lf 118209782145159)) (node (lf 864778000343957648) (lf 129207314768011) (lf 3309861) (lf 864778000343957648)) (node (lf 1433647) (lf 118211661586583) (lf 10603487262) (lf 1433647))) (node (node (lf 96216999387271) (lf 66524279136281) (lf 132507057873069) (lf 14362001475)) (node (lf 50029859659795) (lf 864793395251757214) (lf 66528440295481) (lf 50029859659795)) (node (lf 98967590600866) (lf 113813011087502) (lf 83572547584016) (lf 98967590600866)) (node (lf 62126769446959) (lf 6376087631) (lf 11678277678) (lf 62126769446959))) (node (node (lf 10403111059) (lf 7084382990303170461848) (lf 7449927727) (lf 126458199326806)) (node (lf 120409073868947) (lf 1745097) (lf 8255266907) (lf 120409073868947)) (node (lf 12416524455) (lf 1974417) (lf 136349106503696) (lf 12416524455)) (node (lf 8855301943827497287824) (lf 1892455) (lf 16107462768) (lf 8855301943827497287824))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 4353927053985891008550) (lf 102266258800686)) (node (lf 14161436819) (lf 67624059232299) (lf 576522882093252656) (lf 14630559834)) (node (lf 8043618172539944263818) (lf 118211393167559) (lf 16376496316) (lf 8043618172539944263818)) (node (lf 15637881001) (lf 120410953392339) (lf 100065759117336) (lf 15637881001))) (node (node (lf 92919001325703) (lf 12148170901) (lf 136904835915945) (lf 119858981978166)) (node (lf 100615582834835) (lf 846779546229620890) (lf 134156727894194) (lf 136355548954736)) (node (lf 1302681) (lf 15638012041) (lf 8658034753) (lf 1302681)) (node (lf 8633913990596238000266) (lf 16443416787) (lf 102265050841116) (lf 8633913990596238000266))) (node (node (lf 17043571204103) (lf 12416639127) (lf 130307900334251) (lf 136351925076026)) (node (lf 7896026205551422750854) (lf 7084401006900703232156) (lf 8121147495) (lf 7896026205551422750854)) (node (lf 1368227) (lf 1679563) (lf 3309867) (lf 1368227)) (node (lf 495422350444281870) (lf 118211594469526) (lf 105563719991326) (lf 495422350444281870))) (node (node (lf 113810124955783) (lf 136901614297269) (lf 16175177901) (lf 16241279043)) (node (lf 120407194837147) (lf 70373106745400) (lf 4722911483303528431672) (lf 120407194837147)) (node (lf 127005875314855) (lf 16174932169) (lf 100065222246416) (lf 127005875314855)) (node (lf 62126769446953) (lf 1859683) (lf 12885426211) (lf 62126769446953)))) (node (node (node (lf 1335443) (lf 133602810945683) (lf 127008828350631) (lf 117659421818926)) (node (lf 954862087250813074) (lf 549472143847866410) (lf 132506990739632) (lf 133055537627226)) (node (lf 103914386186389) (lf 118210990497927) (lf 1056891) (lf 103914386186389)) (node (lf 58827831894059) (lf 120410819158163) (lf 113259898847256) (lf 58827831894059))) (node (node (lf 900812294652559497) (lf 16443220149) (lf 136904835670185) (lf 133053121708086)) (node (lf 100615582834823) (lf 35738222026781) (lf 2007157) (lf 100615582834823)) (node (lf 1286297) (lf 129206509478091) (lf 3285391) (lf 1286297)) (node (lf 4094042157) (lf 1761367) (lf 117658213859356) (lf 4094042157))) (node (node (lf 25840603750411) (lf 12282290327) (lf 129758144512170) (lf 119859653066816)) (node (lf 828746454143238280) (lf 1581215) (lf 7986896983) (lf 828746454143238280)) (node (lf 10773348927599370633250) (lf 1695823) (lf 3318163) (lf 10773348927599370633250)) (node (lf 11745452199) (lf 120410684874907) (lf 119857371365406) (lf 11745452199))) (node (node (lf 7600770206283894702214) (lf 136901614297257) (lf 7584211047) (lf 13825253454)) (node (lf 120407060603019) (lf 1581241) (lf 136905574121656) (lf 120407060603019)) (node (lf 127005875298439) (lf 16174932113) (lf 113259361976336) (lf 127005875298439)) (node (lf 132503030849681) (lf 133606435250403) (lf 13825761358) (lf 132503030849681)))) (node (node (node (lf 13355786375) (lf 6863008549520194945170) (lf 127558852591782) (lf 131953073193006)) (node (lf 17044108140551) (lf 12685107379) (lf 4501537042520553046098) (lf 128658296356966)) (node (lf 51679127093270) (lf 127007486173319) (lf 1007735) (lf 51679127093270)) (node (lf 102815948431499) (lf 133605092909203) (lf 128653061865496) (lf 102815948431499))) (node (node (lf 10403045515) (lf 65424767508519) (lf 1925227) (lf 113262180548666)) (node (lf 118209782145171) (lf 12685107381) (lf 136905641320629) (lf 118209782145171)) (node (lf 1253521) (lf 129207314800843) (lf 3178789) (lf 1253521)) (node (lf 12685025453) (lf 4353854988144777773078) (lf 131951865233436) (lf 12685025453))) (node (node (lf 43433863667727) (lf 35737953558569) (lf 1941613) (lf 133053792796736)) (node (lf 50029859676187) (lf 1499311) (lf 7986667575) (lf 50029859676187)) (node (lf 1417385) (lf 4058707078016750108686) (lf 3342711) (lf 1417385)) (node (lf 35737416622125) (lf 14698496154) (lf 131951999451166) (lf 35737416622125))) (node (node (lf 10403094675) (lf 136902151184553) (lf 7449960527) (lf 133054732320846)) (node (lf 102815008776331) (lf 680003) (lf 8255332459) (lf 102815008776331)) (node (lf 8486322024707295297670) (lf 1974473) (lf 128652524994576) (lf 8486322024707295297670)) (node (lf 132503030800529) (lf 827491) (lf 15436374118) (lf 132503030800529)))) (node (node (node (lf 11208417415) (lf 1482805) (lf 136905372803303) (lf 105565330604086)) (node (lf 30238650327059) (lf 103916399648923) (lf 134706483716307) (lf 131957099724906)) (node (lf 10671579287) (lf 1035945575462789254) (lf 974943) (lf 10671579287)) (node (lf 129204361715851) (lf 1089990970819895442) (lf 86871887822876) (lf 129204361715851))) (node (node (lf 13624369291) (lf 531455546046595094) (lf 4501501009324950700074) (lf 126456320278586)) (node (lf 6715326495144419672198) (lf 12953559213) (lf 16712114357) (lf 6715326495144419672198)) (node (lf 319523) (lf 981897982156300426) (lf 3326245) (lf 319523)) (node (lf 26941189316623) (lf 14430126278) (lf 10940039198) (lf 26941189316623))) (node (node (lf 113809185431687) (lf 66524816023605) (lf 15906726093) (lf 14630469699)) (node (lf 32437673615371) (lf 1581121) (lf 70926621122649) (lf 32437673615371)) (node (lf 1368103) (lf 1695949) (lf 85771570872336) (lf 1368103)) (node (lf 62125695688721) (lf 6376087583) (lf 12214255651) (lf 62125695688721))) (node (node (lf 12013723795) (lf 9150449853405433594024) (lf 7449731119) (lf 128657222615126)) (node (lf 120409073868939) (lf 1745101) (lf 8255266875) (lf 120409073868939)) (node (lf 15637749927) (lf 1080977173958426768) (lf 85772107743256) (lf 15637749927)) (node (lf 8855301943827363070096) (lf 65427989127207) (lf 16241279011) (lf 8855301943827363070096))))) (node (node (node (node (lf 1335431) (lf 92487031319405306755432466) (lf 128108608643271) (lf 105564793733166)) (node (lf 7748434236364146507923) (lf 67624059232283) (lf 576522882093219888) (lf 126458467762266)) (node (lf 8043618172539877081226) (lf 127007486189767) (lf 1999036) (lf 8043618172539877081226)) (node (lf 15637749897) (lf 133605092925651) (lf 102264782405656) (lf 15637749897))) (node (node (lf 92919001391241) (lf 16443154611) (lf 136905372803273) (lf 126456051843126)) (node (lf 118207768879251) (lf 1548349) (lf 134156727763122) (lf 136355683172466)) (node (lf 1302673) (lf 1663051) (lf 8657969217) (lf 1302673)) (node (lf 1417261) (lf 14295916693) (lf 105563585773596) (lf 1417261))) (node (node (lf 25840603766799) (lf 101717107859607) (lf 130307900137643) (lf 12885450816)) (node (lf 48932092846103) (lf 1581243) (lf 8121147479) (lf 48932092846103)) (node (lf 1400995) (lf 15906480331) (lf 3277107) (lf 1400995)) (node (lf 495422350444249102) (lf 66526426882073) (lf 10603749406) (lf 495422350444249102))) (node (node (lf 113811198697607) (lf 106115288719513) (lf 15906480301) (lf 16643981379)) (node (lf 102814874558611) (lf 70373106745392) (lf 4722911483302723125304) (lf 102814874558611)) (node (lf 127004935774343) (lf 13893181585) (lf 102264245534736) (lf 127004935774343)) (node (lf 62126769446929) (lf 63229100089443) (lf 12886237248) (lf 62126769446929)))) (node (node (node (lf 89070240874630) (lf 133603213631667) (lf 127558852821190) (lf 119858445107246)) (node (lf 954862087519248530) (lf 549472143847866394) (lf 1990771) (lf 136354072559706)) (node (lf 846763051944411276) (lf 127007083520135) (lf 1056887) (lf 846763051944411276)) (node (lf 90068884478223274941366282) (lf 133604958691475) (lf 117657945423896) (lf 90068884478223274941366282))) (node (node (lf 1138699) (lf 16443154581) (lf 1080992019110232232) (lf 136351656640566)) (node (lf 118207768879239) (lf 35738221977629) (lf 13724918087123332661300) (lf 118207768879239)) (node (lf 1286289) (lf 113813212455051) (lf 3293443) (lf 1286289)) (node (lf 11879686315) (lf 48934106488855) (lf 119857237147676) (lf 11879686315))) (node (node (lf 43432789794827) (lf 828762948696850582) (lf 129758144315562) (lf 126456722931776)) (node (lf 1269787) (lf 1532087) (lf 7986896951) (lf 1269787)) (node (lf 1384611) (lf 495447641359466566) (lf 3309923) (lf 1384611)) (node (lf 11745452175) (lf 14698561738) (lf 10604027934) (lf 11745452175))) (node (node (lf 1187857) (lf 136901614297241) (lf 7584211023) (lf 126457662455886)) (node (lf 120409073885339) (lf 12953559225) (lf 16712106168) (lf 120409073885339)) (node (lf 6715398561535624495238) (lf 1974477) (lf 117657408552976) (lf 6715398561535624495238)) (node (lf 132504104607917) (lf 128658297348258) (lf 14362632278) (lf 132504104607917)))) (node (node (node (lf 10134610055) (lf 8929061901273753084066) (lf 127008761233574) (lf 133052584837166)) (node (lf 30238650343447) (lf 12685107371) (lf 4501537042520553046066) (lf 131956831289446)) (node (lf 51679127093262) (lf 127008023044231) (lf 1007727) (lf 51679127093262)) (node (lf 129205167038635) (lf 133605361344659) (lf 131951596797976) (lf 129205167038635))) (node (node (lf 11476787339) (lf 65424767508503) (lf 67627280851019) (lf 117660227125306)) (node (lf 118208171532423) (lf 12685107373) (lf 16443662549) (lf 118208171532423)) (node (lf 1581209) (lf 120410416439435) (lf 3195173) (lf 1581209)) (node (lf 15906250925) (lf 4353854988144777674774) (lf 133051376877596) (lf 15906250925))) (node (node (lf 96216999387275) (lf 35737953558553) (lf 16175177963) (lf 136352327729216)) (node (lf 50031738724379) (lf 1499295) (lf 113038991888536552793096246) (lf 50031738724379)) (node (lf 1482921) (lf 13893198023) (lf 3187075) (lf 1482921)) (node (lf 35737416622121) (lf 120410617757850) (lf 133051511095326) (lf 35737416622121))) (node (node (lf 12013707411) (lf 136902151184537) (lf 7449960495) (lf 136353267253326)) (node (lf 120407194820747) (lf 811075) (lf 8255332443) (lf 120407194820747)) (node (lf 3825541159) (lf 1646737) (lf 131951059927056) (lf 3825541159)) (node (lf 7084346957107568115856) (lf 860261) (lf 15704809578) (lf 7084346957107568115856)))) (node (node (node (lf 13355901063) (lf 7852171315) (lf 132506789404873) (lf 12214362166)) (node (lf 47830836371475) (lf 12550824107) (lf 134706483585203) (lf 133056611369066)) (node (lf 1302683) (lf 1646791) (lf 909407) (lf 1302683)) (node (lf 129205167022219) (lf 1089990970954113170) (lf 10940022812) (lf 129205167022219))) (node (node (lf 13624500363) (lf 531454995955236886) (lf 4501501009324950503466) (lf 128655343566906)) (node (lf 7895918115861830975622) (lf 12953559197) (lf 16443416757) (lf 7895918115861830975622)) (node (lf 352291) (lf 1053955576194228362) (lf 3211559) (lf 352291)) (node (lf 61026184060967) (lf 118211594469526) (lf 95668115193886) (lf 61026184060967))) (node (node (lf 113810124955787) (lf 66524816023593) (lf 15906726061) (lf 15435874371)) (node (lf 50029859659787) (lf 35738222010417) (lf 66527500640313) (lf 50029859659787)) (node (lf 56628540203047) (lf 16174932173) (lf 86871082516496) (lf 56628540203047)) (node (lf 35737416605713) (lf 6376054863) (lf 12215148598) (lf 35737416605713))) (node (node (lf 14161207443) (lf 9150449853405299277976) (lf 1974385) (lf 131955757547606)) (node (lf 6862900449933387776138) (lf 14228750536) (lf 8255135803) (lf 6862900449933387776138)) (node (lf 12416589993) (lf 1728595) (lf 86871619387416) (lf 12416589993)) (node (lf 1466419) (lf 4353927054535982596166) (lf 16241680498) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181a354c3910779 0x15a2355c1dd03ce 0x1aae355856303b6 0x1ab6236846f0cdd) (w 0xffa357c31f06b5 0x1aac24343ff898a 0x1a5c23886108d63 0x11b423d86148d67)) (q (w 0x11c0e246b38d66 0x1ade0ec82e88d6b 0xba235cc0e10229 0xfb420746bb83ce) (w 0x1afe13082e88d7b 0x1482360c1e7090d 0x96411c46c389fe 0x1b1e19a83ce8d8b))) (q (q (w 0x3a364c17d0865 0xc1418982ff065e 0xd841b382fe865f 0x1b2e0af81c286cf) (w 0x16d2366c1db05d1 0x2bc1e146cf855a 0x13ec27e86388da3 0x1314263867a8da7)) (q (w 0x11ac23986968dab 0x1a6c26886828daf 0x38408b46d58daa 0x1864263860c8db3) (w 0x131c26a862e8db7 0x1a0c26486228dbb 0x132431346dd8dba 0x134c34d46df898a)))) (q (q (q (w 0x1ac236fc6df0c5e 0x6340e246b18836 0x1b8e2df85c30dc3 0x1b960a48213001d) (w 0xf0a373c1db0385 0x106c20146e9863e 0x139e20d84e68dd7 0x852376c0970231)) (q (w 0x6cc28246ef8442 0x5a420846f18362 0x1bd625884a68de7 0x18c237bc4570895) (w 0x16fa37cc2bf0572 0x3a37dc2cd0596 0xf642e646fd8bde 0x3a4076800e8dff))) (q (q (w 0x1c0e2f186390e03 0x3ac2f9c5f3001d 0x1c0e38180ef01ce 0x3a382c5e7001d) (w 0xcac1ea45e38bc6 0x41400481028e0f 0x4161ae82fe8207 0xf8433447098c92)) (q (w 0xf84325470b8b92 0xf7c2e5470d8b8a 0x3a385c70b07c6 0x1882387c0f301ee) (w 0x172a388c6770992 0x3a389c5c109aa 0x96434145df8bbe 0x151a38ac64b0c46))))) (q (q (q (q (w 0x81e29c82070a5a 0x1912296c5ef02b5 0x176229cc637098e 0x17622a3c5cb098e) (w 0x17222f7c5c10992 0x14f238bc5d508de 0xf52299c14d0a66 0x1fc1e9453d866e)) (q (w 0x1c6e25884ee8e33 0x1c1238ec3930781 0x195238fc64900be 0x195a390c6570986) (w 0x1952391c61d0992 0x100a392c64b099a 0x12c425244df89be 0x1ca61f6844c8e4f))) (q (q (w 0x1cae2e285250bb1 0x109c396c36f05fd 0x13bc278872f8976 0x1cce29286828e63) (w 0x195a39ac4b109d5 0x19ea39bc5230a4e 0x185239cc67f083a 0x16fa39dc611083a)) (q (w 0xf84306473d8232 0x13fc344473f8b7e 0x16fa369c6d30c7e 0x172a3a0c60b07c6) (w 0xf7433c46ff8dfe 0xf3a37fc6ff07c2 0x11ac2e94743866e 0x11e42e447458baa)))) (q (q (q (w 0x11d42e947478ba2 0xab432147498b92 0x11f4324474b8b6e 0x17641ee868e8e9b) (w 0x17641f186768e9f 0x17641f086828ea3 0x1d562ed800e8ea7 0x174a2f6c5ed001d)) (q (w 0x23a3abc5d707ce 0xe241e04759844a 0x5ce0a281728eb7 0x10c624683230861) (w 0x1d76239846d0d39 0x1d7e26884cb0d01 0x1d8634e84770c29 0x1d84238846b0c25))) (q (q (w 0xf422783f28ec3 0x6c40dc844e8ec7 0x1d9e28986b68ecb 0xa3a3b4c3c709c9) (w 0x106c240476b840a 0x5540ac827c8edb 0x7de0bf81f684fb 0x3a3b7c38505fd)) (q (w 0x14a23b8c0b70166 0x53400085350aae 0x12641d8823a8ee7 0x96432843b18a32) (w 0x14a400047758d42 0xc7c18e45298a56 0x14ae12d823c863b 0xb9218ec31d06b5)))))) (q (q (q (q (q (w 0xa9c17247778e2a 0x1dee0e982e88ef3 0x1df612b82590b35 0x18620b8c14502e1) (w 0x181a3bfc645031a 0xf4a3c0c60304b2 0x57c11e478381f2 0x1e1e12d84e48f0b)) (q (w 0x7221b2c36505fd 0x52c1f8478982be 0xec01e845287e3 0x1e3619a835a8f17) (w 0x121a3c7c25905d1 0x115c226479183ba 0x1e5625685028f27 0x144c3cbc2ad05c9))) (q (q (w 0x1e6e0ed84848f33 0x140a3cec2050471 0x9642e2479f88ae 0x1e8e102849a8f43) (w 0xf5a3d2c4550909 0x71a3d3c0fb0726 0x25c11d47a982be 0xefa3d6c25b0f57)) (q (w 0x81411d47af814e 0x125422a87948f63 0x1ece25685068f2b 0x140a3dac0fb07a5) (w 0x140a3dbc509045a 0xe941cd47b988aa 0x1ef622a85088f77 0x1d9a3dfc2a705cd)))) (q (q (q (w 0x1a43aa47c184b2 0xcd41eb47c380ca 0x1f1e28986ba8f8b 0x15da3e4c4bb0a0d) (w 0x76c3e5c61503b2 0x1aac3e547cd8376 0x1f3e25684e28f97 0xf5404180f70e09)) (q (w 0x1c3401087d1879e 0x19341ef8649066a 0x1f423e9c64b07b2 0xcd43e9835b00ca) (w 0x19341ef86490e1a 0x13aa3e9c64b07b2 0x1ac424386570832 0x1f5e0c681c28fab))) (q (q (w 0x1f5a3ecc6ab0909 0x96c32b47d78d56 0x10fc15387bc8fb7 0x1f5c32947dd8522) (w 0x18c4303836b06d2 0x57428f82d305b2 0x19243e986510e1a 0x8fa3e9c64b07be)) (q (w 0x1c7400747d78122 0x17141ee864d066e 0xf7419b864c8fbf 0x2e405a85c50e0a) (w 0x1f8416b87de8fc3 0x17123efc7d30bce 0x19243f0c3e305ae 0xc141e147df8fbe))))) (q (q (q (q (w 0x1f961ab83c28fc7 0x1f9e00e80210785 0xf5a3efc7d30fbe 0xc441ad47e98722) (w 0x19241b187088fd7 0xf023f6c3850e13 0x1fb41e747ef816a 0xb5c2e283dd0c9a)) (q (w 0x1f7e3e987df0fc2 0x5d23f0c41b09c5 0x1fc618887ed85b2 0x1f4c3ef85e7077a) (w 0xf3c32683dd0b8a 0x7401083be8fe7 0x1fce3e987f30feb 0x17143fa870f07ad))) (q (q (w 0x19241f183db0c9a 0x1fce3e985e70fe6 0x1c7e32480650e3d 0x1c7c3f387f106b5) (w 0xf6c1ee86490b8a 0x179c1c283890c9a 0x1c243f987df0fa6 0x1fce29586568fe3)) (q (w 0x19341f187d10b89 0x1f4c3f387f107b6 0x1fc603d83c08fa3 0xbfa3fac3570fa1) (w 0xe4c1c287050666 0xb640ba830b0782 0xf4a3fbc5e70042 0x193438787f70776)))) (q (q (q (w 0x19241f183db0b8a 0x1f7c3e985e70fea 0xef2387c0210fa2 0x1fd638787d30726) (w 0xf6c3848389077d 0x1f4c3b887f50c9a 0x1fde2f3800f0e1e 0x17141ee87f50c99)) (q (w 0x1fd62f3800f0fee 0x1fca3fbc3e30e11 0x14743f6840f0846 0x1624048861d02ba) (w 0xe441f983c30156 0xbec3fb85c5077a 0x179c3e9870f0fbe 0x1f441ed864d0676))) (q (q (w 0xd8c32447f38fea 0x5640fe47f38fe6 0x5f416c816e83fb 0xef41c383f3081e) (w 0x19341ee85c50fda 0xd3419c83370e12 0x1c3c3ef87d30bce 0xef23efc7d10fea)) (q (w 0x193419982ff070a 0x1fcc38787d307b6 0x19223e8c7d10fea 0x1f4a3e8c7d10fbe) (w 0x1f4400e870f0786 0x11a416285088e1f 0xda4016815502ae 0xb6387802306c6))))))) (q (q (q (q (q (q (w 0x194428f85190fb9 0x1c3e31880cf064e 0xcc432483db0c99 0xf0432547d1865a) (w 0x192419e83df079a 0x1f9432547d3807a 0xcd43eec64d07b2 0x1c323e8c7d10fa6)) (q (w 0xf419f82d90fca 0xb6408147d38fa2 0x6d416247df8656 0xf8c16c85c48fcb) (w 0x181c3e987df0c92 0x1f44328870f031a 0xc4c1e2470f8c62 0x394380870d0fa7))) (q (q (w 0xd02380c5e7079a 0xf8c32447df868a 0x1f7c07287010b8a 0x1712380c7d1007a) (w 0x19241a183e301f2 0x1f4c3824343807a 0xf3407c80fb0e1a 0xb4c2e247ed807a)) (q (w 0xd0c3f6864d07ba 0xd0e3e887010e1e 0xd14380c31f05fd 0x1f461c2870f8786) (w 0xf7c326864b0782 0xcbc1e147ed87b6 0xf042f383850726 0x3a197c7ed0c92)))) (q (q (q (w 0xd5c384802d071a 0xcd41e983370bce 0xb4c0918127024a 0x1c343f686490656) (w 0x19243ee8343065e 0x1922016c3590fda 0x1c7a016c02d0fda 0x19241ad8709071a)) (q (w 0x192c38683df079e 0x1c22197c02d0786 0x192c1ad871f0712 0xf6c324802d07b2) (w 0xcbc32683dd0b8a 0x19341ec864b078a 0x5540fc432f865e 0x144c3ea41f983f6))) (q (q (w 0xe9416c86ab0a3e 0x1c2418883c10c9e 0xda4329836b065e 0x47c1ea41fb8c92) (w 0xf641a1c64d065f 0x7ee01681fb0c96 0xd0a3eac04b0389 0xb601681fb07b6)) (q (w 0x193438483850781 0x171438683dd07c6 0x81424c402d805a 0x1c1400f83bc83f7) (w 0xd5c1de434380f6 0xb41a183d28fbb 0xf4c01e83ce8fdb 0x1fdc2e247ed8fda))))) (q (q (q (q (w 0x10ea3fac0f70fe7 0x4842e247958f2a 0xcdc32483e30fef 0xe1401687f507aa) (w 0x1dc43f947f58fda 0x179c3f683850fea 0x106420145e7805a 0x1fb620d84828ee3)) (q (w 0x10ba3f9c22104f5 0x1fd627584ef030a 0x193401683dd0fed 0x48438645e78bce) (w 0x412016c02d0bce 0x147c370410586c6 0x16062c0800e8bcf 0x80610082030ee5))) (q (q (w 0x80e33b83db0d1d 0xbfa0a7c14f001d 0xf6c310470d86ea 0xf6c2c847f78c4a) (w 0xf7c30647f98b1a 0xf6430747fb8c16 0xf642c847fd8c1a 0xf6434547ff8b1e)) (q (w 0xe441e048018cfe 0x201619883d49007 0xb9a403c38b07a5 0x14341724809855a) (w 0x203621684ea9017 0x203e275818509dd 0x180c408c0470ac9 0x81e103814c9027)))) (q (q (q (w 0x13fc35183910d15 0x110c234481589f2 0x140c25183470372 0xa7407f48178a0e) (w 0x26408a48198102 0x10341f8481b87c2 0xc8c18f8414903b 0x20861f684a2903f)) (q (w 0x208e28381b90a05 0xf4c1e7803d067d 0x8a40dc815a904b 0x209e277880f0a06) (w 0x20a6113849f0981 0xdf2415c52505c9 0x20b617e82fb025e 0x1c32417c1f30919))) (q (q (w 0x12408b470d86de 0x20ce06981149063 0x20d617f83850679 0x148241bc3110789) (w 0x1aac174483988fa 0x20f626285209077 0xcb441fc45d0895 0x210e02481189083)) (q (w 0x884422c45b02b5 0x211e277880f0fea 0x148c424c4570c29 0x213605181149097) (w 0x21261ff841b1091 0x213e30884790a41 0xfb4428c4b70945 0xffe20d83fe90a7)))))) (q (q (q (q (q (w 0x82c40788450fe9 0x122427548458bb6 0x12cc1b487f490ab 0x1854359876c90af) (w 0x215c30c83690edb 0x148242bc61108aa 0x1b0c302485987b6 0x12cc268884510b7)) (q (w 0x129c308847907b6 0x67c37248458966 0x128c1f2884890bb 0x182c1818479096e) (w 0x183442286190c22 0x215c305831b077a 0x16fa422c3cf0c1e 0x1acc290484985a6))) (q (q (w 0x217e221885090af 0xc0c1a74845908a 0xef400f83c090c3 0x141c14a885a90c7) (w 0x134425386b310b7 0x115c25b88630c1a 0x218c3fe8611108a 0x217c1e7860f108a)) (q (w 0x1e1e1e38786908b 0x211a422c8531089 0x12cc25184a707da 0x176c422884b0c32) (w 0x218c18d83bc908b 0x214e1a482fe908f 0xe943fa4845908a 0x21961c3885290bf)))) (q (q (q (w 0xd2442fc85f05fd 0xe9442a4867908a 0x2114433845905fe 0x21a61e383b290cf) (w 0x186442584550ed9 0x1db622b861110ce 0x13c2433c24109dd 0x21ae212841102f6)) (q (w 0x1292436c1a108a5 0x59420842418482 0x824252486f884a 0x209c2834871896a) (w 0x21ce2ed88278962 0x103c20880210631 0x21de18a841690eb 0x1b2620786c9082d))) (q (q (w 0x211243cc45d05fd 0x1aac173487b90ca 0x182c303836b10fb 0x141c23782a705d6) (w 0x21e41d284a510b6 0x1b6c1e487fd108a 0x1db430a83ed10f6 0xe2c43c485b90e6)) (q (w 0x216e422885b0c1e 0x21b243dc41d09d5 0x5bc20b486d867a 0x82c43680030632) (w 0x21d4210815b0412 0xe94252836907da 0x116417f838b070e 0x21142ed885b08b6))))) (q (q (q (q (w 0x18623b6c76d07da 0x176c3b6884b104e 0x96c09b85828bb7 0x140a3b6c6030f02) (w 0x38414947818962 0x211604b8114904f 0x1e0242dc331079d 0xd74423486d8bb6)) (q (w 0x148c270487f85fe 0x220630c841b098a 0x160c1b881370d61 0x18642918881078e) (w 0x21fc28184ad0c1a 0x1acc17f86110bb6 0x1cb6396861510da 0xd4a436c04906a1))) (q (q (w 0x28c11d487f8092 0xf5e07e83d69103 0x13ba424c8490c09 0x12dc396488385da) (w 0x35406b88488e5b 0x22162ed85029093 0xfc19e472d8e5a 0x140a443c44d0896)) (q (w 0xd1417f4889896e 0xfb422588511117 0xef2396c5db0e5a 0x984415488d8622) (w 0x21662628858911f 0x1862448c25705d1 0x158a449c7810a46 0x9a427748958092)))) (q (q (q (w 0x22661b586b0912f 0xfba3acc0770eb1 0x52410d43ef8296 0x5be0a2816e8437) (w 0xfca0bac14502e9 0x52410c43f38296 0x6860a381a08433 0x68a0d2c1470349)) (q (w 0x52410b41a3828e 0x8560a48214842f 0x1f2a377c1490ddd 0x17c3e147cb85ba) (w 0x63e09f818e8f87 0x12ba09fc13f0321 0xbd41c1419187f2 0x58609e81608707))) (q (q (w 0xfaa1f4c14307d1 0x29c3ad43eb8286 0x1ae61ee86b8895f 0x1ac21d8c4cf0761) (w 0x52c3b146b188da 0x226e1f188308ec7 0x1cf244ec4d50a41 0x14bc000473d8e82)) (q (w 0x629880008a5f 0x532298c5350299 0x14ec0a645358a6e 0x135e2aa84d6829b) (w 0x14d229bc5570a85 0x153429745358ab2 0x62a480008a5f 0x3a0a2c145001d)))))))) (q (q (q (q (q (q (q (w 0x52c007415382a6 0x51e0a3800e8297 0x3a0a4c149001d 0x17a4007415182a2) (w 0x150e2de800e8a77 0x3a2a4c5f5001d 0x17ec007454d8bfe 0x155e2cf800e8aab)) (q (w 0x3a2acc601001d 0x1584007459f8bee 0x1e003815a801f 0x56a005c00b02b5) (w 0xbdc1f4400d801a 0xfa617b83ea82b7 0xfa20adc3f502b5 0xe9441443e987ea))) (q (q (w 0x158626486c487d7 0x1ac22dec3e11099 0x11c437345e98a46 0x17de01d87628beb) (w 0x140a2fdc4c90f59 0x176c39682ff074a 0x12741a2844a8bff 0x1cb42ff85db110a)) (q (w 0x180624e85028bff 0x2182358c16d0429 0x1482362c4730652 0x17fc30984fb08e6) (w 0xbfc1c3860d09a2 0x1b14305472d8c22 0xfbc251476386d2 0x20a617f84b70bfe)))) (q (q (q (w 0x149430382eb0a0d 0x18643b1885e909b 0x183c308872d109a 0x18341d285ff0c26) (w 0xbfc41483870ffa 0x1d8e1c588508e5b 0x17fc1f782ff0e5a 0x2c00381488e5b)) (q (w 0x217e13087989053 0x140a430c4fb0a41 0xbf4042839910ca 0x17fc1f784a3094a) (w 0x216430548658e5a 0x1844239861906ba 0x17fc30984fb0e5a 0x216643284b10c1e))) (q (q (w 0xf2a442c76d09c9 0xdbc30a489f8652 0x216425886190a46 0x160a42cc72d10ca) (w 0xccc1ea4865911e 0x47c44d85be911f 0xf5430588a1819e 0xdc41a2835d0ac6)) (q (w 0x1852396c72d10b2 0x21661a4836f1126 0x4dc2df881b0b05 0xe9425548938252) (w 0x11d443048a3894a 0x1b6c433860290c3 0x1482452c3ad09aa 0x229429048a78ec2))))) (q (q (q (q (w 0x92c09080bc914b 0x1dc1e088630192 0x2296452860c8193 0x13ec23a83ab0192) (w 0x1b6c29048a9894e 0x11d426385209157 0xd3a456c5ff0c26 0x18341de88af8602)) (q (w 0x22a42598619115a 0x209430784fb0652 0xbfc309834d08ea 0x1d8445248a98bfe) (w 0x129c1d583690192 0xbfc2ff861309f6 0x205a064c8a90c16 0x32430783cf06d2))) (q (q (w 0xbfc25b88a90c16 0x205e04c88328193 0xb3c2c185bf0c0a 0xdf413785a1024e) (w 0x180c43d84ef105a 0x182c43084d50db6 0x183c1c3860d074a 0xbfc06486130716)) (q (w 0x11a2430c5ff0e5a 0x140c28388a58372 0x2184456c3691153 0x17fc17f80c9074a) (w 0xe1c412860e8193 0x218630587fb07b6 0x1cfc458c11f07a5 0x1ff2459c88d0ffa)))) (q (q (q (w 0x2184459838b070e 0xbfc39685ff0192 0x2186259887a8193 0xd42459c3871119) (w 0x1afa44ac37b112a 0x68a45ac5830d56 0x132429048b7806e 0x3400387549173)) (q (w 0xd243c048bb8016 0x4a443e8606917b 0xa9c2b1886d0b7e 0x18543b0860b0652) (w 0xd241b7835d0a12 0x3242ff861306e2 0x22fe175850890fb 0x1684460c0d51035))) (q (q (w 0x230e09b81310b06 0x462462c2b30a11 0x180c02488c78146 0x232607c82cf0b7e) (w 0x1814465c4fd0a41 0x183c2ff86131192 0x183436d856310fa 0xf543b0860b0722)) (q (w 0xd141b7835d079e 0x21f430785ff06e2 0x2ec3aa487d8192 0xdfc1e948c9816a) (w 0xf3a466c3b5019e 0x23461c888cf868a 0x21f606488bd10f9 0x183c1ed835d0c15)))))) (q (q (q (q (q (w 0xf3c1c887fa917b 0x21f445e834506ba 0x17fc45440c98192 0x18622ffc2ff096e) (w 0x12dc2ff8861109a 0x17fe39680c905fe 0x16fa064c0c910b2 0x1cb6094860d1186)) (q (w 0x1482426c3e70929 0x21f6261885989ee 0x182c45ec46f0a41 0x234e1f284949187) (w 0x4dc2c183c71109 0x9c413a88ba910b 0x120622a848091ab 0xf1c46bc0990769))) (q (q (w 0x4b409185830b7e 0x185c27b88c291b3 0x16fa46dc6150192 0xb3c16986030b7a) (w 0xbac3d9888491bb 0x1aac40447b38592 0x237430287b30c0e 0x168446d836b1092)) (q (w 0xe0430a84c311b2 0x1ece30c80c90c2e 0x230a442c3a50a0d 0x32430b84f70986) (w 0x211430148c38c2a 0x4dc37d82c90b06 0x215e446885691b3 0xe9446dc7bf0a0d)))) (q (q (q (w 0x181c355885711bb 0x13dc261884911b2 0x181a424c36b0c2a 0x1684098812d116a) (w 0xbfc461836b1092 0x185406486170c32 0x16fa3d9c7b30c1a 0x160c1e3812911ae)) (q (w 0x215e04883c29093 0x141a45ac4810a05 0x98427348c38ef2 0x12b424a44e78c22) (w 0x237e22b888691b3 0x168402480d5022d 0x4b42b188e18b7e 0x160c471c135024a))) (q (q (w 0xb5c30148e5878e 0xed404c809b0b7e 0xe0447288e30b06 0x238e1b4860b0986) (w 0x2396092812d11c1 0x2386098812911c1 0x484473c8430b7d 0xda430583c10122)) (q (w 0x238c306837b0ac6 0x182a471c0c90c2e 0xdec2b1836911ca 0x238c1d288c291cb) (w 0x181c472858304c2 0xbfc1bd856311c2 0x230a470c3690c16 0x23843d948e384c2))))) (q (q (q (q (w 0x13d445347b38c32 0x130c36388a78c26 0x1aac1be88dd11c3 0x160c09b81350c0e) (w 0x32430b82ff078e 0x1ec3aa48e58c2a 0x1482474c3c110c6 0xf447448eb89ea)) (q (w 0xe14474c3cf07a6 0x206a477c2ff11db 0x16fc2c18099119a 0x130c1be8127026a) (w 0x183447280c90c2e 0x1aac46d48cd91de 0x18541b581370c0e 0x11a4180878c91e3))) (q (q (w 0x141c28181b90766 0x160c46b85bf0f86 0xdfc1d2838d11e2 0x183447288cd11c2) (w 0x185c26182ff11de 0x94417447c38192 0x183c3e18618919b 0x20c42df47c38f66)) (q (w 0xdec418856291af 0x16fc092886491c3 0x115c28482a711c2 0x209406788930c0e) (w 0x21961b4860b07a6 0x160a424c1371091 0xb3c301489391c6 0x46406980a30c0a)))) (q (q (q (w 0x168430580491062 0x158c09285bf025a 0x2124303889306f6 0xbfc432837f074a) (w 0xda406486170986 0x2196476860c9063 0x186417f87c31062 0x14823d9c7b30c1e)) (q (w 0x4a444c47c389f2 0x18541ee85bf0a3e 0x20c61ed860b06d2 0x184418881210785) (w 0xf6c30587fd1062 0x20c630783dd0b7e 0x160c303885f0c09 0x49409480f90b42))) (q (q (w 0x1cfa2d0c7410246 0x217e418812911da 0xefc3d780af0ea9 0x1f1a3d7c1250e7e) (w 0x1ebc2c1889384c2 0x18542b1885f0c0e 0x16841b4836b06ae 0x20c41e783d3007a)) (q (w 0x158c44986148b43 0x49c1b485830c0e 0x1cfc3fd81250252 0x1ecc41885a1070a) (w 0x1d522d0c61905fe 0x18523d7c0f701e6 0x8a445d47b3917a 0x13bc281850708be))))))) (q (q (q (q (q (q (w 0x4623fdc4bb101e 0x1fec2d048318132 0x2154452485f85fe 0x168425d85030a0e) (w 0x133429045a185fe 0x217c2d048998c1a 0x217e46684ee8b43 0x132c29048a5874a)) (q (w 0x12ec45448e18c22 0x239606783d291c7 0x23be19380cf07a9 0x16f2478c4bb0a05) (w 0x20ec30348f3819e 0x23d611685089077 0xf1247bc22d0981 0x23dc28448f98036))) (q (q (w 0x11bc45548f78a06 0xef403f839c9157 0x23f618588fb8786 0xc2c47fc41f081d) (w 0x240e185840e9203 0xf02482c3230919 0xfb42254907870e 0x12dc1c384a29213)) (q (w 0x243625c84a49217 0xcc4225490f8412 0xe44474491188b2 0x244e0d881a091d3) (w 0xf5248ac0ed0fd1 0x246607e89178676 0x246e1ea803b08a5 0xc84208491d8676)))) (q (q (q (w 0xa64284491f882e 0x248e12882e49243 0x24960d9803f0345 0xbfa493c3170785) (w 0xc7c1de4929861a 0x12e410584a49257 0xf54041839a925b 0xbf4198885b125f)) (q (w 0xdd41b785a09263 0xbec18f88fa9267 0x24de49987b2926b 0x23da47ec2fb11f9) (w 0x229a49cc34905fa 0x130c47b845d08c6 0x229e17e86190c2e 0x168249dc46311ed))) (q (q (w 0x11bc3ec48a7914e 0x22f427c8605058e 0x130c499861506ee 0x23dc22a86190c2e) (w 0xf523ecc8a705f6 0x24041833f867e 0x1852453c8250736 0x22aa273c3c709ce)) (q (w 0x24cc30a87d911d2 0x12419483509157 0x1af42b185bf0c26 0xf0c19183770172) (w 0x1b6c30886030616 0x186449b84c50992 0x185423787d90192 0x1b6e455860f1266))))) (q (q (q (q (w 0x4a42c184e70c0d 0x21fc2df44e7824a 0x1af4308830309ce 0x24cc30a846f0c32) (w 0xc7c19186db0a2a 0x1f6406483770ac6 0xba4167876c89cf 0x181442486070d56)) (q (w 0x184c41284fd06fe 0x18641a6837709ce 0x18543ec80c905f2 0x1db636d85151266) (w 0x183c27d84e70c25 0x1812273c6db0eda 0x24447384ff05a6 0x183c1bb86e90ac6))) (q (q (w 0x324273860d11d2 0x249a273c6db0fb2 0x2dc1e146db816e 0x20d43aa830d0edb) (w 0xf5440283930676 0x840b7475587a6 0x212623185028fb3 0xf541bf83270f29)) (q (w 0x1f64207479587a6 0x13c412187d98822 0x112a121c41110d6 0xec0d0487f88b2) (w 0x22ae225845308c2 0x240a45ec423081d 0x2ec49348e98846 0x24de47285bc9207)))) (q (q (q (w 0x34c148493d86fe 0x6d40bf88ba927f 0x142424684bd09e2 0x250622b879f083a) (w 0x1422497c92f079d 0x251622f89438eca 0x5ba4a3c27709e1 0x104c00e817b048e)) (q (w 0x107412149498786 0x12f413284ec9297 0xc2c4a484f0929b 0x20fe198883e929f) (w 0x117c4a8c2b70a11 0x12f415a850692a7 0x201422e892092ab 0x6c41f8845092af))) (q (q (w 0x1ebc08e82c5124e 0xcc4498812901f2 0x33c25e88d70216 0x201428185090ac6) (w 0x183c273845d06e2 0x11bc44c861688a3 0x1d523d7c9330c2a 0x91c40f4755823a)) (q (w 0x132c26786110c06 0x1ebc37484f10a42 0x185c22885a10646 0x24cc30a846f09ce) (w 0x158c45083d4848f 0x11463078371068a 0x229c278894911c1 0x168417d8323063e)))))) (q (q (q (q (q (w 0x11bc12383f308a2 0x185c1a689330c2a 0x20ea123c60f09ce 0x24cc30a825111aa) (w 0xddc27c860512a6 0x184c49885a109ce 0x183c30b824709ea 0x24c42d0832309e2)) (q (w 0x185c12384f50c26 0x239a228c60f09ce 0x1ba42b180910eaa 0x11444ab85a106ee) (w 0x13e427a86050c26 0x183c30b834d048e 0x91c42c8616848f 0x1d5613284ee88a3))) (q (q (w 0x1ebe22f82c30a11 0x13c23d9c9410f65 0x2166212883b84da 0x10a4246817f09e1) (w 0xbf42d0489988ae 0x11bc39d48a185f6 0x101c225473b88f2 0x139c27b87b291ab)) (q (w 0x1ece1238617099a 0x9e42c1809b0c05 0x1ecc42748d784da 0x185c12384f7099a) (w 0x132c46a86108f67 0x168422e83450a42 0x185c27b873b0642 0x228412383c911f6)))) (q (q (q (w 0x1cee27387b30c1a 0x1c3430a846f08a1 0x11744a144519142 0x9142d088bb0e1e) (w 0x184430188fd10b2 0x12f422884cb099e 0x183439d84eb09e2 0x185c27388a10f66)) (q (w 0x23ea122c2470792 0x1144266860d115e 0xca423a83c90c2e 0x228412382450c26) (w 0x91e25a8754848b 0x90a228c3970955 0xd1c1e7424387da 0x1cee23285048b43))) (q (q (w 0x91627388730489 0x24ba273c311081d 0xcb417f47558656 0x213e0d981a08f67) (w 0x21ce17d84bb0fe9 0x22be18887fb11f5 0x125424d821f0321 0x78e0f185328323)) (q (w 0xbfa299c3a50d8d 0xbf43aa48d591c6 0x238647882fe8eab 0x238e17f845d11ed) (w 0x239e17d830511f5 0x21a43fc32d10fd 0xaec45d40878112 0xe3c17f48f1857a))))) (q (q (q (q (w 0x1fbe1ca87ee9267 0xd924a0c4b30945 0xe541e0436586be 0x252605186b89287) (w 0x20ba4acc2230429 0x12b4253495b8842 0x241622b890492bb 0x141c254829d07a5)) (q (w 0xd6a14ec4b70716 0x5b443b44a9862a 0x5b418a841492bf 0xf0c03f888c92c3) (w 0x5e420a49638622 0x1266256849892cb 0x13c249dc2fd1275 0x25a6212896784f2))) (q (q (w 0x16fa45ec3071179 0xe541de496b9062 0x4a44b5496d860a 0x182c450810492d7) (w 0x12f42774245848a 0x142441788f092df 0x25c617684f0905f 0x22fe1be8349117d)) (q (w 0x185429386070272 0x35444d4973848a 0x185c10287aa92eb 0x9442c184b10c06) (w 0x251c27582c90c0a 0x143c37d82c709e2 0x186430389730646 0x91430a85230a4e)))) (q (q (q (w 0x25ce25c85068c0b 0x1c3425d84890a05 0x25de38684bb09d6 0x20bc478842107e1) (w 0x184c4258509110e 0x4a42df88950652 0x25dc30c85250c0e 0x18141b783750192)) (q (w 0x914305860f0a22 0x105c00e80bc8193 0xc4413483f30786 0x21cc27788af12c6) (w 0xd742ff872d0976 0x414291861906c6 0x181c3078129026e 0x9141b486150a4e))) (q (q (w 0xc8c45f40c98192 0x25c39e45ff8272 0x17fc27882690c06 0x16fc02481370b06) (w 0x4e42b1860b0252 0x91430a85270c0e 0x22ec46b83b88bff 0x13cc181837f0452)) (q (w 0x11942448611104a 0x21ec283879f0c1a 0xdd425d88ed11c2 0x143c2ff870d06de) (w 0x17fe30580c9048a 0x12409b896b0b05 0x149430381290b7e 0x18541bd85630c16))))))))) (q (q (q (q (q (q (q (q (w 0x9142ff86190a46 0x148c30a870d10ca 0x32412285ff0c32 0xda43fd88d48193) (w 0x158e1ae810506c6 0x186429183690c29 0x32612280c90ac6 0x512122c3ed0d91)) (q (w 0xf0a2b1c01d00fe 0x13ec31445ff8626 0x18a423a86208c0b 0x184e0c581c48c23) (w 0x114a30cc2610c5d 0x1540e2472d87da 0x1fee19486248e7b 0x2417c1db05cd))) (q (q (w 0x14ba425c0d901ba 0x1f0a06dc0db01be 0x2c2ef47c38996 0x77c0f14865801a) (w 0x78e003886483bf 0x1422432c4790c41 0xb642e048958572 0x22fe030835a915f)) (q (w 0x207246bc2230a0d 0x20c1e7481d891e 0x6dc28448ed87aa 0x12d425241b7836a) (w 0xf7408b48f18416 0x74c0e8496b81aa 0x10f60c6843c92f3 0x146428e851f0f29)))) (q (q (q (w 0x236646c84ea8f2b 0x25ee1de85630785 0x10c24bec18d0881 0x1d9a4bfc15503d2) (w 0x95c172476784ae 0x260e15685131303 0x5224c2c2570475 0x89c10a498780fa)) (q (w 0x262e25584a31313 0x12aa4c6c3910955 0x263e1c884a3044e 0xe444c782150955) (w 0x261628e8984931f 0x103c20b817d02dd 0x264e28e823c9323 0x1e8a4cac3270881))) (q (q (w 0x213c225499787ca 0x2cc2c0484f88a6 0xc4420b49998b1e 0x2676166802c9337) (w 0x264a4cfc3010809 0xc2c17f499382be 0x268e18889909343 0xb24d2c33508a5)) (q (w 0x7742b349a785ce 0x14de29b85309353 0xf0a4d5c1db1121 0xfd43b949ad8622) (w 0x1f8c17f43f585ee 0x26be19083c28ee7 0x9ea4d8c04b038d 0x13bc407822905de))))) (q (q (q (q (w 0x26ce0c6828c85df 0x113a4dac1db0389 0x10c2f349b78c26 0x26e6193843e8bcf) (w 0xf4a4ddc80705fd 0x10742084885910a 0x15c43b387fe937b 0x4a40938125005a)) (q (w 0x14ae04d852a8ecf 0x1d9e1ec87670dfd 0x18923ffc1d905cd 0xf6437f876705ae) (w 0x146428e884c87b3 0x1ff416c86fe8ecf 0x144c35f43d987b2 0x213646684f08ffb))) (q (q (w 0x20a422f82b70a09 0x13bc40786ef0442 0x12c425284a3010a 0x11341a384528ddf) (w 0x11bc29386c0868f 0x12c02a855e8d83 0x1724023856c919b 0x15408c48cd919a)) (q (w 0x172406985aa937f 0x34c2da49c18c6a 0x11324e1c6410baa 0x76c32449c588b6) (w 0x192402a85c4938f 0x2c003854c9393 0x2c00385e29397 0x2c2a149cd801a)))) (q (q (q (w 0x1c124e7c00d000e 0x2746003800b001a 0x105a4e9c91f0631 0xc0c32549d587da) (w 0xfb420849d78c9e 0x276e22f844c93b3 0xbfa4eec4570919 0x12c428249df8712)) (q (w 0xf0443180bc93c3 0xdc41bb82fe93c7 0x279e0c989c493cb 0x27a619d80ed07a9) (w 0x1fb24f5c471090d 0x103a3f6c47b03b6 0x10ae21589ed863e 0x27be2eb84f70b99))) (q (q (w 0x23d622b88f50f3d 0x20224f8c41d0919 0x1c3428184bb0e56 0x157c15b85c303b2) (w 0xaf42e282c30b3a 0xf4a4f9c4650a12 0x1b419e800501fe 0x1d9420481d10072)) (q (w 0xb0c15b81b1138a 0xdbc28481b5091a 0x1c3425d897f074a 0x11944f985bf0a06) (w 0x27ce1ed887c80db 0x1b43a488250b9a 0x12ec2eb85d90e56 0xdbc28184b7074a)))))) (q (q (q (q (q (w 0x14242e482bd0e1a 0x3fa036c36908ca 0xdec03649f5807a 0x12f415a850480db) (w 0x27e625e885513ef 0x1c324fdc757092d 0x273c40789fd8976 0x8144fd49f993f2)) (q (w 0x9b420885c10ba2 0x226427883f302f6 0x175c27c84ad0852 0x27e64fc85c30962) (w 0x133c278826d0b81 0x10a425885d713f2 0x8a428349f9901e 0x115c28249fb897a))) (q (q (w 0x12f44fd84ee93ff 0x27e64fc89cf1403 0x13b24cac18d1329 0xca42e64a0384ea) (w 0x281e1bc82fe940b 0x1bba504c0ef07a5 0x213a120c3ed0482 0x5940b182150012)) (q (w 0x12ac25a885d139e 0x273a505c3ed0946 0x28361f684b510d6 0x1bbc104886f139d) (w 0x28361f68a0d094a 0x24242a1832d1265 0xc5450681b30332 0xe3c2a14933860e)))) (q (q (q (w 0x114c1a3833905fe 0xc1c18a83ed1266 0x283621284109267 0x24242308a0b139e) (w 0x12d417f8347065a 0xfb449984a30966 0x2422230c307062a 0x1482499c32d08ba)) (q (w 0x115c2ea852308e2 0x6742e185bf09fe 0xce4484845310ba 0xe3c2e686ff0a86) (w 0x21441f688a30716 0x17642a3893305fe 0xc4418a830708c2 0xf6c361446187da))) (q (q (w 0x21761e0831890a3 0x273c0d08163123e 0x24ce01f846107da 0x64c3ec832110b9) (w 0x84403e893302aa 0xfb40028085041a 0xd1419e485d88c2 0xbfa499c461007e)) (q (w 0x24cc1988a0b8ec6 0xfb442e8543061e 0xa6c284485d807e 0xe6214dc44710ba) (w 0x150a42ec319000a 0x2172499c317072a 0x150a42ec2ff0662 0xbe41878887072e))))) (q (q (q (q (w 0x12ac451893310ba 0xfb4223803f0536 0xcec2a1429b88c2 0xc7c505430f872e) (w 0x21761f6829b068e 0xcf4001890b0631 0xd1c18f82ff10ba 0xa6e23083ed0536)) (q (w 0x214c42ec3ed1215 0x15fa499c29b1212 0xdfc1d380cd10d2 0x12dc21984a3030a) (w 0x5400f887908ae 0x172c2a388750632 0xfb42e683db1266 0x176423085c90602))) (q (q (w 0x214a00ac29b1212 0xfb414d89090ec6 0x1ca200ac31f002a 0x21bc4e7845f0de2) (w 0x12c437784a50412 0x5600a829b87da 0x6644c8890f139d 0x105c0be8003033a)) (q (w 0x66600a86bd07da 0x82c2a1816b0341 0x12e425184a5010a 0x541f6841702b2) (w 0x1ac42a143a78332 0x14108899088c3 0x10ca230c41708c2 0x12c403686b18646)))) (q (q (q (w 0x64c0cb8461094a 0x5f40cc83a7139e 0x5435e83ed082e 0x15fc12d823880db) (w 0x6ec4c8801d019a 0x6662e0841702ba 0x17342e4871710a1 0x5ac2a1830f0672)) (q (w 0x17bc2e181990b7e 0x8241058221044a 0x12e425184a503fe 0x10cc4e78523064a) (w 0x115c22f85d90baa 0x1af420b817d0536 0x1b42268453002a 0x117c4e7419987da))) (q (q (w 0x105c0be820d0417 0x1b422680150d7a 0x82a0ccc19907da 0x11340cc84a50972) (w 0x1af420b817d00da 0xf0a00ac3ed002a 0xf1c2c3406d849a 0x9a427841998c8a)) (q (w 0x127c042821a8417 0xbf41be420d844e 0xc84423421b85f6 0xdec4664221877a) (w 0x92c4c4422586d2 0xe1c1e084a300fa 0x542eb424d9146 0x130c187c5d10537))))))) (q (q (q (q (q (q (w 0x79c24243a7898a 0xb3c16b85c288c3 0x214622e85088ec7 0x21a61a28349089d) (w 0x1882147c0d3051d 0x11dc290487980aa 0x262625f82fe9267 0x1b82505c3490a0e)) (q (w 0xeb41ec46e188ee 0x20a6006882887b3 0x1b62362c3db0d89 0xf8446346d987ba) (w 0x50e0a183f4918f 0x10f21fac46f090d 0x148c3f6443d89fa 0x1e1e26a87868fdb))) (q (q (w 0x20c2436c3e310d9 0x11d44f9483187c2 0x236626788d893e7 0x30606080050185) (w 0x26aa061c4770879 0x11bc436443d8a4e 0x284629386cc941f 0x23e2475c4cd11d5)) (q (w 0x1407f48f9802e 0x11b41ff4a138006 0x285600f841487ff 0x69250bc33507a9) (w 0x696223803f0366 0x2866208891f0865 0x68250dc1390abd 0xfe226844b007e)))) (q (q (q (w 0x287603380610a85 0x1c005800d0ab1 0x274e4e98416943f 0x288600183390639) (w 0x2f2511c3a50781 0x115c4624a2580f6 0x28a62328508944f 0x1c005800d0295)) (q (w 0x28b600681449457 0x12a2517c3e70935 0xe4443144a980ce 0x28ce07783d49463) (w 0xf5a51ac33908a5 0x12ec27743d78676 0x28e619184f0946f 0x157a51dc1dd07e9))) (q (q (w 0x5944e94a3d83ba 0x290623685d0947f 0x290e2eb80150ba5 0x13b450182711455) (w 0x9941368a2a9407 0x1d9e2568766948b 0x26661d680b71331 0x1c005800d0b01)) (q (w 0xf540678292948f 0x2c003859e9493 0x1c0a34a4b801a 0x1c2f64a4d801a) (w 0x1882527c00d0016 0x1232528c66f02be 0x1422529c4ed0a02 0x12ec52ac2ff08c6))))) (q (q (q (q (w 0x296651b82fe94af 0x109c52b850508c6 0x11dc34a442789e2 0x34c2d7450588f6) (w 0x296e08b86d914af 0x1f62061c3e70185 0x13e44d94a5d883a 0xb2c45d49b3840a)) (q (w 0x1e4c52589b31177 0x51c15989cd054e 0x28ac41487271396 0xaf4006800b000e) (w 0x78a4d9c4270576 0xaec15e89b30592 0x11c0e349b3884e 0x13b625884ec94bf))) (q (q (w 0x13f40c68477087d 0x298e27e829094c3 0x295a3b5c4f90ed5 0x10a45294a5781c2) (w 0x7ce21389b303e6 0x9d413884651175 0xb1c4e6442783e6 0x6ec3ec85490186)) (q (w 0x1c9c2a68489084e 0x20a400680071496 0x115c2328a2b0016 0x9d4134827108aa) (w 0x57c3ce40c383e6 0x272c16389cd09a6 0x9440a485490e4e 0x9d4515826903c6)))) (q (q (q (w 0x9c400381f304e2 0x9d400581f304ea 0x9c400681f304e2 0x6ec52e81f304ea) (w 0x9c413a8a2b04d2 0x9d413888bb03e6 0x13a439d426983e6 0xaf40f781f3091a)) (q (w 0x19d2061c0c304d2 0x13d431f41ef8096 0x134c34c41f389f2 0x28c04b858e84d3) (w 0x57c269840284e3 0x814267823a8807 0x186c0c68628884f 0x26ce267879c9177))) (q (q (w 0x294e06b80e10b39 0x29961ed83dd0b91 0x18da533c0d50b49 0x29a62c385c30132) (w 0x9c42c280990c45 0x34003854894d7 0x344e54a6d8016 0x170c02387a89397)) (q (w 0x1b82537c5670c7a 0x57c34d4a71808e 0xc7c3544a738c5e 0x29de1c883d294eb) (w 0x8f253cc3e306a9 0x34c4224a7b8146 0x29f60ed82e2908b 0x276a53fc2611421)))))) (q (q (q (q (q (w 0xa9c53e49db832e 0x29c057814694fb 0x11f402a81c69503 0x2a1602381189507) (w 0x1a020fdc38103f5 0x194a543c4cf09aa 0x19c23e6c7cd0d56 0x1a92544c47d08ee)) (q (w 0x293a545c5270a4a 0xf02546c27304f2 0x11e41a94a8f80fa 0x11c08b4a918606) (w 0x1b6254ac0e11527 0x11c2e54a978086 0xc6018813e9533 0x71a54dc33b08a5))) (q (q (w 0x21da018c1c30062 0x944171487782d6 0x2a7e15382e2953b 0x52a550c2511421) (w 0x64c3944aa391da 0x2a9e19a88ec954b 0x110614888ef0881 0x20aa477c1d30f1d)) (q (w 0x2832554c6830e2a 0x26042c74a0d82c6 0xcb42274aab8c46 0x2abe198844e955b) (w 0x2ac638583350dfd 0x2ace25588a30731 0x2ad606981310b59 0xb9255bc0a10a51)))) (q (q (q (w 0xb0c2964ab9846e 0x10844ee4abb8582 0x19ec22f8aa4957b 0x19fc235846d0cfa) (w 0xfb448f4aa59452 0x1e3a55fc67b02c6 0xa1c2904ac18a4a 0x11cc33e4ac3822a)) (q (w 0x19ec236867f13ba 0x19ea562c16302fa 0xbfc33e8473103e 0xbfa563c46308ae) (w 0x19f455f8ac990a2 0x2b1c33f846b08da 0x12dc25c852d158a 0x19e255fc5070a12))) (q (q (w 0x2b1606780e107aa 0x14b2563c71b0e29 0xba2565cabb12e6 0x7ac33f8acd8a4e) (w 0x95c0e981b71596 0xa9c4c041b78c46 0x2b2c5528abe9597 0x2a962c786230a22)) (q (w 0x203a55fc2a71555 0x14943418acb8962 0x2aaa55fcabb157e 0x1c2a555ca6b1586) (w 0x1b742928aab020a 0x141c25884b70d06 0x172c0db8aa5157e 0x192c09686370b1e))))) (q (q (q (q (w 0x2a962588aa8836f 0x18dc2d682ad0eed 0x1a0c29281b70c96 0x6e4162822909de) (w 0x6dc32585070a06 0x16b432582ad154a 0xa3a0dbc637036e 0x4b42d6828f855a)) (q (w 0x81427c85cb0c96 0x18dc31181b70d02 0x1a0454387b08eef 0x2aae0b581d0954b) (w 0x29ac12b81b71549 0x188c31b87770b1e 0x6de16c85cb0c96 0x19f23bbc4ad0f3d))) (q (q (w 0x12c42834aa589fa 0x2b0e2378484957f 0x6da567c4f90d01 0xca453041b78596) (w 0x2b4e0db82da95a3 0x15ba56ac42309e1 0x1e7256bc1d9024e 0x19fa0dfc1bf0a36)) (q (w 0x27455b479d86da 0x2b6609c856e956f 0x13ac56dc4bb06c9 0x11f433f87390cd2) (w 0xfb4377473988e2 0x2b7e22b850895bb 0x14ba501c4251405 0x141a570c051009a)))) (q (q (q (w 0xdec2b74ae3896e 0x76c0ec867f15cb 0x764097856e95cf 0x2bae53585ca95d3) (w 0x2bb622b88890e19 0x412577c13714d5 0xa9c55f4af1896e 0xab409185ac95e7)) (q (w 0x183456b82e095eb 0x4942c74ad795ea 0x192c5698ad704ae 0x2b4e0db86230c6e) (w 0x2b64089c0470225 0x172c55a813714d6 0x183431b8ad3059a 0x2ad616a81b7836e))) (q (q (w 0x2b4e19a891b109d 0x2b5e132826d0a59 0x14b2503c373140d 0x1ae20f8c1f503e2) (w 0x24444704ad98122 0x2bde261868095eb 0x243a57cc0a50df9 0x11543f6490f87da)) (q (w 0x2bf625e850695f7 0x2b5257fc41b13d5 0x15436c4ad584de 0x2b14549856e9603) (w 0x2a4e31b833506d6 0x29c2562cac50c6d 0x16b4097856f15d2 0x2ba60c68a6301a6)))))))) (q (q (q (q (q (q (q (w 0x1e760ed879d0add 0x9842d6812d0b1d 0x149417382e9055a 0x1834325868315ce) (w 0x114255ac637156a 0xdac2b744518422 0x183402a80470cd2 0xb5c2e582d50db2)) (q (w 0x2b9e33c81b70c6e 0x1c6a39cc47b0e71 0x2c0e258882315ae 0xd4408b83271589) (w 0x172c549866900aa 0xb54306873905ae 0x2bcc5744a93836e 0x11544dc892e958b))) (q (q (w 0x26e628385090976 0x16b433d886f1575 0xa4422080d307ce 0x1a041f989b9054e) (w 0x19f427e818d158a 0xb5430687391526 0x18dc57382d70b96 0x11060db8ab50c96)) (q (w 0x1ce616b83690e15 0x110437f82d7036d 0x26e625d810490df 0x21cc0824a938a06) (w 0x23b43dd84ee9577 0x2c0c19a86c715ae 0x2352549ca9308be 0x2b143aa83f3117a)))) (q (q (q (w 0x1ce455d8a930cfa 0x172c38582d50c1a 0x110455a886f05ae 0x110632581b70c6e) (w 0x1a5239cc9b90a0d 0xb9236bc6d70eba 0x11d433a475d84b2 0x9642d1486f8d3e)) (q (w 0x131c26686a6917b 0x2ad602488c69527 0x231a562c1d90f1d 0xbd41dc4ad7808e) (w 0x545204ae785e2 0x1d1a520c7450baa 0x1bba00ac749002a 0x13544404ae98942))) (q (q (w 0x2bce21684f09103 0x6d44f84b0385fe 0x1544634b058372 0x2c2624c84ee960f) (w 0x19ca585c46b0d15 0xaa586c47508d6 0x11ec3374325864a 0x1052588c47d161f)) (q (w 0x14406d4b13884a 0x1354268862680a3 0x148441c8b0e962b 0x2c3e12b880a9073) (w 0x161243cc8790b81 0x162230cc77d0c32 0x15fa3bec77d0fb6 0x1f6e1d68a6b0136))))) (q (q (q (q (w 0x29324e2c1971389 0x9cc2774a4d8016 0x2b5c2b44b17897a 0x11745564ad78c3a) (w 0x13dc27d869e955b 0x1ece3d9844a9633 0x1ea258dc08f0199 0x9643664b1d88f6)) (q (w 0x19c427a8674963f 0x2c8e463862a9643 0x2c9633584fb0ce1 0x19ca3eac1d90fa9) (w 0x1592593c47d08e2 0x764594c57b04b2 0x18aa595c2e705ca 0xcec2274b2d8b7a))) (q (q (w 0x19240258568965f 0x7d60fa8abc9663 0x23e03a83a9011d 0x1a2a599c96b0b4d) (w 0x248a59ac5b501aa 0x34c2de4923854e 0x2ce652185d0966f 0x193259dc0470db1)) (q (w 0x17144e48b3d8db2 0x10742784b3f8c62 0x19e405186249683 0x1a2427a868c9687) (w 0x140834b199632 0xfb43b041078006 0x38430d4b458d66 0x2d2627c8674968f)))) (q (q (q (w 0x1a825a5c1d914e1 0x8d4541477f8efe 0x2d360af8a82846b 0x15725a7c4c30ce9) (w 0x149458f4b51855a 0x2d4e293882e963f 0x175a5aac15f0ac1 0x2bdc3414b5789ea)) (q (w 0x2942a14a939526 0xfbc0b6814a95ef 0x134c267830e96b3 0x9cc25a84ee861f) (w 0x1a7427d868a896b 0x22f645e85b896b7 0x2d7631082590ced 0x2c5433d84d30c45))) (q (q (w 0x1c0068556962b 0xb044e645578016 0x133434c4b5f8586 0x17423afc75f0cf6) (w 0x15525b0c5d9098a 0x2d8e0058007001a 0x1eca5b2c6f90b4d 0x2c0a3d9c2ff08ba)) (q (w 0x1c8c2904b0390e6 0x2da627c863096cf 0x15325b5c1af1499 0x1c005800d099e) (w 0x133c2e04b6d83c6 0x132c3134b6f8bae 0x9a43164b71899e 0x13f4525426996e2)))))) (q (q (q (q (q (w 0x13f434f4a4b939a 0x19f25b9c1f30c86 0x28a25bac68109ea 0x2a542b64b77857a) (w 0x13f43384a958b92 0x1f843224b798c6a 0x28aa3f0c63d0c82 0x18925bdc2bd0576)) (q (w 0x1a825bec68f0992 0x170a5bfc64509fa 0x1a3a5c0c5d309fa 0x1a1a5c1c6a109f6) (w 0x28f42ea4b8589f6 0x2e1e069889a947b 0x2e2630d84fd0c51 0x2e2e320818d0d39))) (q (q (w 0x2e3631a80550b85 0x175a4d4c9a90c81 0x25ac31c4b8f89f2 0x13fc2e64b918b4a) (w 0x13243224b938b86 0x131c33b4b958c36 0x2e6619d814e972f 0x2e6e27b84ff0c85)) (q (w 0x2e6c31c84f90d19 0x164427f85869737 0x18ac26486a4973b 0x16142698592973f) (w 0x164427b85989743 0x189427f861a9747 0x2c00385f2974b 0x115c4ad4ba7801a)))) (q (q (q (w 0x2eae18186969753 0x174a5d6c0551061 0x9944b74b5796ae 0x1cb40d98908975f) (w 0x2ece263852c9763 0x1a925cbcb970cd1 0x20c25dac67f098e 0xcd44274bb7808e)) (q (w 0x18d435c866a9773 0x2ef641487269777 0x2afc41182bb16f6 0x26fc5dd4b7b8962) (w 0x1a7427e86409777 0x2f0622b803e977f 0x2f0e31e84fd0d29 0x1912020c041021d))) (q (q (w 0x159a5e2c63d098a 0x454023857101c2 0x2ec0a54bc78232 0x131434c4bc9816a) (w 0x132c3534bcb8986 0x15e4261857a979b 0x18d454a866a979f 0x2f4635884e6952b)) (q (w 0x2f2e5e58bcd0d35 0x19d25a7cb4f0ced 0x23ea5e6c66f0996 0x2f4e188888d074a) (w 0x18da5eac19f08a5 0x1c5164aa5954a 0x13fc3354a2d8016 0x20543204bd78c6a))))) (q (q (q (q (w 0x119c1d28824902b 0x2f6628385090982 0x1562511ca230981 0x1ae42d74bdb9206) (w 0x2b3c31b4bdd9066 0x2f7e0a38452959f 0x19fa5f0c4cd0b95 0x16b25f1c69709a2)) (q (w 0x15e25f2c5b109a2 0x8bc04741ef83de 0x1a60348a1c811f 0x2662117c1bb0f99) (w 0x8c43ed40ab8156 0x1f6e15c8b5e8f9b 0x29ea4ccc3df1521 0x131c3b44a1d89aa))) (q (q (w 0x14ae264852a8ed3 0x24ca0fdc4f703f5 0x11f43ea493389fa 0x29ee23e81c48fab) (w 0x26fa100c1410401 0x13e452449bf87c6 0x2a4625b88a89493 0x2b120fdc4d503f5)) (q (w 0xb0c5144ac58a4a 0xe6c17e833e96bf 0x6cc526433f87a6 0x2ece5d98a1e97cf) (w 0x159a5f4c5330435 0x161a5f5c57909f2 0x161a5f6c59909f2 0x15c25f7c59509fa)))) (q (q (q (w 0x18da5f8c56709fe 0x2b9c32d41998332 0x19f41e3859497e7 0x16c406b868697eb) (w 0x1a5c23c867297ef 0x11cc34c46ad8d5a 0x1244184bf98d3e 0x16c440b85d097f7)) (q (w 0x205e33d863d0b26 0x2ff631f84730c79 0x2ffe34384730d11 0x215a600c0470ae9) (w 0xe4442348578602 0x266c0be8bd09807 0xe441e74bd189ce 0x301e374837c980b))) (q (q (w 0x19ba604c091137d 0x1b8c2e94c0b88ea 0x18f427f86868dc7 0x1904236863c981b) (w 0x2e3e5c785c2981f 0x30464e684f91395 0x1902609c4f90c79 0x305e3518c1589f2)) (q (w 0x1a9c60cc4f90c89 0x2dfc27e8bf49837 0x295c2e641998332 0x11b434d4bf594a6) (w 0xcec3f44c1d8d4a 0x1c7605a871c983f 0x1c142aa8a7f0b01 0x155423685489843))))))) (q (q (q (q (q (q (w 0x309627d864c9847 0x309e33a84f70cd5 0x2bda57cc0b115f1 0x2d2431a40a98152) (w 0x178c27f85f295ef 0x1b5c51a86ac9693 0x2a6e0ce8a9a946b 0x136e17484db090d)) (q (w 0x1952614c387094d 0x1932615c65109ea 0x2dca616c63109fe 0x18d2617c3ef08a2) (w 0x1ba418d4c3189f2 0x193444f86489867 0x13fc345489f8ca2 0xff40e34c358c82))) (q (q (w 0x193c239865087fb 0x1e4c0d88a28986f 0x6c45e04c399782 0x11e431a4c3b8f26) (w 0x89c46b4c3d8c7a 0x275e4eb864891af 0x1662605cc0b0d29 0x1a5261fc59509ea)) (q (w 0x19c2620c69909ea 0x302e605847308f2 0x310e2e884730ba5 0x311601e80350639) (w 0x12aa623c2290589 0x200a624c0810106 0xb5c37f4c4b816a 0x313e16b870a989b)))) (q (q (q (w 0x1ce2628c38b0209 0x141a629ca130216 0x12c462ac823058a 0x313c16b8c5298af) (w 0x316655d870a98a7 0x1422629c2cf18a5 0x284a62dc2ff0692 0x316c08582cf05ae)) (q (w 0xf041e18385061a 0x41a629cc530176 0x41e62982cf05ae 0x19f62e983e10cf9) (w 0xb5c385836918b1 0x285c38388d498a7 0xc5420a8423083a 0x1c2c0838c5302da))) (q (q (w 0xd141ea470785ae 0xf0c1c2830d05fe 0x41c38380bb0782 0x19aa383cc4d020f) (w 0x299653285cd07c6 0xf0c1898c5385ae 0x41e08387070176 0x15fa383c2610d6d)) (q (w 0x31761f0812d0ffa 0x1e34427831507e1 0x1e5262fc003066a 0x42c28347959426) (w 0x201c62e8a1298c3 0x1d5c62e879498c7 0x17440828c630bae 0x76c33e87530e16))))) (q (q (q (q (w 0x4123abc3e10baa 0xfcc3cac35d1522 0x1d5c0b68315082e 0x1cfc016870b020e) (w 0xb5c164844105aa 0x1d5e16b870b06d2 0xf542998c611425 0x1c2c3ab8335020a)) (q (w 0x4d42f4475785ae 0xb41f087fd0afe 0x1d5e16787568ffb 0x2ec2ff4c5d9462) (w 0xdf2632c75718c7 0xf0c1c2830d13ca 0xd2447b4c67904a 0x319449c8c6698d3))) (q (q (w 0x31743ab80bb020e 0xf0c1c28928820f 0xf8c337492990c6 0xf8c3394c5d8ba2) (w 0xf8c2c64c658baa 0xdbc4944c678afe 0x41e08387570176 0x31ae1c8885b1251)) (q (w 0x24a440283311155 0x2ec0838c6b07e2 0x240c16a82cf0eae 0x1d5e62681078eae) (w 0x22ae34383dd0ba1 0x2ec08385ff14c9 0x19ca083c2d70eae 0x15c23abc68b07b6)))) (q (q (q (w 0x179c18e4c6b87b6 0x17542a181db066e 0x110439f83e10ec6 0xb2416782d5005a) (w 0xfbc22881070cfa 0xf522f3cc4f05ae 0x2a8c5dc467d988a 0xb5419a8107059e)) (q (w 0x41c19a867d0bce 0x12aa2f3cc4f0bce 0xe441e083910496 0x150c1f185ec8cfb) (w 0x2a8e19d83ce8ec7 0x19f41f787ef0296 0x179e08385e70722 0x17ce2a183dd0be5))) (q (q (w 0x19f634583dd0ba9 0x16fe30783dd0b7d 0x4125dcc4b71851 0xf742bf4c29870e) (w 0x1afc3a74c6d8b22 0x129c08281db0966 0xb54125802d0b7e 0x29942898c290592)) (q (w 0x2e40588c6d0cfa 0x1fd2614c5e7189a 0x241c0824c6f8966 0x179c6268c2918e3) (w 0x1f1c5a885669853 0x30a46294b5185ca 0xf842a145e78bce 0xf842e84c298dfa)))))) (q (q (q (q (q (w 0xf842ea4c4d8cf6 0x1ff43a94c538cfe 0x316439f802d03b6 0xb2416782d50882) (w 0x22a239fcc53189a 0x1d543a187fd8f76 0x316600486ff0e16 0x2c416a8c211191)) (q (w 0xb12464c1070ab2 0xb3c13f8507025a 0xb24464824f1446 0x54c0a2873f0bce) (w 0x41c0a781510292 0x1c7408387631576 0x277c1e0427f8e7e 0x17cc05a835d0fc6))) (q (q (w 0x1cfc083827f14ca 0x17ce3ee83ce84ff 0x213a3eec105070a 0xe1408248c985aa) (w 0x2f62610c74313bf 0x23dc23481590372 0x24e4234c825070a 0x3b416180409273)) (q (w 0x20ec09d808d0016 0x106004820b129a 0x3b4046c2c90275 0xc8c46a833307aa) (w 0x24e443989e50082 0x1cfc13f8c210162 0x31a4234420b8bce 0x82c61983c28587)))) (q (q (q (w 0x9fc39f81071842 0x11a619983ce8417 0x19c239fc3e30ce9 0x175a49cc5d307c6) (w 0xe14423473f8e7e 0x179c1f8891a929b 0x82e13f820b0676 0x22ac1b582c90bd1)) (q (w 0x1d3c53282d50cfa 0x82c5328abb0416 0x9fe2898b508417 0xda4105c2d70415) (w 0x223e07b888e8bcf 0xf525a8c5e7189d 0x93a5ecc33301fa 0xc8418d47598eb2))) (q (q (w 0x29944a6870c9867 0x82c1ba8b510bce 0x52c4cd420b85ae 0x179e188896312f6) (w 0x1d8c3dac3930f69 0xf8c2e14b5197b2 0x11a44124c4f8c6a 0x31a60ed848288d3)) (q (w 0xf6e30583db0c1d 0x1052307cc6b0ad9 0x31ae20f830b00da 0x31ce2b683e30abd) (w 0x1d8c551caa31049 0x299417f83850e3a 0xda41ba836f0e16 0x23343704c75820e))))) (q (q (q (q (w 0x24e4234838513ca 0x31de0ed8a650e16 0x4ec1a480b1180d 0xec07689e5089e) (w 0xcec1e783d5070a 0x1c2c38e876318ee 0x31d4632810714ca 0xb3c62782c9005a)) (q (w 0x170a603c2d50e82 0x223231bc63707c2 0x301c1058105070a 0x1aac15389a698ef) (w 0x2f4c16a85070592 0x82c2898c770cfa 0x269e603836b18ea 0x1b24614835711d9))) (q (q (w 0x41c1f988d518b2 0xd741b1820b18ea 0x41e4d386ff180e 0xb4083853311b5) (w 0x41416a82c90d56 0x144c4d386ff18a6 0x41e603836b18ea 0x82c459c8b30209)) (q (w 0x2a42105c107180e 0x1bfc082838b0d8e 0x301c1ae81070416 0x1882083c2d718ea) (w 0x82e08385c107c6 0x140a1f1c8cf1049 0x23a417f83490932 0x126610285190a3a)))) (q (q (q (w 0xb0c24c8a2f18b9 0x1cfc28c851d040a 0xdfc1f989390416 0x1c2c1f183850e1a) (w 0xd2449083d48933 0x1c2c47482ff068a 0x9e401280cc8a33 0x23c09d8007015e)) (q (w 0xf5446282b9056e 0xd245a88c5b0fea 0x279438682f9068a 0x13aa012c9550e16) (w 0x9417f83230ece 0x313c161851918ba 0xfcc49c873f0932 0xf8c1c2870d06fe))) (q (q (w 0x1ec3b140258e16 0xf0424cc3d31546 0xdbc386838510c6 0x216c24c45198e16) (w 0x126638588630782 0xd24524818b089d 0x4dc0164767868a 0x96c12c8c67119f)) (q (w 0x24421349398416 0x1d4447189390dd2 0x1d4639f820b0e16 0x28e40488251084d) (w 0x1d443b382ff0dd2 0xe14105873f040a 0x1cfe38580250932 0x317446681dd0f51)))))))))) (q (q (q (q (q (w 0x158c16884150e82 0xbfc4948323063e 0x313c48c89570ec6 0xe144f28c730e7e) (w 0x146424c8c650726 0x82c385851f004a 0x82e38682c2804b 0x188a161c097084d)) (q (w 0x146608385c107c2 0x944ef85f30049 0x1d063c7802c8e7f 0x1d462b783e10abd) (w 0x15fa3b1c6bb0059 0x4b401687cd130a 0x15fa3b3c3e10262 0xec412d8259119e))) (q (q (w 0x3fc03a83ab095a 0xf842eb82050ece 0x146408381b70c6e 0x9439f8753020a) (w 0x9643e3407587a6 0xd5c3644767805a 0xda41f98363079e 0xb442f446c9804a)) (q (w 0x1d43648c4d058e 0xdac62c88a9074a 0x1d4c0828c5306ba 0x1d6012873f06d2) (w 0x18dc1f0876b0bad 0x33c28c8107036e 0xf84159876687c3 0x14cc1ea8507054e)))) (q (q (q (w 0x14643a980751562 0x1d44082836918a6 0x1d6012836b0e7e 0xf54153829907c1) (w 0x235425d8ab10a0e 0xd7439f810500ea 0x96012836906c6 0x41c2e083dd0c49)) (q (w 0x4dc355874080eb 0x5c2f380bd00c2 0x258c03a81070a26 0x1bfc53283110786) (w 0x9644678c6c87c3 0x157a12dc07504b6 0x2f21eec57107ba 0xf0c277801d0196))) (q (q (w 0xc445e989631336 0x146637f8a65020e 0xb417489790f95 0x5c3f5844905da) (w 0x9440658409017a 0x14641e184ef09d6 0x144c1888bd312c6 0x17a653286ff020e)) (q (w 0x1d6455899300e9 0x147428987cf1151 0x22ac20d835d04b6 0x1d3c1f986ff17a2) (w 0x9453283690cfa 0x18dc28c8aba8c6f 0x9453283f306d2 0x110c1f087ea8a33))))) (w 0xdac5e88bd30a06 0x1bfc28c83690cfa 0xf86012874f14ca 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,1094487969752801310),(18,133055605096543),(22,12885680192),(24,737845512785097024938428432422),(31,8707921672960638042284),(32,5050894461684005219644222358028427),(40,1002758937318736161087940681743),(52,932341339932188702),(54,118210789040295),(58,69521278119878286595448854),(67,64383048328715367900954771),(70,824245603697623184),(71,134700644655253),(84,6752197464743073595422),(85,968361341193633816),(96,963870386419859607),(97,16712081601),(100,11677712430),(109,122407096840658888262115334),(129,981886983952629915),(130,1736911),(131,1499231),(137,211686226661654545),(159,10994736881380184383498),(161,29922832695026112912244742),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,99515601338502),(173,194620672491619),(176,10847144907794660253702),(183,819750800968704134),(184,1035927981531660455),(185,1035923583082487942),(186,1035927981531652230),(199,10994736874783114616842),(200,921064265893571236389595021394),(204,74962034856206089942163545),(208,837765199746654346),(209,1053937981860438154),(210,130305752514731),(219,117660227911766),(223,34760712756848120325087279),(239,123616354697173141394046993),(241,819754099772031030),(247,8929151952371149299727),(248,8892294512816187121750),(249,128655343706227),(250,1085496718316085393),(251,7084382987553988771984),(252,1080969475564880016),(253,4280162589091381600311),(254,8855301946026721869968),(256,2028404386284037923462673126735878),(257,1117012568180719711),(259,2312442300355490579888528234397714),(261,74962330094201408012845262),(262,134704335896755),(266,837769598330101906),(267,1089973376620331187),(268,1089971177462849682),(269,131955691208848),(272,1049465171444646094),(274,132501754732559),(279,1080969473349263407),(282,35968457975834282608156703),(288,9187577560622870356153),(289,9187573052624995147950),(290,74962367014719950362837190),(291,136905506611381),(294,1094498968695120058),(301,981871588306313273),(308,133056343490679),(312,963853886832238615),(318,1116998273120780461),(319,56220806644811729128136760),(327,4501298320399858393117),(333,1058472916629209118),(334,1094498968963555515),(353,4243016880121228550169),(375,1121530460318908568),(391,1058432781837066270),(398,8486466158039661658246),(402,1049431081818857606),(407,14698496159),(415,599233709255209296722970951818),(417,64987511301573626892992576),(419,129207784546474),(434,16174973135),(435,14228775057),(449,12470512453668838203410),(467,1058432781971808286),(472,35063091947850996377903154),(491,1058466323049701515),(492,14630510679),(493,981897980142149678),(494,981871589849817104),(496,1117025763998285919),(497,128657559011534),(500,194621209395299),(501,136355885244595),(503,15705358563),(504,16242229475),(505,16242262243),(506,576522881690361904),(510,35969601890166022993207310),(511,544997684231815238),(513,4058752127206894788655),(531,517946396499173398),(533,1085494518957547689),(536,9150670557827942449320),(542,508942495712141337),(544,117660630597718),(552,1094498968963309715),(560,4722875450107925897233),(564,1053962723422486667),(576,1067423488015188072),(588,8670956118424430035039),(596,1040445326933483655),(599,118211795427475),(602,136905506594969),(619,123314861355260900778098742),(621,38690090875724456748654640),(623,299617156877488273996927934502),(627,1044962122311327951),(630,136905507012792),(642,128658296397871),(652,133056611729503),(660,14351864145614343323654),(661,544983387358937113),(662,963869287847886934),(663,14942159955973048975366),(664,14315123789751604543522),(665,1103511116020621519),(666,14499591230488700059682),(667,11031603344631304355874),(668,1117010367815278650),(669,80273610948675),(670,120410416038027),(673,711649014735487006),(675,1117010365936230430),(676,1035908187906162790),(678,1089951383434608754),(682,1080944184179867760),(683,810742502202245148),(684,1116972981198831736),(688,544971292731129894),(689,116009685147786),(704,684627416971264024),(719,1053922586415644778),(720,130306826453197),(734,47832447049754),(735,981880386882363438),(749,8966185102140568354862),(751,819735405792378934),(753,837749804301860922),(755,1040449725315235974),(756,5050919226832500246659682012364895),(758,927821796849270862),(759,1116992773750186014),(761,120410953367759),(762,508942495175229478),(763,1090000867430719627),(765,544965794837291033),(767,118211392749703),(768,133606502326483),(770,1053942376617959478),(775,981897978128883728),(776,1053955574717079606),(777,770176012641493006),(780,1116992773347090489),(830,1080983767940464735),(852,133605361377478),(853,864786795631353905),(854,131956832059503),(855,113813011112078),(856,136355549880488),(857,131956831797359),(858,4058499894839557218321),(859,576496490189807633),(860,50031738740758),(861,576522879072927761),(862,1094503917638443206),(863,576527277119373337),(864,508963937799643153),(865,4722897968105123438651),(866,481941791085092943),(867,129207314825423),(869,4058747597217511890986),(870,576522879072927791),(871,8855139778499468304443),(872,118210788794503),(873,128657491705979),(874,136354878636151),(875,131957100691567),(876,50031738740750),(877,127008022716551),(878,136353804632183),(879,136354878374007),(880,481917598943272974),(881,579412159856348615777823473678),(882,1094477525801844870),(883,4169459592354651783206),(884,14430052502),(885,36574359983911165934223398),(886,423368603623170062),(887,1121529913650462902),(888,16375980203),(889,1044962122311065775),(890,136905506832562),(891,132506923581642),(892,103914385440826),(893,12952387614),(894,963850593868234838),(895,119861130018911),(896,14228750535),(897,707150362641645626),(898,864771402066083904),(899,4722911454161839267857),(900,116561118085184),(901,117661569892447),(902,1974484),(903,118211728728214),(904,1117005969500332110),(905,963870386419589150),(906,9150548936445525671993),(907,1080977170870689822),(908,120406859243667),(909,16712097976),(910,120410953146515),(911,7084265876919165763648),(912,1117025761380720704),(913,1116998272918937664),(914,1089988770453708864),(915,136905506963634),(916,1094504467595583658),(917,1116998271308406814),(918,1094503917571096746),(919,136905641304297),(920,16712081592),(921,1117010363989803073),(922,16712098024),(923,136352327802993),(924,16711803068),(925,134156593365165),(926,4058639506978097152031),(929,120410617798795),(930,1080992564033478686),(931,1035941174596984862),(932,1053955573106466846),(933,8929061886975671803965),(934,927847083804196911),(935,1117012564959494239),(938,1089991520709894349),(939,1080983771161690207),(940,64079857665644473118539925),(941,118211795402899),(942,576527277119471671),(943,133056343752823),(944,131957100232815),(945,7084126247185554014225),(946,129206173802669),(948,4722911482202070384665),(949,517946946456313882),(950,118210788843655),(951,986406530055766216),(952,8596714223584733085734),(953,968390482010407062),(954,9150639008432972570679),(955,16175161461),(956,103912439291960),(957,97315369525304),(958,1116998270905163831),(959,9150639005139001606187),(960,16712098028),(961,120410617634975),(962,4353895502947090292758),(963,4722911482202070376473),(964,4058747597217444741134),(965,129207784136843),(966,1058466322848465038),(967,576527277119430704),(968,4722875450107657314321),(969,132506923581610),(970,133606770819279),(971,576496490391207965),(972,427877702687981597),(973,4722875450107925897263),(974,64685168688774481971634192),(975,16376537323),(976,7084261359569871495198),(977,36876591447815424003498039),(978,1067423488015188016),(979,986406529451647123),(981,4353683833214512390169),(982,4464643520833666670617),(983,15772000413),(984,4353949547791953354774),(985,1058470171474780360),(986,120410953179283),(987,1933493),(988,1998957),(989,1103514963975757970),(990,1540205),(991,103912439291952),(992,4464539943540130963473),(993,4722884457306845331515),(994,1058466323049865370),(995,508958989057720337),(996,16711852220),(997,1080959577744744497),(998,711652309847171095),(999,9039481123398356893752),(1000,986406530055757974),(1001,968389382498336903),(1002,355820107844632593),(1003,680108418610380838),(1004,8560329705972183711912),(1005,103915124400186),(1006,14698602703),(1007,128657491845258),(1008,5030631862444568640833098671931448),(1009,118211393167510),(1010,7084401006900703273116),(1011,14429773959),(1012,1094495120404332698),(1013,1040449725315760270),(1014,4464621031976145002543),(1015,133605092679827),(1016,118211594117267),(1017,7084382990303103352984),(1018,1121530463741853896),(1019,981897980679020598),(1020,981897978665754648),(1021,8043600130098720235574),(1022,73148867577800420365009042),(1023,576496490458243089),(1024,1080983771698561119),(1025,133605361377430),(1026,129207314784410),(1027,133605361361050),(1028,576496490391142429),(1029,67624327675960),(1030,136905573867689),(1031,16712106153),(1032,6715263390866586460175),(1033,6715398548333900587023),(1034,8855405545311429419120),(1035,569517102465524759047630012510),(1036,6973675491067398676618),(1037,47830836396057),(1038,124807925784691),(1039,15503794342),(1040,1099011915513651410),(1041,1999021),(1042,1053962723422486732),(1043,4501415413990170116127),(1044,98968060395688),(1045,66524816048184),(1046,131955691208861),(1047,576522879072960559),(1048,47830836387854),(1049,423370802646458390),(1050,64987548258139110620332170),(1051,1040449725517127830),(1052,69520835262927376313204783),(1053,136904768413865),(1054,4722915988552020713566),(1055,129207784661197),(1056,129207784562893),(1057,423381797762678801),(1058,3468253628474060939289),(1059,1035946125889749192),(1060,16376537293),(1061,123615100291544634567647238),(1062,1121523859154542640),(1063,8670987639222433071242),(1064,15772262588),(1065,15906537672),(1066,136905574195437),(1067,14428987415),(1068,136904701305001),(1069,129207314825421),(1070,1094503917571203285),(1071,1121530456224309296),(1072,1121529914053157077),(1073,14430126215),(1074,927841586246377526),(1075,136905573720243),(1076,15772262570),(1077,136904701657257),(1078,495439394686361617),(1079,1089999766509469807),(1080,1121529913046130869),(1081,136905305669845),(1082,8560329705974331457736),(1083,1040455772629491847),(1084,7600878300365559554063),(1085,136905574195431),(1086,4722911481653858386011),(1087,1085496717980852429),(1088,391843957598208031),(1089,16712106177),(1090,120410818969754),(1091,8707921672962785788108),(1092,16309387477),(1093,14228742344),(1094,127008023134415),(1095,120410281861259),(1096,576496490122706969),(1097,4464621024826768957457),(1098,15839223965),(1099,136905573802167),(1100,136905372819625),(1101,43432789884945),(1102,4722915982503632887863),(1103,4746623651378383114372056873435162),(1104,117109666349102),(1105,133605831123122),(1106,9187437931435053817904),(1107,73148646149317541506957516),(1108,134156526633164),(1109,1035947771666677855),(1110,134156123758796),(1111,100067302621214),(1112,14698561695),(1113,133606166683855),(1114,1098948685406781544),(1115,1053937981860438159),(1116,4722915988552020639799),(1117,8633913996085943459883),(1118,9150404801458388541468),(1119,932356186829086859),(1120,409875396927135769),(1121,134149009055800),(1122,15839273147),(1123,47832447049742),(1124,8670987639222433144970),(1125,4722897968105995878459),(1126,927828394320977935),(1128,133605361377485),(1129,8375371313497647243346),(1130,1121528264315732168),(1131,1482931),(1132,75264192109763250392547383),(1133,134149009055792),(1134,959382727697113136),(1135,8892389113699881304268),(1136,136905037021384),(1137,1117025764267163848),(1138,14698561563),(1139,1089990971021189321),(1140,1121523315976626377),(1141,4722884457307113766999),(1142,14698496147),(1143,797207510909460535),(1144,1121529913046163637),(1145,85217990074399),(1146,16175161525),(1147,136355684122836),(1148,118211594018951),(1149,1089990971021230278),(1150,1089998118048161993),(1151,1085494518957547718),(1152,1085494518957662409),(1153,127008022913159),(1154,132506923376816),(1155,133605092925590),(1156,1094504467595583690),(1157,133605831139541),(1158,133605830860978),(1159,1094503917570941109),(1160,1085496717980950733),(1161,851282595832750218),(1162,8966104026352293486731),(1163,129207314366603),(1164,129207314636939),(1165,1058470171944501387),(1166,129207784661131),(1167,127008761258150),(1168,15839223963),(1169,103916265013313),(1170,1067481768171782315),(1171,127008022642823),(1173,14430126281),(1174,133605830910133),(1175,1089991520709935306),(1176,1090000317138518221),(1177,4722897966455855734831),(1178,133055538454729),(1179,986403772953976863),(1181,136355684163789),(1182,986336152720433183),(1183,4501275802401184669725),(1184,1121529913046376658),(1185,133605092409491),(1186,15772237997),(1187,136904768495769),(1188,409875398806396959),(1189,1121528813870399662),(1190,8486488680436583743688),(1191,75264192600716640523985070),(1192,15839223981),(1193,15772115117),(1194,16711639221),(1195,129207314784443),(1196,851282596369686674),(1197,1085497268072095913),(1198,133604757094517),(1199,1040455772629557383),(1200,1044962121035997319),(1202,1044962120431968425),(1203,136904768299161),(1204,136904701190297),(1205,50029859676174),(1206,1094492920844198035),(1207,16711614645),(1208,16712007873),(1209,16308994229),(1210,409870998880624657),(1211,2040049),(1213,118210788909194),(1214,36876296263881447094837295),(1215,9150670557827942441133),(1216,576496490458308633),(1217,3505174140419878133785),(1219,98416425255046),(1220,134703866249397),(1221,8966135548799832473746),(1222,1094498968963571890),(1223,73450582456316567458594962),(1224,8523413684433464967302),(1226,61357486846451205206925359),(1227,68611041800172174246895671),(1228,56630687948814),(1229,1040455773166624934),(1230,10671087680),(1231,7342335626572483805222),(1232,1040449725651321031),(1233,69823804979453883109982342),(1234,1058470171944542378),(1236,8855274904080005603375),(1237,4722875425365357355033),(1238,127008023109782),(1239,128107534688406),(1240,4058639506978097119249),(1241,517946396499173414),(1242,4169459592354651783182),(1243,71335294236765365886902286),(1244,16712114383),(1245,1094495119666118810),(1246,1121528813870399654),(1247,43433863667734),(1248,7600896314770914394139),(1249,8855274911783164182555),(1250,1085496717980688557),(1251,7600923311624432263215),(1252,7600923336362504347663),(1253,1089970077414260850),(1254,837768498281513018),(1255,810742502202261534),(1256,864790096045736000),(1257,8523413693231168536710),(1258,1094503917571063974),(1259,8486466157489234174016),(1260,1094503917638443174),(1261,129207784399021),(1262,132506923630768),(1263,120410953375951),(1264,136905507045564),(1265,7933045807683017572498),(1266,1736849),(1267,1085496717980590253),(1268,129207314391179),(1269,576522881690107951),(1270,127558852821193),(1271,1089990967195295774),(1272,1121528814205984944),(1273,4722911481653657034831),(1274,7490215850328657715346),(1275,136905036882101),(1276,1121528809910419486),(1277,16711622837),(1278,16712114417),(1279,134156593750204),(1280,2039989),(1281,75264635322574957832405161),(1282,8043492043707663343646),(1283,16174973073),(1284,120410617634973),(1285,130305551204533),(1286,1121523315976298665),(1287,508950193568473105),(1288,62126769504303),(1289,837756402579759239),(1290,1044962118284271751),(1291,129207314800794),(1292,9150666051479267508390),(1293,106113475526672),(1294,391843957598109727),(1295,1116991675178483832),(1296,8671005660219421343883),(1297,9150688575523980214422),(1298,6715326496793754263686),(1299,132506923311291),(1300,16174776493),(1301,124806650757288),(1302,98967590600871),(1304,133605361377415),(1305,120410080764061),(1306,8855473107551103574127),(1307,16711852216),(1308,16711753912),(1309,4722875446807444709393),(1310,8855148803289835233310),(1311,69823804974949733793865862),(1312,1094506661450473502),(1313,1040418382992457758),(1314,1121521114201645228),(1315,810742502202212376),(1317,8633913994994351669371),(1318,98967590625448),(1319,927840490828922958),(1320,8486430115490425069607),(1321,711654509138894875),(1322,132505379864764),(1323,981870484633411611),(1324,136902889504952),(1325,8043483029360240484366),(1326,75264524642109965081100456),(1327,4058499894839288782865),(1328,486447588594638895),(1329,481918149437243418),(1330,119860593147999),(1331,6862891406993494630427),(1332,7896044219949998620695),(1333,963870386016215063),(1334,1035926881885814886),(1335,4665414770292381391469059561095215),(1336,3947868970543292342289),(1337,9150620988537844391975),(1338,133605361377481),(1339,133605361377434),(1340,4058639521273291726862),(1341,355810761995796494),(1342,6973445782741283438639),(1343,544997681681260569),(1344,968367938397724810),(1345,355810761995763743),(1346,423364205576634385),(1347,133055269232695),(1348,128656685785135),(1349,136355549028417),(1350,9187406391946964574286),(1351,118211594313875),(1352,1094506666551582924),(1353,136355683942519),(1354,539804123671036396590739341359),(1355,78621188775967),(1356,7895918079570966880271),(1357,1058470171944280203),(1358,833236304170287152),(1359,851250702679736368),(1360,101712409403439),(1361,986403780941152395),(1362,1053959973032124502),(1363,129207314800787),(1364,74961296887361746305032252),(1365,8523188491806907154567),(1366,129206509478058),(1367,1062978719374221482),(1369,8966135553199758000274),(1370,391856601981771793),(1371,117570471175457090184601610),(1372,4722902446963457187863),(1373,136905305669839),(1374,1085496718316142761),(1375,16712097980),(1376,66524816007216),(1377,576522881958797360),(1378,544971292731105297),(1379,73450139612844565790900281),(1380,129206844981436),(1381,16712097961),(1382,62126769504304),(1383,1089988770051088470),(1384,3984978655114472939567),(1385,8670987648569691291822),(1386,1121523314298642585),(1387,58035154604911210055196703),(1388,83019235287071),(1389,136905641304271),(1390,1121529913650503862),(1391,16175161532),(1392,122406174417886809864421391),(1393,16309199036),(1394,132505513148432),(1395,531476438915244054),(1396,9187573052623585460403),(1397,7896026205551489368087),(1398,16309428459),(1399,963876435343433751),(1400,16443662543),(1401,136902688047273),(1402,75264524664632913973436616),(1403,1089984372004577358),(1404,6752197464743073595478),(1405,8744301688622559010863),(1406,16711647413),(1407,4722911480553876619311),(1408,409871000759820319),(1409,9187559539075454533801),(1410,1121528813870096557),(1411,391856601981902879),(1412,75262421222333824683884594),(1413,1080983764786307162),(1414,131955220668523),(1415,553978492321456153),(1416,126457662529583),(1417,1121523314097201318),(1418,126458199982199),(1419,16711590041),(1420,133056612221051),(1421,524942193886234021699280584840),(1422,463901001410535438),(1423,544997681681326127),(1424,1089999766509543502),(1425,8855256872091256086542),(1426,1053962173397557326),(1427,131955220668463),(1428,9150404794861318774800),(1429,74960116079538558556667951),(1430,8855256872091256086554),(1431,1062978719373934731),(1432,7600923328665922953231),(1433,7084252335878411902990),(1434,8855419025868774957083),(1435,391845606865494045),(1436,711631420401696798),(1437,409860004838105105),(1438,8043645142454151405582),(1439,65894058092349051996995631),(1440,136905372786872),(1441,8043744286519219970071),(1442,1094506666081501295),(1443,6863008500583537827867),(1444,8043618165941666365563),(1445,3947895998188370518033),(1446,3800385093794521276447),(1447,1117025762320244814),(1449,62126769537071),(1450,4464575972337149952047),(1451,1089999763288317982),(1452,8634098644228005576842),(1453,1080992568060108912),(1454,9150512902143969075257),(1455,16174653597),(1456,1117019162029252638),(1457,1080962878159519856),(1458,864795036599402524),(1459,614076294640081489210523762752),(1460,864793391291850816),(1461,98967926169768),(1462,8929043885775195013239),(1463,1089971175985963038),(1464,126456051982451),(1465,133056611958907),(1466,1089999767046414422),(1467,16174817453),(1468,1053955574985613390),(1469,136905506693288),(1470,1117012566570098778),(1471,1117021362931589240),(1472,1053944577990287390),(1473,1117021365079072888),(1474,1035947769317908582),(1475,355816808235900945),(1476,1053944579600900150),(1477,8855491099955487432747),(1478,7600896314764337471503),(1479,1089973375009251358),(1480,8043618171433854951438),(1481,981886983952359454),(1482,1116994974384054330),(1483,1117010369157455950),(1484,8670956114573656211590),(1485,133055538217083),(1486,981886983549706264),(1487,1117024661198004336),(1488,1035927980054863896),(1489,1089990966792642584),(1490,981886985562972214),(1491,981883686357368922),(1492,1085496718316282025),(1493,8855473044873370263623),(1494,391856601444900889),(1495,16711606453),(1496,1094503917571096749),(1497,9150548929847785488503),(1498,1117024663345487984),(1499,391839008185065489),(1500,133605092925618),(1501,65894058065276869248540694),(1502,9187573047673702678696),(1503,1080992565912625264),(1504,8892389113697733558444),(1505,1053968769125146726),(1506,1117019163908300858),(1507,65893320006362736516915222),(1508,1022435325195247754),(1509,136355684073591),(1510,1089997567486255182),(1511,1117025758159495184),(1512,9150666051479267893455),(1513,9039994594235728453839),(1514,1058470170803527819),(1515,981897980947685454),(1516,120410282090635),(1517,74961924180243597642252408),(1518,8043483029360240484374),(1519,8670987639219748421766),(1520,963857189662777374),(1521,1080990368768385136),(1522,1035945572509343772),(1523,130304208887976),(1524,9039985589235564060816),(1525,1089973374069727248),(1526,1089973374606598168),(1527,1053944577587634200),(1528,981886983012835344),(1529,963835197752107030),(1530,981871590654828571),(1531,8486484144393913065499),(1532,1089999768120082543),(1533,391856600371109905),(1534,1053968769125048378),(1535,1053968771272532058),(1536,8633724803119682150415),(1537,8966153568148090634440),(1538,133605361377482),(1540,83018429882399),(1541,128658297176175),(1542,1035947773545898086),(1543,1080990366889271354),(1544,8929061900173704495227),(1545,1035930177131929702),(1546,1080966173405634672),(1547,1090003063702249584),(1548,1116994970424639603),(1549,1117025760978100344),(1550,1117024664419237999),(1551,8966176086146227060875),(1552,120410953343115),(1553,8855473063568490938479),(1554,981890280138301504),(1555,1089990970416521294),(1557,1089999765570019392),(1558,981890284366291008),(1559,70730646936120298371702907),(1560,927843786075037774),(1561,1049465170840576134),(1562,1080983769819603056),(1563,1053968769527701568),(1564,1085496717980680366),(1565,8892389113697934983342),(1566,1035941176476033082),(1567,1089999762885664792),(1568,1089999768120156262),(1569,1053968767246000158),(1570,8486466158036507517062),(1571,7084401006901038776476),(1572,133605830647955),(1573,1094495120404177043),(1576,133605361344719),(1578,1098983874678390940),(1579,9187573028982407725212),(1581,14228717756),(1583,599234011486632664189098901639),(1584,16375849115),(1585,118211393020039),(1588,38689795687284131567771695),(1589,1085494518219350199),(1591,9187573055373639852232),(1592,133605092876438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x106c28f85131169 0x19f43a783e11156 0x1f3c0128a6506d2 0x96c1f088ab0836) (w 0x19f428e85130e9e 0xf860128a6506d2 0xdac1f085e91575 0x94532851906d2)) (q (w 0xe442f983e2804b 0x1f3457543e1804a 0x14761b487948a33 0xf8601283e10e16) (w 0x941c886c70931 0x3144363449987c2 0xf8424c870b0a3f 0x96c3a743e1804a))) (q (q (w 0x4141c3888d18de 0x29941b483630dfe 0xf7212dc3e1004a 0xf761f08a6506d6) (w 0xf7428982cb0ec5 0x223412d80750b7e 0x31c433e83870122 0x1bfc5328369020a)) (q (w 0x1d5a012c02507c2 0x4741e940758f8e 0x209212dc0250782 0x18d21eec2fd0716) (w 0x2d5434b43e19306 0xb6401244998c56 0x17a605989428b7f 0x922f9c2d3036d)))) (q (q (q (w 0x41c0db863785a6 0x1f041ed467d87b2 0x1b264c1864087b7 0x16aa37fc0f7122d) (w 0x1852385c5ad07be 0x186417444998932 0x1cfe4d086a88c2b 0x41c31183df0c41)) (q (w 0x16341ef858e8e83 0x94189876c8e9f 0x203c3f984a48ea3 0xf7c1f0475389de) (w 0xf7e3a08107036e 0xf86385874f05a6 0x4a401685bf07b5 0x1fdc012837b0c1e))) (q (q (w 0x1f1a101c203020e 0x4a4307802d0efa 0x1fdc0128125024e 0x80e1018757020e) (w 0x921edc6db0049 0xe1c42345bf824a 0x12c41778abe8e83 0xbbc42a850a8eaf)) (q (w 0xbbe083870d0976 0x183c016825700ea 0x16fc3fc81270252 0x41c3fb80250406) (w 0x80e094802480eb 0x41c31586c90b69 0x94091807506d2 0x15744c185668a17))))) (q (q (q (q (w 0xdac28982e903ce 0x142c012812300ea 0x18bc44985648c1f 0xdac083850b0c1e) (w 0x1e642be450b80ea 0x186431b850b0b0e 0x9409181070b7e 0x1552285c025133a)) (q (w 0x268a078c0f101ea 0x41c45983f305b2 0x3d603a8751004a 0x94307c1210781) (w 0xd8c07a87f5074a 0x1d4285810506d2 0x142e1a0835a81eb 0x82a07ac0f50cf9))) (q (q (w 0x3d41f18391070a 0x82c3ee80f48417 0x19f609080248417 0x9ec1ed842f09e1) (w 0x8b4162815502a2 0x223c07c85090a06 0x1c3c46a83d50692 0x86c1c9867d0dd2)) (q (w 0x48c09382ef07c6 0x82c3ee85bf0406 0x82e07a8025020e 0xb4091812507c1) (w 0x8b610580250406 0x18ac01282591339 0x1902177c10706d2 0x3e432043db85a6)))) (q (q (q (w 0xe941d883d3040a 0x22a417786a3095a 0x1a9431582ff0a3a 0x3d401281070cfe) (w 0xd8c1b4835d0416 0x186413f42ef845a 0xb4091812501f2 0x4141d2820307a6)) (q (w 0xda41b582ef1152 0x94083822d06ba 0x95c3e340f581ea 0x1c2c1ef802c845b) (w 0x1d3c01281230252 0xd8c46a420b8416 0x3d607a835d06d2 0x49407a86370415))) (q (q (w 0xf7c38540f5804a 0x9fe09180248417 0xf52177c3150f19 0x47c090825b0fa2) (w 0x82c3a7425b804a 0xb34169825b005a 0x49403a827f004a 0x23741e04075804a)) (q (w 0xb408287cb0242 0x9428982cd05b2 0x82e03a836b06d2 0x188c101822d0059) (w 0xdac2b783691002 0x4942c7810700ea 0xb61ec820b004a 0x1d40168335065d)))))) (q (q (q (q (q (w 0x18a2012c02501ea 0x9445c402d8992 0x3d6012852080eb 0x1a72083c77d0c39) (w 0x29ea101cb0d08de 0x5c1e1420b831a 0x2f7212dc01b045b 0x25c421427f804a)) (q (w 0x4b409785870ace 0x1314337432f804a 0x945b343b18cee 0xb601686a087b3) (w 0x19421efc0970d71 0x1cf21f0c64908ea 0x11e432743e3831a 0x134c31245138c92))) (q (q (w 0x16fe214883a8b1f 0x18de32b84c50c9d 0x80e58682030ce1 0x188233ec89b0af5) (w 0x128a364c66f09a6 0x18aa203c4eb080e 0x1482385c69709a6 0x134c07a45218d92)) (q (w 0x163e2c786868d93 0x1cf632485250ced 0x1d3e34785250c99 0x1cde39b8a8b0ca5) (w 0x1d460128b010191 0x4523b1c30d0da1 0x943614115804a 0x1d9e04881148d87)))) (q (q (q (w 0x1752120c4b10481 0x4523b6c5d90a46 0x1b3c329477d812e 0x233411781c48d9f) (w 0x1e6654789e28f2b 0x45a3d4c0cf1135 0x58c5894117804a 0xc5c0b584168f83)) (q (w 0x1f1e0bd841482d7 0x14823e7c0cf022d 0x9441c4521804a 0x1a5c0af862a8fa3) (w 0x1fce02a81168fbb 0x1bb23fbc0251085 0x8bc4d846ed804a 0x25c4df47f98ad2))) (q (q (w 0x165427d85909003 0x181630286249073 0x174a421c89b0ac9 0x28ac5de4855940a) (w 0x1f865e287e09127 0x22ae26484cf0d4d 0x22ac31684c30c5d 0x19dc23a86a09167)) (q (w 0x4660128118916b 0x46a1d9c0250765 0x941db411b804a 0xee601283b8876f) (w 0xf2a1dac0250769 0x941a843cb804a 0xd4e012835286a3 0xd521a7c025069d))))) (q (q (q (q (w 0x944194355804a 0x2276012889c9067 0x1f0a43ec02510f9 0x9406447c3804a) (w 0x22e601288ea8193 0x296a465c0251195 0x9442248cf804a 0x23760128932908b)) (q (w 0x2a12475c02515cd 0x9441e4917804a 0x24a60128a94907b 0x205a499c025178d) (w 0x945dd4817804a 0x258e0128bf29273 0x272a012c025113d 0x203c27785070452))) (q (q (w 0x118c23282ff0976 0x45a44fc4bb0a06 0xbec44f497981a6 0x29ac28c85c0913f) (w 0x186a4c1c3b50a33 0x26c1db498594de 0x26761bf83b49327 0xee24d1c5190231)) (q (w 0x24408c49a78606 0x28164678b909363 0xf3c517c32706a1 0xdbc24488869493) (w 0x45435c8a6694b7 0x299e16481b694cb 0x15ba537c2cb0191 0x1e242e84a7b9532)))) (q (q (q (w 0x2a1c5e98882950b 0x220e455823104d2 0xcd41f9897b1335 0x7440644a8b8622) (w 0x1a8c17481d303b6 0x95c1f98449083a 0x19542cc8417082a 0x220c0578017003a)) (q (w 0x143c0018a8b0bfe 0x9a454383111156 0xdac2bc48838462 0x143c24386a303ce) (w 0xfcc27384190a36 0x22ac5e9887b0d46 0x2a1c44185e70672 0x175a273c23104d2))) (q (q (w 0xcdc2734a8f85b2 0x2a1c11882690bce 0xcdc54544e79106 0xfcc16589909517) (w 0x139c32a85e70672 0x9a454383111106 0x24448b44e78462 0x185c5b785790786)) (q (w 0xc4445f805f00b2 0x8c413484e70fd6 0x96c2f3405f950e 0x139c3f5805f1107) (w 0x17e1188269150e 0x2842273c30106a5 0x15e254ac1db046a 0x4cc28d850f0f22))))))) (q (q (q (q (q (q (w 0x2d0435189470832 0x22ac118826904ee 0x2ae4419413394de 0x190c28785b70e96) (w 0x139e27383c284ef 0x195413bc2d104ed 0x1e460968a8f0266 0x2db422d877b13e1)) (q (w 0x2974115825107e6 0x2a54351887b1682 0x1e4430b812516de 0x8c4134850f12d2) (w 0x1954455805f0cea 0x215c1a941338266 0x1e4616c80c88ef7 0x32242bc7f70af1))) (q (q (w 0xa9c417494785a2 0x19d40978856951f 0x4cc2cc809700be 0x26fc30b427784ee) (w 0x17c33a827710af 0x9de0998599012e 0x2dba54cc50f05d1 0x9ea13bc23104ee)) (q (w 0x3543be422b8456 0x19d416588569563 0x4cc2cc809700be 0x8c45b782770caa) (w 0x195421e861680bf 0x4cc2cc82cd05b2 0x27f443d413380be 0x9a409986a304ef)))) (q (q (q (w 0x1c32099c2311156 0x1d9c1e04269913e 0x55c0c38b1a90af 0x13bc278842f074a) (w 0x9bc00487e30782 0x96c09d806b0162 0x18b41b582d50592 0x225a3f1c2690266)) (q (w 0x2c409d8105074a 0x223444183c300b2 0x4cc31687e30622 0x2f4c44b813a80b3) (w 0x26b454580b106d6 0x164099862d0fd6 0xf04058808c80b3 0xd8c08287f5074a))) (q (q (w 0x16413481330c5a 0x33c08a405986d6 0x1f8e1348aba811b 0x4143f188a51119) (w 0x4bc32a857903ce 0x1a8c28780590262 0xb54064405984d2 0x4cc164862c8fc7)) (q (w 0x18b4167874a9107 0x20bc3f148978266 0x220c32a8897113f 0x1a8c099862d0a1e) (w 0xb54316489784d2 0x245c30b48a58266 0x16642bc8099114a 0x1a0444b812d025e))))) (q (q (q (q (w 0x1b0202cc5d700b2 0x166413784f10832 0x4cc3168579175a 0x16433a82690d46) (w 0x2eb42cc48978bae 0x16433a8897026a 0x71244bc6810bae 0x41808a790066)) (q (w 0x24404a80930786 0x602a851b0232 0x86c20587590199 0x4d427883c30056) (w 0x166456a80b104de 0x19d42fe86650002 0x9a435181db00b2 0xfec26c83ad09ae))) (q (q (w 0x4cc31688591206 0x2132000c8970bae 0x4bc2bc86c10832 0x1a8c28781db0002) (w 0x1f8c02c867504d2 0x1952000c1330c5a 0x4cc31680010592 0x28ec4f285788003)) (q (w 0x13c420c8221074a 0x9a4351850f09de 0x16433a80010ebe 0x1a8c28781db153a) (w 0xa9c441865504d2 0xae099862d0fc6 0x8841d28a3918b5 0x1d7c02c84ef09e2)))) (q (q (q (w 0x1fda015c02b0002 0xddc37485790122 0x279435d85788067 0xcc42387f5074a) (w 0x220c32a802b04a2 0x16433a80010ebe 0x9a4351850f0bae 0x4cc16b862c8003)) (q (w 0xd241be40018002 0x1adc30b402b8a12 0x1a9c38385988067 0x19545e782d50c2e) (w 0x18b428780010592 0x20242db40598266 0x185c0ec8059025a 0x2f3c16782d50c86))) (q (q (w 0x143c00082c90caa 0x166202cc1330c5a 0x195402c81350d7e 0x4cc316850f0592) (w 0x1a8a000c0010d4e 0x185c00081db06f6 0xb2432a805905aa 0x1d6a000c1330c5a)) (q (w 0xb3c3164059816a 0x25602a87e28127 0x832099c05506a5 0x836277824f059e) (w 0x2fa26bc9af085d 0x20da383c0030012 0x11944e547598726 0x20de25d887a8eb7)))))) (q (q (q (q (q (w 0x1a02426c2510d6d 0x11c407a487b935a 0x225e23e80f49107 0x3d2452c0550235) (w 0x433a88ab88de 0x1a7c23580f4935f 0x2a2e293888293fb 0x195254ec2d30bad)) (q (w 0x1fcc33a4ab9858e 0xe1441f82fe95ab 0x15453c4ae7879e 0x10dc4db869e95d7) (w 0x407a8455064e 0x26de2378351090a 0x221c4e58abd07e1 0x14241b682b5056e))) (q (q (w 0x15e4351845706e6 0x2c640e981d903b6 0x19c2a64b0d9736 0x2c6e07c83d49627) (w 0xd523efc7df06b5 0x13dc07a4355864e 0xde41b988e096a3 0x2d563fb856886f3)) (q (w 0x2d9607080d516c9 0x2d9e287850d0929 0x3225b7c9f90bb1 0xca41e54b918fe6) (w 0x191429286309777 0x195429286a6977b 0x2f3e1b48736978f 0x19525e9c4bb09d5)))) (q (q (q (w 0x9ea5eec6a30a4e 0x9cc5264bf385ae 0x8144404c0784f2 0x2d8c29389d09103) (w 0xb643c280c89853 0x31361148c288f0b 0x30a2627c9450a0e 0x13bc411822906d2)) (q (w 0x41425d8507101e 0x14943284bcf979e 0x14942c44c518d42 0x1b643954c538b36) (w 0x2d9e1f38b6698b3 0x31762dc85250b4d 0x35c070872b0246 0x1904293863098cb))) (q (q (w 0x16d429385a698cf 0x1934293868a98db 0x175429385c498e7 0x165c293858898eb) (w 0x192c293867e98ef 0x1cce399864a98f3 0x2ef263dcb3106a1 0x18640834a6194c2)) (q (w 0x1866156876a820f 0x31f631785250c39 0x31fe34d85250c9d 0x1a5a640c2d50c55) (w 0x18aa641c64f0a4e 0x149c3394c8585ae 0x31da643cbcf0c92 0x203c6274c899182))))) (q (q (q (q (w 0x4d46444c4f89de 0x15a2644c12f18da 0x31da645cc8912ea 0x322c636812d1062) (w 0x322664485690092 0x354644885718f1 0x313e627873690af 0x27444f289690275)) (q (w 0x251462784bd0976 0x226c2b44c8b8e6e 0x354647c9e5191b 0xf2c1938c8a9923) (w 0xf245e7850d004a 0x215c1bf8c9110e6 0x1cdc088810901aa 0x31b40978c8c804b))) (q (q (w 0x24d462d4109804a 0x20b40848b65157e 0x322463c802518da 0x9639b8bcf0792) (w 0x14444f2886d0ad1 0x203c6264109864e 0x12ec442882309de 0x31cc1ea87370212)) (q (w 0x24d60468857804a 0x86c38d8109125d 0x162430e813504de 0x31e449a80990146) (w 0x946398737179e 0xf3c1c28c8e8213 0x215c067802518e6 0xd0c1e049358212)))) (q (q (q (w 0x42449a803d079a 0x960128c7310ae 0x42601282d918e9 0xc9c0848c7b0191) (w 0x31d40938bcf0a22 0x14442734109804a 0x2cc408483d5023a 0x31d40938bcf0192)) (q (w 0x91c62b4343804a 0xd0a273c7370eae 0x2c6c273892f05b2 0x494093821b0212) (w 0x9463a8bcf0246 0xd4c59887908213 0xc041a1cbcf0a22 0x49c3ab821b11f6))) (q (q (w 0x9463a8bcf024a 0x31d416b87370212 0xb5c63a44e7804a 0x7ea49ac02510af) (w 0xb4c2818c67095a 0x9463a8bdd0c3a 0x31e449a81090c9a 0x1f1c5f9410989ce)) (q (w 0xc7c51c84eb097a 0x2f3c1be81250846 0xd240128c750e6e 0xd0e4eb83428f8f) (w 0x31d45e781090f8e 0xd0a084c4e7004a 0xd0e0128c75179e 0x23543e3c3490a05)))))))) (q (q (q (q (q (q (q (w 0x12c41a182410846 0x1cdc084871b0e6a 0x9463a812709ce 0x15dc4ba8c6c804b) (w 0x49409a812d18ea 0x42663980250a4e 0x42463b8bfb18e9 0x90601285270aee)) (q (w 0x1d5c25681fb17b9 0xb5c6278c670c56 0xc9c194869d05a6 0x31cc01285270e6e) (w 0x12c1a843438212 0x14441a182d90192 0x90401285270aee 0x31d44608c6c8483))) (q (q (w 0x31cc1208127025e 0x1e42120c10918ee 0x31d41a1c3530096 0xd0e288834289cf) (w 0x43c07082b918cd 0xd0c63a813b1136 0x1e041ce80790106 0xf041be83490696)) (q (w 0x42463987370dd2 0x149c2bb82410cfe 0x1e65e7821b004a 0x1e404887f709cd) (w 0x9429385110aee 0x141c15b8c2880f3 0x30a2087c73712aa 0x140c46a822908be)))) (q (q (q (w 0x13bc40787370a0e 0xddc1b889e50976 0x6e461443438e6e 0x2afc3ab824704da) (w 0xc0447d871b0f02 0x19fc1a1821b00f2 0x1cdc5e781090482 0x10203cc0250a4e)) (q (w 0x30a42aa882309d2 0x1cdc05c82650176 0x215a020c0cb13ca 0x1c3c1ea80cf1136) (w 0x27942bb871d0082 0x10603c80250a4e 0x1c3c084c7a907a9 0x9ec09280cb18ea))) (q (q (w 0x149c4f285770082 0x1cdc03c89fb004a 0x31d44e18b2c8083 0x90639b812504de) (w 0x4ec16c87cb05c1 0x31b463382ad0482 0xd1445387af12a6 0x12c40208c79125e)) (q (w 0x9444fd8c291046 0x279403c8737179e 0x1552020c0250a4e 0x31d2120c88f0db6) (w 0x24bc06782411136 0x10bc1a283d511da 0x1c6c2788a3906fa 0x1e439b8bcf0082))))) (q (q (q (q (w 0x9429389e50aee 0x334057814e8083 0x24bc162808f17b2 0xd1428483d511da) (w 0x28e40c3837d0692 0x2f3c096827909e2 0x203c258815502ae 0x1ba4015408f8e6e)) (q (w 0xf5458d811d058a 0x484387402b979e 0x5540ab813b0056 0x28ba015c9e5011e) (w 0x48c63a81090092 0x15dc03c85110056 0x104012852713ca 0x1fdc3c28c748057))) (q (q (w 0x18ac20a809b1906 0x28e441d825102f6 0xd1417f831f0646 0x31dc0158c79125e) (w 0x10440784b1011e 0x1cdc28789e50aee 0x9603c80250a4e 0x13bc407810f188d)) (q (w 0x20b425d85071046 0x9639b8bcf004a 0xdfc169860f0881 0x884275402b8702) (w 0x31941698bbc8083 0x1dc46b808a80f3 0x1c3425b83ab094e 0x25dc5e38123024a)))) (q (q (q (w 0xae012837f0056 0x25dc03bc8b10e9d 0xae012837f0056 0x22e23184571049) (w 0x23e5e9870d0049 0x140a084c0250912 0x94084808f0e5e 0x2f3c1d68874811f)) (q (w 0x3241698a608213 0x1154194808f05b2 0x943cf850318a2 0x1e2087c08f0e9e) (w 0xac28683cb011e 0x23c3a78c510652 0x1e446988de80f3 0xac5e7850f0a1a))) (q (q (w 0x94047848f1276 0xb8203cc10f095a 0x644063855303be 0x87c32b859b0af6) (w 0xecc24d84dd0282 0xf9c5b383f90772 0xac287850d0606 0xae0478125024e)) (q (w 0x1224015810918fd 0x1ccc1538c5107e6 0xe14283879f0a06 0x1c341ba83a1074a) (w 0x123c03c83c900ee 0x1d3a015c025011e 0x47c1ba89bb15a2 0xb6406482d3177a)))))) (q (q (q (q (q (w 0x1154047802b178e 0x1c34444802508c6 0x23c0158bc7004a 0x1e61f68c3880ef) (w 0xb6403c807718a1 0xac5e3802505a6 0x1b143994077811e 0x1c341ee890b0e9e)) (q (w 0xac5e38025179e 0xfbc0478c5118fe 0xac5e38aed00ee 0x15ea015c025011e) (w 0xac395837b0fee 0x31f46298097004a 0x2d5203bc02b0e56 0x9403b852506f6))) (q (q (w 0x1cac63e8c53012e 0x25ac3a740778056 0x1e6015872b0092 0x1e4063c3851491) (w 0x169c02480798e1a 0xac39585110ad2 0x4260128135025a 0x4b42dc851100f1)) (q (w 0x424292857b0092 0xac3958025026a 0x4261d2879e80f3 0xac1678c591779) (w 0x15a203bc07900ee 0x1422087c57b0a4a 0xe141e9808b0216 0x43c02480770e9e)))) (q (q (q (w 0x1e4386837b0276 0x94015872b179e 0xac3e7872a80ef 0x22e51783d480f3) (w 0x317203cc51100f2 0x25ac04c8c53025a 0x1cac03c874f0232 0x1de03b87330056)) (q (w 0x1dc024837b021d 0x23c01580250e56 0xae22b8af4804b 0x1cd4435889907e5) (w 0x25dc39e40778852 0x960128c87179e 0x11c08b407981ea 0x9fc5328638811f))) (q (q (w 0x112c1a28886821f 0x9443bc873a823b 0x16fc5d78a4f09de 0x2c444f3860a823f) (w 0x13e407a41919816 0x2f340c880f483bf 0x293c08f84b107e2 0x2c8210fc5bf175e)) (q (w 0x77c31a821f138a 0xfc40c88675179a 0x2ebc527811f0962 0xac335411f8b7e) (w 0x87e33a8b2109ee 0x9413b811f0c91 0xadc10a411f86d2 0x2c5c54680850e76))))) (q (q (q (q (w 0x12c43a984a3094a 0x8861b4811f0e36 0x9dc1b4811f0a41 0x1e041f84241804a) (w 0x9046058457048f 0x2772136c36904ee 0x12f4527842903d6 0x182c13681910f3e)) (q (w 0xda41208c0b1622 0x29440e1419184ee 0x74c31a819b0c16 0x19d40c5890509f2) (w 0x145c3778793043e 0xda408f8457048e 0x2c8208fc19104ee 0x64408f83ef0442))) (q (q (w 0x293a0c8c27706d2 0x23c40c2c1851046 0x2de438d87350962 0x6120e1c3ef1642) (w 0x1cd425886ef04ca 0x294437341858e36 0x145c0c5819b0c16 0x19d422684f90c6a)) (q (w 0x1924527842d1076 0x23844fb81910ce6 0x19ac27c8635107e 0x70c0c2867509ee) (w 0x87c0cb844c843f 0x61433a84f90c6a 0x2bcc52741978386 0x22442c68b17151a)))) (q (q (q (w 0x188430582ff03b6 0x19cc16782d110e6 0x19ac27c8635107e 0x117c0c2867509ee) (w 0x65c3248191004a 0xc8c3fa41978386 0x65c1f887350962 0xfb40c241978322)) (q (w 0x13e41688634830b 0x2de20e1c1850cea 0x293a0e1c1c305a2 0x12c4212882312aa) (w 0x87e5908b790e6a 0x19d427c89530c69 0x8860cb821f030a 0x2a7c2848443125d))) (q (q (w 0x192433981db004a 0x90633a84f70cd6 0x904185895705fd 0x12ec128817b082a) (w 0x1094435880f09e2 0x18d44aa8221149e 0x19d427b84f90cd6 0x70c305821f030a)) (q (w 0x21d20c2c191032e 0x2d74324419793da 0x87e0f38ac08387 0x1102110c8970cd1) (w 0x10c08b424194ce 0x99616881b6848f 0x1e72136c2371531 0x12c442f427f83b2))))))) (q (q (q (q (q (q (w 0x2a1c36e850f04fe 0x324163864b0c46 0x2b9213fc1b705a2 0x8d454c42e183b2) (w 0x19a454a867f05c2 0x172c32580c904fe 0x6dc16982c705a2 0x8ac27842358c46)) (q (w 0xb1c0db422b89d6 0xb861698a7a84ff 0x172c02a836b0cd1 0x18340db82e105a6) (w 0x192c0ed8b1c85c3 0x6dc163860d0c46 0x2c7c34142e185c2 0x192c5638a108687))) (q (q (w 0xd0a1a5c27f0c1a 0x1543348367146e 0x17cc2e5860d0c46 0x172a1a1c27f0c96) (w 0xd0c09a83a19346 0x21410c43438be6 0x25a45f488f68793 0x11543db85030a5a)) (q (w 0x13dc4a98679090a 0x6dc1a5868116ea 0xe84170867b08fe 0x17cc1a18a7b01ea) (w 0x1834238864b03b6 0xb8611a827f004a 0x18321a1c2a70ffd 0xb8617082511422)))) (q (q (q (w 0x6dc17082c70c95 0x332170c1b705a2 0xe841d48319003e 0xd1453d82ff06ae) (w 0x5fc0f8881f082a 0x108455e81790302 0xb8433f879f02ae 0x5fe4a983f282f3)) (q (w 0x5fc29682b50a11 0xb4c0bc83f308ae 0xfc4132860d089e 0x19fc1f98457036e) (w 0x2b7c33f417985c2 0x5fe0db829705c2 0x5e20c0cadf07e5 0x20aa0bcc3f302fe))) (q (q (w 0x2b142b7417f84b2 0x141c49184ee83e3 0x8d411043198976 0x19fc1b482650c1a) (w 0xde4554422185c2 0x192c15387d50ade 0x18340db8a270a12 0x62c170867f08ae)) (q (w 0x115c22583350cd2 0x13dc5ba86790f26 0x1a04170867f0442 0x3d20bcc17904ca) (w 0xb1c012422188ee 0x5e60db8179046b 0x13b20f8ca0703e1 0x19fc12887150852))))) (q (q (q (q (w 0x99613f817905c2 0x7c625b81f10d05 0xadc232873b13c2 0x5e4170867f0c46) (w 0xb44306827f0c96 0xa841e9434b836e 0x12c40f84379893e 0x5e4170867f0c46)) (q (w 0xb44306827f0c96 0x1cd20bcc507036e 0x99417241f18852 0x5e415382b50a5a) (w 0x9fc012864b0696 0x11ec3654179836e 0x168a132c18b036f 0x170413fc565170e))) (q (q (w 0xb8609481390262 0xd2e32a84f70c99 0x921d0c2dd00f1 0x27d41e943f9859a) (w 0xadc5b14421879e 0x3ac2aa447f856a 0x2ec2aa40e781ce 0x96431840eb816a)) (q (w 0x1d1407a44dd8c8a 0x38432044e7804a 0x2c7c35344e98d16 0x10c2276c62d0caa) (w 0x3d2218c15508ca 0xf1c4c94521899e 0x154e26580008a5b 0x1e22b7c36d0d45)))) (q (q (q (w 0x403c45bf8592 0xee41d183828be7 0x225c0644383876e 0x76409385788747) (w 0x18b416c80c91582 0xede166865505ae 0x9a61db82690d4d 0x1d2a1dbca8f0a11)) (q (w 0x1a8c012882f0246 0xb6406482d304d2 0x1132134c2cd0caa 0x1422305c5090362) (w 0x24443d460d8f4a 0x9a42eb86b91292 0x188e04683d48c1f 0x28c311833513f9))) (q (q (w 0x175c00082d50c5a 0x19a616e802504d2 0x433488830191 0x26ba334c2dd004a) (w 0x19a433dc2dd004a 0x1a0e16e85f28cd3 0x23b43f588bf1625 0x1a7c34c83350622)) (q (w 0x11c4235846d0c2e 0x19ec33486810d06 0xb54307862c8cd3 0x11c423686170d32) (w 0x19a434686c30c86 0x9432180010cf6 0x285c346466985ba 0x9a42eb80cf01c2)))))) (q (q (q (q (q (w 0x1a0e01282208cf7 0x19a42b7468d85ba 0x1a3634680c88adf 0x964362cb410d4d) (w 0x28c43d46cb84a2 0x2fe408c86e78122 0x9a42eb80010742 0xc041c186808e2b)) (q (w 0x8f40ae84171336 0x364425854b0d96 0x17f4332860f022a 0x9a42eb86e70002) (w 0x1c5402283a117f2 0x1a8c13485d70002 0x1a3416a862d07e6 0x19a432180010d3e))) (q (q (w 0x114a022c56f0af2 0x153411ec339033a 0xf0c18282ff095e 0x16641f885ff10fe) (w 0x24404b86e70d02 0x9a42eb81150b7a 0x11c30b82d50c5a 0x45c33d82690bae)) (q (w 0x11413485d70cf6 0x19a4351856f0af2 0xfc461c40458c86 0x152e1538ade8707) (w 0x1b2c172456f85ce 0x1e4c56f83f1054e 0x18b416e8025039e 0x1b2c174460f85aa)))) (q (q (q (w 0xb7401289dd03a6 0x74447786a68cf7 0xfc433d8409083a 0x18b416e80250f26) (w 0xac08e467b85aa 0x241422b89f107e2 0xac3ae86a68057 0x19ec0e58adf054e)) (q (w 0xb5431682dd004a 0x41d186a30c1e 0xe8e33a82dd004a 0x1141d1886f01e9) (w 0x416e80250cd2 0xe8e1768a38808b 0x175c09b88450b31 0x16dc164862d04d2))) (q (q (w 0x190c02286550262 0xd94299879e808b 0x1145b98b9b0c1f 0x19ee28b81c48cd3) (w 0x15433d828505cd 0xcd456a42858a1a 0xb2c3f986168d1b 0x1b9c08985788d3f)) (q (w 0xfc434f867506d6 0xf5447680ff0f16 0x4c42db80d30d1a 0x185c5cd8269171e) (w 0x1145b986430596 0x185a089c2c90c5a 0x2924021805503a2 0x23dc4e583a50362))))) (q (q (q (q (w 0x1024284879f11ea 0x115c015848d157a 0x23d4608468d8cea 0xa1430b81eb03d2) (w 0x9a45c7864303a6 0x44c32a804516e6 0x293234fc6690cea 0x1e4c61c89e711ea)) (q (w 0x145c34f8abd0d1a 0x2dcc5cd8269171e 0x18b2346c669008a 0x142416a82a70eba) (w 0x143401586a71872 0x19a422b81130caa 0x1145b9868d07e2 0x6bc0e58bc08057))) (q (q (w 0x1a341f887930056 0x1212015c04516e6 0x30420e5c5170a1a 0x23844b784f1085a) (w 0xba412882590d4e 0x72c22a844d0326 0x20fc01586a30a1a 0xb543168b731736)) (q (w 0x44c32a82850c2e 0x190c1348045171e 0x260409a85988327 0x15e4286812f0e96) (w 0x1a8c33a819303ce 0x11408986550056 0x72e0ed82848327 0x64c31682d50c2e)))) (q (q (q (w 0x1145c786430cea 0x1a8c089865504d2 0xcd448d41938056 0x1a0405186228cd3) (w 0x73c31686af15ce 0x114c334884f05aa 0x9a45c78193066a 0x64e0228b731736)) (q (w 0xb5431686e70c45 0x64c1f88269171e 0x1145cd8b73066a 0x52c3d285f68d1b) (w 0x33c08b804318be 0x185c0ed83d511da 0x145c28683350d1a 0x2dcc5cd8269171e))) (q (q (w 0x1a8c0898655008a 0x63a346c1930056 0x804297828b0a8a 0x4540278053013a) (w 0x1a4c33285fd022e 0x15320c7c1e503c2 0x27a407484451556 0x63c153874b0a12)) (q (w 0x2dcc5cd84fd019e 0xb54316819307e2 0x1a3433a81cb0c2e 0x44c32a802b0d46) (w 0x190c0228269171e 0x110c1ea41e183a6 0x2dcc5cd82a70a12 0x3042100c193008a))))))))) (q (q (q (q (q (q (q (q (w 0x110c0e887b702c6 0x16dc3d783d50892 0x784100818f01a6 0xfc45b98b9b09fa) (w 0x185c16a862d0326 0x1a8c34686750396 0x2e3c08986550056 0x74c321804504d2)) (q (w 0xe4c463868082c7 0xb543168b9b07a6 0x15c02d814b0086 0x185c0f3857902c6) (w 0x1a8c34686750396 0x2e3c08986550056 0x64c321804504d2 0x2e3c0b180430f9e))) (q (q (w 0x183202bc04504d2 0x145c28682e7054e 0x44c32a802b0d46 0x1c62015c057008a) (w 0xb1c089404580f6 0x16e0f7835080af 0xf543cf83351059 0x141c15c8b9b16e6)) (q (w 0x1e6c0644113874a 0x2e6c299882c82c7 0x14242838b7308ae 0xf4a0c7cb731592) (w 0x63c0858b9b0226 0xbfc08588048227 0x2e6c5b9818f0226 0x63e3f986348227)))) (q (q (q (w 0x64e16a89810c35 0x186a0f0c42d12cd 0x7845f68b0f1076 0xbec27c88f7085a) (w 0x1f6c37c82a70226 0x806284802b09f2 0x1afa134c3350d5d 0x4c45f5863103ce)) (q (w 0x306c0968bed025e 0x2dcc22b86410a1a 0xa2e100802b09f2 0x18d45c7832f0c35) (w 0x10b439c81231076 0x140414584bd1822 0x2dcc10081130f5e 0xb9a089c02b09f2))) (q (q (w 0x14340c9428b8a1a 0x1be414581db0192 0x80422b8641054e 0x2fb401584f916e6) (w 0x44e0898507025a 0x2e9a0c9c46117d5 0x185a100c9cb09ee 0x145c02d428b85a2)) (q (w 0x2e6c22783270516 0x16e3d28c271632 0x16a216c2c71735 0x145c286867b0316) (w 0x16e1bb81ef161a 0x14341be845d076d 0x26da0f7c6a31632 0x175a306c50d00aa))))) (q (q (q (q (w 0x16c0f7860d024e 0x16e3518b0d184e 0x121422a83430a11 0x1a8c02d836b0af2) (w 0xd2c58685170a1a 0x2c34286856e80b7 0xb1c1a5805b1632 0x16e5cd828b1736)) (q (w 0x2e6a0f7c9bf0191 0xb4c5cd428b85a2 0x15be0568af88687 0x80233dc50d0f7d) (w 0x1a065cd82b5056e 0x1422346c2570471 0x2844345469f88be 0x1b2e12b87aa8d7f))) (q (q (w 0x213237cc8d70431 0x143436647158a1a 0x143424887868d9b 0x100e20d84028923) (w 0x1bb402a836b184d 0x27bc06481351746 0xa2c21681f90686 0x2b7c02d84f70c4a)) (q (w 0x14340e987bf1632 0x15c20fcc42d0696 0x9e40c4802714be 0x62613984f0804f) (w 0xfc44ed84f7174e 0x1a2c4d58ba307f6 0xa2c06481f913ba 0x1894216834b0a1a)))) (q (q (q (w 0x2e6c58c805b09ee 0x1a2c4d58ba312ce 0xd2c58c850d13ba 0xa2c06481f9085a) (w 0x9e602d84f70c4a 0x145c11f84930801 0x2d0a249c15f0a2a 0x106424980910786)) (q (w 0x3241a189ef04f2 0x16c27b86250516 0x124e28686b684f3 0x115c1b9836d110d) (w 0x96424985710d7e 0xfec1f882790d1e 0xd2c14580c91632 0x16c27b8625085a))) (q (q (w 0x121422a83b684f3 0xd2c0ed85170a1a 0xede14580c9085a 0x115c55e86810a11) (w 0x9e434383b70d16 0x7e402d84f71632 0x4741ab844a84f3 0x14243408abd07e2)) (q (w 0x9e40fc8b1908ae 0xa2c54780c8876f 0xd2c28683b70d16 0x1a0602d84f7085a) (w 0x1afe3478afb0a11 0x1a2c35f88730f65 0x9a38cc68707e2 0xc6c01086bf0ee2)))))) (q (q (q (q (q (w 0x7e458c85170e32 0x2e8c0ed82790602 0xa2c064815f1356 0x1a2c1a189ef0a2a) (w 0x10b41a5850d076e 0x13dc34386810c4a 0x276c5d3402180b6 0xc0428b86ea8637)) (q (w 0xa2c064815f04f2 0x18941db868b0a2a 0xc6a340c05b09ee 0xc240c48175004e) (w 0x2c645cd85170642 0x2e8c1f8827903f2 0x1a04347850d1356 0x1a1c0af8a83184e))) (q (q (w 0xedc34581db0c4a 0x10b41a5805b09ee 0xd0c4f7828b0192 0x10bc0c4831a804f) (w 0xfc458c8b9b0042 0xa2c06489ab1746 0xd2c28683b70d16 0x1a043478625085a)) (q (w 0x9c02d84f70d0e 0xedc366868a8043 0x10b41a5805b09ee 0x802013c28b0192) (w 0x2e6c58b896912a6 0x1a3c12b8ba31632 0x10b41a5802704b2 0x8402d84f70c4a)))) (q (q (q (w 0x3d4010cb9b059e 0x16e35980f4804f 0x20fcc3f50ba9 0x1712100c0f5099a) (w 0xe7213cc5d503b6 0x271c339428b874a 0xa2e14584ee8613 0x174218dc9bf0ce5)) (q (w 0x1ffc2b9432180aa 0x1e21a1c0250c9e 0x30bc369434b9512 0x10b616a861c876f) (w 0x322217c055128d 0x13de20c82d518d2 0xd6a340c0031889 0x2edc2d646bf868a))) (q (q (w 0x16b62ce855d0afa 0x1b365b18523143d 0x15dc375c08f0191 0x29a44bc85ac8e33) (w 0xb3c5b945ad8232 0x1cbe1688b728e57 0x2092399c2a71015 0x1ccc28383a506d2)) (q (w 0x1a9c395862d04b2 0x2ae458c893b0e1a 0x1bb461f473396e6 0x2b6c50388cd03c2) (w 0x141c25d82ff0c5a 0xb4c5ab850908c6 0x1cbc064872b0e66 0x2554284875b16e6))))) (q (q (q (q (w 0xbfa39bcb730e66 0xd24280880d0632 0xadc4e58429091a 0x30c61589550e6e) (w 0xc665b9850d0e66 0x31020c8c0c30321 0xfcc0c8894b169a 0x1cbc18c81d30192)) (q (w 0x14343c744298c5a 0x1a9c316831903a6 0xb3c5b98ab90852 0xc665b98a9d16e6) (w 0x5e2214c0fd0a99 0x25c05185990ec6 0x15e2399c1190462 0x1540238b2106ce))) (q (q (w 0x251c17d87330e6f 0x2a745b9809316e6 0x1fcc5ab409396e6 0x2c8419f8783019e) (w 0x2dcc17e87550736 0xcfe58c80050006 0x23cc00287fd07a5 0x32419f82d316ae)) (q (w 0xc645b98b750e5e 0x1cda19fc62d1632 0xb4c5ab811705fa 0x1cbe0648b73019e) (w 0x1cbc17f838510c5 0x1cbe19f8b190126 0xf4c1ea83851115 0xcfc58c80930e5e)))) (q (q (q (w 0x24e3958b7305a2 0xf4a19fc0fb0851 0x2c6419f8429810a 0x1cbe5b980930a9a) (w 0x5341528ae10c25 0x95428b81a7056e 0x19ec15241a784a6 0x19942fe81a70346)) (q (w 0x2c645b9833f0d26 0xc6435181db0376 0x1534039872b0c5a 0xc643518a110126) (w 0x2dcc1698b570e5e 0x68e5ec88d480e7 0x65615b81950549 0x166458b81e10015))) (q (q (w 0x68c351850d1356 0x2c645b9831900e6 0x6520d1c72b0c5a 0x240d181590432) (w 0x2dcc049833f00e6 0x1cac276872b1632 0x2ae418c86a305ba 0x1ce5b9894716e6)) (q (w 0x2c3a049c38507a5 0x2dcc1598c2b054e 0x1cc27a872b0c52 0x65628687fe82b3) (w 0xa9c09a8575128e 0x16545b982b31856 0x56603984f502b2 0xa9c0d1c50d0eb9))))))) (q (q (q (q (q (q (w 0xc663f680c8834f 0xdac19fc3851049 0xc4c41244ed93ca 0x1d8c17f43bf877e) (w 0x4ec05783bf070a 0x3e416e834909da 0x3ec07e859f01de 0x13d40ac8b730a12)) (q (w 0x2dd21dfcb1900e6 0x1cac31483bf0b7a 0x2d5c03984f5019e 0x3e65b98b1901f2) (w 0xefe15282d11249 0xf541df80850df1 0x2c6407c850907a6 0x3e6395815916e6))) (q (q (w 0x13d407c82c70ca1 0x1942039cb7300e6 0xed207cc63109fa 0x2dfa0acc0990a2a) (w 0x129c25684b109ca 0x14340ac837f09cb 0xb5c5c080730a2a 0xe4427244ed859e)) (q (w 0x145428684ed0882 0xb3c5f786d300e6 0xc44234444184a2 0x28c435483ef0296) (w 0x1cc4c683910fde 0x2912272c2cf0da6 0x66439384b11046 0x1cc164844109ca)))) (q (q (q (w 0x1c6c0394441859e 0x98427644418882 0x2dfc5f78aa50332 0xb3c22082c901f2) (w 0x9bc38d444189ca 0x129a272c44100e6 0x11a2276c4b70716 0xbfc08283490c02)) (q (w 0x2b4052814b0646 0x13b42208409049e 0xfbc03982cf0da6 0x14343e582e6814b) (w 0x141c42482a7026a 0x1cc19983cf093a 0x93a27ac0f90da6 0xfbc5ac814b142a))) (q (q (w 0x15341a288ec8a9b 0x29422082d509ea 0x1cc36984ed05fe 0x15d2052c2cf0592) (w 0x209227ac56709fa 0x153608288a9093a 0x13b405282f90e1a 0x29603982cf0da6)) (q (w 0x15322fec1051049 0x20aa2a6c07305f2 0xbfc2338509054e 0x119c386854c88cf) (w 0x3e413582631496 0x13b4052825104ce 0x11042728b7f00e6 0x3e2052c2cf0da6))))) (q (q (q (q (w 0x32416782c90e2a 0x137c1d9426385aa 0x98c127815d0926 0x145428b813509ea) (w 0x12ac1bf8b7f0882 0x32427282c901f2 0x2a945e1830305aa 0x1cc36980a5131a)) (q (w 0x14541d94263859e 0xc0420c840e84cf 0x1454286826709c2 0x99c1d7835284cf) (w 0x2e0428b805504c6 0x12942568b7f05ae 0x263455284ab06fe 0x139403986d3014a))) (q (q (w 0x24416a80c9059e 0x98e0828b78814b 0xb3c36984ed014a 0x26fc5c040a580e6) (w 0x32405282cf05ae 0x1b4c276826305aa 0x2e02052c2cf00e6 0x133c02f4263859a)) (q (w 0x99e17e870c80bf 0x2a42054c0ad0151 0x11f4099426b85fa 0xebe23e8aea8267) (w 0x2a8a1d9c74308d1 0xbec637440f8e86 0x119e23d87888883 0x1e5208fc0c3023d)))) (q (q (q (w 0x148c57f4469964e 0x137e293889e894b 0x3d21ecc02507b1 0x9417344e18a4a) (w 0xda452d42e785ba 0x13b623e87f889cb 0x1da226dc51b09b5 0x1942292c37f12ba)) (q (w 0x12c44614527984a 0x2fbc12b80730a1a 0x2941698b89024a 0x143429283b48a9b) (w 0x95c04d80730a2a 0x2dfc0528b8917de 0x494169854d0332 0x13f43194525875a))) (q (q (w 0x208c501454d8cc2 0x1c9c2588b7b07de 0xb3407c460180e6 0x14aa292c2d30a4a) (w 0x24dc369461382be 0xb1c5c485251702 0x4dc0cc899d014a 0x2e245c080a30c02)) (q (w 0xeb40528515058e 0xf1c0ac41998a4a 0x4143fb8b7882b3 0x5645f7813509ea) (w 0x1b4c039837f0716 0x2e242928b810146 0xd142fe4159814a 0x129c25b86d3079e)))))) (q (q (q (q (q (w 0x292a0acc07302b2 0x141c3c082290372 0x2dfc258871b101e 0x28aa0acc07302b2) (w 0x141c2fec2b7056a 0x1c9c258880f0c03 0x15ea332c15900e6 0xe2c0518367122e)) (q (w 0x18bc5c182d10192 0x199429285d9014a 0x18ba33dc07302b2 0x19da349c0c9160e) (w 0x176416886930cf6 0x56429280a50cca 0x12c421286008ccb 0x149449b85d88c03))) (q (q (w 0x1bd45c180a50c5e 0x2482332c0730cca 0x12dc17f83d30b42 0x19ee0398159094e) (w 0x28c0f7c2d103dd 0x1aa63d085c08d27 0xd3433d82f91049 0x1a4e34981588cf7)) (q (w 0x45c045c0cf0115 0x145c16880c900aa 0x10e41a846f982b2 0xb4406488cd08d2) (w 0x1c341a68517026a 0xdfc28a83b50f9a 0x1aec2af44398716 0x15fc38681350baa)))) (q (q (q (w 0x17142e98439078e 0x29428686f90b82 0x19940ac81990a4a 0x10e6039867b0716) (w 0x12428b808b1135 0x41c09a84d91652 0x199421c86a909b2 0x22e05285250332)) (q (w 0x1874051813516a9 0x10e408386a90116 0x13640cc8525014a 0x1474324408b8cca) (w 0x10e6045819900e6 0x1ca33dc1e71599 0x19ec33946bb8a3a 0x4d41ee870d0ada))) (q (q (w 0xf1c35d858d16ba 0x199426c80a500e6 0xed221cc4390116 0x18840518515127a) (w 0x10e621c808b014a 0x10e226cc0cf048d 0x172221cc0730a3a 0x1cc04584390a3a)) (q (w 0x13ec2e6408b8a4a 0xdb45ad44398ba6 0x15d437cc0c91422 0x10e405180c9122e) (w 0x29430282590a4a 0x19940cc808b0a4e 0x22c0ac8b2505a2 0x1a4c21c471589f6))))) (q (q (q (q (w 0x29404586050a4a 0x15c238ac7150d27 0xb4406489170df2 0x664293825902b2) (w 0x149421c80a30cca 0x2c9438a80a50c0a 0x1b4a045c08b0d26 0xfec1f7898d05a2)) (q (w 0x8e40de80c902c2 0x145429a82070a7e 0x2940458179091e 0x26345c2415980e6) (w 0x5e403983ef0d2a 0x52a0ccc0a50116 0xf4c1e7833300f6 0x28c41e083ef0e7e))) (q (q (w 0x5e45dc8391131a 0x81e03980a50116 0x2444d6842f1649 0x81c3698115022e) (w 0x8e6052808b02f2 0x5640a183f70801 0x145c0de81d7009a 0xabc15889470a2a)) (q (w 0x1b4c14080a50c0a 0xba40cc850d05ca 0x143404e80a1022e 0x29411c82070c0a) (w 0x15842ee404d822a 0x2940268141027a 0x9641038604809b 0xb4c369409d814a)))) (q (q (q (w 0x1b4c16984388143 0x13604e804d040e 0x5062d984fb0b5d 0x2cc0a580f707a5) (w 0xe444c68803016e 0x29404581790142 0x127428340a180e6 0x5660ec86b48287)) (q (w 0x2c941b38ac50ae9 0x2ee416880c90fe6 0x1814039808b02f2 0x10e427d86d3014a) (w 0x17fa0dec2070142 0x10e43be8839015e 0x5e410386050142 0x45a11cc0a50116))) (q (q (w 0x1b4c11c8b25085e 0x8e610380a10872 0x62c09581590ae1 0xb4438180c9054a) (w 0x6f43be88390472 0x10e414081410572 0x28410386d30c0a 0x1360528517009a)) (q (w 0x13436982c70a4d 0x180439a404d840e 0x1b4c5c1872707de 0x136039804d040e) (w 0x214a050cabf00e5 0x1e240cc41598d5e 0xef20ccc0550a2e 0x664215830b093a)))))))) (q (q (q (q (q (q (w 0x1cc052808b02f2 0x28445ad846305fe 0x2f9c45b8159164a 0x12e428483bf0366) (w 0x2845c1809d0a0e 0x62c06485270872 0xa9416882c705a6 0x1cc04581791772)) (q (w 0x1814369804d019e 0x27417240a1814a 0x149c1538b52813b 0x1b4c05080c90566) (w 0x7c404e8b828333 0x149c15380730a1a 0x2d6c36980a10566 0x10e406a8ba70332))) (q (q (w 0xad415b804d05a6 0x1b4c05082b90282 0x13610386d305a2 0x148c2dc80d30c89) (w 0x15da04ec1111386 0x1b4a050c57b0a46 0x25ca052c0a5041e 0x266434341998576)) (q (w 0x148c2da41bd8cf2 0x148c32241f18b72 0x134440b42078c82 0x174426885ca8473) (w 0xcce26883428563 0xd0e3378bad0b25 0x4721dfc4b3080d 0x98432243f788b2)))) (q (q (q (w 0x38431a44078b0e 0x12aa22cc5c90cd6 0x18f225cc3950426 0xf8a292c6871602) (w 0x1aa42ec43e383b6 0x137626e861a8a6b 0x18ac32982590d49 0xfde1fb88de8a7f)) (q (w 0x158630d84d30c79 0x6e655f81b90f01 0x16be2ea81e70abd 0x14d456645dd8b8a) (w 0x1754300c1db0b8a 0x175402a86728ccb 0x19dc23c869a8cf3 0x1c343e388a88d27))) (q (q (w 0x1a56010804d093e 0x142429381a71705 0x83c30288c50f02 0x69e01086d3009a) (w 0xbfc25b82950a0d 0x1a52293c3bd063e 0x69c1a48527070e 0x69e01086d3009a)) (q (w 0x1a562258be708a5 0x1aa6329846d0c9d 0xb1237ccbab0ce5 0x1c0e1148c1104ea) (w 0x1c5630d84f90c59 0x1edc0d881130589 0xcc422e844f0a12 0x113a393c0730042))))) (q (q (q (q (w 0xcc422e85091226 0x2014393803b0596 0x84198845d089e 0x1204470472780e6) (w 0x1c9c28b850d0646 0x1422240c419182e 0x3044395c45f0362 0x2382397c0731402)) (q (w 0x304422f8727063e 0x1082399c0731402 0x25ec002839b1162 0x44c399841502de) (w 0x1c9c47082fb0902 0x117c397844f0676 0x1cc0108a011822 0x25ec50e8ace8737))) (q (q (w 0x2faa399c41502ba 0x2b3c05187f7026a 0x2e3c11587330616 0x12041cd82d90596) (w 0x2bdc19d872711c2 0x117c397844f066a 0x840398a011822 0xfc4226439b8e2a)) (q (w 0x304422f839b0e5e 0xe6e12880731402 0x1cbe31884f90ca9 0x1cbc2868a7d0a11) (w 0xe6c16482d50192 0x2804608845f182e 0x1204278825100e6 0x14341bb81928737)))) (q (q (q (w 0x305c28484550a2e 0x55438187c905fe 0x9d439787270226 0x64e24084f10736) (w 0x115c47082fb0e19 0x64e03987270326 0x200a13ac33b1229 0x21c4377439b8122)) (q (w 0x1ec0a584aa8903 0xcec1e083d3130e 0x1c0e602839110c6 0x64a240c4810d29) (w 0x8a438d47339596 0x6e455f87331126 0x13fc34741938326 0x2d22399c1930c8a))) (q (q (w 0x360058007001a 0x1cde2bf82610bb1 0x83239dc4710fc5 0x9bc1e183c10816) (w 0x2a2c064420d8162 0x1cf613784ee8817 0x18fa3a1c2d117f9 0x5e23a5c64108d6)) (q (w 0x156a3a7c241059e 0x245c2b8475393ca 0x35452985a48eb7 0x1da652b86390ebb) (w 0x1dc62d582ad0c91 0x30d23bcc19301e9 0x30b43998c0d0fda 0x1e165a386248f07)))))) (q (q (q (q (q (w 0x2af23c3cacb1125 0xf1c2bf478f83d6 0x117c30543c78bb2 0x2b2c11488928c17) (w 0x312238dcabf0e36 0x25ec48f479587da 0xef23cec3ed0616 0x295418589010286)) (q (w 0xd4a0a1c2a715c6 0x96c325830308fa 0x10c031871f0192 0x6c4ea864f000a) (w 0x6a40e340638032 0x37c06d8545027e 0x119c08d85e50c8e 0xb3c30e80a302be))) (q (q (w 0x10d40218c2d09fe 0x193403185c50022 0x2754327847b0c96 0x11ec07a80190036) (w 0x192c26880250192 0x6400d89d50c9e 0x19c4cc864881b7 0x193c021864b01b6)) (q (w 0x8b400c801b13aa 0x19c06440db8036 0x37e327847b0a26 0x36a08dc2b910a1) (w 0xe4447c413f8a3e 0x8b608b85c48353 0x8b4067835507a9 0x10c09f864913ae)))) (q (q (q (w 0x36c0d480df00c6 0x6600c801b13aa 0x200a00dc2cf0ef1 0x11ec202406380f6) (w 0x6e438d40db82be 0xdac1b4822e81bf 0x6a643e864c827f 0x8b6012872f01e9)) (q (w 0xc920d4c0250351 0xce445f4187830e 0xc962f3831104b7 0x18c406486ab14e1) (w 0x19442b482cf05aa 0x194c18a816d13aa 0x13443278961083a 0xd5616484c70cae))) (q (q (w 0xd6c31889950191 0x105c1f282cf05aa 0xb2402e831502da 0x194416b85c506aa) (w 0x193c0b6831513aa 0x146c28a872509a2 0xd5616487050c96 0x882233c0f901e9)) (q (w 0x1b1a28fc65101f2 0x3841e545458716 0xb24167822c8797 0x8b616a80c908f6) (w 0xb3c233c02508cd 0xcd459e45e58592 0x15a402382cf0c62 0x11ec2f282d70b8a))))) (q (q (q (w 0x192e16482d50192 0x194c2528c6f0cad 0xfec0828369027e 0x179400c864b0d5e) (w 0xb54064847b045a 0xda432940198592 0xb5406485bf08e2 0x5b420b83ed0e5e)) (q (w 0xdac00c864f062a 0xb24167870506aa 0xb3c16a80c90a3e 0x661648355004a) (w 0x8b62bb80470ba9 0x165a052c0a50041 0xd562ea84e91036 0x129a28fc41d12c1))) (q (q (w 0xbfc1c584b310ce 0x17964b0842306ba 0x1cf42ea88310b2d 0x1412087bb13d6) (w 0x8bc0218419004a 0x17428f80670192 0x1e3403286c70592 0xfcc4b082cf062a)) (w 0x5c493895f0bca 0xc542f283f30f1a 0x5d92be 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241320050),(3,98967590600839),(5,98967590600843),(6,8043618184635646017659),(7,657604719695413264),(10,1094487969752801310),(12,7896138809285666750528),(13,1121496921120096366),(16,16242131067),(18,1572993),(19,1089990965181988974),(21,16241868914),(22,1117021362663121002),(24,737845512785097024938428432422),(25,73146432130146144822427665),(31,8707921672960638042284),(32,9187577553474702426318),(34,14698078355),(38,15704932475),(40,1002758937318736161087940681743),(43,16241926258),(44,118211795673235),(45,8855473078960982540406),(46,9187519000631695564935),(47,133051511136311),(49,1094495120403947667),(52,932341339932188702),(54,118210789040295),(57,16242262139),(58,576527830633791543),(59,136905372786857),(60,105561304514670),(67,64383048328715367900954771),(69,128654806835287),(70,10402127894),(71,25840603840529),(73,120410953392282),(74,100610615795727),(78,74962256091017690671734811),(80,1117024658647949328),(82,128657491681403),(84,824242854582894622),(85,968361341193633816),(96,963870386419859607),(97,16712081601),(99,8080642295310039244814),(100,1425454),(109,4353895526037841174575),(111,2040051),(115,8855279414832968810608),(117,8855405529915917942896),(120,8855279415932480438384),(122,70376932425838),(124,1053947878404218944),(129,981886983952629915),(130,1736911),(131,1116998272919207993),(132,132506923475155),(135,981886983817388054),(137,133053390495867),(138,2080587798),(139,2080587790),(140,2080555022),(141,129206375112861),(142,1062978719844090062),(143,136905372819534),(153,43435407302687),(159,113812338778159),(160,1053962170042114076),(161,1094507216106086461),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,14905419600110310195234),(167,92918531571846),(168,95117554827398),(169,99515601338502),(172,1067469673812541582),(173,194620672491619),(176,10847144907794660253702),(177,6420043460533017215041),(181,1040455773166362759),(183,819750800968704134),(184,1035927981531660455),(185,1035923583082487942),(186,1035927981531652230),(188,14362787926),(191,66524816048183),(192,133057082056892),(194,1121509569798824014),(195,128102769434758),(196,136904768397465),(199,7600896259788017754138),(200,16712081486),(201,16711630971),(202,553978492321390609),(203,1044962122311319758),(204,16309035189),(208,837765199746654346),(209,554009278982619191),(210,130305752514731),(211,128657491943547),(212,8043645173793991540800),(219,463901001410535466),(220,16712097965),(222,8486484176278945128462),(223,34760712756848120325087279),(225,9150512907648506642489),(229,37178638273130614130860063),(239,576525631207882811),(240,136902687924377),(241,819754099772031030),(247,102809639051286),(248,1117024659453255708),(249,128655343706227),(250,1085496718316085393),(251,7084382987553988771984),(252,72541378924522974910742558),(253,4280162589091381600311),(254,8855301946026721869968),(256,1089941486756020311),(257,131957100494959),(259,1117024661466521658),(261,3947959048583220944910),(262,9187528014428556943513),(266,837769598330101906),(267,1089973376620331187),(268,1089971177462849682),(269,131955691208848),(271,544997681681326097),(272,576527830432440367),(274,132501754732559),(277,9187523489386238115992),(278,8855148803294063091727),(279,1080969473349263407),(282,1532033),(284,569517102465524759047630151767),(286,1058470171138973835),(288,14362820694),(289,9187573052624995147950),(290,74962367014719950362837190),(291,9596821530),(294,1094498968695120058),(301,1058459725174530187),(305,1053948428160032798),(306,770172164820566063),(307,1974477),(308,1058466322848489614),(309,133606770819285),(310,535964093476372503),(312,963853886832238615),(314,8966176086146227085451),(315,16712081639),(316,8855301933373747224606),(318,1116998273120780461),(319,55011880825178405839749151),(322,37177383831479907825082399),(325,9187568539678109270162),(327,4501298320399858393117),(333,1058472916629209118),(334,1094498968963555515),(344,1035945572643561502),(353,4243016880121228550169),(368,869294788942716982),(371,4362567728),(375,8671010166567827783815),(388,8855365002462174257199),(391,1058432781837066270),(396,6420011935335491362881),(397,8855364958479628623894),(398,8486466158039661658246),(400,8486213898727913283599),(402,8671010164368804798598),(407,6862895903996052430879),(409,69520318826149255135592495),(415,8634062633026260156620),(417,69520835371002770173059103),(419,129207784546474),(421,8634004073580612993071),(423,60478441734214),(424,60478441734158),(425,60478441701390),(426,72543592795050290157846615),(434,16174973135),(435,14228775057),(444,1103515514066919603),(449,8929309628393672097966),(461,133605361377303),(464,67078129041473),(465,16711753921),(467,1058432781971808286),(471,355825057190502431),(472,1117019165250478158),(473,128657559011467),(474,531473140380483606),(475,8634112156677228879995),(476,531472590289027094),(479,9187573050424696651975),(483,9150296712869919252510),(484,1089987120515678387),(485,4501415426636164587551),(491,1058466323049701515),(492,9150449851752139046976),(493,131952066560058),(494,1094503367010066638),(495,409860005374976025),(496,1053955575388168256),(497,279807698286494396312000520223),(500,194621209395299),(501,136355885244595),(503,15705358563),(504,16242229475),(505,16242262243),(506,576522881690361904),(507,1085496717980942542),(508,1302657),(510,35969601890166022993207310),(511,544997684231815238),(513,36574175502955779451183151),(515,9150422813657874776121),(517,783693413291532353),(519,120410617774219),(528,8080619762471717273746),(531,517946396499173398),(532,120408536989843),(533,1085494518957547689),(534,105564860842038),(535,102809639051279),(536,1117025214175510701),(540,1053962170176331806),(542,508942495712141337),(544,1121529913986040021),(552,1094498968963309715),(556,8043708259925788049435),(560,4722875450107925897233),(563,8633941019887026421824),(564,72543150100214118355427370),(575,1080967826968477808),(576,9187573052624592257192),(584,37178933583177474428526617),(585,553978492052955153),(588,594280738807008908822534692914),(594,544997684231405615),(596,1040445326933483655),(599,118211795427475),(602,136905506594969),(604,1094498968694907027),(619,8855486620552029077654),(620,10403045407),(621,4722911483853082730544),(622,9150449853955188408377),(623,100612897775676),(624,549505682912428097),(626,1085496718450770138),(627,72544183117882244614504478),(628,8855419042361449373723),(630,72542633375163836296192038),(634,1053944577050763280),(635,70426681077406009215778881),(642,128658296397871),(645,70730204160229230425260170),(649,1035941176878686272),(652,963870386419859479),(654,16309371087),(655,9187564043225039036551),(656,576527830231138359),(658,69521278245982925996023839),(659,8966086009205139398835),(660,14351864145614343323654),(661,544983387358937113),(662,4464643538427195088921),(663,14942159955973048975366),(664,14315123789751604543522),(665,1103511116020621519),(666,9150449851754554531870),(667,11031603344631304355874),(668,1117010367815278650),(669,80273610948675),(670,120410416038027),(671,9150666030035837517881),(673,711649014735487006),(674,1094503916765880527),(675,1117010365936230430),(676,1035908187906162790),(677,16175161405),(678,128655343706179),(681,16241320039),(682,1080944184179867760),(683,810742502202245148),(684,1116972981198831736),(688,1035930181091385402),(689,116009685147786),(695,824242854582894678),(704,684627416971264024),(711,1035947773277429850),(719,1053922586415644778),(720,130306826453197),(726,4340896216634397575742135382302734),(727,8855148803290908991518),(734,47832447049754),(735,100613502189678),(749,8966185102140568354862),(750,8855301933380122583070),(751,819735405792378934),(753,837749804301860922),(755,1040449725315235974),(756,133605092483219),(758,927821796849270862),(759,1116992773750186014),(761,1089976671128141934),(762,508942495175229478),(763,1090000867430719627),(765,544965794837291033),(766,124807254859944),(767,118211392749703),(768,614076294640216592248522268702),(770,1053962171786944566),(773,15772434605),(774,599200157689443801895899881503),(775,132506923524303),(776,1053955574717079606),(777,4464575984431777832985),(778,9150404799263593209904),(780,4243043903368260198426),(785,120410079485974),(795,1117019164310954048),(818,614090802119094960402878291998),(820,1058470171944542347),(828,8855364983772758269967),(829,62126769504273),(830,9150233644882278473754),(832,1035945575932190859),(833,864758206584152111),(838,4353724365611158781977),(841,1117019165250486383),(842,1058470170803470504),(847,15772123309),(852,1080990367291924544),(853,864786795631353905),(854,131956832059503),(856,136355549880488),(857,131956831797359),(858,4058499894839557218321),(859,576496490189807633),(860,50031738740758),(861,15705170043),(862,1094503917638443206),(863,113813212414094),(864,508963937799643153),(865,576525630872182843),(866,8929309626191561293938),(867,129207314825423),(868,576527829895536695),(869,4353724365611158724633),(870,9150666023438097121409),(871,8855301932278463569979),(872,118210788794503),(873,128657491705979),(874,136354878636151),(875,131957100691567),(876,50031738740750),(877,127008022716551),(878,136353804632183),(879,136354878374007),(880,481917598943272974),(881,579412159856348615777823473678),(882,1094477525801844870),(883,73148535414754917602287639),(884,14430052502),(885,95659592204305),(886,30238650343438),(887,1121529913650462902),(888,16375980203),(889,1044962122311065775),(890,136905506832562),(891,132506923581642),(892,8855473096552094556231),(893,12952387614),(894,963850593868234838),(895,129207314407563),(896,14228750535),(897,133606435152087),(898,864771402066083904),(899,963857191877664907),(900,116561118085184),(901,1080990366620901488),(902,1974484),(903,118211728728214),(904,1117005969500332110),(905,963870386419589150),(906,1089973376619864118),(907,1080977170870689822),(908,8855220860888100888602),(910,120410953146515),(912,1117025761380720704),(913,1116998272918937664),(915,133054665801851),(916,1094504467595583658),(917,15772000427),(918,1094503917571096746),(919,1089976675423182912),(920,16712081592),(921,119859250684024),(922,16712098024),(923,9150296712868308394014),(924,16711803068),(925,12281847919),(926,136905573720217),(927,8966158071747718054092),(928,8966153565948933161160),(929,1053968768386850874),(930,1080992564033478686),(931,1035941174596984862),(932,1053955573106466846),(933,1080992565912526906),(934,927847083804196911),(935,1753174),(936,783676368243613727),(937,116558433288208),(938,1089991520709894349),(939,136905506603160),(940,8523382168583599734931),(941,8043428983964883476502),(942,6862900449929091866651),(943,133056343752823),(944,131957100232815),(945,118210990121095),(946,129206173802669),(947,10133692442),(948,8043618172539943247899),(949,517946946456313882),(950,1117024659587473438),(951,986406530055766216),(952,7600923335263932358715),(953,968390482010407062),(954,9150639008432972570679),(955,16175161461),(957,968334398325973006),(958,30238650351641),(959,9150639005139001606187),(960,16712098028),(961,594280740135255582657781530671),(962,8043618185727237677083),(963,136905506586796),(964,4058747597217444741134),(965,129207784136843),(966,1058466322848465038),(967,1085496718316134569),(968,1302574),(969,132506923581610),(970,1094503917570711699),(971,576496490391207965),(972,7933045807684426907800),(973,4722875450107925897263),(974,8966176092743297212554),(975,16376537323),(977,36876591447815424003498039),(979,986406529451647123),(982,4464643520833666670617),(983,15772000413),(984,4353949547791953354774),(985,1058470171474780360),(986,120410953179283),(987,1933493),(988,1998957),(989,1103514963975757970),(990,1540205),(992,1121523314097250473),(993,576523981604839483),(994,1058466323049865370),(996,16711852220),(997,1080959577744744497),(999,10402127886),(1000,8486430085806564491311),(1001,968389382498336903),(1002,355820107844632593),(1003,680108418610380838),(1004,8560329705972183711912),(1006,8855473083357954695207),(1007,8634058125027579117706),(1008,614090803521065507914061922360),(1009,1499182),(1010,7084401006900703273116),(1011,14429773959),(1012,1094495120404332698),(1013,1040449725315760270),(1016,118211594117267),(1017,43433863667738),(1018,1121530463741853896),(1019,43432789852177),(1021,8043600130098720235574),(1024,355814610286403609),(1025,133605361377430),(1026,129207314784410),(1027,133605361361050),(1028,576496490391142429),(1029,67624327675960),(1031,16712106153),(1032,6715263390866586460175),(1033,6715398548333900587023),(1034,8855405545311429419120),(1036,6973675491067398676618),(1037,47830836396057),(1038,124807925784691),(1039,15503794342),(1040,1099011915513651410),(1041,1999021),(1042,1053962723422486732),(1043,4501415413990170116127),(1044,98968060395688),(1045,66524816048184),(1046,131955691208861),(1048,47830836387854),(1049,32437673631766),(1050,64987548258139110620332170),(1051,136905372786901),(1054,576527830633791591),(1055,129207784661197),(1056,129207784562893),(1057,6715263404610951569434),(1058,265742616665235481),(1059,1035946125889749192),(1061,123615100291544634567647238),(1063,8670987639222433071242),(1064,15772262588),(1066,8634058098081557733406),(1068,136904701305001),(1069,129207314825421),(1070,1094503917571203285),(1072,1121529914053157077),(1073,14430126215),(1074,927841586246377526),(1076,15772262570),(1077,136904701657257),(1078,495439394686361617),(1081,136905305669845),(1083,1040455772629491847),(1084,7600878300365559554063),(1086,576527280475324507),(1088,4243142982560129671199),(1089,576527830432489519),(1090,120410818969754),(1092,16309387477),(1093,14228742344),(1094,127008023134415),(1096,576496490122706969),(1098,15839223965),(1099,576527830432210991),(1101,43432789884945),(1102,576527829895405623),(1104,117109666349102),(1105,133605831123122),(1106,355810211166109718),(1107,73148646149317541506957516),(1109,576527830432489551),(1110,134156123758796),(1111,100067302621214),(1113,136355683680375),(1114,1117021364273741935),(1116,576523981604872279),(1117,8633913996085943459883),(1118,9150404801458388541468),(1119,932356186829086859),(1123,47832447049742),(1124,8670987639222433144970),(1125,576525630872313915),(1126,927828394320977935),(1127,981870484633411598),(1128,133605361377485),(1130,1121528264315732168),(1131,1482931),(1132,75264192109763250392547383),(1133,134149009055792),(1134,576525630670594095),(1135,8892389113699881304268),(1136,136905037021384),(1137,1117025764267163848),(1138,14698561563),(1139,1089990971021189321),(1140,1121523315976626377),(1141,64877025058838),(1142,14698496147),(1145,85217990074399),(1146,16175161525),(1147,136355684122836),(1149,1089990971021230278),(1150,1089998118048161993),(1151,1085494518957547718),(1152,1085494518957662409),(1153,127008022913159),(1154,132506923376816),(1155,133605092925590),(1156,1094504467595583690),(1157,133605831139541),(1158,133605830860978),(1159,1094503917570941109),(1160,1085496717980950733),(1163,25840603807761),(1164,129207314636939),(1166,129207784661131),(1167,127008761258150),(1171,127008022642823),(1172,65894058065312060130574383),(1173,14430126281),(1174,133605830910133),(1175,1089991520709935306),(1176,1090000317138518221),(1177,8043618164836046987286),(1180,8043708259918338580502),(1181,136355684163789),(1183,4501275802401184669725),(1184,1121529913046376658),(1185,133605092409491),(1186,15772237997),(1187,1531950),(1188,409875398806396959),(1190,8486488680436583743688),(1191,75264192600716640523985070),(1192,15839223981),(1195,129207314784443),(1196,851282596369686674),(1197,1085497268072095913),(1199,1040455772629557383),(1200,1044962121035997319),(1201,117655663566870),(1202,1044962120431968425),(1204,136904701190297),(1205,50029859676174),(1206,1094492920844198035),(1207,16711614645),(1208,16712007873),(1211,2040049),(1212,32437673631758),(1214,36876296263881447094837295),(1215,9150670557827942441133),(1216,576496490458308633),(1217,529893348768790962596945256530),(1218,4665414777546452971141873311023151),(1219,98416425255046),(1220,134703866249397),(1221,8966135548799832473746),(1222,1094498968963571890),(1223,73450582456316567458594962),(1224,8523413684433464967302),(1227,68611041800172174246895671),(1228,56630687948814),(1229,1040455773166624934),(1231,7342335626572483805222),(1232,1040449725651321031),(1233,7896026205551488917518),(1234,1058470171944542378),(1235,4353895519991332724758),(1236,8855274904080005603375),(1238,127008023109782),(1240,10133692430),(1241,517946396499173414),(1242,4169459592354651783182),(1244,16712114383),(1245,1094495119666118810),(1246,1121528813870399654),(1247,43433863667734),(1248,7600896314770914394139),(1249,8855274911783164182555),(1252,7600923336362504347663),(1254,837768498281513018),(1255,810742502202261534),(1256,864790096045736000),(1257,8523413693231168536710),(1258,1094503917571063974),(1260,1094503917638443174),(1261,129207784399021),(1262,132506923630768),(1263,120410953375951),(1264,136905507045564),(1265,7933045807683017572498),(1266,1736849),(1267,1085496717980590253),(1268,129207314391179),(1269,576522881690107951),(1272,1121528814205984944),(1273,4722911481653657034831),(1275,136905036882101),(1276,1121528809910419486),(1279,134156593750204),(1280,2039989),(1282,981886983817388046),(1283,16174973073),(1284,120410617634973),(1285,130305551204533),(1286,1121523315976298665),(1287,508950193568473105),(1288,62126769504303),(1289,837756402579759239),(1291,129207314800794),(1292,9150666051479267508390),(1293,106113475526672),(1294,391843957598109727),(1296,8671005660219421343883),(1297,9150688575523980214422),(1298,6715326496793754263686),(1300,16174776493),(1301,124806650757288),(1302,98967590600871),(1304,133605361377415),(1305,120410080764061),(1306,8855473107551103574127),(1307,16711852216),(1308,16711753912),(1309,4722875446807444709393),(1310,8855148803289835233310),(1311,69823804974949733793865862),(1312,1094506661450473502),(1313,1040418382992457758),(1315,810742502202212376),(1318,98967590625448),(1319,927840490828922958),(1320,8486430115490425069607),(1324,136902889504952),(1326,75264524642109965081100456),(1327,4058499894839288782865),(1329,481918149437243418),(1333,963870386016215063),(1334,1035926881885814886),(1335,1581102),(1336,3947868970543292342289),(1337,9150620988537844391975),(1338,133605361377481),(1339,133605361377434),(1340,4058639521273291726862),(1343,544997681681260569),(1344,968367938397724810),(1345,355810761995763743),(1346,569500174699681124342946840590),(1348,128656685785135),(1349,549504033309073455),(1353,136355683942519),(1355,78621188775967),(1357,1058470171944280203),(1360,101712409403439),(1363,129207314800787),(1366,129206509478058),(1367,1062978719374221482),(1368,409857804741091353),(1369,8966135553199758000274),(1370,391856601981771793),(1371,117570471175457090184601610),(1373,136905305669839),(1375,16712097980),(1376,66524816007216),(1377,576522881958797360),(1378,544971292731105297),(1380,129206844981436),(1381,16712097961),(1382,62126769504304),(1385,8670987648569691291822),(1387,58035154604911210055196703),(1388,83019235287071),(1390,1121529913650503862),(1391,16175161532),(1392,122406174417886809864421391),(1393,16309199036),(1396,9187573052623585460403),(1398,16309428459),(1399,963876435343433751),(1400,16443662543),(1406,16711647413),(1408,409871000759820319),(1409,9187559539075454533801),(1410,1121528813870096557),(1412,75262421222333824683884594),(1413,1080983764786307162),(1416,126457662529583),(1418,126458199982199),(1423,544997681681326127),(1425,8855256872091256086542),(1426,1053962173397557326),(1427,131955220668463),(1429,74960116079538558556667951),(1430,8855256872091256086554),(1431,1062978719373934731),(1433,7084252335878411902990),(1434,8855419025868774957083),(1435,391845606865494045),(1436,711631420401696798),(1437,409860004838105105),(1439,65894058092349051996995631),(1440,136905372786872),(1441,8043744286519219970071),(1442,1094506666081501295),(1444,8043618165941666365563),(1445,3947895998188370518033),(1447,1117025762320244814),(1448,576525631207882843),(1449,62126769537071),(1453,1080992568060108912),(1455,16174653597),(1456,1117019162029252638),(1457,1080962878159519856),(1460,864793391291850816),(1461,98967926169768),(1462,8929043885775195013239),(1463,1085462078800461854),(1464,126456051982451),(1467,16174817453),(1468,1053955574985613390),(1470,1117012566570098778),(1471,1117021362931589240),(1472,1053944577990287390),(1475,355816808235900945),(1476,1053944579600900150),(1477,8855491099955487432747),(1478,7600896314764337471503),(1479,1089973375009251358),(1480,95662813470746),(1481,981886983952359454),(1482,1116994974384054330),(1483,1117010369157455950),(1484,8670956114573656211590),(1486,981886983549706264),(1487,1117024661198004336),(1488,1035927980054863896),(1490,981886985562972214),(1492,1085496718316282025),(1494,391856601444900889),(1495,16711606453),(1496,1094503917571096749),(1497,9150548929847785488503),(1498,1117024663345487984),(1500,133605092925618),(1501,4501487489178541875226),(1503,1080992565912625264),(1504,8892389113697733558444),(1506,1117019163908300858),(1508,1022435325195247754),(1509,136355684073591),(1510,1089997567486255182),(1512,9150666051479267893455),(1514,1058470170803527819),(1515,981897980947685454),(1516,120410282090635),(1517,74961924180243597642252408),(1519,8670987639219748421766),(1520,963857189662777374),(1521,1080990368768385136),(1522,1035945572509343772),(1525,1089973374069727248),(1526,1089973374606598168),(1527,1053944577587634200),(1528,981886983012835344),(1530,981871590654828571),(1531,8486484144393913065499),(1533,391856600371109905),(1534,1053968769125048378),(1535,1053968771272532058),(1536,8633724803119682150415),(1537,8966153568148090634440),(1538,133605361377482),(1539,1121498023584948377),(1540,83018429882399),(1541,128658297176175),(1542,1035947773545898086),(1543,1080990366889271354),(1545,1035930177131929702),(1546,1080966173405634672),(1547,1090003063702249584),(1548,1116994970424639603),(1550,1117024664419237999),(1551,8966176086146227060875),(1552,120410953343115),(1553,8855473063568490938479),(1558,981890284366291008),(1560,927843786075037774),(1561,1049465170840576134),(1562,1080983769819603056),(1563,1053968769527701568),(1564,1085496717980680366),(1565,8892389113697934983342),(1566,1035941176476033082),(1569,1053968767246000158),(1571,7084401006901038776476),(1572,133605830647955),(1573,1094495120404177043),(1578,1098983874678390940),(1583,599234011486632664189098901639),(1584,16375849115),(1585,118211393020039),(1589,1085494518219350199),(1592,133605092876438),(1600,131953140301878),(1602,131952066560054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c0018bc9124d 0x192e1288acc8bcb 0x17542bb84e9011d 0x106406487cb13d6) (w 0xb24012836b05aa 0xc002801912c2 0x1742f282cf05ae 0xb54205405d8a3e)) (q (w 0xda402e8aba8817 0xcb419580a480bb 0x147e05d87d2865b 0xb543e584b711b5) (w 0x318c00c836b020a 0x1400182c9004a 0x79c46d401986d2 0x4143638beb074a))) (q (q (w 0x305c397802106d6 0xda416480250032 0x51a00cc2cf0d76 0x1cc010833511da) (w 0x2a9c02645e58032 0x17d2357c5e50422 0x241448f8c3502ba 0x2ec41f6832d05fe)) (q (w 0xb246168211009a 0x2a8461a432d859e 0xcb40b98431049e 0x5540d786f1096e) (w 0x30b416a80c90342 0x6416482110d5e 0x17940c582cf0326 0x167a0b9c019028e)))) (q (q (q (w 0x52c2f184fd134a 0xdac03541a19692 0xb5c16a815900d7 0x844026844f0032) (w 0x6416781730342 0x84457884a7071e 0xb3c00c81730342 0xcb65788502835f)) (q (w 0x84402681af0886 0xb3c00c81730342 0x6bc4518104835f 0xb3c0b981a10422) (w 0x2a9c01041af8032 0x5cc0d081af00e6 0x305a0b9c2cf0032 0x183c16a845502c6))) (q (q (w 0x19a40b1c3d50bee 0xb2401280730e5e 0x5cc19b82cf0a2e 0x6be3968a208343) (w 0x13410483eb18a9 0x3b401d8035035e 0xb2460283cf07aa 0x6be19b82cf0326)) (q (w 0x30d20d0c1730342 0x32422a84570f36 0x145c012823d0896 0xce416782c9185a) (w 0x8260b981a1014a 0x113c22a84570f05 0x31c419c8a21006e 0x5cc16482d50192))))) (q (q (q (q (w 0x294010820907da 0x276201bc2cf0342 0x243c006816509ee 0xb246168517004a) (w 0x30d422f84550042 0x3616780a508ae 0x3460682d50631 0x1ccc22a8457186a)) (q (w 0x29416782c9185a 0x341968020801b 0x1fc03d87c4801b 0x640a588c8814b) (w 0x340528335059e 0x6bc0064019806e 0x58c39740a58032 0xcd400c8669014a))) (q (q (w 0xb3c28b82c9004a 0x92c01b400d801a 0x1e2006c00d009a 0x11b4364401988fa) (w 0x2960ab81fc806f 0xb9421e8143173d 0x426a81790a1e 0x195c11886df099e)) (q (w 0xeec4c541438992 0x41c0a141639322 0xb3406481250b36 0x50e264823105b2) (w 0x1cd20b2c4c90bb2 0x40a18173883a 0x28ac4de4143899e 0x5cc00041a1945a)))) (q (q (q (w 0x62c14941af899e 0xbfc1b9867c83fb 0x240426780011216 0x2df407084d502f2) (w 0x13240d785d90462 0x13240d786770286 0x31241e9420986d2 0x5e41048391131e)) (q (w 0x133c000823109aa 0x18c1e942098502 0x28c42ac40638722 0x5e41c883b300c6) (w 0xfb4264823109aa 0x21b2031c4cf0002 0xdec2bd42938a36 0x19dc19485d90526))) (q (q (w 0x41f686a106d2 0x18c5be84c9099e 0x8c40d781430412 0x18c0c886de80c7) (w 0x1d020a1c34d0462 0x211a0d7c70d06ea 0x50c0d742099256 0x8c426a817900c6)) (q (w 0x2031c4cf0002 0x8c436f84cf01be 0xbfc1df83bc8287 0xc66168802a8527) (w 0x28a2196c097122d 0xb3c0154373856e 0xdd602b85f28057 0x1b12015c02b0c59)))))) (q (q (q (q (q (w 0x15c32a825104c2 0xece30b847b0d32 0x19542bc80250065 0x3407a403380ae) (w 0x95c1d983bf8c5a 0x166401280010066 0xefa019c0570caa 0x1954012800104ae)) (q (w 0xcc35184710d6e 0x16642bc8617004a 0x1ada019c0570caa 0x185c02b8655004a) (w 0x18b400d86a68767 0x11f41d9825704c2 0x9400080330cea 0x19542cc85790c2e))) (q (q (w 0x1a8a000c37b00ae 0x195430b80011422 0x95c015400180ae 0x15c32a85990002) (w 0x1a8c1bd85788003 0x195430b81db03b2 0x1b9c48b401b80ae 0x202432182cf0c5a)) (q (w 0x195401281250bae 0x11ec34c801b00ae 0xdac2bc812d0b6e 0x430b847d0cea) (w 0xf54067808e8037 0xda433a8351064e 0x15e409285d7008e 0xdd40108001026a)))) (q (q (q (w 0x140a015c6170036 0x19d422a81050a66 0x4942eb860d0f36 0x185c01586a303b6) (w 0x1cc02b8655004a 0x400d83750042 0x60c4b240018632 0xb7401289808037)) (q (w 0xb2416a86068057 0x15e06b85a68067 0x6ba06bc4710065 0x92c10a418386d2) (w 0x235c1e0852700fa 0x1c341b78bb9070e 0x15f444a8586835f 0x10ec06a80e108aa))) (q (q (w 0x16541f38329022e 0x42c8802111be 0x11e417e81af07e2 0x156c2bf80490b26) (w 0x1c341b4858d06f6 0x11e42bf8049018e 0x156c2c983690b1a 0x2532125c70d06f6)) (q (w 0x9c386836905f6 0x11e41258129004a 0x164c2a983690b1a 0x27cc000424b835e) (w 0x288a18cc59b004a 0x165447a879f0242 0x1e3c52343198632 0x3242ca88f50f5e))))) (q (q (q (q (w 0xc6409d889713e6 0x438688370b36 0x92c1b4858d035e 0x1602037c06f004a) (w 0x103c1e0886300f6 0x1c341b783850126 0x15fc3ae889a8633 0x16340988129058e)) (q (w 0xdec2ad859106d2 0x156c2c8806f0632 0x20dc2cd84c306f6 0x84000824b0e1a) (w 0x1632037c1af0632 0x1f542ca8b9d142e 0x49c2ad88cb0742 0x94037859708e2))) (q (q (w 0x92e16985870b12 0xe845f68c1f1739 0x11c4125818d0b2a 0x1bc2cb82d90b06) (w 0x92e16985870b12 0x59418cc0df0001 0x44412584cf06df 0xc942c6424b8b0a)) (q (w 0x11bc2ca85930192 0xc96235846d08e2 0x5921bac3a10b11 0x1dac00083750eae) (w 0x38c5ce857d055a 0x161412580cf01ee 0xb4c2c381110b12 0x1bc2cb8003064a)))) (q (q (q (w 0x17a42c040e385ae 0x133c0a180010db6 0x2fb44018b9c8497 0x160c1258a8a86eb) (w 0x165c16b82d90b0a 0x2ac1ba858900de 0x1612055c2d301c6 0x240c0b5837f132e)) (q (w 0xc942c980c910c6 0x77c071c46d08e2 0x4012806f0b2e 0x1bcc53885828497) (w 0x15fc01284870832 0x1bc2cb81e70156 0x1ebc2ca83f30b12 0x2ebc523812f0ab6))) (q (q (w 0xab426f437590b2 0x166c1ba857d0767 0x132c26185850b26 0x165c125851b099e) (w 0x2fb4000858900de 0xfb40b5424b8b0e 0xc942ca85930192 0x5ae235846d08e2)) (q (w 0xc964f281e70ab5 0x2b321bac0df0495 0x9aa192c387064a 0x87c2ad426b90ba) (w 0xb542c2826b13ca 0x1bc2cb824b0b12 0x3d210fc3750b36 0x4142c681cb09b6))))))) (q (q (q (q (q (q (w 0x5ac06f826b0b36 0x2ac2bf85870496 0x87c2c181db004a 0x87e03785970b12) (w 0x2c044df839b0b21 0x2cec1b5855a84d7 0x161c055857f0b22 0x244472811486eb)) (q (w 0x15fc1ba83911006 0x2e821bac24b0156 0x940c980f505aa 0x1bc2cb824b02d6) (w 0xdd61ba80c9043e 0xe6e5f787031739 0xdd42c6826b0fc5 0x3d42628ba10b36))) (q (q (w 0x161c055857f004a 0x164c037859702d6 0x5ae125839b043e 0x1e6210fc39d13c5) (w 0x4141678bb9070e 0x1d4a125c16b0156 0x1e640488bb90fee 0x1634055857f0782)) (q (w 0x162408383250496 0xb3c06f806f0b2e 0xb3c0b5424b82d6 0x2d44063859084d7) (w 0x27942c6846f085e 0x94037859706d6 0x17c000816b0afe 0x92c055826b0b0a)))) (q (q (q (w 0x31e238894680bf 0x4ec23082b90f79 0x1624012805f0ab6 0x165c0b580c70156) (w 0x1dec3fb405f80de 0xb1c02f40ab8092 0x156c5c3857e818f 0x4c409c81290afa)) (q (w 0x1634063858700be 0x92e0378abb02d7 0x22340488385021d 0x4a42bf824b135a) (w 0x17c0b581050262 0x38c361416b818e 0xe1c2c88b9d0002 0x161c082888d070a))) (q (q (w 0x1bc2cb8523018e 0x16140b5859b0992 0x3d2071c05f0592 0x132429180c717da) (w 0xb242c2816b0b36 0x38c2c6846f00be 0x3d2125c06f0b2e 0x11bc125826b8736)) (q (w 0x148c06380e30b1a 0x166c264806f0b2e 0x17c164858502d6 0x148c063826a81c7) (w 0x16140b5859b0992 0x164c236805f0592 0x92e037859701c6 0x11b412587c30001))))) (q (q (q (q (w 0x31c2c380e30b26 0x166c03785970a46 0x2754000406f82d6 0x5ae58a80f481c7) (w 0x2125c6ef0001 0x124310426b931a 0x12433b43258aca 0x20421443758af6)) (q (w 0x1b4c02688d7042a 0x16cc42285d28737 0xb2431481310252 0x4dc2ca439d804a) (w 0xb1c012863f073a 0x25c063439d804a 0x148c31740c78a32 0xefe01282c90c56))) (q (q (w 0x161c2b3832d0b85 0x22ec09b81390252 0x63401282c9046a 0x25c037439d873a) (w 0x4e435a80a087cf 0x1a921f5c0250a22 0x2840ee85970bf6 0xefc09b813907d6)) (q (w 0x1c3401282cd0eda 0x85c28381ff096e 0x94163839d0592 0x37c10b41dd91ae) (w 0xb1c16481dd15fa 0xb1c30d41dd804a 0xb8601282c905c2 0x7741f5c2eb0049)))) (q (q (q (w 0x10a606a811483bb 0x1e2221dc1390ab9 0x11c4bc44438a22 0x12ae25580008897) (w 0x4e42c6832d0ad9 0x18841fc85c9026e 0x136e1b480250592 0x10fe288850d087d)) (q (w 0x9227bc2cd139d 0x228c38641998332 0x142423281991456 0x12243ec419983ba) (w 0x273c02a844314da 0x6ec16481e3059a 0xfcc26d8025073a 0x1c320ccc4650332))) (q (q (w 0x14240cc8507097e 0x143449f84f68333 0xaec2ab89cd004a 0xa9c15982bf057a) (w 0x666012839d0332 0x776400806f0b59 0xafe2b2844b0b45 0x772170c2e109b5)) (q (w 0x4c409b83f9058e 0x136c02a80250272 0x209442a41dd85c2 0x118c283843f074a) (w 0xd344ad870d08aa 0x2a1401283f90ba6 0xfe40ee85c109b6 0x94164819907d6)))))) (q (q (q (q (q (w 0xfe4112839d0a22 0x1db422580a08333 0x66401281390252 0xe8c1a488d483bb) (w 0xb860cc80250a12 0xb821a4c2cd0b81 0x7c2170c02505d6 0x81c012813103ba)) (q (w 0x6661708199046a 0x9415e82bb0d99 0xb861d182fe83bb 0x28dc4b884231591) (w 0x940cc82ed05d6 0x14444d48984873b 0x2aea1d1c0250592 0x10fe1ce83eb92ee))) (q (q (w 0x14340bc83811611 0x81401282c90a1e 0x1461943a38746 0xb2447d821f12e2) (w 0x6f4335421f8252 0xbb451b821f0746 0xe7411a80df0002 0x4e421f88cd12ee)) (q (w 0xb820dec0250252 0x37c1f881bd107e 0x6641ce82ed146e 0x25e430d40df804a) (w 0x168c2e08813046a 0x4e40dd82c901be 0x37e01281290262 0x2b7c1df809d0ef9)))) (q (q (q (w 0xa040cc80250262 0x81a04ec0250576 0x66404e82c715be 0x1db204ec0250576) (w 0x165a0dec3f915be 0x166c56f821f8a46 0x37c0cc81bd013a 0x1b3204ec0250576)) (q (w 0x7740cc809d0d3e 0xb1c5e041bd81be 0x6640dd80251456 0x77415e8ade83bb) (w 0x2740cc8025037a 0x6f610f859a813b 0x6f4166832d0ed9 0x2ea406f83bf0142))) (q (q (w 0x4e40128199013a 0x2114103409d804a 0x94166876d058e 0x4c40f840a1877e) (w 0x28606f80250142 0x2b7c57682b30705 0x77405081bc83bb 0x6ec01280df013a)) (q (w 0x27601281370332 0x9c2050c6f50001 0x16f40bc40df87ce 0x9404e8a6e8333) (w 0x1b7c04ec0f5004b 0x134372807281eb 0x20dec009000a 0x9444b41dd9286))))) (q (q (q (q (w 0x5ae012816a83e3 0x16d2103c0251139 0x165c345862b1562 0x94455421f8baa) (w 0x9c623e87e2846b 0x2159c0250a41 0x940ef42bb8e52 0xaf601287d083bf)) (q (w 0x203ac02500e9 0x128c00042e18722 0xe0e2538000865b 0x13021c8c3ed0001) (w 0x1b94000439d891e 0xefe24783f28747 0x21f3c4a10001 0x9417443ed893a))) (q (q (w 0xb8e01282e285d3 0x210cc48f0431 0x12dc00043f38962 0x10fe01284e287f3) (w 0x21c3c3870001 0xe3c000438b8716 0xe7e247839e871f 0x21cbc3970001)) (q (w 0x127c0004395872a 0x112e01284848887 0x2241c0250905 0x123c10b420f841e) (w 0x12162598000842f 0x2109c2130001 0x9417242118422 0x121e012848685cb)))) (q (q (q (w 0x2244c48f0e41 0x123c3dd449d8fd2 0xfc624783f0893f 0x2250c8070001) (w 0x1e0400044a38bb6 0x12c64448000894f 0x23da259c8d10001 0x123c47d44b7891e)) (q (w 0x136e43080008983 0x2271c90b0001 0x228c00044f78d7a 0x143e012887c8a1b) (w 0x2288c0251141 0x123c47e45219212 0x149e24788a68a47 0x22a9c48f125d))) (q (q (w 0x123c49842438486 0x15e624788e28ab7 0x22bec0250f85 0x25b40004245848a) (w 0x160e24788e68b03 0x214ec29d0001 0x944484591931e 0x167e4dd80008b33)) (q (w 0x1b0a2d6c0251011 0x944f545b7804a 0xfd601283f48baf 0x232a2edc0251171) (w 0x278400045e5804a 0x93612680008bd3 0x22f9c90d0001 0x29dc00045f79316)))))))) (q (q (q (q (q (q (q (w 0x181e53a80008bf7 0x2306c8030001 0x9446e4617925a 0x190e55f80008c5b) (w 0x232acab30001 0x1cb4000467595ba 0x5600a80008cfb 0x1ada34cca410001)) (q (w 0x2d1400046a3804a 0x1abe2478a928d4f 0x1d7a35ac48f16d9 0x943f046b7891e) (w 0x1af6012883c8d77 0x288a361c48f1795 0x123c5e646c5891e 0x1b362478b4e8d93))) (q (q (w 0x236dc0251475 0x300c00046e59042 0x110622080008dcf 0x2228c4510001) (w 0x123c49d46ef9772 0x1bce63880008de3 0x317a37ac48f171d 0x312c000471b891e)) (q (w 0x1c8624788b28e3f 0x230ac0250c29 0x301400043dd87ba 0x1ca639f80008e4b) (w 0x2396cae90001 0x943cb472f8e6a 0x1cfe0128b2a8e6b 0x23a0c0251585)))) (q (q (q (w 0x123c0c0437986f2 0x123c01282008303 0x147628e80008403 0x7e2145c48f0515) (w 0x123c3aa41f9804a 0x8624780208ea7 0x2039c48f00e5 0x123c39347559282)) (q (w 0x6e60dc80008e4f 0x23abc7870001 0x2bb400047038e06 0x1c5624787148ebb) (w 0x882230c02508c1 0x2b2c0004221804a 0x44e24781128ebf 0x213ac2750001))) (q (q (w 0x120400044b98972 0x1db657180008903 0x23bcc79d0001 0x9401b477b8f2a) (w 0x1e060128882806f 0x202dc02500b5 0x58c00042938526 0x1e0e483800082c7)) (q (w 0xf223c3c0250f35 0x5cc00043c9891e 0x15162a2800082e7 0x96012848f004d) (w 0x2013c1830001 0x12d40004183835e 0x2e9412c87328003 0x123e3678640835f))))) (q (q (q (q (w 0x13c225acb270139 0x1cc04e420d841a 0x1e56101809c8f13 0x2723cbc4750139) (w 0x11d431f479b96e2 0x1c8404e479d8c6a 0x141c23189888f43 0x2a2404e44638a12)) (q (w 0x1ea623b80c88f4b 0x1a223d5c0630139 0x11ac31547af9616 0x4dc06f47bb8c52) (w 0x1efe36b809c8f7b 0x17023e1c7610139 0x49408347c7822a 0x1c0c41247cd8252))) (q (q (w 0x1f4639282e1068a 0x1f6e16886a30c05 0x14623f0c917128d 0x1e123f4c091135a) (w 0x79c30a47ed942e 0x4c41b4861d0c56 0x170230ac12f0aca 0x180a3f7c1791062)) (q (w 0x1d0431047f9915e 0x14245198455066a 0x1c5401080730572 0x159430e81e7013a) (w 0x18ac236812f0262 0x28223a0cb710c4e 0x84039870d0212 0x11e404e41098e2a)))) (q (q (q (w 0x2dc431383690c42 0x112a3a0c7410212 0x142416884550d56 0x4c4315812f0572) (w 0x42604e87150212 0x18ac27781e70c95 0x22341b48105074a 0x192c05586208c97)) (q (w 0x4bc2b281310c3a 0x42439084cd02f2 0x4263a081230b82 0x20dc083854b05c9) (w 0x1d04098870d0c3a 0x18ac09684750c52 0x192e084862108de 0x192a355c5190fed))) (q (q (w 0x33c3f647fd86d2 0x4b43f4811505a2 0x192c3a081230b82 0x18ac23886030f76) (w 0xc64084c1090ffa 0x192e36c86248c07 0x4bc192812d1345 0x9a3a0c1230b82)) (q (w 0x136e3a0870d09b6 0x180c30ac12d0c29 0x4b43f785848c07 0x180c0978325075a) (w 0x192a1d6c1230b82 0x4bc192861b0fa2 0x42409185c10c06 0x1f6a192c3ad02f2)))))) (q (q (q (q (q (w 0x4bc2b28325020e 0x136c09681310c3a 0x1702192c3690212 0x188423781230156) (w 0x1594192862b0c06 0x180c31086ab025e 0x17040978565025a 0xa5410a43258246)) (q (w 0x2e521d6c8d70a0e 0x8c41b9806380c6 0x27426dc4cf0372 0x1194258870c8c07) (w 0x1aae0c9809c8c97 0x1daa3a0c3691815 0x1d0404e47db819e 0x6c40c983f10f26))) (q (q (w 0x11942848373160a 0xf4a1b9c64b09b6 0x208c25b83a50fb6 0xdcc5148465054e) (w 0x137441547db8c96 0x1f6c3f6c6450c62 0xadc1538b770462 0x5e21b9c3731452)) (q (w 0x141404e47db918e 0x1ff623d809c8fdf 0x5544f881e914b9 0x1ffe18f88fe83d3) (w 0x332401c259084d 0x26cc2e140cd830e 0x18fa0c3c15d143a 0x201e2d986510e6a)))) (q (q (q (w 0x180a404cbfd0139 0x20361b986038042 0x18f44ed8505128d 0x3244f38742902f) (w 0xfc4406881708f6 0x3240c8897e8e87 0x11e6232847908f6 0x2fdc2d886190c9d)) (q (w 0xdcc5bb8b5f08f2 0x11e61b986030e86 0x60202bc0570c99 0x7a623281e9160a) (w 0x180e0e1843f0ced 0x32416c8bf50ed5 0xa9c3f6880d08fa 0x11945bb89511452))) (q (q (w 0xdcc5af847903d2 0x1cfc06447438462 0x1dac5fa805705b2 0x12b43a1860306da) (w 0x123420c87ed1046 0x28a44a882a7036a 0x1194118847903d2 0x2ddc5af837309b6)) (q (w 0x6d612c843e80af 0x27202bc0570c95 0x26844c841e99726 0x11c415943738006) (w 0x119623886fa887f 0x32223cc0730565 0x1e0406444db896a 0x7440d2835a8c07))))) (q (q (q (q (w 0x1f4306406780ce 0x1b9a03ec59104d6 0xf143e9830d062e 0x2dc3e341a585c2) (w 0xf4c06781a50122 0x1ec30641a585c2 0xf40d285df0b23 0xf6170872507a6)) (q (w 0x9fa0d2c8330b45 0xbfa13fc325026a 0x244422b84b10ffe 0x9fc30d464b8722) (w 0x9fe01e81110a32 0x18aa37dc46f0c81 0x1dc115473f88de 0x3cc07b85e280ef))) (q (q (w 0x1f1e236809c8e87 0x77a3e9c4c30139 0xac404e47ed88de 0x2a402e83c68563) (w 0x310c04e40a98a86 0x1742a383b48fff 0x24438380bf0152 0x2a603f85cb06fe)) (q (w 0x17521dac1db0905 0x32423885cb86d2 0x3404e480d85aa 0x1214082480d901a) (w 0x20345f085470e7a 0x13bc39b40a98152 0xdac2ee8acd04a2 0x4141d283690baa)))) (q (q (q (w 0x2a405882c90b8a 0xd6c02189b10153 0xcdc1678932901b 0x318c4068917001e) (w 0x1f8c048807f0152 0x1fbc064400f86d6 0x5c36a878d05aa 0x3403f80bf00ba)) (q (w 0x343fe4817801e 0x3242a484d11043 0x205c056856f05aa 0x1e7c359454980fe) (w 0x1b54064809d0a0a 0x3405f805d05aa 0x152403f8399074a 0x261c32a456f801e))) (q (q (w 0xe7c2b780ad0296 0x2b6007807f0a92 0xe7c17e80e30a15 0xe2c17f450b8732) (w 0x1e3435f83bf103e 0x142c2a4c017082e 0x2b420b814b002e 0x2b62b1800f00fe)) (q (w 0x324087812b1265 0x2a4383809105aa 0x3e00780ad059e 0x2b400783371019) (w 0x2b619b8622801f 0x4ae06487a91801 0x2b605480910159 0xdac16789330fc5))))))) (q (q (q (q (q (q (w 0x2a60548091015a 0x412056cbb30771 0x7c05f873d074a 0x2b403f800f0776) (w 0x53c37e815102a6 0xc041dd801f0152 0x1fc1bf8091001e 0x1e341b486d6801f)) (q (w 0xe2a054c017003e 0x7c3c681050f12 0x31405486dd002e 0x742a4800f00fe) (w 0x3c03f80c5003e 0xe9406584ee8153 0x3c06080a9020a 0x140c22a844a8153))) (q (q (w 0x175434c85dd015b 0x1a5c0af8a1c817f 0xb443fa84a30a7e 0x38c3158c350a06) (w 0x5e4056801f003a 0xb440338502815b 0x2b40e9822f0192 0x27409b801f003a)) (q (w 0x38c58a8137017e 0xd6c17e8341003a 0x31400f80170006 0xe7c1cc82fb074a) (w 0x3c06080a900fe 0x1a2c236868680cf 0xb4460786b9015b 0x4dc05f80670d66)))) (q (q (q (w 0xe941ad834101c6 0xbf400b80910182 0xe7c00e80030732 0x1fc062801f0152) (w 0x19e1b58369001e 0x114a054c2d100b5 0x193205fc1470296 0x202435c8bff0742)) (q (w 0x31635c858e8183 0x1a20e9c2210ae9 0x1fc04880430232 0x1a44ef87de80d3) (w 0x1e6a034c0670776 0xe1c1a087eb0ec2 0x69c082836906ba 0x5c035434193be))) (q (q (w 0x19c00780690682 0x52c1ac845280d3 0x1a403f8017028e 0x308c35a809c802f) (w 0x53c0a881530bce 0x841b4800f00fe 0x5c3c68105070e 0x1ae03480670776)) (q (w 0x109c31e80370c81 0xb2c09d81070c2a 0xd8c1b4836b0fea 0x4141c38021074a) (w 0x13bc358414f85a2 0x744052801b04f6 0x10544cd84490596 0xdac1ad878d029e))))) (q (q (q (q (w 0x6e08283a506d2 0x175c2ea89170aed 0xdac176814f827e 0xdac0a7415186d2) (w 0x1e0410f414f86d2 0x13bc390814f0262 0x1064010836902a2 0x2dc402d414f882a)) (q (w 0x2bc00d80c9029e 0xe1c1d2802100d6 0x5c3c6810506d2 0x3c048856300d2) (w 0x1f0a00bc0670776 0x175200dc72106d2 0x10c08c80698f02 0x1c8400d833906b6))) (q (q (w 0xda41c283870042 0xeec04880c9020a 0x6e033800f002e 0xe141c380cb0515) (w 0x2f4033801b020a 0x1fc00780170006 0x139c16880c08037 0x32c277872117a2)) (q (w 0xe1c1d28137077e 0x277c0d3810506d2 0xc05e801b04b6 0x3c03383bb002e) (w 0x3e090807f0122 0x5e02688d70429 0x2f5410a89591415 0xe4429081470a1a)))) (q (q (q (w 0xef200dc2fb0cfa 0x133c25a4067801e 0x1fe5938a6e80d7 0x3243d4847b1671) (w 0x306167861e817b 0x196c065c0a312c5 0x3243d4897c8243 0x10d42a682f705e6)) (q (w 0x28c475414f8c66 0x3c4d641518b8e 0xb2c0a74153911a 0x15343d54215858e) (w 0x11d421a82d10c66 0x13240b98666843f 0x5ce32c8797099e 0xbcc17883af0b8d))) (q (q (w 0x3240b9854d05a6 0x5ce21a8659043e 0xa8414a888506c9 0x153402684fb0cba) (w 0x196a10fc173086a 0x9ee26a825b82a6 0x87c10a817300f2 0x53a10ac2d10f52)) (q (w 0x9ec0a8821505b2 0x5460b9825b02e6 0xba20b9c2d90b8d 0x1fdc2b542158382) (w 0x87e09680df06f6 0x12416889790c65 0xa2c1bd856a8517 0x5fa10fc21f0b52)))))) (q (q (q (q (q (w 0x1ddc0da428b8a96 0x6d622b848d0832 0xa8613d81530241 0x18ca10fc21f0cb2) (w 0x13e43d142ed85a2 0xf2a1a0c2f505ee 0xeba17ac2f505e6 0xd6632c82f305e2)) (q (w 0x87e10f86090542 0xa8610f82d30b8d 0xa841c88057007d 0x171c0a8866105b2) (w 0x5443308457043e 0x544267834082a3 0x544169863282a3 0xbd20a8c21f0b8e))) (q (q (w 0x32c2e3421f89fe 0x54432f84d305b2 0x33c3b340cb8cb6 0xda437342a18c1a) (w 0x87c32e42f58c0e 0xbd631985c705ea 0xd76319821f0b8d 0x32c16c82d105e9)) (q (w 0x87c0b940cb82a2 0x197c269834082e7 0x32e17681510196 0xbc406580db0c11) (w 0x54432f84d305ee 0xbdc17880da8197 0x546168854c81b7 0x197a10fc3ff0ccd)))) (q (q (q (w 0xbc41ff40db81b6 0x106424142f585ee 0xe7e0b380e286c7 0xbce17982f1069d) (w 0x198c304865908e2 0x162a1dcc34d0196 0x14b42e383cb824a 0x196c26a82f10242)) (q (w 0x10561c88ad287ff 0xee432c827b0285 0x36e0a980da84f7 0x112e1dc86590c12) (w 0x196c4b1809b0795 0x1b1a04dc27b0896 0x36c09043cb85c2 0x196404d85c704f6))) (q (q (w 0x197a04dc6090772 0x36e06586630f8e 0xbc406d8193043d 0x32c331865f05ee) (w 0xbb206dc09b05a2 0xffa10fc09b09f2 0x13fc333865d00fa 0xe4416886330326)) (q (w 0x87c0a8809b0462 0x19720a8c09b01b6 0x4820b9c7c502e6 0xb642e38173072a) (w 0x8f443b853b0ef6 0x36c04d83410722 0x11bc32c846b0cc2 0x32c3318151013a))))) (q (q (q (q (w 0xbca04dc09b05da 0x196c0a986590a36 0x26c269865f09aa 0x26c16a861e8137) (w 0x247c1fc82fe8197 0x216c207853b02da 0x187c1c884510dca 0xcc442740db8136)) (q (w 0x5b448f82cf05fe 0x187c1c884510a76 0x36c1c5891d0136 0xb3c0a740db8722) (w 0x1984090c09b0c3e 0x26c06040db81b6 0x187c16a80da8183 0xbd432f40db8136))) (q (q (w 0x5460c98a8a829f 0x18241648647059e 0x36c065814f0cce 0x196a0a7c09b0c3e) (w 0x197c0a784d10e06 0xda41ac40db81b6 0xb5c2e380cb0c12 0x26c30f80db0cc6)) (q (w 0x1984065812081b7 0xb5c1ae40cb81b6 0x187c065865d059e 0x30431940cb8136) (w 0x80406540c189f2 0x187c1798659001a 0xbcc32c825b0136 0x198c1b4865881b7)))) (q (q (q (w 0x182406d847108fa 0x32c26585be81b7 0x182406d865f08f6 0x32c060809b0c3e) (w 0x26e04d861f05aa 0xcf408284850d61 0x1a5415d834708b6 0x17dc113829f1052)) (q (w 0x13dc0be832d0956 0x5b41c880050006 0x139412240c181c6 0xe4417d850d0e5a) (w 0x23d451640cb89ee 0xe643bc860b048a 0x5b433a80c10196 0x5f41c88003000a))) (q (q (w 0xbfa060c0e309ee 0x73412683470646 0x264427b80e305a2 0x1d5206dc0c10722) (w 0x41427286b1071e 0x4860be8145067a 0x242fb80cb0731 0x73433e83470242)) (q (w 0x264427b80e305a2 0x32e06d80c10722 0x38c1c882490955 0xe44124850c81b7) (w 0xe620a7c0cb01c6 0x38c06d814f00da 0x213a036c0090196 0x10cc17c82cf0242))))))))) (q (q (q (q (q (q (q (q (w 0x30427b817d0722 0x1b407180cb02d2 0x108c445848081b7 0x36a090c17d0722) (w 0x38c1c8812109ca 0x8440a240db89ee 0x32c03680db0a1a 0x1b61c880e30182)) (q (w 0x1b41c883470e01 0xd5c41682c48183 0x141c46b82eb052a 0x14343c9845f07f2) (w 0xe4415d867d0182 0xfe462a40c180da 0xdf417f812f0272 0xd52065c8d7063e))) (q (q (w 0x104409f84190bae 0x92416b812d0a22 0x51c00d82c5033a 0x1b94283838f05d6) (w 0xbfc3a783f911ae 0x32c18a83070622 0x6cc2238391053e 0x1b422e84570182)) (q (w 0x6c28687008037 0x6e036839108ba 0x6c25881050239 0x16dc326401b8722) (w 0x3065c6811680db 0x32400684f9031d 0xb545c840cb85aa 0x218c3b1883481b7)))) (q (q (q (w 0x201437482fe8243 0x4fe01080730126 0x30c402581270acd 0x1d0c16c85ff0192) (w 0x8427c82d3027e 0xf5447680fe8097 0x2b4c3f583f0827f 0x840648b8d066a)) (q (w 0x53e02184f900e6 0xcd439386e91069 0x4fc1e080730042 0x5a602580210226) (w 0xc342f680550a85 0x1ed41e088350786 0x5a402582d10192 0x1cc01083350662))) (q (q (w 0x5b61908a508097 0x12c22982a307a9 0x5ce0b480730042 0x2fc0b9892707e1) (w 0x840b4804b0f4e 0x1e9c05f404b80e6 0x150c21785ec817f 0x8405f83350f6a)) (q (w 0xf4a05fc2d300e6 0x842f1839300f6 0x2fe02580bf09f2 0x278a0b4c38513c9) (w 0x233400289e5070a 0x7c3c682d10192 0x2ec05b80af0086 0x8403980bf0096))))) (q (q (q (q (w 0x8422e8aae815f 0x27942b3417380e6 0x170c61880930092 0x1e3405781131426) (w 0x12c05f80b7003e 0x10c27c80730042 0x12e0b48420803f 0x34408a40af8012)) (q (w 0x7942988ab70a52 0x5fc17481ad055e 0x137438a8c3100a6 0xb543f58c1516d2) (w 0x113c1f884570596 0x170c0a7819d1536 0x7c19d802f0086 0x64c60c80730042))) (q (q (w 0x44c2d2863b0bc2 0x8437f809b09f2 0x7c48c801f00e6 0xbfa00fc0730042) (w 0x14e22e844509c6 0x62c28b86790391 0xb7411783670fba 0x2fe17d80210a42)) (q (w 0x1d8c1e08395028d 0x2fc2cc40d19502 0xb1c32981dd0166 0xb3c22484450c56) (w 0x165c0cd80c90972 0x2fe0cf802101a2 0x278a0a7c31b0ba9 0x2ec05b814f001e)))) (q (q (q (w 0x3440cd80c90122 0x67c05f81470042 0x2fc0a3830d0786 0x14c28440bb833e) (w 0x14e01080bb052e 0x21a05dc3350939 0x843d040878712 0x34635686aa817f)) (q (w 0x6a05ac0b50eb1 0x51e18b83c505c2 0x1e20b4c60d0035 0x6ec02d40798dbe) (w 0x28c4d68178831f 0x464315819b8122 0xb7429f809d042a 0x14408a41ad831e))) (q (q (w 0x272028c09b0232 0x270c08a41b387c2 0xb3c2ea8c3504ea 0x72605c80eb0122) (w 0x7260e482cf1829 0x1cc026820f177d 0xb3c40a83c0839b 0x12aa0e4c1cd0392)) (q (w 0x5a41c884f70776 0x1ed448c8554841f 0x5f410782158042 0xb443f3817502de) (w 0x19e44b5416f8392 0x23c0bac57706ce 0x32415c85b5166a 0x175434582d1054a)))))) (q (q (q (q (q (w 0xd9c116417d85a6 0xb44064896b0cf2 0x17540be80e70b6a 0xb84345805305a6) (w 0x124c0ba420f870e 0x39c2da82d10192 0xb1c0be853f0ca6 0x175434586ef0142)) (q (w 0x724169819f07ae 0x160417f40e7841e 0x155402986ef155a 0x2ea0bac21501ce) (w 0x39c2aa817501f6 0x7bc2ea40bb842a 0x19cc0ee80910166 0x85407385550176))) (q (q (w 0x9ac224849c8177 0x4d42bb40e780a6 0x194c4008597032a 0xa9c33985d50c56) (w 0x39c15282d3058e 0x39e0e482d10192 0x165a071c31701c5 0xb4406486d11002)) (q (w 0x2ec0e4862b0baa 0x4020bac67305a6 0xc3417f82d30236 0x1400186ef02ea) (w 0x267a080c0e70176 0x46e34b85150a2e 0x46c1e280911149 0x175416880c90fba)))) (q (q (q (w 0xb8413582d307ca 0x5bc05d80e30392 0x40407380cf0ce6 0x1b442cc859681cf) (w 0xb4418983670f96 0x72431580bb0dde 0x165a05dc2c70ca6 0x54c3ee86d10d1a)) (q (w 0x18ac16883130192 0x4060ff82c70ca6 0x3243ee899f0779 0x1a5c16883e507ce) (w 0x52419c867d17aa 0x145c05d82130202 0x14c0e480210a2a 0x138c1b940bb96b6))) (q (q (w 0xb4415d839108ba 0x92c24c86a48203 0x46e0e481010ca6 0x46c1f387d70781) (w 0x18ac28a80c90fba 0x84c0a4810103fe 0xb4416381c901ce 0x2d6c01080530176)) (q (w 0x7fc0e4849880a7 0x194c32186a501ce 0x8405d82d1058e 0x2ec073829516b6) (w 0x38a05dcb5b0042 0x2ec00ec147003a 0x14e5ad802100a6 0x2ee10187590dad))))) (q (q (q (q (w 0x19fa071c77d0ba9 0xa3c32940e78b7a 0x16d407985d50596 0x19041028c1501d2) (w 0x39a080c62b01f6 0x1ec0678b270eb2 0x45208dc0f30baa 0x13404e8735046e)) (q (w 0x33c08d876b0ef6 0x16d432085d50102 0x3cc32980fb091e 0x2e2c531411b81d2) (w 0x1904067877b0d3a 0x32407480fb091e 0x13341e0867e828f 0xb9a0b7c08300f6))) (q (q (w 0x5bc04e89790382 0x19042ea80cf0196 0x194c07d848f0b6a 0x46c31580e901e6) (w 0x2f8a08dc0c9028e 0x51e041807b0782 0x19e453c8327027d 0x3433f86730df2)) (q (w 0x240a3809d0392 0x3a407985d501f6 0x51e16a80c90d66 0x114a0b7cc150139) (w 0x1b5c356833503fa 0x19041028c15019e 0xfc40a3862b01f6 0x1c2c07d8c15013a)))) (q (q (q (w 0x16440734175828e 0x18ac07985d5019e 0x51e0ba814701cf 0xb540bacb2d0cfd) (w 0x33c3bd87610176 0x51c07985d500f6 0x5f616a81008177 0x2c9c164875902e9)) (q (w 0x33c0be80c90236 0x51c07985d500f6 0x133c0b740bb8176 0x1354306867e81e7) (w 0x3cc16480e682eb 0x2ec07d82c90c56 0x1340ba809c81cf 0xb54080862b0ef6))) (q (q (w 0x20403d80e70236 0x2ed2040c0bb028e 0x84438f838307e6 0x3ac1e040bb872e) (w 0x2ec266867f0726 0xf4a05dc0090c56 0x20405d84cf072e 0x39e59387908177)) (q (w 0x16d2075c2cd0ca5 0x2041e940f39066 0xb5426d40fb872e 0x46e60a80bb0203) (w 0x231a079c0f30ba9 0x2c8a0a3c5d50cf2 0x104a0bac5d50cf2 0xc1c11f832302ba))))))) (q (q (q (q (q (q (w 0x1b5c1ea832b05fe 0x3ec05d8a17077e 0xb642ea80a3071a 0x2741c9867f0102) (w 0x285c042804d0176 0x19020becc810102 0xb54315820505a2 0x1f0a0bec0fb02fa)) (q (w 0x2ec0408a17009a 0x2041e9817d010a 0x5f612b82c2810b 0xf02071c9c301c5) (w 0x2140a340a7814e 0x32416982cf0c56 0xf020cac67f05a2 0x6541c9819f9812))) (q (q (w 0xb4c16885d50192 0x5ba0cac0850ce6 0x5be07d81950176 0x3ec0ca80850235) (w 0x190409680f28237 0x1b2c32940f3832a 0x38c31582050262 0x18ac05180f30b2e)) (q (w 0x65432080bb0236 0x2ee33f85d501f6 0x20405d839307a5 0x214073816e8103) (w 0x6c35940818102 0x2cc0b440bb8ec2 0x38e12b87348167 0xb5c1ed862b01d6)))) (q (q (q (w 0x48c2da81250b2e 0x1ab400d820281cf 0x3ce04787e281d7 0x13a42bb80e70baa) (w 0x4bc04080e70baa 0x1f842bb40fb859e 0x3ec31580df025e 0x46e07385d5025a)) (q (w 0x18ac08d83df0c81 0x1a2c096859701f6 0x3ee07385d50102 0x190208dc2d50e31) (w 0x4520cac4cf0f62 0x175404080fb166a 0x4d406f41c981ce 0x7f607385d50392))) (q (q (w 0x19cc0fe889b0aed 0x175404080fb166a 0x40c04341fd81ce 0xeac25f82d1042e) (w 0x16c08283890112 0x133c11880810042 0x37c0fe85e70122 0x724051867f0012)) (q (w 0x3ec07385d5000a 0x14079862a800b 0x15dc04080fb166a 0x175404c8597026a) (w 0x175459a811501ce 0x21e07380fb0102 0x14315805913c9 0x4ea02cc0870cfe))))) (q (q (q (q (w 0x18ac16480fb01ce 0x19ca002c059000a 0x1425781051136 0x21c33f80590aee) (w 0x39c2ea80fb166a 0x14c61a40058102 0x16604d852e80a7 0x2b82043c09b1095)) (q (w 0x26c55b40898136 0x2a638580a88137 0x17ea073c0530139 0xf4a046c091011a) (w 0x2342ea80b701e2 0x2a2046c60d05c2 0x14e0468053059e 0x19cc0758329069d))) (q (q (w 0x14c0b481530d3a 0xf0c180808d0d16 0x14e0a980528153 0x19cc23e808d01cd) (w 0xb440648b9f00a6 0x53c064408d8632 0x14c04682d50172 0x1da2029c0a90122)) (q (w 0x8c4031408d8222 0x2a6237846080c7 0x88205bc111018d 0x11b420140b9899e) (w 0x39e263809c818f 0x139a078c0030241 0xe2c08240f38bde 0x40e4bc85a681f7)))) (q (q (q (w 0x4865f287fd0b61 0x18f423d84d10139 0x486120812112f2 0x32409080bd0561) (w 0xcdc07d83ce8243 0x7260a98240829f 0x194c32085ad0b69 0x7fe100824083fb)) (q (w 0x93c2068ad31159 0x141c62a82230452 0xe943a980ed0592 0x3c340835b0aa6) (w 0x53c1678c21079e 0x53e29e8035066e 0x53a100c6c30139 0xda451a414f85aa))) (q (q (w 0xfc433481f3013a 0x53c01d82d116e2 0x1c9403083370fd6 0x83e19b83d5066e) (w 0x133404e85bd0f75 0xf3c1c584cd09ce 0x241b48105002e 0xcdc107814f02f2)) (q (w 0x3dc16580fd019e 0x31541b580a48013 0x5640e885330916 0x19a4227867d103a) (w 0xc7445f82cb0012 0x3b401d833700c2 0xe107800301fa 0xf52004c46b0b65)))))) (q (q (q (q (q (w 0x1e22001c3370006 0xfc41e540178a0a 0x14f401a86691442 0x2960f9809c80c3) (w 0x53c052807d0d01 0x14141f7853d01fa 0x29600180c900c2 0x2945b8807d1629)) (q (w 0x14f407e806107de 0x2e0404e4061829e 0x3b637a809c814b 0xf9424d837f0d8d) (w 0x2e410285d30cd2 0x170400180c90dea 0x1843f5814f0e26 0x3dc2e18035066e))) (q (q (w 0x29205cc53d01fa 0x1c4c05c867d017a 0x3f401d8003029e 0xd403087eb01ee) (w 0x23cc01dc3370a7a 0xcdc0a787eb02f2 0xd6030853d006a 0xd41b58813022d)) (q (w 0xc29e80cf0076 0x2a9c5ef4003829e 0x23b4001814b0006 0xee1fe85d6806b) (w 0x272030c25105c9 0x1c5c04e40a58daa 0x170c5d685868173 0x25c0ca40bd8c6a)))) (q (q (q (w 0x26b412040f784ae 0x13a40ca85bd0122 0x56616a86b2829f 0x656397875f09ad) (w 0xd2107c47d14dd 0xe442fb4211866a 0x6760ce8b2e8427 0x856335846f0d15)) (q (w 0x1eb210bc1c305d1 0x1b3404e421f840a 0x89e16084628447 0x8a632680e10c61) (w 0x27211bc4cf0049 0xe443ec423d82ca 0x92623881de848b 0x272126cbc50139))) (q (q (w 0x3a41e8424f8286 0x133c0f840e98726 0x9d6237850e84b7 0x83213dc3870779) (w 0x864152420d84de 0xa7e16386d2851f 0x272009c013047d 0xbec394429f853e)) (q (w 0xb543f442938526 0xac63e080c8855f 0x27215cc7130139 0xe441fb42bb8d5e) (w 0x58402c85408583 0x8141c0863880b3 0x273a0b0c497092a 0x2ad42b342c391ea))))) (q (q (q (q (w 0xb66432862685a3 0xb7631081c31101 0xbb62e887c70ba9 0xbc634d84730d41) (w 0x189a003c00713a5 0x272179c62b08da 0x242da42f58e96 0xbde354809c8013)) (q (w 0x188217ccb150d55 0x1f8a13fc0a304fe 0x143c32242fb9602 0x1d4416a87208623) (w 0xc4e18881df0622 0xc6e18981830a71 0x1d4416a81830db9 0x1b4c04e83130636))) (q (q (w 0x1f4a189c3130036 0xb545be431b8042 0x4bc2b8431d8626 0x1540c688cf0faa) (w 0x193431c831d0192 0x1a3c18d801b0d12 0x6c369809d0626 0xc4e189868f0636)) (q (w 0x23d4515427184e2 0xc6e1fb878f00ae 0x11d41a6863f0c36 0x9c4189847d0192) (w 0x22d418d862e863b 0xe420481d0863f 0x6c43b289dd067a 0x23d428481e30fca)))) (q (q (q (w 0x1e3c378831b064a 0x165201cc45707ee 0x87c40381b1825a 0xc7c01c86110eea) (w 0x32423a851b069a 0x9c418e831308fa 0x28c0b482408073 0x74607081150122)) (q (w 0xac153876d0e19 0x1cd42d9812d0b2a 0xf8430887750f3a 0x11d41a687e30036) (w 0xae01c831308fa 0x192433b828b0c41 0x8401582228073 0x840a982ba8447))) (q (q (w 0x2a243f142238446 0x3241bd892884e3 0xda4015811105aa 0x141c11386c48577) (w 0x24456f83bf1202 0x8ec15387710482 0x70c102876b0b7a 0x44431a84590c42)) (q (w 0x186a0e1c51b0056 0xda40e142278516 0x60c0e1c2230576 0x88c5cb85b68447) (w 0x902111c02b0c6a 0x18840c182bb9292 0xb041118a890fc6 0xda40e1802b0c6a)))))))) (q (q (q (q (q (q (q (w 0x88e26385b68387 0xac0e183690cd5 0x191413a86408057 0xb5430141c38c6a) (w 0xc4e04d85308583 0x1c8418dc2350d49 0xc7e23783a0863b 0x1b62190c02b0385)) (q (w 0xecc2dc432b86ea 0x1a94195812f065b 0xd060f887e2866f 0xcde01083370986) (w 0x19cc33b873b0a1d 0xc860158321066e 0x1dac2cb812d0d9d 0x70c070862b01ee))) (q (q (w 0xc7413a802b0642 0x9d601580210642 0x1dc418ec12d0b19 0x19dc310876b043e) (w 0x1c840e180e104ea 0x1a3a0e1c02b0642 0xac0e182150fa6 0x1cec18841c38042)) (q (w 0x9d601586390c82 0x26b43f583391791 0x1a3c5e883bf152e 0x70c01584c30d5e) (w 0x38408d431184ea 0x1cec18880248237 0x46e1b5811a8623 0x46a190c1530d5d)))) (q (q (q (w 0xac0e182750622 0x46c160868a8237 0x70c010802b0642 0x18ac29f814e8237) (w 0x53e08d81c30056 0x137433d836b0acd 0x9d60e1811b029e 0x79c160c5ad0b45)) (q (w 0x9042de81090aca 0x9d41b580e102a6 0x53e08d81c3029e 0x9640a98b43084d) (w 0x53c31c868f0c4a 0x192208dc1c30236 0x2720a7c021046a 0x54c15d41c381ae))) (q (q (w 0x53c0e1861d04eb 0x194c318864d0042 0x46e015811b0912 0x2e7c34582fb0c81) (w 0x53e01586730056 0x18ac2db81d10405 0x1904339814f0682 0x46c015868b186a)) (q (w 0x74617d8676829f 0xd42188c1cb0fc5 0xca416a80c9171a 0xac07581110c7e) (w 0xbee17d811b0036 0x15b4190cb4b0191 0x137c3b8812f05aa 0x53c17d86350ce2))))) (q (q (q (q (w 0x32217dc11b0036 0x18e434482d507c6 0x3ac0a782fb0cd6 0xbee08d801b0056) (w 0xcac1ef81350b35 0x41c39a432b8c5e 0x159419285a3026a 0xca4507832b0992)) (q (w 0xb45be8711172a 0x3ac36982fb013a 0x46c015814f0036 0x53e0a98bb481d7) (w 0x15ea17dc1530a71 0x16e409782d50642 0xc8635084df055a 0xc84195c4c70391))) (q (q (w 0xac00d814f05f6 0x2ea0a7c0eb0236 0xac006809d05aa 0x53e0a780eb0236) (w 0x53c07581530db9 0xc8608d801a85f7 0x1b4c17d802b05e9 0x11ac2db43378642)) (q (w 0x25243dd809c869f 0x1b4c19b81530482 0x53c075802b0642 0x1ebc1d040eb85f6) (w 0xbec075801b0da6 0xca075c11b0056 0xf64318864d1602 0x194c616864908de)))) (q (q (q (w 0x90208dc02b01d6 0x193406b81530446 0x3ac32986570c62 0x194206bc11b0056) (w 0x35c3918321069e 0x3ac32686310ca6 0xe941e9402b8056 0x13e418f86a481af)) (q (w 0x56c24d40eb8e42 0x155400880870aa2 0x270c1e989e906fe 0x13e421a8111019e) (w 0xc6a008c0810bf2 0x1e2c2fd408789f2 0x5a400e826b130e 0x7c4324411b8722))) (q (q (w 0x12da0a7c48916d2 0xe141e7415b88ae 0x1c745ed42238e1a 0x27a419642fb8676) (w 0x191438e89030ab2 0xbec11186a50056 0x20d40cf42fb8056 0x1c744818c6b0bda)) (q (w 0x88c06483310676 0x32c04e419f85aa 0x190423783d5019e 0x402111c4c30c6a) (w 0x67c080c22309f2 0x88e01582fb0986 0x2e640a581451431 0x88c19d871d1206)))))) (q (q (q (q (q (w 0x35a0cfc02b033e 0x32c0ad879f019e 0x324357863503e2 0x32e015819f05aa) (w 0x16ac09688310b19 0xdec2b681d90b5a 0x13e40f88111044a 0x90416a80c90196)) (q (w 0x1912065c19f0d5e 0x32c0808677010e 0x21e015819f0d5e 0x190404a846f06a1) (w 0x21c19380cb0c6a 0x67c3578340810f 0x19ca06bc08709f2 0x21c27c80d70816))) (q (q (w 0x21e0cf86af0196 0x114512812d01fd 0xf4c43183c1081e 0x11638682fd070a) (w 0x123413e807b0199 0x4ec16284211426 0xdec1e9810b0fca 0x23d428483a50752)) (q (w 0xac22b815b0f3e 0x191203dc0870222 0x207a065c67701d6 0x1c3c2bc833b0ac6) (w 0x33604983d507a6 0x444057889b0acd 0xf343f840af819e 0x334057813f01fe)))) (q (q (q (w 0x18d430d8111065e 0x1882057c0870056 0x18aa06bc09d0e7e 0x4d42ae40eb846a) (w 0x87c156806f1136 0x13e439080eb0ed6 0x4b410f805e81ff 0x1dc43b541018212)) (q (w 0x33c08080ff0c42 0xac0578721019a 0x2be043807b0196 0x1384066c4910f59) (w 0x1fdc2b381350b0e 0x190430d846f0146 0x3aa07fc7210c6a 0x42075c4f90e42))) (q (q (w 0x8141d085bd08de 0x3fc27c872101d6 0xfec06580af0482 0xb74015808700f6) (w 0x32c057824101fe 0x192c008c08700f6 0x4bc509407b8056 0x1ac42cf837d147e)) (q (w 0xe4441f81970646 0xac03d80878236 0x84a03dc0110222 0x2be250838b0ef6) (w 0x20fc17f8323032d 0x3ae05780cb8722 0xe4403d80ff80fa 0x3182008c02b0022))))) (q (q (q (q (w 0x4141ea813f0a66 0xd6a03dc003066a 0xf5418a80cf048e 0xac0088335006a) (w 0x194a080c14f0023 0x44401580450fda 0x11600886310912 0x1ec208dc8330b4d)) (q (w 0x18740518489020e 0x18c4096811a829f 0x11412080a3029e 0x18c408080330c3a) (w 0x21a019c0110c92 0xcc088802b0c96 0xac019839101fe 0x11c45b4809c8067))) (q (q (w 0x41432980c90716 0x9041b484a9098e 0x54c47683cf0e0a 0x195c01983350006) (w 0x1b1a008c02b0022 0x1dbc412403381f6 0x1161df89010de2 0x21e3bf80551369)) (q (w 0x51207dc4890365 0x257c001899b016a 0x1a8423586a4816b 0x406031809c81ff) (w 0xf2073c0e70481 0x1aba08dc6dd0992 0x21c0644145808a 0x1b340a286a505aa)))) (q (q (q (w 0x1e0435241458986 0xac0a2809c829f 0x44138801100e6 0x3ee008807301f6) (w 0x51600883dd0e19 0x21a0cbc02b01f6 0x9045cb8bb5098e 0x4416a80c90fa2)) (q (w 0x21e0cb802b01f6 0x1f2c0cfc1350b2d 0xd420d9c0c903b6 0x4d427a80a9086e) (w 0x1540e5863f017a 0x65c04e8b79039a 0x1f4416a82410192 0x44401580fb0022))) (q (q (w 0x1f440734087810e 0x9c4043865701f2 0x21e008802b01f6 0xb5435787c306d2) (w 0xefc006802b016a 0x147205ac0870022 0x21e05a80870022 0x27445a817f0c21)) (q (w 0x149c1d28507054e 0xac3788045104a 0x21c390801100e6 0x4403987210f2a) (w 0xac0a28045810e 0x454048860c816b 0x1b7415085fa817b 0xae0158045010e))))))) (q (w 0x21c022c39b0139 0xac00880b50406 0x3e41f083d88057 0xae04380110056) (w 0xb586d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136901345615986),(1,14698537099),(2,131951261278320),(3,571996610354788217590283305126),(4,1080992563899260956),(5,98967590600843),(6,13893034107),(7,14161666199),(8,9150643533478849101855),(9,4353679326864226770951),(10,927828392308236318),(11,1053968764561678383),(12,864758206583922735),(13,129208120197234),(14,1058472920454586482),(15,118205755318287),(16,14630740083),(18,119854687215726),(19,132506587947122),(21,9150625505336444272671),(22,1117021362663121002),(24,737845512785097024938428432422),(25,129207314800754),(26,1058466322848497798),(27,67077793439799),(28,74962293205209711851782222),(29,35969712593148463387369486),(30,986406528108871734),(31,8707921672960638042284),(32,9187577553474702426318),(34,1053944579600859246),(37,66196621561609045002043537),(38,15704932475),(40,14942272553111632732182),(41,1080982120619196528),(43,16174653495),(44,252553672137058329290067755014),(45,1080990366084055158),(46,136903090692231),(47,118210386133016),(48,12415672380),(49,1117025211222253623),(51,118211393142935),(52,8855148791199837839390),(53,8855364963981750362159),(54,8043645172144388177979),(55,14429650968),(57,15704481907),(58,67078330368055),(59,75264524646616314158694552),(60,9150620994039563894894),(61,1058466322848366750),(62,8338914727845095194738),(63,131955221340271),(64,131956093378672),(66,1080984320984899696),(67,9150625497639460200479),(68,14942074387581001416719),(69,128654806835287),(70,981886983817388059),(71,25840603840529),(73,120410953392282),(74,100610615795727),(77,14351814606019314769930),(78,8188248174),(80,136903291977842),(82,1117019165787373678),(83,118211594100883),(84,508966136822898705),(85,968334398326038545),(86,1080990369036755034),(87,71032915284526946693070962),(89,8671010164365583343730),(90,9150670555076613324831),(91,6899902022266128687127),(92,8855364983773429940254),(93,1080983769014222959),(94,986406523544789018),(95,1117012566570066030),(96,62266542610549452566683674),(97,16712081601),(98,69521278227977871993069590),(99,4464621029225151258671),(100,1425454),(101,71032915284527498193911922),(102,304569824024196453342768259097),(104,9187559539075588767862),(107,8855364996967569473590),(109,100610615795738),(111,83566574952471),(113,292766415063326745),(116,986406529451401363),(117,581901642010849261904649961586),(118,6862900429039982198814),(120,7933027805382155903111),(121,614090803668666511791135604766),(122,1117019163639890030),(123,594267438150850188057484976153),(124,1053947878404218944),(127,1117024664687673455),(128,9150670530332903456823),(129,7084252321034669383694),(130,1736911),(131,1116998272919207993),(132,100066095161398),(135,981886983817388054),(137,102265118482547),(138,2080587798),(139,2080587790),(140,2080555022),(141,9150571448942011015282),(142,1062978719844090062),(143,136905372819534),(144,4665484103398169130937943388471310),(149,8633859932003519160335),(153,43435407302687),(159,8080583733674698309770),(160,1053962170042114076),(161,15436013623),(163,72543149947066438432251951),(164,98416089710726),(165,124804368777350),(166,14905419600110310195234),(167,9150665991548769845295),(168,9187316283116817489967),(169,15503909071),(172,131956831871087),(173,1117025214511349875),(176,4422025844167269766211133808238647),(177,38386042735230309766337391595998986354),(178,136347428249630),(180,1058472920454709362),(181,1035945574254198894),(182,569514684466311547505743290383),(183,1080984316958081134),(184,1035927981531660455),(185,112711351361651),(186,72543150055178119934566447),(188,14362787926),(190,4243043903368260214809),(191,66524816048183),(192,132506386399347),(193,16174997618),(194,1121509569798824014),(195,56221212536232844496142391),(196,136904768397465),(199,1080990362594361391),(200,16712081486),(201,16711630971),(202,9187559539076192452722),(204,963870379506655258),(205,8523328107235927908375),(206,1062978719373975691),(207,131951127035928),(208,9187564043223227007144),(209,554009278982619191),(210,6715317436811363737622),(211,128657491943547),(212,8043645173793991540800),(214,41210936160199455351396705962859814943),(215,8043618185731868467257),(216,128653397409816),(217,1080959572443013144),(218,72846451394196114055372855),(219,463901001410535466),(220,16711524466),(222,128655411011707),(223,34760712756848120325087279),(225,824225809937866816),(228,127007486066774),(232,74961001698890085780906015),(233,8633724811920540033040),(238,118207567519858),(239,64878904459323),(240,136902687924377),(241,819754099772031030),(244,8043618172537393758238),(247,102809639051286),(248,67078128787503),(249,128655343706227),(250,1085496718316085393),(251,7084382987553988771984),(252,8855148781301615951902),(253,4280162589091381600311),(254,8855301948774091194416),(255,963872583026892910),(256,1117019159613300846),(257,131957100494959),(259,67077591982135),(260,126458267320526),(261,3947959048583220944910),(262,1121523315238166681),(263,12952920143),(264,129207314800774),(266,1080983771161682010),(267,74961001739456566415335472),(268,819754100241612915),(269,131955691208848),(271,36574359992890324420911129),(272,67078129016879),(275,72846451439265645635051578),(276,8043645209524696244251),(277,9187523489386238115992),(278,8855148803294063091727),(279,1080969473349263407),(283,119854485848119),(284,569517102465524759047630151767),(286,1116959785179602974),(288,14362820694),(289,9187537022178641166450),(290,71032952232041246404968562),(292,531487985532100655),(293,1121525514999611506),(294,9150620990737002381370),(295,126452025376823),(301,549502381759848495),(305,1053948428160032798),(306,770172164820566063),(307,1974477),(308,1058466322848489614),(309,1017933926738837618),(310,535964093476372503),(314,69823103872510913023500319),(315,16712081639),(316,8855301933373747224606),(317,118211795796082),(319,542280003749715227038449917975),(322,37177383831479907825082399),(325,1085496710933258295),(327,465521978768795551508016021619),(329,75264155653179249926963314),(333,1058472916629209118),(334,1017933926604693618),(335,1053962172525101166),(343,8523328103394550415383),(344,1121523314097201198),(345,67077927714871),(348,7896026205549476298782),(349,7896044183110117941279),(350,1035941172181123119),(351,55011880825167410387869727),(352,6715317440110234353712),(353,8892389084009711517726),(360,56220363666230087157997599),(364,1035941176207597622),(368,120410953375858),(369,35738154893360),(370,4362567736),(371,4362567728),(372,4362534960),(374,8855473070164486832158),(375,8671010166567827783815),(376,1117021365884354671),(377,1080990366620835894),(378,8855491099956159103034),(379,8855473088856184504384),(380,9187514494281879830638),(388,8855365002462174257199),(391,1058432781837066270),(392,55312894655361610257227807),(393,2028377149487147582856308617043978),(396,2039922),(398,113260234391576),(402,12215099446),(405,1040445325859299447),(409,69520318826149255135592495),(415,8634062633026260156620),(417,69520835371002770173059103),(419,129207784546474),(420,106115086336030),(421,8634004073580612993071),(425,60478441701390),(433,1049400842967154736),(434,16174973135),(435,14228775057),(439,65428592713758),(444,1103502317779837042),(456,129208120270962),(461,128655344189563),(462,1117027411990839411),(463,8671010155020405497970),(464,67078129041473),(465,842271545871089778),(467,1058432781971808286),(470,134152633868434),(471,355825057190502431),(472,1117019165250478158),(474,4169459615997977174063),(475,8634112156677228879995),(479,15705333875),(483,9150296712869919252510),(484,950359589014364275),(492,9150449851752139046976),(500,194621209395299),(501,16711991503),(502,134705409843314),(503,15705358563),(504,15436898419),(505,16712114290),(506,62129386938416),(507,1085496717980942542),(515,9150422813657874776121),(522,71032915284523648158122098),(528,8080619762471717273746),(531,517946396499173398),(532,50029859676182),(533,1085494518957547689),(534,105564860842038),(536,1117025214175510701),(540,1053962170176331806),(541,106113341292560),(542,508942495712141337),(543,549502384041549871),(544,1121528264047370354),(545,134704335839346),(552,1017933924591100018),(556,8043708259925788049435),(562,106110456291358),(563,8633941019887026421824),(564,72543150100214118355427370),(572,128650578870327),(575,1080967826968477808),(576,9187537018878160076914),(579,62129789796400),(583,8855301948774091194429),(591,1103499570611110003),(594,544997684231405615),(595,16712040562),(596,1040445326933483655),(600,15839436914),(601,120410953326706),(602,1080977168454828079),(603,136355281272947),(608,981902930495455347),(620,10403045407),(622,9150449853955188408377),(625,124259244089458),(628,8855419042361449373723),(630,72542633375163836296192038),(634,1053944577050763280),(642,128658296397871),(646,124259109585010),(649,1035941176878686272),(652,963870386419859479),(654,15705170034),(655,968389382498607239),(657,1040451375120064627),(658,69521278245982925996023839),(661,544983387358937113),(664,14315123789751604543522),(665,1103511116020621519),(666,9150449851754554531870),(667,11031603344631304355874),(674,1058466323251191922),(675,1117010365936230430),(682,1080944184179867760),(683,810742502202245148),(685,1058466323318284403),(688,1035930181091385402),(702,63229301415995),(705,981902930159935603),(716,35737819283481),(719,986400482003206258),(720,130306826453197),(726,35738087718941),(727,8855148803290908991518),(731,64878568759355),(734,47832447049754),(741,113810057592862),(749,63229301448791),(751,819735405792378934),(754,64878568890427),(756,136905036890226),(759,1116992773750186014),(761,124256962101362),(762,508942495175229478),(765,120410952908914),(766,124807254859944),(768,614076294640216592248522268702),(770,1053962171786944566),(773,15772434605),(774,120410952876146),(775,132506923524303),(777,4464575984431777832985),(778,1117006519256457270),(779,124257364779122),(780,4243043903368260198426),(790,64878367170607),(795,1117019164310954048),(801,16711647346),(818,614090802119094960402878291998),(828,8855364983772758269967),(829,62126769504273),(833,864758206584152111),(841,1117019165250486383),(842,1058470170803470504),(847,15772123309),(849,35737886384145),(851,1080988716816547951),(853,136901680873582),(854,131956832059503),(857,131956831797359),(859,126458199466099),(860,50031738740758),(861,74962256289192566078259256),(862,67078330368103),(864,508963937799643153),(865,136354877857907),(868,1035941171979771982),(871,8855301932278463569979),(873,128657491705979),(874,136354878636151),(875,131957100691567),(877,508963937799495697),(878,136353804632183),(879,136354878374007),(880,481917598943272974),(881,579412159856348615777823473678),(885,95659592204305),(886,30238650343438),(887,118211795632242),(888,136355616759923),(889,118211392749682),(890,837756400364838942),(891,132506923581642),(893,1080966172600033338),(897,129207314866290),(900,116561118085184),(902,1974484),(904,1117005969500332110),(906,837769594504372278),(907,1080977170870689822),(909,581898014790542441863391010931),(910,120410953146515),(912,136351656632435),(917,15772000427),(920,16712081592),(921,119859250684024),(922,35738087784477),(923,9150296712868308394014),(924,16711803068),(928,132506856505455),(930,1080992564033478686),(931,1035941174596984862),(932,1053955573106466846),(933,1080992565912526906),(934,927847083804196911),(939,136901278662770),(941,8043428983964883476502),(942,16175161458),(943,16711491698),(944,131957100232815),(947,10133692442),(949,517946946456313882),(950,14295728242),(952,7600923335263932358715),(953,968390482010407062),(958,30238650351641),(960,67078129066031),(961,118211795402866),(962,8043618185727237677083),(963,508967238280683567),(964,128650780237934),(966,1058466322848465038),(967,1085496718316134569),(968,1302574),(969,132506923581610),(972,7933045807684426907800),(973,1035927978041565294),(975,16376537323),(976,1116992771334234222),(978,1053955570690605103),(980,11677851755),(983,1080992568060010586),(985,1058470171474780360),(987,1933493),(988,1998957),(989,1080992565644091446),(990,106106563321879),(991,1080992568865407094),(996,16711852220),(998,136351656960057),(999,10402127886),(1000,120410953334898),(1002,355820107844632593),(1005,963870379506655246),(1009,1499182),(1010,7084401006900703273116),(1012,8523328107242841112599),(1015,1053968764830138415),(1017,43433863667738),(1020,100059182383134),(1021,8043600130098720235574),(1022,67078128984111),(1023,8634112141279972212766),(1024,355814610286403609),(1025,4464630015532946874390),(1026,129207314784410),(1029,67624327675960),(1031,16712106153),(1032,6715263390866586460175),(1036,6973675491067398676618),(1037,47830836396057),(1039,15503794342),(1040,932345736099323951),(1041,1999021),(1042,1053962723422486732),(1043,4501415413990170116127),(1044,98968060395688),(1046,131955691208861),(1051,136905372786901),(1055,129207784661197),(1056,129207784562893),(1057,6715263404610951569434),(1064,15772262588),(1068,136904701305001),(1076,15772262570),(1077,136904701657257),(1081,136905305669845),(1083,1040455772629491847),(1084,7600878300365559554063),(1090,120410818969754),(1101,43432789884945),(1117,8633913996085943459883),(1118,9150404801458388541468),(1123,47832447049742),(1126,927828394320977935),(1130,1121528264315732168),(1132,75264192109763250392547383),(1136,136905037021384),(1140,1121523315976626377),(1145,85217990074399),(1146,16175161525),(1153,127008022913159),(1154,132506923376816),(1160,1085496717980950733),(1163,25840603807761),(1167,127008761258150),(1171,127008022642823),(1172,65894058065312060130574383),(1180,8043708259918338580502),(1186,15772237997),(1187,1531950),(1188,409875398806396959),(1191,75264192600716640523985070),(1195,129207314784443),(1204,136904701190297),(1205,50029859676174),(1207,16711614645),(1217,529893348768790962596945256530),(1224,8523413684433464967302),(1228,56630687948814),(1232,1040449725651321031),(1234,1058470171944542378),(1235,4353895519991332724758),(1236,8855274904080005603375),(1238,127008023109782),(1240,10133692430),(1244,16712114383),(1247,43433863667734),(1248,7600896314770914394139),(1249,8855274911783164182555),(1252,7600923336362504347663),(1256,864790096045736000),(1266,1736849),(1267,1085496717980590253),(1268,129207314391179),(1272,1121528814205984944),(1275,136905036882101),(1276,1121528809910419486),(1279,134156593750204),(1280,2039989),(1282,981886983817388046),(1283,16174973073),(1286,1121523315976298665),(1287,508950193568473105),(1288,62126769504303),(1291,129207314800794),(1293,106113475526672),(1294,391843957598109727),(1301,124806650757288),(1302,98967590600871),(1308,16711753912),(1310,8855148803289835233310),(1313,1040418382992457758),(1318,98967590625448),(1319,927840490828922958),(1320,8486430115490425069607),(1324,136902889504952),(1326,75264524642109965081100456),(1327,4058499894839288782865),(1333,963870386016215063),(1335,1581102),(1337,9150620988537844391975),(1343,544997681681260569),(1345,355810761995763743),(1348,128656685785135),(1349,549504033309073455),(1360,101712409403439),(1376,66524816007216),(1378,544971292731105297),(1382,62126769504304),(1385,8670987648569691291822),(1387,58035154604911210055196703),(1388,83019235287071),(1391,16175161532),(1399,963876435343433751),(1408,409871000759820319),(1409,9187559539075454533801),(1416,126457662529583),(1418,126458199982199),(1423,544997681681326127),(1426,1053962173397557326),(1427,131955220668463),(1433,7084252335878411902990),(1435,391845606865494045),(1439,65894058092349051996995631),(1440,136905372786872),(1441,8043744286519219970071),(1449,62126769537071),(1456,1117019162029252638),(1457,1080962878159519856),(1460,864793391291850816),(1461,98967926169768),(1463,1085462078800461854),(1464,126456051982451),(1468,1053955574985613390),(1470,1117012566570098778),(1471,1117021362931589240),(1472,1053944577990287390),(1476,1053944579600900150),(1477,8855491099955487432747),(1478,7600896314764337471503),(1484,8670956114573656211590),(1487,1117024661198004336),(1490,981886985562972214),(1495,16711606453),(1501,4501487489178541875226),(1508,1022435325195247754),(1512,9150666051479267893455),(1514,1058470170803527819),(1515,981897980947685454),(1516,120410282090635),(1527,1053944577587634200),(1528,981886983012835344),(1530,981871590654828571),(1533,391856600371109905),(1539,1121498023584948377),(1542,1035947773545898086),(1543,1080990366889271354),(1545,1035930177131929702),(1546,1080966173405634672),(1548,1116994970424639603),(1550,1117024664419237999),(1558,981890284366291008),(1562,1080983769819603056),(1563,1053968769527701568),(1564,1085496717980680366),(1565,8892389113697934983342),(1566,1035941176476033082),(1571,7084401006901038776476),(1578,1098983874678390940),(1602,131952066560054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c390839b05e9 0x176a073c011016a 0x3fa07dc6290f76 0x3ec05183a11006) (w 0x2d45e8824101ce 0xe6c01583bf0e42 0x4428e8011010e 0x11ac1ec40b58056)) (q (w 0x3e401583690ca6 0x21c05a80110ca2 0x1e4c0c588268057 0xfc437b83350042) (w 0xac1004087840a 0x39e58887e2816b 0x1a4a07dcc1d0139 0x3064361809d06d2))) (q (q (w 0x1b0c60c80fb0056 0x4b42c940fb8056 0x42c1e940ff8b62 0xda416283a5023a) (w 0x2b7c3cf88f502b6 0xfc422b8c3913ce 0x1d0405a410b8056 0x121a085c10b0056)) (q (w 0x18aa08ec41b05be 0x4b416a859701ee 0x3de3598c0f0d9e 0x303c10f815905e5) (w 0x3dc23680fe828b 0xbca07bcc0f055a 0x51407b876b05aa 0x44403d80ad01c2)))) (q (q (q (w 0x1b5c60786b30d5a 0xac361810b016a 0x10c416240b581f6 0x3de47a8adf0fca) (w 0x12b427c84070d75 0x1b042b3410b8a0e 0x18d4153810b026a 0x444010807300f6)) (q (w 0x304c60a841b09f2 0xb540d983f48217 0x42c17284dd04c2 0x18d407b8c150836) (w 0x13e40898c1300f6 0x3ec05a802100e6 0x80205ac02b0222 0x3ee05a802b16d2))) (q (q (w 0xcd432680870859 0x144c61b86f71872 0x18c401583f101f6 0x2da436182f7016a) (w 0x932043c02b016a 0x1af434340b58056 0xac05a80e10d1e 0x33c2fd80a481c3)) (q (w 0x296043802b01c2 0x38636980870eb9 0x3ee00686c10c69 0x79c07d84dd05d1) (w 0x1ccc20d812f0ace 0x384274802b181a 0x2fc2046c0a5011a 0x116406487d506f6))))) (q (q (q (q (w 0xa24088800d05aa 0x3ee0d7880a81c3 0x38422c83110d15 0x13fc14380fb001a) (w 0x2360528111011a 0xeba070c0cf0bf5 0x32407dc3d5064e 0x18d418180cf05aa)) (q (w 0x2340708241001a 0xac31e8087014a 0x18d41bb82d08217 0xf5440283350b3e) (w 0x904085861b0736 0x33c046808701c2 0xfb461d40e1814a 0x42e22b879f0a12))) (q (q (w 0x19c41bd87d509e9 0xb5406483d30216 0x3414484fd019e 0x19dc18886a48217) (w 0x2640d94113801a 0xb540648285137e 0x32453f831c828b 0x51433985ab05aa)) (q (w 0x44c1e982e10482 0x42c00680d3019e 0x38404680a5010e 0x44e45e880a8217) (w 0xcd405189a70ced 0x145434d8b7f0c5e 0x5140d18324828b 0xf542fd837f0482)))) (q (q (q (w 0xa1c085811307a6 0x29404680e101a6 0x236043802b019e 0x44416a80c10191) (w 0x16f412040a5801a 0x3863be85868183 0x38409a867b0acd 0x1b4c11386410c36)) (q (w 0x23405284dd0c8a 0xdac2bd40b5816a 0x1a3c0e882d50dd6 0x2d4046802b01ea) (w 0x42e580868681c3 0x18943148bbb0c41 0xc143c182fe8227 0xec20a2c3c306be))) (q (q (w 0x45c04e815b812a 0xac07a808d0056 0x1bac1b58572832f 0x141a0d1c2d5098a) (w 0x2720d9c2a70886 0x234070802b0346 0x38601580f5032e 0x36e00680db17ad)) (q (w 0x8ea0cbc1ed0369 0xaa415581e50626 0x14540bf8acd0506 0x30d427f86850be2) (w 0x13c0648bf1032e 0x14545eb80550092 0x6bc08b87330da6 0x2d407080db174a)))))) (q (q (q (q (q (w 0x244379404f811a 0x13c08a8b43022a 0x2d407084ff01b6 0x9aa027c08d010e) (w 0xc170851f0292 0x56c08b40b588a2 0x52c5e481dc81b7 0x36c001851f016a)) (q (w 0xac04e86d505c2 0x3d4027808d010e 0x4bc21040b58056 0x115c2588a0681b7) (w 0x45c02a88cd16f2 0x44400682d50192 0x386043808d016a 0x2240a682ab16a5))) (q (q (w 0x97412f8115013e 0x17ac16a80c91422 0x25433b86730cda 0x343818241022e) (w 0xb8406d4089814a 0x4d45f74095876e 0x25412081150132 0x2de408b80490aea)) (q (w 0x29427e80e10112 0x2d4006808d0056 0x226088804f010e 0x1ec043827f0229) (w 0x22404680bd0482 0x2560888087009e 0xfbc5c4807d0181 0x266306824080fb)))) (q (q (q (w 0x2d4044809500f9 0x21c015808d009e 0x30743ae82f0809f 0x39c1b4815880fb) (w 0xac3ae87408113 0x412046c04f010e 0x1ab417282a70eda 0x22404682f304b2)) (q (w 0xac043804f00fa 0x1f628985b6809f 0x13c318863700d9 0x1d9c0a2406d8056) (w 0x18dc326822900fa 0x13c043802b0c62 0x32416a861d0576 0x193c318806d08f6))) (q (q (w 0xbdc027864d0056 0xac0278637185a 0x16245fd856880db 0x34c2d3812d025e) (w 0x4d440d858880fb 0x90403e889b0ad2 0x21c32486310e06 0x1c2203ec04f00da)) (q (w 0x21c03e834d0a8a 0x119a036c06d009e 0x13c31b806d186e 0x13e355802b8056) (w 0xba2036c837140d 0x1e6a03ec25503ca 0x158404e40878326 0x23622b84a68113))))) (q (q (q (q (w 0x102027c4cb009d 0x2362020c2e107e6 0x108c18583bd06fe 0x13bc0868c46812b) (w 0x24c1c283ab08be 0xbfc47084bb0f92 0x29641f88e9013f 0x2fa05ac03d02d5)) (q (w 0x6c14f40bd8592 0x15ea060c0bd017f 0xca406dca0f0272 0x13243888b9f16fa) (w 0xb240608063005a 0x29ba016c0bd0036 0x188430d80bd9602 0xb6164802d0c4a))) (q (q (w 0x1660bb813d00b1 0x1ef404e801f0231 0x1912060c2c90e42 0x3342c3407580ea) (w 0x77c3228075026e 0xb2439080c10482 0x1d438a809c80eb 0x45a03ac2c90e42)) (q (w 0xf4c09c80cf119a 0xb2c064811105c2 0x2de2060c02d00ea 0x28c04e89bf01d6) (w 0x32416480c10482 0x30601680750596 0xb841e7832701b5 0x46c38886dd173e)))) (q (q (q (w 0x1d416480c100c6 0x3ac5c440c1805a 0x188401e811b03e2 0xb2c06480c10c5e) (w 0xb6164802d00ea 0x1d601681930565 0xa4a016c3190059 0xb2060c2e10966)) (q (w 0x34c421407580ea 0x188430d85a30272 0xb2401680750212 0x188405e8624805b) (w 0x2f618080fa80eb 0xf041e183851341 0x36e0b38a2c819b 0x109c06c8059047d))) (q (q (w 0x1ca02cc4cf040a 0xb408882b300f6 0x54c0ff40d9846e 0xb2406c871501c3) (w 0xb2457740d9805a 0x39e0168091135a 0x32409c89170ac9 0x39e07382c90596)) (q (w 0x285c1cd836b03a5 0x231c2de8047019e 0x1b7412080e7005a 0x54c16580c90592) (w 0x36405f40fb805a 0x54c16486dd01f6 0x81c07340bf805a 0xb40e480bf0326))))))) (q (q (q (q (q (q (w 0x2fe16587a8805b 0x4dc30a87e90349 0x1d8206cc1110592 0x39e01682cb06d2) (w 0x36407388f3142d 0x2fc31f40d98482 0x4c409f40e7805a 0xc08880e7066a)) (q (w 0x13641ea40d981b2 0x3660a980d881cf 0x188202cc0dd00b1 0x163206ec2c9041e) (w 0x11f433b8137043e 0x4c02c40fb8a36 0x16f428d80a3040a 0x90406e80fb118e))) (q (q (w 0x16610786348027 0x36401683fb0026 0x107c21582448027 0xe44057891105fe) (w 0x1fc16580c91512 0x1bec31a40fb8592 0x4dc10f806e8213 0x146c16486210cee)) (q (w 0xb406c80fb0026 0x36402c802d041e 0x4dc2cb4013805a 0x18ac32086a5043e) (w 0x324238851b0592 0x18a202cc369005a 0xda405d406f8036 0xb2c009802d00b2)))) (q (q (q (w 0x16406e802c80b3 0x29bc3de893881b3 0x4e02c801301b2 0x2140a580e70e35) (w 0x1d84238833515a6 0xb416580030192 0x190202cc02d00fe 0x11c4315868b04ea)) (q (w 0xb402c82cb0192 0x30c016807f0592 0x2b4c3b040598026 0x16405d82cb0d4e) (w 0xb403f82cb005a 0x1e6a009c0130186 0x2dc40ef402d8592 0x4c01640598592))) (q (q (w 0x1fe359824e805b 0x1fa042c013049d 0x16a03fc0130596 0x4c044405b8596) (w 0x19c3b940898592 0x138c033c2ff060a 0xb2c61c40bb9082 0x1ef430d40d987e2)) (q (w 0x1ec01040dd8592 0x153c028863881cf 0x10041f283e915a6 0x39c16580c902be) (w 0x15842f084350222 0x191420d82c90c36 0x22406e863d0326 0x1460098c0f0c82))))) (q (q (q (q (w 0x20044d481350b0d 0xb2c064815f1506 0x18f430d80510c6a 0x272028c0130592) (w 0x2dc402d408985e6 0x2b202dc0130592 0xc9409f40ad9292 0x44400182c90f7a)) (q (w 0xb2403f80b481bb 0x4c16586b300b6 0x4dc379851881cf 0x16c08882c90122) (w 0x1fc192810e80b7 0x16e16480e700b6 0x16c356805900a1 0x9fc04c40598026))) (q (q (w 0x21403a407f8122 0x144164805900fe 0x166009805b0d5a 0xb2401680850169) (w 0x31404e402d8026 0x16c3568059005a 0xb602880130592 0xb2403f833501b9)) (q (w 0x1643de8ba480b3 0x44403d40598592 0x14427c870280b7 0x12421d4075805a) (w 0x44406989c1118e 0x1d412081150262 0xb402884f900b2 0xc940d2404980b6)))) (q (q (q (w 0x13e402c82c90092 0x43a024c02d00a2 0x13e402c80490262 0x362016c051005a) (w 0xb2024c02d0026 0x212016c0490eba 0x126164802d0736 0x141402482bf0c35)) (q (w 0xb400982cb0192 0x4e09c81310592 0xb600984650ba9 0x29a024c6f50171) (w 0x1b6c06440518726 0x16e009823c80b3 0x2b7a03ac8770aa9 0x64c127407f85d6))) (q (q (w 0x2660098262810b 0x11b40a1807b03d1 0x162053c0130ba2 0x286c05385c90596) (w 0x17642ea85d10836 0x174423680450026 0x50c00982c90baa 0x4fa053c2cd00b3)) (q (w 0xbb205ac3350006 0x4a40c981430026 0x4c3ff40a7814e 0x1fc164839b0286) (w 0x1b8a053c129014e 0x1d140648a3d119a 0x3160dd81708173 0xb6a06cc1eb0191)))))) (q (q (q (q (q (w 0x73c06440dd8376 0x3ee0dd86b281cf 0x7da086c1bb0ec1 0x6ec121410f8376) (w 0x4a60dd89908237 0xfa09bc1bb14b9 0x6ec353403f8376 0x51650680c8827b)) (q (w 0x4aa0a4c1bb02c5 0x6ec090412b8376 0x5360ce80c88243 0x253a0acc2af0191) (w 0x1e3c064415b8376 0x59e0dd841482c7 0x32203ac0750191 0x6ec05c40c98952))) (q (q (w 0x5ae2118a588173 0x1a076c0ed0535 0x4c405a40079456 0xd418a878d00ca) (w 0x54c15c4035866a 0x4c032c0990592 0xd605382cd006a 0xd405382370035)) (q (w 0xb3400980a700ca 0x3b403f8058806b 0xc3c3558013061e 0x16a02cc2cd0026) (w 0x16e16480590736 0xd400980590171 0x30c09c82cd14de 0xb34016803580b6)))) (q (q (q (w 0x2fc2e9402d80fe 0xb3401680350026 0x4e16480130692 0x16e2016c57d0b85) (w 0xdc2ea40358e6a 0xde2e285d10516 0x167409785af1599 0x1d742ea82e5055a)) (q (w 0x17142e180370dea 0x4c01582310a6a 0x2c4202cc791006f 0x16412780fb06d2) (w 0x14ac092858880b7 0x2da40af870302f2 0x8c4009864f185a 0x49c1178ac080cb))) (q (q (w 0xdc02c80650026 0x48c07b405980b6 0xde01b801300b2 0x8c409187cd0069) (w 0xac2ec86570c8a 0x114a01ac0370026 0x160c19a826901ce 0xfc4420887305fe)) (q (w 0x1660428034806f 0x16e2e8846d0ba9 0x1ab4607807b015a 0xdc3c8823102f2) (w 0xc6401a80590d5a 0xd40c9818f006a 0x23cc0bc40378286 0x1fe1a6811e80cb))))) (q (q (q (q (w 0x27fa04cc035006e 0x3645b582a7097a 0x23840c58905051a 0xfdc48884570f26) (w 0x64c02c8c3d040a 0xfc404c8037006a 0xd40c98143057a 0xd401b808d0132)) (q (w 0xde3c885c4806b 0x4c00881650091 0x1263c8803502a6 0x16619a80c90421) (w 0x5e409683c71305 0x59402c85cd0702 0x167202cc23102f2 0x16405a8bf50c32))) (q (q (w 0x171437a809d0e2e 0xd400881650b86 0x1263c880490026 0x4402b81630585) (w 0x1e440248013006a 0x18c458f86408093 0x16600980490c8a 0x1240b282490ca5)) (q (w 0x16400980350022 0xba40df82b28133 0x164024825909f2 0x440b2814f0132) (w 0x13e40248013006a 0x2da4159405980b2 0xda43a640998026 0x16402480130132)))) (q (q (q (w 0x77c14586448133 0x4c01a801102ca 0x162053c09900b2 0x19da04cc0990516) (w 0x29c23e809906d2 0xa6a024c0590092 0xd400980110f22 0x2cc0a440598092)) (q (w 0x761c8801d02d2 0x7400d816701d5 0x4c008829b00b2 0x460248231006a) (w 0x64c0098095013d 0xac200ec0350022 0x25140a58a2b062e 0x5343db813f01d2))) (q (q (w 0x37400e845d0662 0x8c40098011006a 0x12ec411404987ca 0x13c202cc52305fe) (w 0xf9400e409582d6 0xd40088013014a 0x1a5419a8006803b 0x182c4358a01145a)) (q (w 0xcf2003c013014a 0x28b434a841706ae 0x2e4358a010016 0xfc3db81451499) (w 0x1c005845d068e 0x207c17f400b8c16 0x13c4407817b0976 0x394162403f884a)))))))) (q (q (q (q (q (q (q (w 0x156c40288510092 0x2c0098a2b007e 0x12600880351402 0x207c0928251030d) (w 0x108c11584f102f2 0x12ec19882ff003a 0x1240aa8823128a 0x8c401a80110026)) (q (w 0x1265008a2a803b 0xfe01a803f0021 0x42438b80df0d71 0x48c4b4809d042a) (w 0x74267819302a6 0x55c42882c504ce 0x440058049007e 0x58204cc013006a))) (q (q (w 0x140c2568179099e 0xf9400e803f08ba 0x64c11880350016 0x4400580490022) (w 0x422005c099006a 0x414159821503f6 0x64c41184ad0976 0x2c02c817900ae)) (q (w 0x8c401a8011003a 0x741a28944803b 0x9cc0d0400b8016 0x290a00ecb4112d2) (w 0x5743c88251143a 0x108c48f811b09e2 0x21ac240833105fe 0x6c05780c102f2)))) (q (q (q (w 0xd40088391086a 0x16ca005c00b0462 0xaca008c59501c6 0x1efa01ac00b03e6) (w 0xfe00581f3099e 0x1942024c1530405 0x1d202cc65308d6 0x6c2001c0030102)) (q (w 0x243d7800308d6 0x5f40bc8b371292 0xefc11887450092 0x1643a58203007e) (w 0x1e44009800b006a 0xc086809c8007 0xe00584cf03e6 0x112004c01301b9))) (q (q (w 0xac01b403f8462 0x1e4407940378026 0x2c1cd80130056 0x11600183190462) (w 0xac0b28b8100d1 0x126022800b0026 0x12202cc013167d 0xfa024c0030632)) (q (w 0xdbc0058045021a 0xe00180490222 0x194407c8683006d 0xc03180130016) (w 0xd41b48748806f 0x4c015800b0006 0xda400a40358f22 0x18c009802b013a))))) (q (q (q (q (w 0x8c4005839b006a 0x88200ac7910006 0xac00585d31702 0x5400180630026) (w 0x2c1cd8100806b 0x4201fc0030462 0x11dc31f81250246 0xd400a8037007e)) (q (w 0x5604280118016 0x104409b817b1681 0x1d0400a4035883a 0x1da005c0030016) (w 0x4c005841d003a 0x4400180570462 0x170c02d857c8007 0x2e009802b0ba2))) (q (q (w 0x1702008c0030111 0x4c01580030fc6 0x4200ec791002b 0x1f8c00e819316e2) (w 0xde00781948023 0x25bc13981590229 0x116009804e807f 0xf43798ad90c49)) (q (w 0x64c022809d162a 0x189c30d80130056 0xc3fc800305e6 0x26e462a40458fc6) (w 0xac30d8bf5007e 0xc9405a80130b82 0xfe3c88003008a 0x170401580e10631)))) (q (q (q (w 0x2e243dd8013008a 0x1f8c3c88003007e 0x64401587f8807f 0xc009803f069a) (w 0x4942c2403f8fc6 0x18ac31785c114fe 0x4c01580030c3a 0x2d845454045807e)) (q (w 0x4c01585d50b8a 0x114006803f05ae 0x2d8441085d0808b 0xac01f80030b82) (w 0x11ec07a40498026 0x13e01f80030c4e 0xc5d2860f1711 0x12416b8045009e))) (q (q (w 0x1263fe85d0808b 0x341d38a8b0b95 0xfc2ec85c50b82 0x13e009802b0006) (w 0x3404e81530a8d 0x13c2e984770b82 0xac0018045007e 0x8842e9400d8026)) (q (w 0x187438a8a8a809f 0x194a02dc0030026 0x18aa031c0130386 0xfc02d806986d2) (w 0x59c037405b8006 0xfc001843500b6 0x18b4314405b808a 0xfc001861b00b6)))))) (q (q (q (q (q (w 0x18ba02dc00d05ae 0xcac022406f85ae 0x34001806f00b6 0x116004803e801b) (w 0x54c12084cd02a1 0x3202dc03f001a 0x64c031406f87d6 0x54c12084cd008a)) (q (w 0x21645b14063801a 0x142aa8339128a 0x174500806300b6 0x6c006806f008a) (w 0x1ba002c06f00f6 0x434006819301c2 0x1428e803f000a 0x76c2d6400586d2))) (q (q (w 0x18ac006c3250b46 0xc009861d0c36 0x1416b803f008b 0x108c0ad400586d2) (w 0x16e2668780807f 0x4c31a877105cd 0x14068405d800a 0xf417c802a80c7)) (q (w 0x1f8c00180130b82 0x1be00880050d5a 0x159403ac44113c9 0x188401587851136) (w 0x1400180130b82 0x1e443f1806f0022 0x40a022c0450023 0x4c31885c51392)))) (q (q (q (w 0x18c005406f800a 0x279405585728017 0x1b242e88209070a 0x1ab400584cb0d6e) (w 0x76c0fc400b800a 0x17142e485d50836 0x4c01585d90ba2 0x1ab43558011000a)) (q (w 0xac5b04063800a 0xa9c19940778026 0x4c02086430482 0x18c03b812f000a) (w 0x10203dc0110016 0x8e41204041800a 0x482040c0770082 0x1040408135119a))) (q (q (w 0x2c03180770a2a 0x2e03d80050022 0x2c008800500b1 0x132c29286c88083) (w 0x1dc18c8011000a 0xea005c00b00c6 0x132c0ed8075119a 0x10400585d10baa)) (q (w 0x14356806300ee 0x2e02282d70022 0x1f8c002800301ad 0x32a008c01d0326) (w 0x2e9438a80af007a 0x18ac2f28a8b0c52 0xc009861d0c36 0x140088b270016))))) (q (q (q (q (w 0x1bd414d8b808077 0x4c015809d0083 0x140088b2705ae 0x2c9c355800b0076) (w 0xb8a008c0050022 0x4bc39b859d055a 0x2334105403b826a 0x130c0ed8a430076)) (q (w 0x17542e185c50b92 0x4400580050bb2 0xee00e80130056 0x4c30e800d0c35) (w 0x7401d82d70006 0x36001803b190a 0x28044f284bb18a9 0x3400183250026))) (q (q (w 0x168c069889b0aca 0x186c19286210b82 0x763f180050006 0x12a01dc12f00dd) (w 0x2812022c12f0e3a 0x12e00285c3171a 0xab45d7869f0aad 0x1140258b53054e)) (q (w 0x4bc266824110b2 0xcfa02cc0090076 0x18e00289e506e2 0x2d4c15687f30b39) (w 0x18c02e804b17ea 0x4bc01d81db00b2 0x1334120801d0016 0x159a01dc00d0022)))) (q (q (q (w 0x146c2e186350156 0x12e00284cd0482 0x2c006814b000d 0x904481871d13d2) (w 0x1e0058011099a 0x130418083531251 0x233426682410a36 0x2ac3384059800a)) (q (w 0x1b8400385d30aea 0x12c09d882d00b2 0x83401d822f119a 0x1400984cd0482) (w 0x34008851b0016 0x32004c01d0012 0x7f2004c0090632 0x4c0228007045e))) (q (q (w 0x2400e80030c56 0x1e00884cd0482 0x4bc4e1848f0521 0x4432085150026) (w 0x7400480071716 0x4c0038b8b08d2 0xc640028009003a 0x2c043454007801a)) (q (w 0x19cc2ea801d000e 0x1e00280090c82 0xb0430d40098f22 0xb5c00180130c3a) (w 0x1a005c22f0246 0x4c004800b024e 0x22ec3ea4007800e 0x4c30e86210aca))))))) (q (q (q (q (q (q (w 0x1a8a004c0050006 0x171400a812d0e6e 0x4c015812f0abe 0x3639b87348017) (w 0x4c01580190b91 0x3dc5c04011800a 0x4c015800b000e 0x5423e8077013a)) (q (w 0x14009802b0b92 0xa443068bf4803b 0x151c52180b1031a 0x17042ec80110986) (w 0x17142ce82ad0006 0x4c01580410b86 0x167400a801d001a 0xac2e285c30016))) (q (q (w 0xc16c400b8026 0x2c52006c7e3000a 0x189c04e84cb004e 0x2c0c980070006) (w 0x1aaa006c00d0fc6 0x1592008c0051622 0x168c069808f026a 0x5609680030c36)) (q (w 0x4600580110019 0x3400a826f0e61 0x2a00ac0070016 0xe14386401d8d56) (w 0x42c0028209000e 0x1436484cb0c7a 0x340038011004e 0x7426883428023)))) (q (q (q (w 0x5400680051622 0xb2006c0110482 0xc642e880050e8e 0x27e2006c00b001a) (w 0x9dc00540118372 0x1e44005c007001a 0x1c8438a8018801b 0x1400180130c42)) (q (w 0x5600582d7001a 0x14310847d010e 0x2a002c00d0006 0xb5c00240198246) (w 0x1845a040058016 0x187430d85a3055a 0xb5c00380030026 0x1400c80150016))) (q (q (w 0xab43e682e4800b 0x187430d83250b46 0xb5c00580030026 0x1404640038016) (w 0x22001c0070006 0x2c001800d024e 0xa04001c00b05ae 0x1e1638002800b)) (q (w 0xa004c01f022d 0xe8c001400b856a 0x4e07e8002801b 0xa00ac0ef0005) (w 0xb3c0014019854a 0x7e4a38002803b 0xa015c2d30005 0xa54001402d8546))))) (q (q (q (q (w 0x10614b80028077 0xa022c2990005 0x255c001404b856e 0x17614e800280b3) (w 0xc2030c9f70005 0x185c0014005800a 0x18e5ec80028063 0xa037cbd50005)) (q (w 0x17f4001407586f2 0x1ee05b800280ef 0xa040c1bd0005 0x14c001408588fe) (w 0x21e0f7800280a7 0x1712001c28f0005 0x662044c5c11582 0x2363028439034e))) (q (q (w 0x2092044c0890bb1 0x141c28484430b42 0x4e00980151032 0x561e9838d096d) (w 0x1e22047c3010779 0x7a04ccb7101f6 0xe74283409f831e 0x3ec0128041110a)) (q (w 0x27a052cb71003e 0x6dc0b6409f96e2 0x29e0ed85f5038a 0x1622055c0fb0f35) (w 0x7c30e8801026a 0x19240af84ed015b 0x26942e2864f0c3a 0x7c00380ab0042)))) (q (q (q (w 0x7a057c3f1014a 0x2a0c33b40b1963e 0x2694058c0b114e6 0x8400f81db07e2) (w 0x7c05780a50156 0x189c252862e8167 0x7c05781db0166 0x7c00380af0c02)) (q (w 0x114c0788b98815f 0x231c2cb808502f2 0x19cc33c88010006 0x2bc2ea862b02de) (w 0x2ac0108173134a 0x29400f80fb07e2 0x1204cc01f0132 0x82002c1ab0a6e))) (q (q (w 0x2ae03980a5942e 0x1624057cc071605 0x2ac4e48119012e 0x201404c872b13a2) (w 0x18742e280730042 0x2742059c01f000e 0xc17f804b03c2 0x16240bc80510126)) (q (w 0x8440280970146 0x19244df861d00e6 0x7c2e280b3134a 0x8404c800707e2) (w 0x2ac053400380e6 0x27c00180fb0316 0x71c00f404b803e 0x14402a818480a3)))))) (q (q (q (q (q (w 0x462028c01f03b6 0x294402a8a110466 0xfc402589a500a2 0x8404c800701f6) (w 0x7c04f800300e6 0x14630581e28097 0x14400f8aa11605 0x201404c83f10096)) (q (w 0x27c00180730042 0xc0ed82648097 0x12c2e085d1013e 0xf241e9404b803e) (w 0x76c17382a70032 0x84001804b003e 0x2bc2cb4003813e 0x2d8c05286731002))) (q (q (w 0x18ac2ea80990e56 0x7c04f8021100a 0x1404407404b8006 0x12c00c8085089a) (w 0x27c010816f0432 0x7c04c80fb07e2 0x3ec5b887890006 0x1ff43134003803e)) (q (w 0x25ac04b80fe8033 0x2c4450b86870232 0x15ca025c01f08f6 0x11ec025804706da) (w 0xc00f879b1622 0x645b8801f0092 0x7c3f78b71003e 0x104284404996e2)))) (q (q (q (w 0x124039879308ae 0x622001c3f10006 0x1261da85930832 0x12f422a836309e5) (w 0x94408e862f00c2 0xc22b806080a3 0x2b0434d4085813e 0x216003864f010a)) (q (w 0x21404e81c10095 0x1ff42e88b71003e 0x7c00c8b71003e 0x2dc400f87ef16e2) (w 0x115437680488033 0x7c00380610c9e 0x2c7c32740498d2e 0x7c024869b000e))) (q (q (w 0x285c33740498d2e 0x122025c01f00aa 0x1262e8804b11ea 0x1cc00f82650f25) (w 0x57c28b81c68097 0x4d42c64061803e 0x15b43398649087a 0x1540238a17000e)) (q (w 0x7c039802100c2 0x2844500853480c3 0x1842ea80070b8a 0x1cc024801f0096) (w 0xc00c85170042 0x23d4039404987e2 0x285c05686488097 0x18600f8007045e))))) (q (q (q (q (w 0x155418680710045 0x24404d8029005e 0x19cc40089bf0b2e 0x5e404982ff06ce) (w 0x1a440b78531118e 0x76c0eb81d50bf2 0x55c062821d00c2 0x7c003822f100a)) (q (w 0x15450b83088047 0x1cc02580070046 0xc00c85170042 0x9e2011c049003e) (w 0x8c005800715be 0x1cc001801f0092 0x14450840238032 0x1c30e862b05ce))) (q (q (w 0x1872014c517003e 0x18ac01481db000e 0x1cc011862711ea 0xe00f80030032) (w 0xfc400cc02d0f25 0xc5b8801f031e 0x2403280028047 0x260018023019e)) (q (w 0x1f42fa800516a5 0x1754508825303b6 0x57c00385c50032 0x16ec2e785d108f6) (w 0xc1f8801f0012 0xdac4084005886a 0x142e0811710f2 0x5c00180cf003e)))) (q (q (q (w 0x4aa001c01f16e2 0x7c23c8a8906d6 0x2a240cd8118800b 0xc00f800508f2) (w 0x1cc00f84cf009e 0x2f43fd83ae800b 0x2600f83c30602 0xefc00180350f41)) (q (w 0x14314847700e6 0x88400f4017803e 0x177c03188d48033 0xdfc04180cf0226) (w 0x1cc49383c10012 0xefc01f86210c52 0x13340bc89b1003e 0x1cc31480190e42))) (q (q (w 0x664b585a28013 0x16c0bc40238c4a 0x5c315800902a6 0x17040398003003e) (w 0x176c0bc4009800a 0x11dc004887902a6 0xc00f80050c52 0x15c1458b6e800b)) (q (w 0x2600280070b8a 0x7c00385c50cca 0x28441288094802f 0x8400b80590053) (w 0x171400485d5087e 0x7c0018005000e 0x5e17782108013 0x1bc40664025804a))))))))) (q (q (q (q (q (q (w 0x96c0038038805b 0x26c4016402f803e 0xc01780210fb6 0x293a016c0050012) (w 0x233456f800b03ea 0xc00f802d00aa 0x2e00280570012 0x28e417f804110d1)) (q (w 0x13ac08784bb0302 0xd44f8841d00da 0x7c02b84570016 0x2e0018005000e) (w 0x2012016c4b5003d 0x24401080cd0f9e 0x164010402f8232 0x133c017802c806b))) (q (q (w 0xc00280090016 0x85a016c0090fb6 0xb402a89c90612 0x7c0058009000e) (w 0x614035801e8073 0x2c01c802d00aa 0x2e0048007003e 0x46423880430049)) (q (w 0x1fc003801f0ca6 0x285c0228738804b 0x16640cf402d8042 0x10fc11682b30382) (w 0x1fc012802d0fb6 0x7c0a981790146 0x242678003000a 0x54c00140258016)))) (q (q (q (w 0x14cc3dc40398016 0x10c00b81a8807f 0x7c3298471118e 0x15a2020c0070cae) (w 0x10408c804706da 0xc0028007003e 0x5e405180250016 0x22020c0090072)) (q (w 0x11601c8179118e 0x5c010843f0359 0x1400f80450086 0x2c00484cf0006) (w 0x15ea00bc041004a 0x231c023828b06da 0xe40bc8041002e 0x7c004800b004a))) (q (q (w 0xc040994009800a 0x7c04380910786 0x1e0401a80288017 0x18740058179099a) (w 0x5e00f8621000e 0x1400b82770c55 0x5e00180090b82 0xda40bc805b0c55)) (q (w 0x7c00b8153005a 0x5e00180050012 0x1c8400f802f0f01 0x115410d84b6804b) (w 0x29ac09a85650152 0x187431580250232 0x1e7a012c621000e 0x33c1e98015093e))))) (q (q (q (q (w 0x2740108457022e 0x21e423e80250016 0x142e0801f0c42 0x2400b87210006) (w 0x41401f87868007 0x7c23887810042 0x1c8400280070c3a 0x1a40048003002e)) (q (w 0x62001c0090006 0xa002c625064a 0xce40374003803a 0xe01580028013) (w 0x28440ba400b8632 0x17438180ca802b 0x5e00183910036 0x171430e88010c91))) (q (q (w 0x41c02f8a110043 0x14a012c01f0016 0x9600180250eba 0x41c00a80210b11) (w 0x7c01281790eba 0x5600e800b0006 0x862c682570c41 0x462012c0750759)) (q (w 0x21a014c4d510f2 0x1874324802d80f6 0xf40d381f0805f 0xb6001801f005a) (w 0x27406785fb034d 0xb4310807b022a 0x7c00a8a890006 0xd6400801e805b)))) (q (q (q (w 0x15401a803d0009 0x1c42002c01f0006 0xc01680050632 0x6cc1e9400580be) (w 0x22c59280131016 0xbc04380210742 0x7c00a8a890006 0xa4002851902f2)) (q (w 0x7c00281790a32 0x69c00985fa800b 0x2a24001809d009a 0x1d42834013803e) (w 0xa9c04e808b0872 0x175400885d902fe 0xc0098179087a 0x17042bf801f1512))) (q (q (w 0x4418c85ee8023 0x5400285c50006 0xda002c02b003a 0x282008c00302a6) (w 0xc00e80110f32 0x31c007808e8023 0x187432786570de6 0xc00e801f02a6)) (q (w 0x14c00881071422 0xc002801d003e 0x247c06d8128801f 0x143430587b3060e) (w 0x7400f83910be6 0xc541cf40118006 0x24305800d1052 0xc1c880110062)))))) (q (q (q (q (q (w 0x193c30986568013 0x41c50885890c3a 0xdac2bb400d82f2 0x2c00685d5122e) (w 0x7400f800f0a32 0x1bba006c0050012 0xc1b28adf0076 0x141b4800c801f)) (q (w 0x14001851c801b 0x16003802b001a 0x1d5c03b845f0bd1 0x1400180010ebe) (w 0x7a000c0030496 0x76c058400d828e 0xc0413d80668023 0x297c2bd840506c2))) (q (q (w 0x1b7c00f869b14e6 0x2ec1f28b1f0006 0xc00f81db0022 0x2600480168027) (w 0x1d7200acad7003d 0x4400640178006 0xc019400d803e 0x189c4cc86208043)) (q (w 0x5c01088cd001a 0x1c0c0bc8009002a 0x14001801f026a 0x11c59940098002) (w 0x7c09a8569025a 0x2400ac64d000a 0x9c00880528043 0x46001801b003e)))) (q (q (q (w 0x440bc80170019 0x400180090036 0x21e400c400d8042 0x7c0068625064a) (w 0x4c029400d8012 0x7c05d800f027a 0x10a42ae400f8006 0x5e405189170ae2)) (q (w 0x7c09a812d001e 0x34001801b000a 0x3600080090042 0x1409a881112d5) (w 0x189419285a3003e 0x222004c009001a 0x4d42af81d90002 0x7c00485c5000a))) (q (q (w 0x9b408c4001803a 0x7c000834a8013 0xc0a987d0801b 0x1340018024801f) (w 0x1d6a008c0010102 0x5040bc80a301aa 0x440d3808d0c0a 0x1409a8001003e)) (q (w 0x4e09680048023 0x2b142ec40118022 0x170409a855f0016 0x1400f80110b8a) (w 0x428e800c8023 0x3c36e80030022 0x3e00a800d8016 0x23343d2822f0011))))) (q (q (w 0xc00f81530306 0x1409a80110002 0x4ac1d04003801e 0x5e436e80a30232) (w 0x44000801f0006 0x3c0058005026a 0xc40880228007 0x1409a801f001a)) (q (w 0x2c03c40038026 0x400f80030a0a 0x2c04440018022 0x42e2855f03b2) (w 0x74002801f026a 0x70056 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h95 h97 h108 h110 h112 h114 h126 h136
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u104 := (R (R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112) u128 128)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u16 := (R u80 Z777 80)
  have u40 := (R u104 Z2011 104)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,(R Z2616 u179 179),Z4014⟩,⟨(R u65 Z449 65),Z1447,(R (R Z2880 u40 40) u184 184),Z4121⟩,⟨Z666,Z1746,(R u126 Z3221 126),Z666⟩,⟨(R u82 Z1008 82),Z2076,Z3921,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),Z2680,Z4038⟩,⟨Z529,(R u95 Z1485 95),Z2958,Z4160⟩,⟨(R u95 (R u80 Z756 80) 95),(R u98 Z1828 98),(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u95 (R u80 Z756 80) 95)⟩,⟨Z1070,Z2117,Z3943,Z1070⟩⟩,⟨⟨Z281,(R u95 Z1368 95),(R Z2726 u181 181),Z4061⟩,⟨Z561,(R u126 Z1545 126),(R Z3015 u114 114),Z561⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u97 97),Z3505,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1139,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3964,Z1139⟩⟩,⟨⟨Z342,Z1413,Z2789,Z4093⟩,⟨Z634,(R (R (R Z1627 u16 16) u31 31) u160 160),(R Z3092 u188 188),Z634⟩,⟨Z940,(R u104 Z2041 104),Z3899,Z940⟩,⟨Z1197,(R u63 Z2401 63),Z3985,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,Z2624,Z4020⟩,⟨Z489,Z1467,(R u104 Z2897 104),Z4128⟩,⟨Z671,Z1779,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z671⟩,⟨Z1021,Z2094,Z3925,Z1021⟩⟩,⟨⟨Z185,(R u82 Z1325 82),Z2691,Z4045⟩,⟨Z544,Z1501,(R Z2963 u125 125),Z544⟩,⟨(R u112 (R u80 Z813 80) 112),Z1866,Z3317,(R u112 (R u80 Z813 80) 112)⟩,⟨(R u18 Z1077 18),(R u98 Z2163 98),Z3947,(R u18 Z1077 18)⟩⟩,⟨⟨Z309,(R u95 Z1378 95),Z2745,Z4067⟩,⟨(R u80 Z592 80),(R u127 (R u95 Z1586 95) 127),(R u63 Z3025 63),(R u80 Z592 80)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u98 Z1943 98) 104),Z3613,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2276,Z3969,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z346,Z1427,(R Z2802 u114 114),Z4103⟩,⟨Z651,(R (R (R Z1631 u16 16) u31 31) u160 160),Z3112,Z651⟩,⟨Z961,(R u112 (R u104 Z2045 104) 112),Z3903,Z961⟩,⟨Z1212,Z2511,Z3991,Z1212⟩⟩⟩,⟨⟨⟨Z88,Z1277,(R (R Z2642 u119 119) u123 123),Z4028⟩,⟨Z512,(R (R Z1471 u31 31) u157 157),Z2919,Z4145⟩,⟨Z724,Z1789,(R u63 Z3234 63),Z724⟩,⟨Z1048,Z2102,Z3930,Z1048⟩⟩,⟨⟨(R u1 Z206 1),Z1341,(R Z2697 u114 114),Z4050⟩,⟨Z548,Z1514,(R u126 Z2992 126),Z548⟩,⟨(R u112 (R u80 Z819 80) 112),Z1886,Z3327,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u82 Z1107 82),Z2183,Z3955,(R u82 Z1107 82)⟩⟩,⟨⟨Z317,Z1394,(R Z2751 u125 125),Z4074⟩,⟨Z619,(R u127 (R u95 Z1594 95) 127),(R u63 Z3035 63),Z619⟩,⟨(R u82 Z902 82),(R (R Z1982 u40 40) u167 167),Z3774,(R u82 Z902 82)⟩,⟨(R Z1178 u119 119),(R (R Z2324 u110 110) u111 111),Z3975,(R Z1178 u119 119)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z1433,(R u63 Z2815 63),Z4109⟩,⟨Z656,(R u34 (R u1 Z1663 1) 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z656⟩,⟨Z965,(R u112 (R u104 Z2052 104) 112),Z3908,Z965⟩,⟨Z1224,(R (R Z2538 u97 97) u114 114),Z3997,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1285,Z2647,Z4032⟩,⟨Z519,(R u95 Z1476 95),(R Z2935 u185 185),Z4155⟩,⟨(R (R (R Z749 u16 16) u31 31) u143 143),(R Z1794 u97 97),(R u63 Z3239 63),(R (R (R Z749 u16 16) u31 31) u143 143)⟩,⟨Z1059,(R Z2112 u97 97),Z3937,Z1059⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1363 u31 31) u155 155),Z2720,Z4055⟩,⟨Z557,(R u126 Z1536 126),(R u126 Z2998 126),Z557⟩,⟨(R u112 (R u80 Z823 80) 112),Z1894,Z3493,(R u112 (R u80 Z823 80) 112)⟩,⟨(R u82 Z1120 82),(R Z2196 u171 171),Z3959,(R u82 Z1120 82)⟩⟩,⟨⟨Z330,Z1401,Z2782,Z4079⟩,⟨Z630,(R u127 (R u95 Z1599 95) 127),Z3071,Z630⟩,⟨(R u82 Z910 82),(R u104 Z1988 104),Z3868,(R u82 Z910 82)⟩,⟨Z1190,(R u63 Z2394 63),Z3979,Z1190⟩⟩,⟨⟨(R u65 Z441 65),Z1440,(R u63 Z2823 63),Z4114⟩,⟨Z660,(R u98 Z1735 98),(R u63 Z3137 63),Z660⟩,⟨(R u82 Z997 82),(R u104 Z2056 104),Z3915,(R u82 Z997 82)⟩,⟨Z1232,(R u34 (R u18 Z2561 18) 34),Z4009,Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,(R Z2619 u179 179),Z4017⟩,⟨(R u65 Z450 65),Z1454,(R Z2881 u184 184),Z4122⟩,⟨Z667,Z1763,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z667⟩,⟨(R u82 Z1009 82),Z2089,Z3922,(R u82 Z1009 82)⟩⟩,⟨⟨Z139,(R u82 Z1319 82),Z2681,Z4039⟩,⟨Z531,(R u95 Z1487 95),(R (R Z2959 u123 123) u125 125),Z4162⟩,⟨(R u112 (R u80 Z807 80) 112),(R u104 (R u98 Z1837 98) 104),(R u63 Z3269 63),(R u112 (R u80 Z807 80) 112)⟩,⟨Z1072,(R u34 Z2119 34),Z3944,Z1072⟩⟩,⟨⟨Z300,(R u95 Z1372 95),Z2732,Z4062⟩,⟨Z563,(R u126 Z1546 126),(R u63 Z3019 63),Z563⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1904 u97 97),Z3517,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3965,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z343,Z1423,(R u126 Z2793 126),Z4095⟩,⟨Z646,(R (R Z1628 u31 31) u160 160),(R Z3093 u188 188),Z646⟩,⟨Z950,(R u112 (R u104 Z2042 104) 112),Z3900,Z950⟩,⟨Z1199,(R u63 Z2402 63),Z3986,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1268,Z2630,Z4022⟩,⟨(R Z506 u66 66),(R (R Z1468 u31 31) u157 157),(R u104 Z2901 104),Z4129⟩,⟨(R u80 Z700 80),Z1780,(R (R u126 (R Z3229 u110 110) 126) u128 128),(R u80 Z700 80)⟩,⟨Z1023,Z2096,Z3926,Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1329 82),Z2692,Z4046⟩,⟨Z545,Z1502,(R (R Z2964 u123 123) u125 125),Z545⟩,⟨(R u80 Z814 80),Z1880,Z3318,(R u80 Z814 80)⟩,⟨(R u18 Z1081 18),(R (R Z2166 u108 108) u110 110),Z3949,(R u18 Z1081 18)⟩⟩,⟨⟨Z310,(R u95 Z1379 95),(R (R Z2747 u119 119) u125 125),Z4068⟩,⟨(R u80 Z597 80),(R u127 (R u95 Z1588 95) 127),(R u63 Z3029 63),(R u80 Z597 80)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 (R u98 Z1944 98) 104),Z3706,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 Z1157 95),(R Z2302 u173 173),Z3970,(R u95 Z1157 95)⟩⟩,⟨⟨Z347,Z1428,(R u63 Z2808 63),Z4104⟩,⟨Z652,(R u95 (R u80 Z1635 80) 95),(R (R (R Z3118 u108 108) u123 123) u128 128),Z652⟩,⟨Z962,(R u112 (R u104 Z2046 104) 112),Z3904,Z962⟩,⟨Z1215,Z2513,Z3993,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1280,(R Z2644 u123 123),Z4029⟩,⟨Z513,(R (R Z1473 u31 31) u157 157),Z2930,Z4147⟩,⟨(R (R (R Z745 u16 16) u31 31) u143 143),Z1790,(R u63 Z3235 63),(R (R (R Z745 u16 16) u31 31) u143 143)⟩,⟨Z1053,Z2103,Z3934,Z1053⟩⟩,⟨⟨(R u1 Z213 1),Z1349,(R Z2699 u114 114),Z4051⟩,⟨Z551,(R u126 Z1530 126),Z2994,Z551⟩,⟨(R u80 Z820 80),Z1887,Z3328,(R u80 Z820 80)⟩,⟨(R u82 Z1109 82),(R Z2191 u171 171),Z3956,(R u82 Z1109 82)⟩⟩,⟨⟨Z318,Z1395,(R (R Z2752 u119 119) u125 125),Z4075⟩,⟨Z621,(R u127 (R u95 Z1595 95) 127),(R u63 Z3036 63),Z621⟩,⟨(R u82 Z903 82),(R (R Z1983 u40 40) u167 167),Z3849,(R u82 Z903 82)⟩,⟨Z1182,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3976,Z1182⟩⟩,⟨⟨Z406,Z1436,(R u63 Z2817 63),Z4110⟩,⟨Z657,(R u34 (R u1 Z1666 1) 34),(R (R Z3123 u108 108) u128 128),Z657⟩,⟨Z966,(R u104 Z2053 104),Z3912,Z966⟩,⟨Z1226,(R (R Z2539 u97 97) u114 114),Z3998,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1286,Z2652,Z4034⟩,⟨Z522,Z1478,(R Z2938 u185 185),Z4156⟩,⟨(R (R Z750 u31 31) u143 143),(R Z1795 u97 97),(R u63 Z3241 63),(R (R Z750 u31 31) u143 143)⟩,⟨Z1064,(R Z2114 u97 97),Z3938,Z1064⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1364 u31 31) u155 155),(R Z2721 u181 181),Z4057⟩,⟨Z558,(R u126 Z1539 126),(R u126 Z3003 126),Z558⟩,⟨(R u80 Z824 80),Z1898,Z3495,(R u80 Z824 80)⟩,⟨Z1129,Z2211,Z3961,Z1129⟩⟩,⟨⟨Z332,Z1404,Z2783,Z4081⟩,⟨Z631,(R u95 Z1600 95),Z3080,Z631⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2010 u111 111) u119 119),Z3895,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1191,(R u63 Z2396 63),Z3982,Z1191⟩⟩,⟨⟨(R u65 Z443 65),Z1441,(R u63 Z2824 63),Z4118⟩,⟨Z663,(R u98 Z1736 98),(R u63 Z3138 63),Z663⟩,⟨(R u82 Z998 82),(R u112 (R u104 Z2057 104) 112),Z3916,(R u82 Z998 82)⟩,⟨Z1233,Z2594,Z4010,Z1233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,(R Z2620 u179 179),Z4018⟩,⟨(R u65 Z452 65),Z1456,(R (R Z2883 u40 40) u184 184),Z4125⟩,⟨Z668,Z1777,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z668⟩,⟨(R u82 Z1011 82),Z2091,Z3923,(R u82 Z1011 82)⟩⟩,⟨⟨Z175,(R u82 Z1322 82),Z2682,Z4040⟩,⟨Z541,(R Z1498 u125 125),(R (R Z2960 u123 123) u125 125),Z4163⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z1841 98),(R u63 Z3271 63),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1074,(R u98 Z2151 98),Z3945,Z1074⟩⟩,⟨⟨Z305,(R u95 Z1373 95),Z2733,Z4063⟩,⟨Z564,Z1547,(R u63 Z3023 63),Z564⟩,⟨(R u82 (R u65 Z859 65) 82),(R u104 (R u98 Z1932 98) 104),Z3524,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2222 u111 111) u123 123),Z3966,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z344,Z1424,(R u126 Z2794 126),Z4097⟩,⟨Z648,(R (R (R Z1629 u16 16) u31 31) u160 160),(R Z3094 u188 188),Z648⟩,⟨Z952,(R u104 Z2043 104),Z3901,Z952⟩,⟨Z1200,Z2488,Z3987,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1271,Z2636,Z4023⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u157 157),(R (R Z2907 u119 119) u128 128),Z4130⟩,⟨Z703,Z1781,(R u63 Z3232 63),Z703⟩,⟨Z1038,Z2097,Z3928,Z1038⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1332 82),Z2693,Z4047⟩,⟨Z546,Z1503,Z2965,Z546⟩,⟨(R u112 (R u80 Z816 80) 112),Z1881,Z3324,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u18 Z1087 18),Z2170,Z3950,(R u18 Z1087 18)⟩⟩,⟨⟨Z314,(R u95 Z1384 95),(R (R Z2748 u119 119) u125 125),Z4069⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1589 95) 127),(R u63 Z3030 63),(R Z615 u108 108)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1958,Z3756,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u95 Z1166 95),Z2320,Z3971,(R u95 Z1166 95)⟩⟩,⟨⟨Z348,Z1429,(R u63 Z2811 63),Z4106⟩,⟨Z653,(R u95 (R u80 Z1638 80) 95),(R (R Z3119 u123 123) u128 128),Z653⟩,⟨Z963,(R u104 Z2047 104),Z3906,Z963⟩,⟨Z1218,Z2525,Z3994,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1282,(R (R Z2645 u119 119) u123 123),Z4030⟩,⟨Z517,(R u95 Z1474 95),(R Z2933 u185 185),Z4153⟩,⟨(R (R (R Z747 u16 16) u31 31) u143 143),Z1791,(R u63 Z3237 63),(R (R (R Z747 u16 16) u31 31) u143 143)⟩,⟨Z1057,Z2106,Z3935,Z1057⟩⟩,⟨⟨(R u65 Z231 65),Z1350,Z2700,Z4053⟩,⟨Z554,(R u126 Z1533 126),Z2995,Z554⟩,⟨(R u112 (R u80 Z821 80) 112),Z1892,Z3488,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u82 Z1113 82),(R Z2193 u171 171),Z3957,(R u82 Z1113 82)⟩⟩,⟨⟨Z320,Z1399,Z2753,Z4076⟩,⟨Z622,(R u127 (R u95 Z1597 95) 127),(R u63 Z3037 63),Z622⟩,⟨(R u82 Z906 82),(R Z1984 u167 167),Z3857,(R u82 Z906 82)⟩,⟨Z1184,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3977,Z1184⟩⟩,⟨⟨(R u65 Z437 65),Z1438,(R u63 Z2820 63),Z4111⟩,⟨Z658,(R u34 (R u1 Z1668 1) 34),(R u63 Z3135 63),Z658⟩,⟨Z969,(R u112 (R u104 Z2054 104) 112),Z3913,Z969⟩,⟨Z1227,(R u34 (R u18 Z2551 18) 34),Z4006,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1288,Z2678,Z4035⟩,⟨Z524,Z1479,Z2946,Z4158⟩,⟨(R u80 Z751 80),(R Z1796 u97 97),(R u63 Z3242 63),(R u80 Z751 80)⟩,⟨Z1065,(R Z2115 u97 97),Z3940,Z1065⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1366 u31 31) u155 155),(R Z2722 u181 181),Z4059⟩,⟨Z559,(R u126 Z1541 126),(R u126 Z3004 126),Z559⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u97 97),Z3496,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1135,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3962,Z1135⟩⟩,⟨⟨Z333,Z1407,(R u126 Z2787 126),Z4083⟩,⟨Z632,Z1606,Z3083,Z632⟩,⟨Z917,(R u112 (R u104 Z2039 104) 112),Z3896,Z917⟩,⟨Z1192,(R u63 Z2398 63),Z3983,Z1192⟩⟩,⟨⟨(R u65 Z446 65),Z1442,(R u63 Z2826 63),Z4119⟩,⟨Z664,(R u98 Z1739 98),(R u63 Z3139 63),Z664⟩,⟨(R u82 Z1000 82),(R u104 Z2060 104),Z3918,(R u82 Z1000 82)⟩,⟨Z1234,Z2603,Z4011,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1260,Z2623,Z4019⟩,⟨Z455,Z1457,(R (R Z2884 u40 40) u184 184),Z4127⟩,⟨Z670,Z1778,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z670⟩,⟨(R u82 Z1012 82),Z2093,Z3924,(R u82 Z1012 82)⟩⟩,⟨⟨Z184,(R u82 Z1323 82),Z2690,Z4044⟩,⟨Z542,Z1500,(R (R Z2961 u123 123) u125 125),Z4165⟩,⟨(R u112 (R u80 Z812 80) 112),Z1852,(R u63 Z3273 63),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1076,(R u98 Z2152 98),Z3946,Z1076⟩⟩,⟨⟨Z308,Z1375,Z2736,Z4065⟩,⟨Z575,(R u127 (R u95 Z1583 95) 127),(R u63 Z3024 63),Z575⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z3559,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2233,Z3967,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z345,Z1426,(R u126 Z2799 126),Z4099⟩,⟨Z650,(R (R (R Z1630 u16 16) u31 31) u160 160),(R Z3096 u188 188),Z650⟩,⟨Z953,(R u104 Z2044 104),Z3902,Z953⟩,⟨Z1202,Z2499,Z3988,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1274,(R (R Z2641 u119 119) u123 123),Z4024⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u157 157),Z2912,Z4131⟩,⟨(R Z722 u110 110),Z1782,(R u63 Z3233 63),(R Z722 u110 110)⟩,⟨Z1046,Z2100,Z3929,Z1046⟩⟩,⟨⟨Z194,(R u82 Z1334 82),(R Z2696 u114 114),Z4048⟩,⟨Z547,Z1512,(R Z2991 u62 62),Z547⟩,⟨(R u112 (R u80 Z818 80) 112),Z1882,Z3325,(R u112 (R u80 Z818 80) 112)⟩,⟨(R u82 Z1103 82),Z2179,Z3951,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R Z1391 u123 123),(R (R Z2750 u119 119) u125 125),Z4073⟩,⟨Z618,(R u127 (R u95 Z1592 95) 127),(R u63 Z3031 63),Z618⟩,⟨(R u82 Z901 82),(R (R Z1979 u40 40) u167 167),Z3773,(R u82 Z901 82)⟩,⟨(R u95 Z1169 95),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3973,(R u95 Z1169 95)⟩⟩,⟨⟨Z353,Z1430,(R u63 Z2814 63),Z4108⟩,⟨Z654,(R u80 Z1644 80),(R (R (R Z3120 u108 108) u123 123) u128 128),Z654⟩,⟨Z964,(R u112 (R u104 Z2051 104) 112),Z3907,Z964⟩,⟨Z1223,(R (R Z2537 u97 97) u114 114),Z3996,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1283,(R (R Z2646 u119 119) u123 123),Z4031⟩,⟨Z518,(R u95 Z1475 95),(R Z2934 u185 185),Z4154⟩,⟨(R (R (R Z748 u16 16) u31 31) u143 143),Z1792,(R u63 Z3238 63),(R (R (R Z748 u16 16) u31 31) u143 143)⟩,⟨Z1058,Z2109,Z3936,Z1058⟩⟩,⟨⟨(R u65 Z232 65),Z1351,Z2708,Z4054⟩,⟨Z556,(R u126 Z1535 126),(R u126 Z2997 126),Z556⟩,⟨(R u112 (R u80 Z822 80) 112),Z1893,Z3489,(R u112 (R u80 Z822 80) 112)⟩,⟨(R u82 Z1115 82),(R Z2195 u171 171),Z3958,(R u82 Z1115 82)⟩⟩,⟨⟨Z329,Z1400,(R u126 Z2781 126),Z4077⟩,⟨Z628,(R u127 (R u95 Z1598 95) 127),Z3042,Z628⟩,⟨(R u82 Z907 82),(R u104 Z1985 104),Z3866,(R u82 Z907 82)⟩,⟨Z1187,(R (R Z2328 u111 111) u125 125),Z3978,Z1187⟩⟩,⟨⟨(R u65 Z440 65),Z1439,(R u63 Z2821 63),Z4112⟩,⟨Z659,(R u34 (R u1 Z1669 1) 34),(R u63 Z3136 63),Z659⟩,⟨(R u18 Z972 18),(R u112 (R u104 Z2055 104) 112),Z3914,(R u18 Z972 18)⟩,⟨Z1229,(R u34 (R u18 Z2557 18) 34),Z4008,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u18 Z1297 18),Z2679,Z4036⟩,⟨Z525,(R u95 Z1484 95),Z2948,Z4159⟩,⟨(R u95 (R u80 Z753 80) 95),(R u104 (R u98 Z1826 98) 104),(R u63 Z3244 63),(R u95 (R u80 Z753 80) 95)⟩,⟨Z1069,(R Z2116 u97 97),Z3942,Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1367 u31 31) u155 155),(R Z2724 u181 181),Z4060⟩,⟨Z560,(R u126 Z1542 126),(R u126 Z3010 126),Z560⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1901 u97 97),Z3500,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1136,(R (R Z2218 u108 108) u111 111),Z3963,Z1136⟩⟩,⟨⟨Z341,Z1412,(R u126 Z2788 126),Z4091⟩,⟨Z633,Z1617,Z3091,Z633⟩,⟨Z935,(R u104 Z2040 104),Z3897,Z935⟩,⟨Z1196,(R u63 Z2399 63),Z3984,Z1196⟩⟩,⟨⟨(R u65 Z447 65),Z1446,Z2859,Z4120⟩,⟨Z665,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3140 63),Z665⟩,⟨(R u82 Z1007 82),Z2064,Z3919,(R u82 Z1007 82)⟩,⟨Z1235,(R Z2615 u179 179),Z4012,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
