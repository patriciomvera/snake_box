import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2561523 : Store4 := (node (node (node (node (node (lf 548871) (lf 1515577) (lf 133056612303075) (lf 119858445107246)) (node (lf 30238650327047) (lf 11953940565911115726914) (lf 62129856716849) (lf 13825343566)) (node (lf 88521223381137) (lf 113813078204559) (lf 909375) (lf 88521223381137)) (node (lf 15906349229) (lf 66526426882073) (lf 10200793112) (lf 15906349229))) (node (node (lf 1269903) (lf 67624059232283) (lf 128108608643271) (lf 12214640694)) (node (lf 7969822190145161560200) (lf 126457663258823) (lf 2007157) (lf 128657491050586)) (node (lf 56628540203047) (lf 114912791199888) (lf 3326247) (lf 56628540203047)) (node (lf 62125695688721) (lf 4501428942933745877018) (lf 95667980976156) (lf 62125695688721))) (node (node (lf 25840603750407) (lf 35738222026797) (lf 67627280850987) (lf 128655343566906)) (node (lf 121508719730837) (lf 1663051) (lf 7986667575) (lf 1876088)) (node (lf 11342766217) (lf 6241853525) (lf 3244381) (lf 11342766217)) (node (lf 102266796671155) (lf 12839352759550854397980) (lf 11677319198) (lf 102266796671155))) (node (node (lf 3422724115) (lf 4228341807) (lf 62129722712109) (lf 13825065027)) (node (lf 18144022470673) (lf 6241787981) (lf 2007261) (lf 18144022470673)) (node (lf 129205167038635) (lf 4353854988144777773126) (lf 85771570872336) (lf 129205167038635)) (node (lf 1499191) (lf 6376054863) (lf 11677319203) (lf 1499191)))) (node (node (node (lf 2617368583) (lf 66524816023607) (lf 958565) (lf 126455514972206)) (node (lf 12215058583) (lf 1745101) (lf 508967238012370992) (lf 14362083414)) (node (lf 352291) (lf 114363102445710) (lf 3187075) (lf 352291)) (node (lf 4058562945784431853582) (lf 66526963769369) (lf 10201071640) (lf 4058562945784431853582))) (node (node (lf 1663131) (lf 4501284809600976371738) (lf 127558852591782) (lf 12214730806)) (node (lf 50029859676187) (lf 7047094345) (lf 16443662549) (lf 1876064)) (node (lf 127005338443943) (lf 63228026216531) (lf 3350935) (lf 127005338443943)) (node (lf 97318524526737) (lf 121510733439131) (lf 10469531676) (lf 97318524526737))) (node (node (lf 13892722831) (lf 103916399665309) (lf 4501501009324950700074) (lf 548928)) (node (lf 8117414157133615939724) (lf 120410416455883) (lf 545000433883349080) (lf 15436021862)) (node (lf 15637815465) (lf 14832804051) (lf 3342691) (lf 15637815465)) (node (lf 7852171315) (lf 121510733389981) (lf 548894) (lf 7852171315))) (node (node (lf 99516339658901) (lf 4228243487) (lf 1067481769849749676) (lf 15435874371)) (node (lf 35736342749209) (lf 15906480331) (lf 1810621) (lf 35736342749209)) (node (lf 15772016811) (lf 4353854987594686316566) (lf 102264245534736) (lf 15772016811)) (node (lf 4353710855362368126998) (lf 436900847076180048) (lf 13825064995) (lf 4353710855362368126998)))) (node (node (node (lf 92919001391241) (lf 66524816023577) (lf 2007269) (lf 11677925422)) (node (lf 3246879176145877778440) (lf 56630687948871) (lf 134706483716307) (lf 128657222615126)) (node (lf 1417385) (lf 53331750412305) (lf 3326211) (lf 1417385)) (node (lf 96768768688294) (lf 119311240331416) (lf 10201333784) (lf 96768768688294))) (node (node (lf 13758505101) (lf 102816351084699) (lf 66528037642313) (lf 12482797626)) (node (lf 12550643867) (lf 15638012103) (lf 8121147495) (lf 16241279072)) (node (lf 126455515512999) (lf 133605361361107) (lf 3293509) (lf 126455515512999)) (node (lf 1466419) (lf 120960977551514) (lf 10469769244) (lf 1466419))) (node (node (lf 114910844559501) (lf 12685107357) (lf 130307900334251) (lf 786496)) (node (lf 34636696870935) (lf 14698520779) (lf 8255332459) (lf 16241279088)) (node (lf 1400875) (lf 16443449557) (lf 3244397) (lf 1400875)) (node (lf 12685058227) (lf 995415378645057692) (lf 786462) (lf 12685058227))) (node (node (lf 1237015) (lf 292768064398032928) (lf 7584210991) (lf 983107)) (node (lf 53330676293663) (lf 8707854109071898132620) (lf 1007735) (lf 53330676293663)) (node (lf 4094042157) (lf 118211661586583) (lf 119856431841296) (lf 4094042157)) (node (lf 101717107957911) (lf 1859683) (lf 917539) (lf 101717107957911)))) (node (node (node (lf 109962438312073) (lf 101716906541208) (lf 4353927054535982596166) (lf 113261912113206)) (node (lf 7969714099905612644488) (lf 127007486189767) (lf 134156727894226) (lf 14630518874)) (node (lf 1876141) (lf 62128917192721) (lf 3260709) (lf 1876141)) (node (lf 1450033) (lf 51133398212635) (lf 10201464856) (lf 1450033))) (node (node (lf 1171471) (lf 846779546229620890) (lf 128108407095464) (lf 12483035194)) (node (lf 119859250954395) (lf 14027399305) (lf 7986896983) (lf 15705350250)) (node (lf 7046766631) (lf 133055538430163) (lf 3293511) (lf 7046766631)) (node (lf 102816619602099) (lf 53332555817037) (lf 10469900316) (lf 102816619602099))) (node (node (lf 7674566190327676371080) (lf 4362592311) (lf 129758144315562) (lf 15704342592)) (node (lf 3468267126628559273998) (lf 15772278987) (lf 8255266875) (lf 3468267126628559273998)) (node (lf 102816082665643) (lf 9003002018649834406036) (lf 3187075) (lf 102816082665643)) (node (lf 12416622741) (lf 6510338079) (lf 15704342558) (lf 12416622741))) (node (node (lf 47830836387863) (lf 811075) (lf 7449927759) (lf 13825253454)) (node (lf 53330676293661) (lf 4058707078566841499662) (lf 974959) (lf 53330676293661)) (node (lf 15906218155) (lf 118211594469526) (lf 9664593936) (lf 15906218155)) (node (lf 101167352135830) (lf 106994141370980030466244642) (lf 11677466670) (lf 101167352135830))))) (node (node (node (node (lf 1161964990027153414) (lf 35737953558581) (lf 827491) (lf 11677728814)) (node (lf 47830836371463) (lf 1679561) (lf 508967238281003088) (lf 133054732320846)) (node (lf 10805805208) (lf 114363102478534) (lf 778303) (lf 10805805208)) (node (lf 1433647) (lf 66526963769429) (lf 95667712540696) (lf 1433647))) (node (node (lf 1400975) (lf 67623924883483) (lf 127008828350631) (lf 15369420854)) (node (lf 1269787) (lf 126458200129735) (lf 66528306159701) (lf 14630649946)) (node (lf 88858040197222780681601030) (lf 114912791167120) (lf 3162411) (lf 88858040197222780681601030)) (node (lf 62126769446957) (lf 4501428942933745811482) (lf 100066027552796) (lf 62126769446957))) (node (node (lf 43432789794823) (lf 35738222026781) (lf 67627146567755) (lf 12483166266)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 66528440295513) (lf 128658296356966)) (node (lf 15637749927) (lf 7852499029) (lf 3318163) (lf 15637749927)) (node (lf 133053122248883) (lf 14832853205) (lf 12214255646) (lf 133053122248883))) (node (node (lf 3422740499) (lf 4228341791) (lf 13429720636300764741676) (lf 14362001475)) (node (lf 35736342749213) (lf 7315628109) (lf 2007229) (lf 35736342749213)) (node (lf 15772000427) (lf 3468384250458863616022) (lf 9663922192) (lf 15772000427)) (node (lf 65424767508519) (lf 6376054815) (lf 12214255651) (lf 65424767508519)))) (node (node (node (lf 4764852231) (lf 66524279136281) (lf 1876195) (lf 128654538260526)) (node (lf 14362542231) (lf 1876181) (lf 1990771) (lf 14362124374)) (node (lf 417827) (lf 113813011087502) (lf 3227907) (lf 417827)) (node (lf 4058562945784431820814) (lf 103972048106303450790821912) (lf 113259898847256) (lf 4058562945784431820814))) (node (node (lf 1663147) (lf 103916399648939) (lf 127008761233574) (lf 133053121708086)) (node (lf 50031738724379) (lf 7047159881) (lf 16443662517) (lf 15435874400)) (node (lf 127005875314855) (lf 102158438002440724053245970) (lf 3178821) (lf 127005875314855)) (node (lf 97318524493969) (lf 120960977617098) (lf 113260167282716) (lf 97318524493969))) (node (node (lf 113811198713999) (lf 12685107381) (lf 4501501009324950503466) (lf 13825065024)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 545000433883349048) (lf 15704391786)) (node (lf 12416524425) (lf 16443416787) (lf 3178857) (lf 12416524425)) (node (lf 7852204085) (lf 14832853149) (lf 13825064990) (lf 7852204085))) (node (node (lf 117108525703317) (lf 292768064666533936) (lf 7584211051) (lf 15704342595)) (node (lf 53328528793625) (lf 14832771277) (lf 16443482301) (lf 53328528793625)) (node (lf 15772115115) (lf 119311441748167) (lf 9664200720) (lf 15772115115)) (node (lf 4353710855362368028694) (lf 436900847076180000) (lf 14362001443) (lf 4353710855362368028694)))) (node (node (node (lf 110511187435657) (lf 101717107974297) (lf 1892455) (lf 102266795671606)) (node (lf 84122774184073) (lf 98531217785703672605851654) (lf 134706483716275) (lf 14362214486)) (node (lf 1482921) (lf 62127843434513) (lf 3350935) (lf 1482921)) (node (lf 96768768688270) (lf 1794139) (lf 15369175064) (lf 96768768688270))) (node (node (lf 13758603405) (lf 103366643826858) (lf 62129453998121) (lf 113262180548666)) (node (lf 14698127515) (lf 13490512009) (lf 8121147479) (lf 983136)) (node (lf 126456052383911) (lf 133605361377491) (lf 3342661) (lf 126456052383911)) (node (lf 63225878470707) (lf 120410617757850) (lf 15369207836) (lf 63225878470707))) (node (node (lf 114910844559497) (lf 12685058205) (lf 129758144512202) (lf 827456)) (node (lf 3468132018089646800910) (lf 15772262603) (lf 8255332443) (lf 983152)) (node (lf 32438747504683) (lf 14564368533) (lf 3309941) (lf 32438747504683)) (node (lf 12148170901) (lf 6510338139) (lf 827422) (lf 12148170901))) (node (node (lf 17044108140563) (lf 581699) (lf 7449960551) (lf 117661569302606)) (node (lf 35736342732825) (lf 1695823) (lf 1007727) (lf 35736342732825)) (node (lf 7315267629) (lf 118761685926086) (lf 9664462864) (lf 7315267629)) (node (lf 101717107859607) (lf 63229100089443) (lf 983075) (lf 101717107859607)))) (node (node (node (lf 1269901) (lf 1531963) (lf 4353927054535982596134) (lf 117659958689846)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 134156727894194) (lf 14630559834)) (node (lf 1876149) (lf 114912858316945) (lf 3309861) (lf 1876149)) (node (lf 35737416622121) (lf 67626206978075) (lf 133051108442136) (lf 35737416622121))) (node (node (lf 25840603766799) (lf 102816283967642) (lf 1925227) (lf 12483076154)) (node (lf 1286173) (lf 15638143177) (lf 7986896951) (lf 1876080)) (node (lf 7046897705) (lf 133055538446547) (lf 3342667) (lf 7046897705)) (node (lf 133602945179827) (lf 53332555816989) (lf 133051376877596) (lf 133602945179827))) (node (node (lf 7674638247921714299016) (lf 4362592303) (lf 129207784521898) (lf 917568)) (node (lf 3468267126078467915790) (lf 15772377291) (lf 8255135803) (lf 3468267126078467915790)) (node (lf 11745468587) (lf 1761367) (lf 3219847) (lf 11745468587)) (node (lf 12685058197) (lf 6376087639) (lf 917534) (lf 12685058197))) (node (node (lf 47832447000599) (lf 598083) (lf 7449927727) (lf 15369617486)) (node (lf 53328528744465) (lf 4058707078566841466894) (lf 974943) (lf 53328528744465)) (node (lf 12685025453) (lf 1777753) (lf 133050571571216) (lf 12685025453)) (node (lf 828762948696850582) (lf 133606435250403) (lf 11677491246) (lf 828762948696850582))))) (node (node (node (node (lf 2617319431) (lf 35737953558569) (lf 860261) (lf 11677769774)) (node (lf 47832447049751) (lf 1745097) (lf 508967238281003056) (lf 13825409102)) (node (lf 10805805200) (lf 936862535504150670) (lf 549504033107984446) (lf 10805805200)) (node (lf 61026184060943) (lf 66526963769417) (lf 100065759117336) (lf 61026184060943))) (node (node (lf 1663119) (lf 4501284810151336230954) (lf 127558852821190) (lf 126456051843126)) (node (lf 17044376608787) (lf 1646665) (lf 13724904574675183108148) (lf 133055537627226)) (node (lf 88859811120682653817520134) (lf 114912656949392) (lf 3277107) (lf 88859811120682653817520134)) (node (lf 62126769446953) (lf 4501428942383386017818) (lf 102265050841116) (lf 62126769446953))) (node (node (lf 43433863667727) (lf 35738221977629) (lf 67627146567723) (lf 133053390143546)) (node (lf 8117288054694580748428) (lf 12175328513094859710530) (lf 66528440164409) (lf 15435956326)) (node (lf 12416589993) (lf 7852433429) (lf 3162467) (lf 12416589993)) (node (lf 133053390684339) (lf 121510733455517) (lf 12482723870) (lf 133053390684339))) (node (node (lf 3422773267) (lf 4228309039) (lf 15906726093) (lf 14630469699)) (node (lf 53328528793629) (lf 14027432139) (lf 1941725) (lf 53328528793629)) (node (lf 12550791339) (lf 4353854988144777773078) (lf 95667175669776) (lf 12550791339)) (node (lf 65424767508503) (lf 6375989279) (lf 12482723875) (lf 65424767508503)))) (node (node (node (lf 4764917767) (lf 66524816023605) (lf 1908965) (lf 11677859886)) (node (lf 14362787991) (lf 125358554317000) (lf 4501537042520553046066) (lf 15369683030)) (node (lf 811043) (lf 1712209) (lf 3285391) (lf 811043)) (node (lf 4058562945234340462606) (lf 119311441764505) (lf 117657945423896) (lf 4058562945234340462606))) (node (node (lf 909820593553129612) (lf 103916399648923) (lf 1908841) (lf 12214796342)) (node (lf 50029859659795) (lf 14027399367) (lf 1103514964915290292) (lf 15704342624)) (node (lf 127005875364007) (lf 120410953392339) (lf 3195205) (lf 127005875364007)) (node (lf 97318457409704) (lf 990912328639266970) (lf 117658213859356) (lf 97318457409704))) (node (node (lf 13892968591) (lf 103916399599773) (lf 4501501008774590709802) (lf 14362001472)) (node (lf 8117414157133615890572) (lf 13893214411) (lf 545000433883217976) (lf 133056611369066)) (node (lf 15637881001) (lf 14295916693) (lf 3211625) (lf 15637881001)) (node (lf 7852236853) (lf 14832803997) (lf 14362001438) (lf 7852236853))) (node (node (lf 116560313385109) (lf 292768064666533920) (lf 7584211047) (lf 917571)) (node (lf 35736342749201) (lf 15906513101) (lf 15906611389) (lf 35736342749201)) (node (lf 4094009387) (lf 119311441748119) (lf 113259361976336) (lf 4094009387)) (node (lf 4353710854812276670486) (lf 436900847076114464) (lf 14630469667) (lf 4353710854812276670486)))) (node (node (node (lf 110512261243017) (lf 101717107875993) (lf 65427989127207) (lf 12214337590)) (node (lf 119307280490633) (lf 98531217821732469624815622) (lf 134706483585203) (lf 133055269191766)) (node (lf 1876137) (lf 62128917192781) (lf 3178773) (lf 1876137)) (node (lf 96768768655502) (lf 67626206978131) (lf 126454038577176) (lf 96768768655502))) (node (node (lf 95118293082253) (lf 103366643826842) (lf 108807751456828358694338600) (lf 117660227125306)) (node (lf 120409073885339) (lf 14564335817) (lf 8121147447) (lf 15435874405)) (node (lf 126456052433063) (lf 119861130461395) (lf 3162439) (lf 126456052433063)) (node (lf 92487031301390908245950482) (lf 1810525) (lf 126454307012636) (lf 92487031301390908245950482))) (node (node (lf 114910844690577) (lf 12684992669) (lf 129758144512170) (lf 1876032)) (node (lf 3468267126628559306774) (lf 129207314800843) (lf 8255332411) (lf 16241328242)) (node (lf 58827831894059) (lf 16443482325) (lf 3342709) (lf 58827831894059)) (node (lf 16443154611) (lf 6510338135) (lf 1875998) (lf 16443154611))) (node (node (lf 17044108140551) (lf 614467) (lf 7449960527) (lf 119860592590926)) (node (lf 35736342732817) (lf 61028331806795) (lf 1007711) (lf 35736342732817)) (node (lf 11879686315) (lf 118761685926038) (lf 126453501706256) (lf 11879686315)) (node (lf 100617327796375) (lf 106993846205060452603936802) (lf 100067235512366) (lf 100617327796375)))) (node (node (node (lf 1400973) (lf 67624059232307) (lf 4353927054535982366758) (lf 119858981978166)) (node (lf 7969822186296669536392) (lf 127008023109831) (lf 134156727763122) (lf 15369715802)) (node (lf 125356406571176) (lf 114912858284177) (lf 3326245) (lf 125356406571176)) (node (lf 35737416622097) (lf 67626072694811) (lf 10201530392) (lf 35737416622097))) (node (node (lf 43432789811215) (lf 1548349) (lf 67627280851043) (lf 15369453626)) (node (lf 51131384569883) (lf 14564270217) (lf 7986798679) (lf 16242221170)) (node (lf 11879653543) (lf 1744981) (lf 3342675) (lf 11879653543)) (node (lf 133603213615283) (lf 53332555767837) (lf 10469965852) (lf 133603213615283))) (node (node (lf 7674638256168252850316) (lf 4362592287) (lf 1941613) (lf 16241279040)) (node (lf 1318945) (lf 1053962173398221003) (lf 13946292525157864652858) (lf 1318945)) (node (lf 129204361732267) (lf 48934106488855) (lf 3244411) (lf 129204361732267)) (node (lf 16443220149) (lf 6376087631) (lf 16241279006) (lf 16443220149))) (node (node (lf 30238650327059) (lf 630851) (lf 7449731119) (lf 126457662455886)) (node (lf 53330676293657) (lf 4058707078016750108686) (lf 974911) (lf 53330676293657)) (node (lf 11879686285) (lf 66526963769431) (lf 9664659472) (lf 11879686285)) (node (lf 101167352037526) (lf 128658297356515) (lf 113261375242286) (lf 101167352037526))))) (node (node (node (node (lf 1543626759) (lf 35737953558553) (lf 893029) (lf 15369355310)) (node (lf 118209782161559) (lf 1876169) (lf 508967238280806448) (lf 119861129461846)) (node (lf 319523) (lf 114363102478478) (lf 3162371) (lf 319523)) (node (lf 4058562945784431853606) (lf 53332287234073) (lf 102264782405656) (lf 4058562945784431853606))) (node (node (lf 1400987) (lf 4501284810151336230938) (lf 127558852821158) (lf 128655075131446)) (node (lf 32437673631771) (lf 5973286983) (lf 13724918087123332661300) (lf 14630715482)) (node (lf 100617059377319) (lf 1728595) (lf 3309875) (lf 100617059377319)) (node (lf 62126769446929) (lf 121510733439179) (lf 10469507100) (lf 62126769446929))) (node (node (lf 11745239183) (lf 35738221912093) (lf 4501501009324950700106) (lf 12483231802)) (node (lf 8117414157133615939732) (lf 12175328519691929477186) (lf 66527500640313) (lf 133056342933606)) (node (lf 11879653513) (lf 14564368595) (lf 3309923) (lf 11879653513)) (node (lf 3825639475) (lf 14832853197) (lf 524318) (lf 3825639475))) (node (node (lf 10182981059645553156114) (lf 4228309023) (lf 15906726061) (lf 786499)) (node (lf 18144022437905) (lf 14832738507) (lf 1941693) (lf 18144022437905)) (node (lf 129205167055019) (lf 4353854988144777674774) (lf 100065222246416) (lf 129205167055019)) (node (lf 4353710855362368127014) (lf 53332555800657) (lf 524323) (lf 4353710855362368127014)))) (node (node (node (lf 4765048839) (lf 66524816023593) (lf 1941733) (lf 133052584837166)) (node (lf 3246879176145877778452) (lf 1630279) (lf 4501537041969656250418) (lf 126458199326806)) (node (lf 10773348927599370633250) (lf 62128917192783) (lf 3293443) (lf 10773348927599370633250)) (node (lf 792729753094504590) (lf 119311441666201) (lf 119856968712216) (lf 792729753094504590))) (node (node (lf 10537279629) (lf 103916399583387) (lf 66528037642343) (lf 12482773050)) (node (lf 50031738740763) (lf 14564270279) (lf 8121147507) (lf 917600)) (node (lf 100067236446375) (lf 133605092925651) (lf 3227973) (lf 100067236446375)) (node (lf 97318323159184) (lf 120960977617050) (lf 119857237147676) (lf 97318323159184))) (node (node (lf 97316510998665) (lf 12685107373) (lf 130307900334283) (lf 14630469696)) (node (lf 18144022421519) (lf 129207314784459) (lf 545000433077911608) (lf 15704457322)) (node (lf 15637749897) (lf 14832836821) (lf 3309929) (lf 15637749897)) (node (lf 12416622771) (lf 14832738461) (lf 14630469662) (lf 12416622771))) (node (node (lf 116560313417877) (lf 292768064666468384) (lf 7584211023) (lf 16241279043)) (node (lf 53328528793617) (lf 15906611405) (lf 134156258083004) (lf 53328528793617)) (node (lf 7315234859) (lf 119311441649815) (lf 117657408552976) (lf 7315234859)) (node (lf 101717107957927) (lf 436900846807679008) (lf 15435874339) (lf 101717107957927)))) (node (node (node (lf 109962438246537) (lf 101717040857256) (lf 57731273252903) (lf 12214362166)) (node (lf 6789122479188201341064) (lf 118211393167559) (lf 133605898215603) (lf 14362280022)) (node (lf 1482925) (lf 62128917192777) (lf 3178789) (lf 1482925)) (node (lf 96218677297294) (lf 67626206978123) (lf 128653061865496) (lf 96218677297294))) (node (node (lf 112710479126669) (lf 103366643761306) (lf 128108608430249) (lf 119859250413626)) (node (lf 14698373275) (lf 15638077641) (lf 7986896999) (lf 15436914790)) (node (lf 1384489) (lf 133055269994707) (lf 3211591) (lf 1384489)) (node (lf 92487031319405306755432466) (lf 53332555817045) (lf 128653330300956) (lf 92487031319405306755432466))) (node (node (lf 6493974569610265067656) (lf 4362592315) (lf 1062978719843958954) (lf 15435874368)) (node (lf 3468267126628559306766) (lf 14698537163) (lf 8255266907) (lf 3468267126628559306766)) (node (lf 10994736881380184383522) (lf 14832803989) (lf 3252619) (lf 10994736881380184383522)) (node (lf 12685090997) (lf 6510338127) (lf 15435874334) (lf 12685090997))) (node (node (lf 30238650343447) (lf 680003) (lf 7449960495) (lf 13825212494)) (node (lf 53328528777233) (lf 4058707078566841499718) (lf 1007679) (lf 53328528777233)) (node (lf 12684992683) (lf 118761685827734) (lf 128652524994576) (lf 12684992683)) (node (lf 101167352135846) (lf 106994141352965631956762658) (lf 102266258800686) (lf 101167352135846)))) (node (node (node (lf 1663117) (lf 67624059232299) (lf 4353927053985891008550) (lf 12214599734)) (node (lf 7969822190145161576584) (lf 117661570236615) (lf 133605831098546) (lf 126458467762266)) (node (lf 1368103) (lf 114912791199944) (lf 3162407) (lf 1368103)) (node (lf 62126769446959) (lf 4501428942933745877066) (lf 10469228572) (lf 62126769446959))) (node (node (lf 43433863553039) (lf 35738222026805) (lf 67627280851019) (lf 126456320278586)) (node (lf 103914386186389) (lf 15638012041) (lf 7986798647) (lf 983141)) (node (lf 12416524455) (lf 7852433491) (lf 3211609) (lf 12416524455)) (node (lf 133603213631667) (lf 53332555702301) (lf 286750) (lf 133603213631667))) (node (node (lf 7674638256168252833928) (lf 4228341815) (lf 62129722712141) (lf 983104)) (node (lf 18144022470681) (lf 6241755211) (lf 2007277) (lf 18144022470681)) (node (lf 12550774955) (lf 65426915254295) (lf 83572547584016) (lf 12550774955)) (node (lf 16443154581) (lf 6376087583) (lf 983070) (lf 16443154581))) (node (node (lf 47830836371475) (lf 696387) (lf 62129856913489) (lf 128656685744206)) (node (lf 53330676293649) (lf 114912858300615) (lf 909407) (lf 53330676293649)) (node (lf 15906250925) (lf 53332287348761) (lf 85772107743256) (lf 15906250925)) (node (lf 100617260679318) (lf 133056343867619) (lf 117659421818926) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x180a36bc33306e5 0x17e236cc5730342 0x15aa36dc1a1034e 0x1b6e36d8565033e) (w 0xc3c23783d705ed 0x11b4237867c8dbb 0x7e424a83748dbf 0x18a434980870dc3)) (q (w 0x8241bd837d0b32 0x132c26482010422 0x1b4c32d86c50962 0xad414646e38942) (w 0xc2c18482cb0dcb 0xc2c15683068dcf 0x106414783728dd3 0xb6422983f10922))) (q (q (w 0x1bae26f86590c9a 0x1222376c4b10831 0x11c430446ef8db6 0x11ec30646f18d8a) (w 0x622378c6f108da 0x1b8c35746f38076 0x9c2371c6f10dde 0x96407886f5833a)) (q (w 0x176c3068579098e 0x1bde36986af0c52 0x175c12c80f104e1 0x131e263842f0c4a) (w 0x184425f8121083d 0x1aaa37cc6c90c5a 0x1b6c37c842f098e 0xc6c37886e30dee)))) (q (q (q (w 0x8c0b48307061a 0x116414e828f010e 0x114c248837507e2 0x12a414b828d0596) (w 0x131e1bd84df0822 0x1b8e355842f0d65 0x10bc37bc3890b29 0x1bf605780d48df7)) (q (w 0x191c1e980f104ba 0x1bec37fc6a70bbe 0xe242cc46fb8dc6 0x1bea380c6d30d5e) (w 0x1c4165845902d6 0xc3437746fb8e02 0x1bc43808023060e 0x1c1601183068e07))) (q (q (w 0x116437d87030636 0xc6c18346fb8596 0x1aaa383c04b0e07 0x1bea37bc6c90dee) (w 0xdd41d584c702d2 0xb2c22c84530922 0x104414e8297051a 0xdec25484e109be)) (q (w 0x12c410484ca898f 0x1c2616c84528df7 0x131c1b9870b8922 0x18e2263c4df06f6) (w 0xad41c8470d815e 0x114c181849106e6 0x1092387c4a909be 0x8c22c471187f6))))) (q (q (q (q (w 0xe3c373828d0596 0xe3c14646e786e6 0x104438586e68e27 0x1322373c4a909be) (w 0x17d2385c42f0962 0x9c238ac25b04b2 0x82426647178422 0xfba38cc6290962)) (q (w 0x122238dc0f107b2 0x175a38ec42f034e 0x136c282471f8e36 0x1c8e12e80d88e43) (w 0x1c3a392c4b50999 0x1c92373c6e705b2 0xc642ba470f8412 0xc642b147258d8a))) (q (q (w 0x12fc39047278bb6 0x18b432383d304b2 0x1ca6236870b0d4e 0x128439487190da5) (w 0x1b2438786248e53 0xa7425087290e1f 0xa3416584e10756 0x1be2394c411052e)) (q (w 0x1c2c38c46f98de2 0x1ca40b3870f0df2 0x116414e828f0942 0xa34165845307e2) (w 0x1be626f8411052e 0x4c2387c13f03f1 0x7e409f811d02ba 0x98437e471983fe)))) (q (q (q (w 0x18342ed83d301fa 0x1bf635185990c86 0x1bfc37e870b0e3d 0x8c0b48307061a) (w 0x5ac38c8071010e 0x116414e84a10df2 0xb2c27083ab09be 0x1be62088297051a)) (q (w 0x1abc359870b0d55 0x114c24884930df2 0xa7414b828d0596 0x128420884c70dce) (w 0x131e25584a909be 0x12c4373c46d0a09 0x96410481e68df3 0x1c2626f87088dfb))) (q (q (w 0x7dc38cc11f0835 0x10bc25884cb0402 0xeaa38fc3f108da 0x1c7c30d472985aa) (w 0x124c347842f0df6 0x1a5c349870907f6 0x1c2a263c4a1098e 0x1074147837706f6)) (q (w 0x10bc25881ff023e 0x3f439146fb88da 0xc2c2cb85d90072 0x1bec0388371010e) (w 0x4ac15b84388df7 0xa7421584250606 0x128420886fb0d86 0x1bee35686cf0d96)))))) (q (q (q (q (q (w 0xadc38fc1430871 0xa7421584250606 0x82425a84ca8e57 0x128424f86fb0c4e) (w 0x1cac36186cf085e 0xf4c36584110d22 0x189a37dc4c70d5a 0x8241ba8597010e)) (q (w 0x1c2c265837b0712 0x1254396c4b1085e 0x1b3c35684a10df6 0x1044348872b0d86) (w 0xeaa37dc4c70d96 0x1bec350872b8666 0x1bee263869109c2 0xc24397c2e50dc9))) (q (q (w 0x1cce1b980250e63 0x1ccc14e872d0d85 0x1b2c25484a10822 0x131c34886ad0d9e) (w 0xb34146472d8df6 0x1b0a39bc2970e6b 0x109412b84db0df2 0xc2411a82b70c82)) (q (w 0xb3414680250052 0x125435083d30e6e 0x104437d872d0666 0x1b3c36584a909c6) (w 0x1bee26386910d5a 0x1762396c0250611 0xc0c18687378e36 0xa741b9837b0e66)))) (q (q (q (w 0x1a4437d83fd0922 0x12a420884c70d5a 0x1bee07f83ee898f 0x1cce18d831d0519) (w 0xc0c18686fb0aee 0x1bec2bb47398822 0xab4146831b0e77 0xf541be8411061a)) (q (w 0xd841ce85048e7b 0xdf439b439d81ae 0x96c078839c8e6f 0x12c30585d908e2) (w 0xe439b83190aee 0x1ce4147873d060e 0x12a427083ab0d42 0x1b3c1be84b30d96))) (q (q (w 0xe7626386ad07aa 0x1c2c36182990e69 0x1b2c25484a10822 0x131c35686cf06fa) (w 0xc6437d4735873a 0xc3418e873a8df7 0x941668309051a 0x12a41ce87350822)) (q (w 0x1ab41ea86cf06fa 0xa3c1b0439d898e 0xcd416b87390e6b 0xdf41ea839d064e) (w 0x12a436786ad0966 0xa8a1cec4c706b6 0xfec39bc30b0dd2 0xb6422c84530046))))) (q (q (q (q (w 0x155c2a8473986b6 0x118e14084630a5e 0x131a2a8c167032d 0xe761ce84df0e72) (w 0x16e2263c19f04e1 0x1c2a39cc6a30776 0x90c2dc473b8942 0x1cfe1be84cc8e7b)) (q (w 0x7e23a0c31d0611 0x1c2432c474380e2 0xdf43754709873a 0x10bc258873b06f6) (w 0x1c241fd865708da 0x194432c865b0cbe 0x99c2e3439d873a 0x136431b46eb8c2a))) (q (q (w 0x12cc347470989ae 0x11cc362473b8962 0xf54343474588d6 0x12f434b474787a6) (w 0x1a623a4c73b0d92 0x1d1e3a3868907b6 0x3c43a5c0af01ad 0x184425985fe8e9b)) (q (w 0x12cc260862c8e9f 0x1a5c25a861a8ea3 0x1cc418547538ea2 0x12c425a86248e63) (w 0x18b425f86c88eab 0x4ac31447558eaa 0x841d847578d8a 0x1d6e16b87598616)))) (q (q (q (w 0x4ac214814d03ed 0x1bbe21786ee8ebb 0x1d7e1e983d90b9d 0x1d7c34c83df0ba1) (w 0x1d860aa81888ebf 0x1d8e07880ed0ae5 0x1d9612d82570bed 0x18e4323837d07dd)) (q (w 0x67c0c347678c6a 0xab415a83768ed3 0x1076217841c8ed7 0x11623b6c42f099d) (w 0x109a3b7c193004a 0x9741374771825a 0x1dd612882348ee7 0x17123bbc25704dd))) (q (q (w 0x2cc31b425f84be 0xa7418147798162 0xf1c16483b08ef7 0x1c4e1c687128efb) (w 0x1dfe2e583e30ce5 0x1dfc1f283e10b99 0x1a1425a86188eff 0x95c13185c68f03)) (q (w 0x1934260861484af 0x170c26085cc8f07 0x1e1e0ad81928f0b 0x193430d82090d2d) (w 0x1e2e09681fe8f13 0x18b23c6c3c70519 0x1e3e30f861b06fa 0x187c32882090d65))))))) (q (q (q (q (q (q (w 0x1a2425986b28f23 0x6dc28685248f27 0x1a3408e450d8a32 0x149629582808a33) (w 0x14ae31a84b30c8d 0x1e562e684b30bbd 0x170c3cbc4b50bbd 0x176c23785ca8f33)) (q (w 0x196c237864a8f37 0x43c289851c8f3b 0x147602681968a27 0x840cb479f82ca) (w 0x8dc11981ef0f43 0xb5c1d847a382b2 0x1e9e12c85c28f4b 0x1ea61f183d50ba1))) (q (q (w 0x126a3d5c0b7046d 0x1ebe20587ad8822 0x1ec611a80270465 0x1ece31c83d50c69) (w 0x6423dac1650c05 0x9942fc47b782ce 0x1eee0b384588f73 0x1ef632f84af0cb9)) (q (w 0x1efe30a84b50cbd 0x1f0630f84b50d65 0x1f0e32684b90cb9 0xc223e2c3fb08a9) (w 0xa5c18447c7853a 0xd5c060806e8f93 0x9418140c183b6 0x136c35041db8612)))) (q (q (q (w 0x17da1abc7090c82 0x1712384c5c104c6 0x986384826904c2 0x17623e5c2d70755) (w 0x10a23e6c5db08d6 0x4b40cb47cf825a 0xc1c151802b0fa3 0x16d23e9c04d0612)) (q (w 0x19123eac63f0486 0x17123ebc5bb0486 0x11f4325479f8f3e 0x96c2e047d98bf2) (w 0x9a42fc47db8b8e 0x17323edc7db04ba 0x1ea63d4868907b2 0x1f7635583d90bad))) (q (q (w 0x1f7e2ee83f30bb1 0xf6435883f30d59 0x74c03747e18fbe 0x17541ec86a88fc7) (w 0x102c20884988fcb 0x1340b281928fcf 0x1fae134818a8fd3 0x1fb6239846d0d95)) (q (w 0x18fc2eb80a70b69 0xad417283248fdf 0x18323f8c3090616 0x182a3f9c6cb08ee) (w 0x1fce3f9847108d6 0x1fd601484590801 0x1fde2ff837d0c21 0x6060bb818108b1))))) (q (q (q (q (w 0x1fe614282890649 0x15a3fdc1b3044d 0x120a3fec01d0046 0xe2426647ff885e) (w 0x200e18683089003 0x20160e781d70469 0x1ba403c11f083d 0xaf400b480986a6)) (q (w 0x14242838002857b 0x142610588008a0f 0x7aa400c30d090d 0x664137480b8416) (w 0x203e11e826c901b 0x204610382090b39 0x204e32381550c21 0x116a1ffc40b07fd))) (q (q (w 0x205e01388158052 0x116a40cc2d50615 0x9c240dc023004a 0x4840f3481d8412) (w 0xf5c1ec85ca83cf 0x19dc1f285d0903f 0x1d7c16a881f903e 0x47c0a881969043)) (q (w 0x20960cf84869047 0x123a413c2090b8d 0x117424348298366 0x20b636c81889057) (w 0xeac3c6c3c30f19 0x13fc4168602905f 0xd44256482d8a06 0x20ce090818a9063)))) (q (q (q (w 0x82c41ac07703d1 0x180c1ec85c0906f 0x20ee14b878c9073 0x20f635683d90bb1) (w 0x20fe0bb817b0325 0x9ba420c13d0325 0x203c11a4843847a 0x18340ce8578908b)) (q (w 0x21260c1819f108f 0x197a423c6db108d 0xa5c1bb420b8416 0x213619983b29097) (w 0xc2a387c70f0261 0x84183484f853a 0x214e1a7828c90a3 0x2156175876b06ea))) (q (q (w 0x6ba42bc2af06e9 0x44410c4859822e 0x217617383ae90b7 0x217e32883d90b8d) (w 0xeba430c1b10475 0x21961d588638052 0x10bc24248678666 0x21ae09f813090d3)) (q (w 0x1332436c70f03fd 0x21c624e886f8942 0x62a439c1bf03fd 0x6fc11d48758342) (w 0x21e6189848690ef 0x21ee2ff83db0c01 0xa7a1fec40b07f9 0xc641f7487d855e)))))) (q (q (q (q (q (w 0x2206014830a90ff 0xec2441c33306e9 0x1262442c3c7059e 0x90c3bb435586aa) (w 0x222627b826c910f 0xde2445c2d50605 0xec2b3485790ae 0x43a447c5f5111b)) (q (w 0xccc351450d8a1a 0x224626a84db0da2 0x352449c4f501a9 0x21741d948958146) (w 0x142625a850890bb 0x225e1f1807901a9 0xffa44cc1bf093d 0x12bc282489b8846))) (q (q (w 0xadc1568428913b 0x75424a84ac913f 0x228625084c8892b 0x228e237830f05f1) (w 0x2296057826301a9 0xe8a453c0af0745 0x22a626b82c30152 0x472455c2c30899)) (q (w 0x115a456c12902b6 0xad4397828d05da 0x22be01e80d688af 0x22c613180a701a9) (w 0x22ce2178389099d 0x127245ac29d06f1 0x21040cb48b7873a 0x214601488509083)))) (q (q (q (w 0xb1428885290a75 0x84426742c58006 0x141245dc5831173 0x119422948bd8962) (w 0x17e2460c2cb117f 0x22e621784b11172 0x1bee2fc86fb0ac9 0x126a461c2c90e05)) (q (w 0x3c42e048c5837e 0x23261878482918f 0x232e25081b10939 0xbe2466c0a901a9) (w 0x362467c03d0622 0xf439148d1807a 0x2356042836691a7 0xfaa44bc0eb112d))) (q (q (w 0x21406a48d78776 0x5ac43b48d984ce 0x23761da83ea91b7 0x17da46fc13d0261) (w 0x1682470c5c1114a 0x23961dd88e384a2 0x2382299c5330501 0x23862e083df01d6)) (q (w 0xe841dc82c50749 0x1444294853d0656 0x238403a80730006 0x17ec1ba838d0b06) (w 0xd6c19e843b0bc2 0x170405783d309b6 0x23842c145e18bee 0xbcc2f08071010e))))) (q (q (q (q (w 0x238621786ec8bc3 0x180a473c60d0de2 0x12a424e81bf0bc2 0x239c30445e18916) (w 0x20d6133883491cf 0xde4474c28f11cd 0x12641f8838d0112 0x23a41b948eb8952)) (q (w 0x12641f888eb11d3 0x18042f086110952 0x183437887fe8bc3 0x1ffe22e830d0c12) (w 0x178415183030c22 0x11e421788c88bc3 0x184422e860d11d7 0x10bc20c48ed8c06))) (q (q (w 0x23c61f8841891df 0x23b42fe48f388b6 0x239a2f0c6090bc2 0xf0c1d548ed87e2) (w 0x12a424c45e18bc2 0x17862f0844f11eb 0xfa247bc0fd07d5 0x3e41f548f9861a)) (q (w 0x23f6186848291f7 0x17862f083fb11e9 0x116c21282d9053d 0x2406150837291ff) (w 0x121a481c2a30605 0xdec1f44905861e 0x4ac0b581c0920f 0x11941464909884e)))) (q (q (q (w 0x178630385e11217 0x240a486c0af0741 0xcbc46485fd11fa 0x18442178465051a) (w 0x1174303860d0de2 0x23f630186090bc2 0x10bc46482d90bf9 0x117430686f10c22)) (q (w 0x23f630188fd0c12 0x7f2487c3d506c1 0xc3c1f44911828a 0x245609584269227) (w 0x4ba297c52f0501 0x10e408e84270376 0x44c1fd8908922f 0x2466303890a9213))) (q (q (w 0x4440bc843911fd 0x50c39a842a8223 0xf4c30389171212 0x109239ac3fb08b6) (w 0xc3c241842d053e 0x1cd247fc5fd08de 0xc9c22e88ff05b2 0x1fdc3a785ff0c1a)) (q (w 0xcbc088834b0936 0x23f41fd85e11232 0x1c7c21541118c0e 0x1fdc487471f884a) (w 0x180419985ff0e9e 0xa3c2f083270222 0x181c47e83fb0e3e 0x1c1422d41118c06)))))))) (q (q (q (q (q (q (q (w 0x3542e045e185b2 0x1cd605782288e0b 0x141247ec07701a9 0x21c1c848ff8de2) (w 0xa02484c37306f2 0x8c18545318a62 0xfc4376828f121f 0x444165845908a6)) (q (w 0x1bb63088607051a 0x12c41f888a10931 0x22863068609085e 0x17dc48bc16b08b1) (w 0xb4c133850509b6 0xa3c48485f50b82 0x24041bd88a111ce 0x44430183d30dda))) (q (q (w 0x12c43788607051a 0x18243068611085e 0x2426079826c8ddb 0x1bea48cc2cf105d) (w 0x1bee16589030636 0x17f414888a111cd 0x183430487f70df6 0x246443d85ff0c22)) (q (w 0x180437686030c0e 0x1bb6303828d1232 0xbe20b9c17308c5 0x238c2fb46fb807a) (w 0xeca43dc0af0152 0x136c45348a1816e 0x238e14888e6914f 0xd62481c4b111fd)))) (q (q (q (w 0x136c113491980d6 0x1d940df87149237 0x180c07883ea8ecb 0x160a48ec5c10bf2) (w 0xd642d0806b1172 0x1fdc48e83b50776 0x1bb4304860d0c06 0xac22948b98c22)) (q (w 0x23b4490c455123f 0x1bb425488b891db 0x17dc43d891a9173 0x1d9448e88e50b82) (w 0x13bc30185f9047a 0xd441a7849d0362 0x1bb408888b906f6 0xfc430888e90ecb))) (q (q (w 0x21ee37684a90932 0x21ec1bd87131175 0x1d9430685f9085e 0x12c437682890c0e) (w 0xfba3b2c6090c22 0x2fc18785a101f2 0x1ca427785f90bfa 0x18341e18359075e)) (q (w 0x180430187f70222 0x1bb425486ed0eca 0xfc447185fc817f 0xd441a784990e52) (w 0x1bb430485ff017e 0x2fe3b286010c22 0x24041a782db0755 0x1bb43b28601017e))))) (q (q (q (q (w 0x2fc1e18728817f 0x20e43b286010dda 0x1bb607280d4817f 0x1b723b2c29d06e5) (w 0xfec48f487b851e 0x44405f88b98f8a 0x22ee108826c817f 0x8ea471c20704e1)) (q (w 0x12b2472c4590052 0x103c23444ad8822 0x10e6206843888d3 0x1252418c4111061) (w 0x102425244958822 0xa561398294894b 0x55a163c275058d 0x101421a41098212))) (q (q (w 0x10d620484a682af 0x6d20dbc10b036d 0x41c09141b58216 0xcae13b832a8247) (w 0xa4a083c1070249 0x4341fb412584e6 0xfd608683f48527 0x2292086c10d07f1)) (q (w 0xf643a643f787be 0xb1613a82c487f3 0x20da253c46d0ddd 0x99c0f446ef84ce) (w 0xf561ea83668e9b 0x35241bc3e5115d 0x130446a48a587b2 0x143e2878002915f)))) (q (q (q (w 0xa288c5110005 0x145c08740038a16 0x43e28d810e8a17 0x1372140c52d0501) (w 0x15642a244dd8aba 0x146e2ac85348a2f 0x148a28fc5590a3d 0x156c14045238ab2)) (q (w 0xe2ab80028503 0x14e2296c5570a5d 0x150c287452f8a86 0x14c62a185308a1f) (w 0x1442290c5290a41 0x9e414945118a52 0xfd613c83f48527 0xa4a086c2790219))) (q (q (w 0x100c1fa42938806 0x436201810c87eb 0x1252200c40b0801 0xbb423444038696) (w 0x14a625a86fc892b 0xfe229ac3e311b1 0xf5c45143f984c6 0x150e1ef88a68a73)) (q (w 0x20da2a2c0270fe9 0xf8c457455781de 0x156e25888b28ab3 0xc0a2aec7b30ecd) (w 0x11cc28246fd851e 0x1ece26b85048ecf 0xe923fac2c3073d 0x143c29348a38586)))))) (q (q (q (q (q (w 0x22be16883b0914f 0xd52459c0a90a69 0xd2c24f43558692 0x2143a648d58936) (w 0x23a623a87b291b3 0x170248dc7f30a09 0x1ecc305491f81ae 0xc4c37d49238fe6)) (q (w 0x24960df87b08df7 0x362493c4b50a09 0x13642824929810a 0x24b605583a09257) (w 0x120a497c4d30a09 0x1174241493188de 0x24d623785049267 0x227249bc07106ed))) (q (q (w 0x1344282489d89a6 0x24ee0e281f69273 0x141249ec20104e1 0x2a4069493f89aa) (w 0x11d416182f681a7 0x250e49a860c9283 0xeba4a2c07901b1 0x28c1d849478146)) (q (w 0x252e05185349293 0x3524a6c32706e9 0x90c137494f80e2 0x12bc269893492a3) (w 0x255638d85c092a7 0xa524abc6070239 0xbe436e82958016 0x18424acc30f08de)))) (q (q (q (w 0xf3c146495392a6 0xcbc48c495b879a 0x14dc14a49198952 0xf9c14082f905ee) (w 0xce41b94295870a 0x257619383a08a6f 0x17e24a9c9530c19 0x257e1f688c7918e)) (q (w 0x7e24b0c60d061e 0xfec22949638426 0xb04161860b12cb 0x17ec3028609052a) (w 0xa561be83b70772 0x24ca4b3c1990eed 0x183c306829507ce 0x250c27c84b10986))) (q (q (w 0xa564b089530c22 0x72e26781cb0949 0x254e254832f0931 0xdda0e5c1cb0991) (w 0x12ac24d4961810e 0xfba4b5c1bb12d3 0x25b6306830f118e 0x1c2884295852a)) (q (w 0x15041e0496f85f6 0x2cc1d843c18a5a 0x5ca2a0c2db0a5b 0x10bc241848905c6) (w 0x181421d860d02e7 0x111a4b8c6110bf6 0xdca223c2e305be 0xaec1b949738536))))) (q (q (q (q (w 0x25d605f829b0e22 0x220a4bbc0b31099 0x17d43078979810e 0x160c4a184b5095e) (w 0x25b41bd87f70712 0xa5630882950c02 0x250e05b82db0761 0x250c4b6c4e508b1)) (q (w 0x25f60b582db12f7 0x13542fb84d10c16 0x2724bfc2950c1e 0x5ac22d49818fc6) (w 0x17e43fb89549307 0x109a4aac60d061e 0xfba4c2c42b0562 0x13ac11a4987861e))) (q (q (w 0x8041364989893a 0x263605a82349317 0x8ec11b81d10385 0x24ce2798932931f) (w 0x13442fb89430c15 0x219c14a860f09aa 0x29c376499192aa 0xdec1ba80710b82)) (q (w 0x1684306830f07d2 0x135430783330796 0x241c1b946ed876a 0x182a4c9c30f076a) (w 0xb6c4738931087a 0x182421780b7109a 0x1e344c9828f0536 0x25fc199860d061e)))) (q (q (q (w 0x181c4c886ed0bee 0x1bb64aa82950c22 0x24c61f483b702e5 0xa3c475845d11d9) (w 0xc3c498837b06e6 0x25d415286090c1a 0x18042fd8605017e 0x245a475c60f0c16)) (q (w 0x181c088828d05a6 0x13cc4aa88eb065e 0x183c26b860b0c22 0x180426d85f709a6) (w 0x126a169c2950dda 0x255c476c4ab037a 0x1c44490843708ce 0x248221bc3fb0536))) (q (q (w 0x5ac49988e5092e 0x135c30584db0bee 0x10bc30084d30c1e 0xc3c16984370c12) (w 0x13cc30888eb0c1a 0x183c26d85f712aa 0x180426b860b09a6 0x8da14ac2950dda)) (q (w 0x10de0b582d38162 0x17de142829b0a6d 0x7da14ac2950c05 0xf1414646ed837e) (w 0xc3c1f643c58792 0x239609784268793 0x7fc0fe81cf0389 0x24c6276823691d7))))))) (q (q (q (q (q (q (w 0x14d2397c3470e5d 0x1b92499c327128e 0xeaa372c34f05d6 0xb3c45f4947866e) (w 0x25560e18232917f 0x1c124abc011013d 0x1c4452470580e2 0x25fe175828c92eb)) (q (w 0x8d24a4c3b51291 0xcd424c4991837e 0x43428b850a9327 0xe7c16086fc932b) (w 0xa74212439f86c2 0x265e19483608dfb 0x247a4ccc3470e51 0xb244a3491f8072))) (q (q (w 0x266e024830a928f 0x251a4cec049060d 0x13443b349478512 0x1dea4d0c60b133f) (w 0x268e14e872d8e5a 0x269618c899d0ac9 0x8d24d3c4d311fd 0x28c48f41dd83ba)) (q (w 0x26a61e283b0923f 0xd941b0800d0249 0x496194839e801b 0x26621cfc6f11139) (w 0x268c2fe4999869e 0x1243fc49ab852a 0x241c4d6c29d0a6e 0x26ac18682950bfa)))) (q (q (q (w 0xb6442749078c06 0xa542fe89071357 0x183c3008611073e 0xb5448f83b0873f) (w 0x1dec186895e920f 0x180c14a85fd05aa 0x1ffc2f0495f873e 0xb544af83ff08a6)) (q (w 0xa542fe8611073e 0x12bc2698124873f 0xfa2092c2950bfa 0xfa614a85fd134a) (w 0xb543ffc8510761 0xb541f4860c92bf 0x17f430781250c02 0x1fdc47c85ff052a))) (q (q (w 0x4963088603073e 0x246a1cfc2d70ef5 0x184430584d1095e 0x1822092c60f024a) (w 0xa141e843e98ece 0x68c0d285128ecf 0x2696160830691f3 0x214a05fc297017d)) (q (w 0xc340ed49af85ce 0x1c7c15b85e09363 0xa7430383fb0e22 0x25364a683a09367) (w 0x1244dac2d9060d 0xc3418c8565136f 0x2fe05f83729373 0x25824ddc31d136d))))) (q (q (q (q (w 0x18242fa89bd853a 0x248a4dfc4b1096a 0xa7436b86011366 0x1fdc1c48583137e) (w 0x270614a85fd06f6 0xa34381c2cb0e05 0x129c30389bb0092 0x17f405f832f1372)) (q (w 0x26fc28240bf852a 0x1fdc2c1c3890b06 0x1bc414a85fd06f6 0x20ec43349b99382) (w 0x26e241dc6070dae 0x182c41d860109ae 0x1fdc4e08609017e 0x183448e837b0c22))) (q (q (w 0x49430182950bfa 0x4961658302817f 0xa3241dc08507ed 0x123a433c3fd12a6) (w 0xfbc301491d8362 0x2fc1da895f061a 0x18424afc2950bfa 0xce24dcc60f095e)) (q (w 0xc344d149bb868e 0x17f42ff89bf87de 0x183c4d38603052a 0xc2a4d3c6011372) (w 0x268c4d689c185b2 0x5ca4d6c37b053a 0x23fa0b9c3e7070a 0x26e430784d3135a)))) (q (q (q (w 0x26b614a85fd0c02 0x181c14e85f70e3d 0x182c20083e906f6 0x17fc4dc89a7135a) (w 0x183c26982950bfa 0xaec38f43e98c02 0x146c00649a7884a 0xa542fd86050a4a)) (q (w 0xfba006c3290972 0xedc1dc800d062e 0x18041f4860d0826 0x23fc30180bf0c1e) (w 0x183c1f484b909a6 0xfa41ad87f70c02 0x241c185400d8c06 0xa7405f83b505aa))) (q (q (w 0x1c121f4c2950bfa 0x146e1d788b50146 0xb243be891f0615 0x181c28d832d051a) (w 0x1bf44d182b7053a 0x2fc1da83e90802 0xfa614a85fd001a 0x3430187f712bd)) (q (w 0x12e448d451b87d2 0x182c26883e90bfe 0x321f4c60f0a36 0x182425b89a112be) (w 0xa3228dc60f07d2 0xa3c3ad470585da 0x25c430583f311ce 0xed430886f1070a)))))) (q (q (q (q (q (w 0x3414a85fd0c1e 0x180c1f383e90c12 0x3605f851b0682 0x72e29885530395) (w 0x180a0b9c7b302e5 0xfa614a85fd137e 0x135c1f4837b0b05 0x17f44d9860b0fe6)) (q (w 0x18040068603052a 0xb644b243e98c22 0x264c14281110a37 0x248c21d83fb073a) (w 0xa542fe83e90e9e 0x72a088c601001a 0x5ca1f4c3ef062e 0x10bc1f484b1076e))) (q (q (w 0x44430486f10962 0xee41db86110c1a 0x180c2fd86050c02 0x446006848b017e) (w 0x2fc1da83330f95 0xa542fe8111001a 0xfa643f856482e7 0xa342b2c2d70dd1)) (q (w 0x181c19880491186 0x180c30683e90f96 0x44400680bf076a 0x5cc3fb82950bfa) (w 0xca41b2400d8c06 0x180c463800c817f 0x4463a48504801b 0x20da0b9c2970dad)))) (q (q (q (w 0xc3c24442958152 0x160e1f8841a87d3 0x18a2300c13d0239 0x135c3134605861e) (w 0x182646e83b08c0f 0x18a2305c46f0c51 0xb643a7c62708d6 0x189423686288f97)) (q (w 0x17d423886288fef 0x1d4c14e87549187 0x239e0b28236918f 0x622302c6050c31) (w 0x84431648ff82a2 0xdd41bd83ee920f 0x59c11d491b87ae 0x248e1fd845a923f))) (q (q (w 0x9ba4afc04501ad 0x12c0c94971833e 0x26861dd88fa9327 0x1c1a4d6c4b7127d) (w 0x38c13747078596 0x8dc0e8823a9367 0x26fe311811c9373 0x8da4e1c20f0a25)) (q (w 0x3bc43f49c5816a 0x11d40ed8618938f 0xd1c24c49c98c4e 0xb6418149cb86a2) (w 0x182c30c49c99392 0x155a4e4c9c90c17 0x18524e6c501015e 0x59c11b49cf8e36))))) (q (q (q (q (w 0x274e1ff845a93a3 0x187a4eac3fb1395 0x2724186837b139e 0x13418549c98b86) (w 0xcdc1fd8456939f 0xa740b489990e52 0x11b423586250c4e 0x188c18386e50c52)) (q (w 0x18aa22bc04d1392 0x13e41bd83fb132e 0xa7430d828f09fe 0x189c0b4845b1392) (w 0x18a4236846b0c4a 0x65a22bc4570c3a 0x115a4cbc8410266 0x226a22bc8c30f96))) (q (q (w 0x4a421347cb8916 0x115e22b860a9137 0x642461c25d0a09 0x12e405f49c98252) (w 0x275e16183a2817f 0x276605483df01ad 0x1df44edc2990519 0x843c683b093bb)) (q (w 0xc0414b875f0fca 0xc2a180c7a9103e 0x207c3d4829d0042 0x3de07b859e93bf) (w 0xa344f0c32d105d 0xb5c3f287a90ebe 0xc6c18e875f103e 0x55422449e3903e)))) (q (q (q (w 0x278c4ce881e8893 0x278e3c683ae933b 0x26724f2c11f0315 0x26763af881f05ae) (w 0xc2c37280210759 0x1f941d6c2d70606 0x1ea41b9875f103e 0x27a617685e093cf)) (q (w 0x1ea43f28297051a 0x27ae410881f08a6 0x1ca444586e506e5 0x1ca414b882e8e53) (w 0x116c4f5890e8e53 0x1ca4199832d07fe 0x207c3d487e51042 0x218424747298ebe))) (q (q (w 0x217c18c871c9043 0x174427f85db0bbe 0x1d9238ec99d0ac6 0x175c14e87e5075a) (w 0x1d7c3d4881f0e3a 0x47c43a85da875b 0xa34026889f1072 0xc2c4ef80390efa)) (q (w 0x1f9427f85030ef6 0x175c14e899d0ac6 0xeb4196881f0e3a 0x1d7c16b875f0f52) (w 0xb5c41743ad903e 0x279c14b875f0fca 0x106238ec7a9103e 0x843be44198dc6))))))))) (q (q (q (q (q (q (q (q (w 0x217e40f875f0616 0xffc4f587e10831 0x217c147829d0fba 0x207c27d84ff0d5e) (w 0x1c74196828d0666 0xf643f2875f0f52 0xa5c3ac4419875a 0x1d7c3d4881f0832)) (q (w 0x10663af881f05ae 0x18e23acc049103d 0x20b40a881551042 0x1ac419384f509f6) (w 0x1f8441e84190752 0xccc1d683d90e52 0x1f743d4875f0e3a 0x1ca63ac80391072))) (q (q (w 0x207c1818301060d 0x1d7c38e8419074e 0x1ba439486ae8603 0xbac146881f074e) (w 0xf643f2832d0832 0x1d7c38e8301075a 0x279444f47298f52 0x1b6427f85030e52)) (q (w 0x15cc41c803b0d5e 0x1064175828d063a 0x1d7c3d4871d065a 0xf6440f83010fca) (w 0xa3414b89cf075a 0x10641d3830105d6 0x207c3af871d065a 0x278a180c7e50f52)))) (q (q (q (w 0xd244bf43ad865a 0xab420cc3b30762 0x12640ea81c089ff 0x9c4cb471d893e) (w 0xc2439783768e53 0xdd415782a08e5f 0xccc24f475986f2 0x12640ea849e8ebf)) (q (w 0x70424f47a98666 0x263a3d4c3330f52 0x4b40fe47dd82ca 0xa7401589968fc3) (w 0x4ba3f2c309060e 0x4be212842b0286 0x10a240fc0f5110d 0xa7421548218576))) (q (q (w 0x20e63c48270905b 0x13fe18584ff060d 0x4ba41ec29b0519 0x7140fc485f853a) (w 0x23ac0988113027e 0x21d60cf877690c3 0x142a487c1a10ad1 0x67c47145238a46)) (q (w 0x103437e86b691c7 0x1cbc45a497f8816 0x1cc2397c29d109e 0xdda4cec34706d6) (w 0x67c0c449df8536 0x23fe47f845893cb 0xec24f3c3cb0761 0x27ae45083370692))))) (q (q (q (q (w 0x1aaa4f6c349066d 0xcc44f149ef8242 0x6c411249e3851a 0x202e03d880a844b) (w 0xa8a38bc7170d4d 0xba422d49f1855e 0x1142b149f388aa 0xec2b6403f807e)) (q (w 0x12224fac03f0b96 0x1ee430a49f78626 0x11406c47158e2a 0x27be4f7861e8f73) (w 0xd924fcc19f0ee5 0x15aa4fdc0850982 0x27f632885c701de 0x16e2464c46f1191))) (q (q (w 0x27fe32185db014e 0x280632580450b8d 0x472501c6bd0239 0x97c2e14a058c7a) (w 0x281e010819284bf 0x4740ac8a09846e 0x9743d34a0b8baa 0x281c11d46eb8dd6)) (q (w 0x5dc3d3c19103de 0x84c3ed8a0b023a 0x1bac12b85c5042a 0x5ec3d14a0b8baa) (w 0xea41a48338941b 0x95c3d185c4941f 0x284e3ed86eb1423 0x284a50ac5d50239)))) (q (q (q (w 0x84c5058a1502f6 0x472505c6eb042a 0x1e8c3174a138caa 0x85450987db04ae) (w 0x282c12e86eb0426 0x1e8c0bd87a68f47 0x97431781651426 0x1bac10982151416)) (q (w 0x85a3d1c2570fb6 0x1e9e09f81cf03de 0x282e32b82910c99 0x8ca50bc3fb084d) (w 0x4fc0c84a1983ae 0x93c4aa4a1b828a 0x287e1a48334943b 0x574510c46708a9))) (q (q (w 0x56441f82369447 0x28660e78a18944b 0x289e0a2813f031d 0xc4618883190d01) (w 0x15fa514c55b0cb5 0x163a515c5bd0712 0xbea516c6a70712 0x140c46b4a2f8626)) (q (w 0x28ce01182369463 0x213251ac2910c31 0x202404b4a37804a 0x92c1194809813e) (w 0x28ee21684269473 0x28f62d182590b4d 0xe9251fc16708b5 0x11c0c94a41864e)))))) (q (q (q (q (q (w 0x5ec5034a4382ca 0x1222522c2330476 0xa0c1914a4788e2 0x8c0ca43218642) (w 0xc8e0a2813f1436 0x292623d819f10d1 0xfba4e2c2511389 0x134c2e744f589ea)) (q (w 0x136c4964a4b8bba 0x293618088f6925b 0x293e15d82af0e21 0xb644b283fb13d1) (w 0x294616c845a93d3 0x136c2ed84710a09 0x5a42e285c104c2 0x1d1c16c845b02d6))) (q (q (w 0x23d41fd83310b9e 0xa643ca89e9051a 0x1d1e1fd85d5053a 0xcd247ac3dd0e41) (w 0xfc17e49e985b6 0xb0440d801f00b6 0x285409e81290b82 0x127c0ea84670f36)) (q (w 0x26143bf89e90932 0xa14156829b0566 0x11543a385cb051e 0xa7a01fc3fb0056) (w 0x27cc01f828d12a6 0x1d1c1fd85d50056 0x242c1fd8952807f 0x25943a385d5053e)))) (q (q (q (w 0x66402d41d5807e 0x11f40c6818713ea 0x5ac00e85c104c2 0x5442e5881b02d2) (w 0xacc156803f08b6 0x7544c2811f0e8e 0x25ac50a403f87f6 0x50c0b48163025e)) (q (w 0xfc38883fb0856 0x7560c1812e82c7 0x173c2e5879b11e9 0x171412f82db05b2) (w 0x126c0dd81bd0f32 0x50c2338a150956 0x116c01f87110856 0xfe1fd816308aa))) (q (q (w 0x10e20b1c2d5060d 0xe042c8425f856e 0xdfc359426186fa 0x1632130c2610b3a) (w 0x1602215c6890712 0x10ac34b45c18712 0xeec496442b84c2 0xdcc15889008e8f)) (q (w 0x23d601181908eff 0x1dba3f2c04d0fc9 0x23d40ca476f82d2 0x27a601f85dc91eb) (w 0x27d625884af0bae 0xf5247ec0df11f9 0x9643264a538522 0x40834a558c36))))) (q (q (q (q (w 0x152c2a6851f0502 0x6202813902ae 0x1d8c2b180ff0ba1 0x223c18d86188a97) (w 0x11622fac5f5008a 0x11430c476385da 0x295e23b8504911f 0x9ba3b0c4770ec1)) (q (w 0x125252cc24301f2 0x152c4fe449582fe 0x27ee1f189fa93fb 0x151252dc3db017d) (w 0xf7445445458816 0x24661c689189153 0x24a21efc3df0e95 0xf64461474b87c6))) (q (q (w 0x24a623789f69187 0x224a224c4d90891 0x964471489389ee 0x279612d89e491c7) (w 0x1bea4acc3d712b1 0xf6c1d246fb87ca 0x27de12d818887b7 0xd821f1c3e31289)) (q (w 0x96c263494587c2 0x297e1e983ea94bb 0xf7a48cc3cd1231 0x99c3a5426384c6) (w 0xf261eb83c887bf 0x2682224c4770891 0xf5c4c3474b87a6 0x22ae23a88aa9343)))) (q (q (q (w 0x23a21ebc3d71269 0x11bc37d48e987ba 0x22ee07e88ba8df7 0x24e249ac4b7133d) (w 0x11b4470499f8972 0xa7e14f871091c3 0x48a388c2d509fd 0x5a40c9400f801e)) (q (w 0x251614889448247 0xf6a530c027140d 0x10e2531c3070582 0x294a532c427130a) (w 0xac1834a6789fa 0x278c3c688ae94d3 0x278e24b83fe915f 0x19da46bc8d70c9d))) (q (q (w 0xf6a535c5730626 0x1b0408e43db8652 0x29be16c873694db 0x29c620084970765) (w 0xdd2539c7590c99 0x21c0fc434b8696 0x29de205811c94eb 0x8da53cc1b90239)) (q (w 0x59c5044a7b8052 0x29fe199849894fb 0x2a0629980750a21 0xfb2541c0b50761) (w 0xb6c4504a8581f2 0x2a263e883fe950f 0x8da545c1bf0465 0x24a42b14a8d8042))))))) (q (q (q (q (q (q (w 0x17140b287da951f 0xabc4294a9184ae 0x8ea429c37506f2 0x95c2e28a938042) (w 0x95c2e287db02b2 0x5ec41f819103de 0x17140eb8a1502b2 0x1f6a54ac7db04ae)) (q (w 0x8ca508ca951422 0x1f6c12b85c502ca 0xe061c08a5a952f 0x2a5a54cc0210fa1) (w 0x175454a8a1114f2 0x2852508c2570b8a 0x2a440c84a95849e 0x28443ed8145027e))) (q (q (w 0x92c54a4a118dd6 0x17140fb87db024e 0x28463758a1104ae 0x69c0c780470ac5) (w 0x206c2a84a958332 0x2a6e0238a8e952f 0x2a6c0c781ab151d 0x2a5412b879f0b96)) (q (w 0x16023cfc6eb024e 0x1e7c2e34a8f810e 0x1e7e2ef85d7085e 0x1f3c2b1828f145d) (w 0x1340a481ab0b96 0x1e7c3e889c90072 0x176c37585030a02 0x1bac2ea824f14f2)))) (q (q (q (w 0x1f6c12b85c51422 0x1e7e22e84848a07 0x171440ac815046d 0x1baa508c50304ae) (w 0x5245324a2f9532 0x8438c8196952b 0xffc2178a110fbe 0x13f43ed8a2f0bae)) (q (w 0x2a2c11b85df0a02 0x95c2e286eb0a06 0x4b40fb45038bb6 0x140e54885028e33) (w 0x29e23efc02314d1 0x28460fc81fd0256 0x172a517c46d0bad 0xfc2ec4a698522))) (q (q (w 0x286c53b4a918bba 0x92c11a4a9b9432 0x7760ee88c4953b 0x2a7e013802b1099) (w 0x472550c0250765 0x19ec08e4aa38d72 0x19f40908618954b 0x11ec23b86c2954f)) (q (w 0x1c26384800c9553 0x1faa555c0a70b5d 0x11dc2254aad8076 0x1a62225c4d902aa) (w 0x1fea557c6770586 0x2bc55547fb89aa 0x2ac616185429557 0x2ace26a84d10c81))))) (q (q (q (q (w 0x163604280770b19 0x167a55ac07106e9 0x169255bc0ab015e 0x1e430d4ab98152) (w 0x15ca2c6c58d0b0a 0x622073c0e701d6 0x1aa408e4abb84ae 0x2afe35b811c957b)) (q (w 0x1b22560c03b1575 0x1412561c62d0242 0x5545604ac58602 0x214c1d74ac188ee) (w 0x1b5a563c33310ba 0x1b5a158c2b10576 0x1dfa564c2ad056a 0xd5436b842105ae))) (q (q (w 0x2134158828d135e 0xac619983af10ba 0x7aa1aac3e505f9 0x95c1134421810a) (w 0x116427283aa844f 0x1dfe1998a9f05b6 0x136c34c84d50d62 0xec242ec4d90d5a)) (q (w 0x8c010845909ca 0x23c422949af85b6 0x1b8c27884f309ca 0x19dc14882db0d5e) (w 0x136c34c89af14de 0x1a2420984d90d5a 0x9c47948f190ba 0x19dc14888f10762)))) (q (q (q (w 0x1a2416d89af14de 0x1ab435786e310ba 0x104c26d84d90d32 0x8ea371c4f109e6) (w 0x2dc0b5845b13c6 0x79c3da485d9142 0x8dc30f87910362 0x138427488c50936)) (q (w 0x1ab41fe84d10d62 0x104c05b83b110ba 0x1b8c31c84f109ee 0x2924420860283cf) (w 0x8dc0de8021157a 0x117427384670466 0x5ac32886af08b2 0x134c35986ad0d62))) (q (q (w 0x18e40f3869909ae 0x4f455e41e78dc6 0x7440c98197144a 0x9aa3dac23b046e) (w 0x23c632884f70f22 0xffc26889210d59 0x67c47848f38d62 0x194447981bf0d5e)) (q (w 0x8f43da860309ce 0x9401582370476 0x18e420981e70052 0x58451041e78dc6) (w 0x180e0a8818682c3 0x55a371c1211015 0x19da09cc4150272 0x1143f547b5808a)))))) (q (q (q (q (q (w 0x11ec28248f188fa 0x278e01d872291e7 0x140a510c25d0a05 0x29c1134acb84d2) (w 0x212436d865a959b 0x11f423b867e8db7 0x1640a381ac9093 0x11c441941ad80ba)) (q (w 0x2b460df849c959f 0x2b4e148847905f5 0x9aa42dc11710b5 0x2b5627e823f041a) (w 0x193256bc03904c5 0x116a56cc6931492 0x3c42e64adb85b6 0x2b7e344826f15bb))) (q (q (w 0x265626a82411329 0x18d440ac1671029 0x9c4107820d132a 0xfc42f5868b15ba) (w 0x2b1411e86890d22 0x1a4c236869715be 0x24824cac4130e92 0xfc45248adf88ba)) (q (w 0x17fc34b86930d22 0x250c3434995932a 0x137c462869509a6 0x1d245624ae189ca) (w 0x2b8e349846d0826 0x59c22a84e71411 0x2b9e11f826c95cb 0x4342a48513041a)))) (q (q (q (w 0x2b74572863509aa 0x6942ff8ae30d12 0x26540cc819f0346 0x1a5c1f885eb0d16) (w 0x442086c6930d22 0x43432649958826 0x2b7e56f8484821b 0x434571ca210c99)) (q (w 0x129447c8554821b 0x133c2658383039a 0x11cc4ca41cd84da 0x9c21c1c301021a) (w 0x138c3d844cb95ba 0x1e24574c8c5037e 0x23243f4867295d7 0x6640cf85ff1193))) (q (q (w 0x136421e8635090a 0x10bc344864d0706 0x43608684730d2e 0x1a4a1c1cadd04d9) (w 0x2822086cae3021a 0x4240c34aed82ca 0x2bbe09688f48213 0x2a52578c48b1275)) (q (w 0x2a565778771025a 0x61c0c48009020d 0x41e54a87528013 0x43434783f11529) (w 0x2bd6265868895e7 0x2be65798af78f12 0x152457c8ae711f1 0x4342f5868b07ea))))) (q (q (q (q (w 0x1e243448add0d26 0x11ac49548f995e6 0x18d4349830111f2 0x240a9851291f3) (w 0x9ac1068209041e 0x18d434b85eb0d16 0x23e42ff8471033e 0xfd42a485210d26)) (q (w 0x87c0c34153821a 0x4dc5328ac5023e 0x54c120823f0a26 0x17ac34583f50a92) (w 0x18d4086868f07e2 0x23e42ff8471033e 0x17fc238892b0d26 0x1a4c180863511f2))) (q (q (w 0x54456d868682a7 0x83c34a800909a6 0x141457a8aeb0412 0x148434b830107e2) (w 0x11c408683f50a92 0x54c3488af90bfe 0x2b942ff45218d26 0x1a442908199033e)) (q (w 0x14860a9869307e2 0x61c08f8a3b0909 0xfc4282843d088a 0x11ac180810d0d1e) (w 0x2be42ff86930a42 0x22b44c98672888b 0x10b4218842712b2 0x43434783f10d1a)))) (q (q (q (w 0x232434b86930d12 0xa4c47685470a5e 0x134421e84430d2a 0x11ac34483010a0a) (w 0x69c2b781990a42 0x1a4c222819f0bfe 0x54e1f8810d02a6 0x131c120823f1385)) (q (w 0x1a2c31a819f04de 0x1d4c57985ff0bd6 0x12bc14985490d26 0x1a5c0a98add021a) (w 0x2bac13842938d12 0x17fc0cf8add0526 0x1d4c2578af30d2a 0x1a24349869702a6))) (q (q (w 0x10b456f415387e2 0x54c3264293884e 0x96c54a85fe82a7 0x1a3c1f8864d14aa) (w 0x2912086c153021a 0xfa4339415382ca 0x18d426d868705aa 0x117422a845302ce)) (q (w 0x1214344842f08da 0xc044ca8697085e 0xfa654a868f08da 0x18d434a8aeb0995) (w 0xfa434884d909a2 0x11b41808689132a 0xfa63268a950d1e 0x2bda21ec2c10a85)))))))) (q (q (q (q (q (q (q (w 0x1a3a1f4c64d07d2 0x1b741498a47082e 0x61c339811f061e 0x114c0a882c105aa) (w 0x146220bc47108aa 0xa4e0dd82930256 0x137c56c849b0d1e 0x1a5420b845d08ce)) (q (w 0x11c426d84d50d0e 0xcd2221c6970d12 0x111646288990952 0x105c34384d30d2a) (w 0x17fc22186350d12 0x17fc221863515c2 0x105c3c484ca882f 0x17fc238864d0a0a))) (q (q (w 0x105e344830107d2 0x119c26f82930935 0x1d243a984711172 0x105c34b84af0d2a) (w 0xa4e1f485ff0d22 0x35408f807110e5 0x28c0a885cd030e 0x6fc27182350466)) (q (w 0x134431a8695118a 0x2220bc30109b2 0x299409b850b0a3e 0x2b540c38461023e) (w 0x12c423881550892 0x2457486348013 0x14143a484af0d2a 0x1a2c0f08add082e)))) (q (q (q (w 0x17fc238810d0bd6 0x2bdc34b86890602 0x2614983e90c9a 0x14720c3c04d0aa1) (w 0xfa6096829382d2 0x11b4237868f0ce6 0x222c33944178d22 0x1224221c30d061e)) (q (w 0x1a3c21788ef051e 0x1354343869507f6 0x8ca224c10d09b6 0x139c233814914f2) (w 0xb0414787bb0f9e 0x19cc187853905f6 0x1f440c381910072 0x1a24180868d025a))) (q (q (w 0x2a6c376418782ce 0x2a2c20d824f023e 0x61c34783ff085e 0x1414224863502ce) (w 0x105c18086890d2e 0x61e2ff8691021a 0xc64184804b0add 0x8f41354417861a)) (q (w 0x240c38af684d7 0x5ac3d541878c9a 0x1a1c137823d0893 0x1a5426a84d30c6a) (w 0x11863448add0d22 0x136c3438443148d 0x2972221c28f0d12 0x110c31a86ed0402))))) (q (q (q (q (w 0x10bc477841b023e 0x2b7423083fb0d1e 0x1a5c3448691021a 0x2bdc23883010a0a) (w 0x61e004864d030e 0x1ec2221c8431515 0x132e1378461847a 0x1d2425783fb0d29)) (q (w 0x1a440c384df8d2e 0x2b7426541878012 0x18d4265c1bf0d12 0x2421d840109b2) (w 0x61c23583010a0a 0x1a2456e88390c9a 0x13141f745218c9a 0x1a2434b8add04e2))) (q (q (w 0xa643e944fb89f6 0xc3c339830d082e 0x113401c89a4882f 0x105c2ff81550ec2) (w 0x1a243a9830f0ce6 0x43431a84fb061a 0x1d4a20bc4f108d6 0xff429084170996)) (q (w 0x19340c3843b0802 0x12c09140098012 0x15bc0cc846f0ce6 0x240cf85ff034e) (w 0x106a0c3c6910c9a 0x147c21788ef001e 0x118a007c20d0a16 0x206c09142e385c6)))) (q (q (q (w 0x19340cf85ff0d22 0x26b220bc0090332 0x73220dc301030e 0x67c0d1800f085e) (w 0x8240e6400f834a 0x1a3c217841b001e 0xfec49f8694801f 0x17ac3458417001e)) (q (w 0x61c34b8691021a 0x243448add0602 0x1e241c1400f8c9a 0x93c1258519024e) (w 0x59c5048191047a 0x664344800f0c6a 0x1934004819f0bfe 0x11743b7400f8d22))) (q (q (w 0x1d2426f8a94821b 0x17fc348800f0ea6 0x3e3268009033e 0x13640c3c46b1589) (w 0x290c31a41a3801e 0x67c2ff81990346 0x193400481a70ade 0x67c08385fe8347)) (q (w 0x1d240d1864d0012 0x11c3c341078346 0xff45778752839b 0x67c2ff8199020e) (w 0x3c21d864d0012 0x1340c940098346 0x41e1608538801f 0x1a4a0d1c2db10b9)))))) (q (q (q (q (q (w 0x9b2004cae30012 0x95c282438384ae 0x106e1658458882f 0xcd2231c2cf08b1) (w 0x14a2265c49f11aa 0x20428344df823e 0x147e12b872089f7 0x1fea19fc33f0869)) (q (w 0x1364348443584ae 0x14be26a86948a43 0x13ea225c2c30895 0x95c52b44fb80fa) (w 0x1526022818c8a8f 0xfd4246833f091d 0x142c28985170aaa 0x89612b8224867f))) (q (q (w 0x10d21fac58d0b99 0x9c27f448d847a 0x1162289c45b1036 0xfda28bc17502fe) (w 0x95c4d6455580e2 0x17fe25786948bd7 0x25aa344c14d1229 0x8f43b9468b87f6)) (q (w 0x1dbe22e8a488ec3 0xf223c3c42f148d 0x95c3734789876a 0x7440eb81f68f57) (w 0x20e602282628ff7 0x145a42ec1271275 0x1fb436148ad804a 0x82413648c98e8a)))) (q (q (q (w 0x23be10485a291ab 0x23e625984b90da9 0x14a20dbc8a7036d 0x59416948a78362) (w 0x245623b899e85a7 0x1960858065036d 0x28ba085c19d0ee5 0xfe3e685db007e)) (q (w 0x6de1f5835f01a9 0x272495c04d1081 0x130446c49598022 0x265602283de9327) (w 0x3624d2c03b01b1 0x26b62e3800d1402 0xf7a4e1c46b0d45 0x11ac3404a2f8072))) (q (q (w 0xc3c2bc4a3b88ea 0x1892188c3110ada 0x64a522c4c1097a 0x18a2524c1590352) (w 0x223c2e14a559342 0x295e4d0864a911f 0x241e40889070b09 0x82e408820b0b11)) (q (w 0xd6c2c6807b0b01 0x27e64fc86a280f7 0x1b3220dc4650835 0x20ca56cc4d309ae) (w 0x82446c483388f6 0x834123810e91b3 0x67c263826f041e 0x83610484c6821f))))) (q (q (q (q (w 0x1af20dbc1b70a09 0x135c356420f8fce 0x19fc2688682898f 0x2b7e1ef862895bb) (w 0x2412570c9870bb5 0xc441f74905833e 0x2b9624386a295c7 0x19fa573c92f0c9d)) (q (w 0x1ab2575c67509ae 0x11c43404af391d2 0x8242b34af588fa 0xb6c22c4af78afa) (w 0x2bee26886b895f3 0x169a57ec8e90bb1 0x9141364aff93b2 0x170c46a85de9603))) (q (q (w 0x15c444e857a9607 0x2bc26d81b6960b 0x2c1e0d88226836f 0x24ea584ca910bad) (w 0xec131493b8256 0x102420284c89617 0x168c25a85bc880b 0x132607885348813)) (q (w 0x224a586c15113ed 0x9c2587c3eb0736 0x13443524185830a 0x8da588cad90d42) (w 0x227434a4b1382be 0x32258ac6870d2e 0x29e454e4035806a 0x23740644b17823a)))) (q (q (q (w 0x3c412e880e9633 0x1bc41fd87f2901f 0x2c7605786129637 0xbc201ac2550069) (w 0x1ac0624b1f8052 0x2c8e0a081fc9643 0x2c960788b0f1185 0x23c2409c8130d9d)) (q (w 0x12bc3414b2783c6 0x255e10a89569653 0x2cae10981bb14e9 0x2362596c8390d09) (w 0x252c11a48d98966 0x2cc60178058965f 0x1aca58fcb1f0191 0x22f43554b33924e))) (q (q (w 0x2cde0908528966b 0x1a5a59cc4d10bb9 0x14122ffc8f90bfe 0xdf42674b3b9622) (w 0x135c3514b3d8412 0x92450a4b3f8d96 0x23bc2de4b41849a 0x1864104868491df)) (q (w 0x26fc1048a6c9687 0x1a3c25f861a937f 0xeec1e4461b948a 0x9541298a048d1f) (w 0x2d1e12d826e968b 0x2d262ef84b10bad 0x123a5a5c0f90b55 0x14ca5a6c1b30652))))))) (q (q (q (q (q (q (w 0x4c5984b4f876e 0x2d4e0a0813096a3 0x284a591cb23013d 0x1efc2824b55849e) (w 0x12c426888f296af 0x2d6607285a691e7 0x22a239ac1550e69 0x135431748a98776)) (q (w 0x2d760ba811c96b7 0x2d7e25d84b70c49 0x2d8650284d91545 0x2acc32284d90d99) (w 0x1a54268869096c7 0x2d963aa85048d23 0x2d9e31984d90cfd 0xf56148837d07a9))) (q (q (w 0x2da635384b50c39 0x2dae32384d90d9d 0x2db62ec84d90b89 0x2dbe07280ef0ac1) (w 0x2dc636784d70d4d 0x13e029804f05e1 0x2dce30984d90c4d 0x2dd632181550d95)) (q (w 0x2606043898114e9 0x3de5b780f70ac5 0x2dbe31980450b89 0x1772487c90f0c85) (w 0x3944584b7789aa 0x171426d85ce96f3 0xb94009831e96f7 0x1a125bec05d00ae)))) (q (q (q (w 0x191a5bfc619124e 0x16c25c0c613096a 0x14d42e840e181c2 0x166407e865a9707) (w 0x134c26d8644970b 0x3c40758588970f 0x18dc26a86a49713 0x3f42c04b87970e)) (q (w 0x136c2c34b8b81e2 0x12d43694b8d8b1e 0x2c943514b8f8c52 0x163c269859a964b) (w 0x187426d86129723 0x14141bf8b0e9727 0x2e44282437f80f2 0x12cc03c859c961f))) (q (q (w 0x2e5635d811c80f3 0x1a125cbc7b90d01 0x17625ccc58b0712 0x135c4eb4b399672) (w 0x2b8657085ca93af 0x191a5cdc69d0239 0x5e44b24b9d8712 0x2e742c34b9f9246)) (q (w 0x2e862598518973b 0x1c025d1c3c90d45 0xfac1f68b99061e 0x3bc07d8580974b) (w 0x158c075855e81f7 0x12cc34340fb81f6 0x12cc2d64ba78d4e 0x12cc3694ba98b7a))))) (q (q (q (q (w 0x13643214bab8d26 0x22541d94bad8d96 0xb9c0164baf85b6 0x125c4d383769763) (w 0x104c45a829d12fe 0x18fc25886469767 0x15c40578568976b 0x2ede06c80d50076)) (q (w 0x2ee625784b10d8d 0x15f25ddc4b70da9 0x1241844bbd895e 0x2f0616c899a977f) (w 0x1c7c12f839f0bed 0xa744bf86fd134e 0xc3c17d425f8826 0x2f0e5cc839f808a))) (q (q (w 0x1b2249dc1131275 0x1b425ddcbb91776 0x10342124bc58792 0x2f1e25786d2884b) (w 0x1b12594cb290d09 0xa741bb4bc9896e 0x148629086349797 0xc3c33a88cd0b55)) (q (w 0x136c33a4bcd8e72 0x22443214bcf8c66 0xde415783909123 0xa6c49b4bd186ea) (w 0x20c41a584ac97a7 0x20c643f85628697 0x157a5eac8bd0bad 0x2a431b49a5934a)))) (q (q (q (w 0x26c1a687e297af 0x2f660438a7506ea 0x10bc18c81a1148d 0x22c41fb85ae97b7) (w 0x24be49786a297bb 0x5242134bdf8da2 0x16cc08e4be18256 0x2f961a6809c97c7)) (q (w 0x1ada5f3c4b90b99 0xc642dc4be98962 0x12f42d64beb8ac2 0x21fc32145ad8b6a) (w 0x12c43674bed8ad2 0x17415c801897df 0x60c36d401980ae 0xac620682b08db7))) (q (q (w 0x1ea0e6c1a90399 0x9445a2407b83c2 0x8a612b8228968b 0x25021f0c3e115a5) (w 0xf4c3a3494187ba 0xf661ec8b788e8f 0x23f2455c4d71155 0x130421048fd84ce)) (q (w 0x7760dc81dc8843 0x2cf237ac25b0de9 0x12d44054ad3896a 0x151e26c85469017) (w 0x2412171c40705c5 0x994419490588fa 0x42e076810a9067 0x8324f1c0ed13c5)))))) (q (q (q (q (q (w 0x134c5a6420d84ca 0x1cd626b8734967b 0x20725a6c47d0311 0xf4c466425984b2) (w 0xf961f287b8919b 0x2c0a05fc3d3017d 0x10140e54b038a06 0xf4e1e9889c8397)) (q (w 0x1082202c3fb0931 0x11b4434442184ce 0xf761ee89d68933 0x1cd2434c4c11679) (w 0x95c52c473584ae 0x233607288cc93af 0x276252cc26907c9 0x96c0874b3d81ca))) (q (q (w 0x5e60bc811c821f 0x15be2b784b30af9 0x1aaa5bccba114d9 0x29a42eb4ba183ce) (w 0x2fc626a856894d3 0x2fce2cd84d50b0d 0x2fd62cb84d90b0d 0x2fde2b484db0ae1)) (q (w 0x2fe634c83f70c71 0x5545ba81a10aed 0x2ff6238818a97f7 0x29923dbc1270f6d) (w 0xdf431c4bff825a 0x11e434046358c6a 0x1b2236fc6df0d8a 0x1eae32386d30f56)))) (q (q (q (w 0x19da600c37d14b5 0x1742601c6ab08f2 0x38607b857301c2 0x15d207bc04d14dd) (w 0x24da602c6c50342 0x1be43554937851e 0x2176089885c980f 0x1bf4416814304bd)) (q (w 0x97e0d086f28287 0x2962379c9730519 0x136c34f497380e2 0x1c8434f4c098c7e) (w 0x190c236863e9817 0x1abc23686aa981b 0x29b41be8abc981f 0x2ddc2e24abd8a32))) (q (q (w 0x281426a8a0296ef 0x18e426a86b0940b 0x20c641885d09823 0x1b44609c4d50c85) (w 0x1a4c1be86ae982b 0x13543234c178da6 0x18d260dc6d51833 0x304460d837d0a5e)) (q (w 0x18e452986328a5f 0x19fc52986ac983b 0x191a529cc1d09b2 0x95c41b46358c6a) (w 0x307e26c86ac983b 0x261c33e4c218c72 0x1aac25886b29847 0xf7605583dc984b))))) (q (q (q (q (w 0x1b7a613c12711e9 0xccc5d74c2994de 0x1b4c23686c8975f 0x30b616d884c9857) (w 0x2a7c0c98a07146d 0x48e0238122985f 0x446364846d0221 0x171a618c21114b9)) (q (w 0x21ca619cb891716 0x8d2387c1bf0e1e 0x3c42ed4c359086 0x30e605885a6986f) (w 0x195a61dc04914dd 0x2cc4d44c3d917a 0x30fe4c3864a9353 0x231426584eb0761))) (q (q (w 0x8d411d83fd0056 0x24ac61f4c4191b6 0x239c11d824f14f2 0x193a621c1650caa) (w 0x2c405b85a71462 0x93c58b4a319886 0x30cc5184c43846e 0x1cdc0148c429463)) (q (w 0x594325804d1256 0x1c4043864d14ce 0x169a533c6570caa 0x310c05880b711ae) (w 0x7f40b28655024e 0xb4a46bc7a314ce 0x235c5184a6784a2 0x4140e6811c91af)))) (q (q (q (w 0x7f45ec81b9024e 0x162404387a303f2 0xdec1be83890c9a 0x140a518ca670caa) (w 0x169c51888d701ca 0x289c37648d794ce 0x93c010811d024e 0x594545823b0496)) (q (w 0x288446b4a31837e 0x288431748d78fb6 0x196a46bc25711ae 0x30fa46bc8d71442) (w 0x2fc32789eb05ae 0x31025ecc64d0cba 0x31165ec8c41837e 0xc12623c02b0c11))) (q (q (w 0xec41b8878d063a 0x312602482d70766 0x2b9c0388655135a 0x2b9e43f856b0962) (w 0x2a7c625c4d70c9d 0x6fc46d823b0cb2 0x2b9e573865d117a 0x2dc2d388cd0c9d)) (q (w 0x22c5738c4d8162 0x171c03885890712 0x195a573c6f10cae 0x24c422c46f98df2) (w 0x1964623894305b6 0x1be426984d10c9e 0xe24573870f0cba 0xf4c32746f98b12)))))))))) (q (q (q (q (q (w 0x1be4627c0b71263 0x2b9c387865d0de2 0x2f6c2b546f99866 0x4040178b1895cf) (w 0x31346224b1984a2 0x14ca5edc071010e 0xfbc2518447062e 0x13441f9870b07d6)) (q (w 0x14440248a6f0cb2 0x261c03f80830c96 0x194c324864d17b2 0x195c43f856b0bce) (w 0x30404e40838cba 0xb5c3be83b10e26 0x8540088c3f0183 0x193c62382371886))) (q (q (w 0x2f6c32a808307a6 0x1c3c32e887f0ad6 0x197462785c717b6 0x20e2e38bdb0e1e) (w 0x1972223cae70019 0x8544ac44a39262 0x310c0af8b168bcf 0x255c08089808ca7)) (q (w 0xcb432982150022 0x197462784470946 0x193404383750e1e 0x1954041837b06fa) (w 0x1ba432540838cae 0x19644ad84d107ae 0x10dc01580230192 0x8d40df865d005e)))) (q (q (q (w 0x3942d38251046e 0x37432a85c713fa 0x171c0728c38888f 0x12c437c8083088e) (w 0x20e37888d70cae 0x297443f82110abd 0x128e2588b0e888f 0x23340df87750afd)) (q (w 0x162c624858f0946 0x8442c985810f72 0x1652251c07114ba 0x111c251855f9862) (w 0x250c2cb44a38116 0x14141f584d1076a 0x2974108859b161e 0x1bc4251870f1776))) (q (q (w 0x128e04188d7001a 0x16042bf88cd0b1d 0xf4c2cd46f99862 0xf4c36347758b1e) (w 0x30c43ba43d38d3e 0x2dc37c80710e1e 0x1bc4251800d0162 0x165a251c08311ae)) (q (w 0x28b43ba88db0f66 0x269237cc4b10712 0x312437c49318712 0x24c43dc8b990b26) (w 0x1c41c4842b0b02 0xe240388581112a 0xa5c3be828c8df3 0x1dd41968bc30efb))))) (q (q (w 0xdd41c485930b02 0xdec2158377051e 0x225405b8774912b 0xe2437b86f90e1e) (w 0x235c00686f10946 0x2c3411d44a39866 0x177444e85ce8df3 0xfbc39b8bcc8eeb)) (q (w 0x8dc015802307d6 0x1dd40cf876111ae 0x1c425180871882 0x235c378800d0106) (w 0x1bc446b8b051632 0x1d8625180871882 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1787965338231652358),(4,1753174),(6,95663820357678),(7,113811266068650),(12,53198934889711963091353740),(26,8117346603139205382289),(31,16308363294),(39,71334740848004539675189385),(50,34456821090472030252523526),(60,684612570140893207),(61,83568722632727),(65,4665417253729353189035299564142656),(95,4243188036150737166358),(96,37887440259950087871157927798746824840),(105,28413114212497433196412942),(112,10470162465),(115,79167052046361),(123,1058472370632253615),(125,83572548182049),(131,914292853273387022),(132,6044430440735662447284741625708582),(133,292766964282286097),(134,129204428857453),(135,8194393095520625958989047787683869),(136,69521130383809858054635582),(145,129204428857489),(146,1058460275534569670),(151,1040455772025569454),(156,13282196230454150496295),(161,1089998118585032911),(169,102816284008621),(171,13282196222757367775272),(176,129207784399021),(177,1058466322915647630),(185,8966104026902922125513),(188,1067478468093370536),(192,129206173802669),(194,33550089850289508216733711),(195,549504033309417534),(209,129208053096635),(214,62870562861605474578579596),(218,11289920813158069854226),(219,18278852568534683501660366785822851103),(229,2454463750349346649189708462620738),(230,11745468561),(234,1040455772025569327),(237,13960339654),(238,8966135536155247419546),(243,8255234144),(261,10201014327),(262,4464621008333423632416),(263,15369650290),(274,806211407535628330),(275,549472143847866394),(276,549471593488007194),(299,516155),(300,544971292731113504),(303,34156212967058508525854737),(304,10201276503),(305,409860003831472142),(309,851216067862134832),(320,14499591248083033849922),(329,129206509232294),(330,27505977261037230997348369),(335,73450914556265487358607560),(344,1094502817254269082),(350,119308287082633),(354,32039412254177977467813894),(355,1486246157188956235),(361,103366643802269),(369,32947139713123221101887532),(384,95),(392,113259362132049),(400,14027440272),(401,12416573609),(405,12470512451469814947858),(415,1360508812254935739502189928356846109486022690),(421,1103514964042612886),(426,4058639521273291726862),(427,128657491705979),(447,19608344243072691544901774122540064793),(448,4464630029828476837910),(449,292766965087797280),(462,134706483552362),(463,279807697917627076529539637279),(470,8412701704141745488026),(480,247616118703174372530829410332),(482,1026942225773822109),(484,508960090381475872),(489,599232500292077306400983490622),(490,36574359938868021761269782),(491,4501537040870077489214),(492,436881601528569878),(493,4501523517975896342554),(494,3948017612972643278877),(495,391843406298734606),(496,463918595744325646),(497,3210012709596625575950),(498,2914864812663677116438),(500,1058472919918108847),(506,963870386016665623),(507,409860003831472150),(508,3579078213603831308302),(510,15705358563),(511,16242229475),(512,16242262243),(513,16443400371),(514,1099011915513651410),(516,100066028085276),(523,549504033107984443),(524,8412701700842472407194),(525,129206509478058),(526,36574359983911165934223398),(528,391843957598109727),(530,127008962789574),(533,14362542169),(538,517946946456313882),(539,129205234262173),(540,15638003880),(542,914281307998478367),(545,601695383127035776167529807904),(546,8966135553199758074039),(547,25258252886511972666271259396785168416),(548,129207314645179),(549,3984978655114472939567),(555,119309226336310),(560,12550815805),(561,1062978719374221482),(564,130307833036972),(582,851243555451494426),(586,130307833077937),(588,544997684567400496),(593,4665417253729353328651287132905566),(594,1675403390463148084),(595,6420115522525302939728),(598,134706416484532),(611,128651115626587),(612,3579060199205053390874),(613,1094498968896454834),(622,14610375311811408511034),(623,752167662586880050),(634,553996086386753568),(637,14351864157160289329175),(639,8412701699742960402574),(641,516126),(643,1751936541212688390),(644,544999333096251417),(645,14315123789751604543522),(646,2312442300355490579888528234397714),(647,1823994135250616326),(648,1842008533760098310),(649,8670996659618042208458),(651,129206173704365),(652,963869287847886934),(653,1094504467595583695),(654,113811198918822),(655,531485235478224955),(656,1053959973032124502),(657,11031603344631304355874),(658,14315123807345938333762),(660,544971292731129894),(661,117660227395642),(662,120960977551517),(663,1089988770051088473),(664,14942313105852063088706),(665,15052993570294320398402),(666,391843406298734618),(667,8929206035155875692742),(668,508960089509019662),(672,129207382007965),(673,414381198463688735),(674,133056746512539),(675,531483586210521135),(676,33248374904214966652682271),(677,9664208929),(680,1058448728514674830),(682,680093575471693855),(683,3579024168757156331537),(684,396364600662482975),(685,4464621029226963206169),(686,963872580207853600),(687,569498361717041311037295812640),(690,120410416423054),(695,117657408823312),(705,8375353294700285845542),(710,963870386016215063),(726,1035945572509343772),(736,684613670324084766),(752,129207784571087),(755,65288746528713412862705809),(757,517974437200117819),(762,63173938059685388611739663),(763,8929264583050610270409),(767,16242098295),(768,1026919682966651047),(769,6309281903255759478822),(770,927841585306673206),(771,1053942376617959478),(772,66196141802114401211973664),(773,113261912383542),(781,126458199982199),(794,117660227149882),(809,1026923531659968666),(836,1040455771153162409),(837,1094503917570941109),(839,4169401059855294529565),(840,1089999767046414422),(875,1094495120471548102),(876,783705507583754289),(877,9664077871),(878,508960089509019718),(879,15436726383),(880,74055672541911589154381974),(881,299617156619161784526542594073),(882,125359158403281),(883,4501537040870480265278),(884,113813011112078),(885,1491007),(886,1094477526137757862),(887,4464643520833666670617),(888,15436464239),(889,69823878770938177635631308),(890,292764765259038737),(891,126454038577241),(892,463043377573797680209449050126),(893,508950193568473105),(894,1044962122311327951),(895,8043618151645263175702),(896,10201464921),(897,1058459725644046478),(898,1067478470241165512),(899,1058459725644292241),(900,102266259095598),(901,544999334170386520),(902,837722313356206107),(903,8966153550553756844182),(904,8670996655768945770638),(905,1026940026482163865),(906,12215238719),(907,65889777875698621601808409),(908,1040432681274720431),(909,436897547735801887),(910,1094498968359354550),(911,1040456873416392902),(912,4353927049037618855995),(913,3468280637427441385486),(914,1035907085978312785),(915,79171347423262),(916,1035927981598662798),(917,1094495670428688586),(918,1040449725382910150),(919,8523422700980246069390),(920,8412692695292820635790),(921,1026937277300465809),(922,3948013091778883608607),(923,1035945575932575886),(924,981870488190722141),(925,126458199482487),(926,702623118883528763),(927,4464643554371925893176),(928,932355637073027214),(929,101167352135703),(930,15435948139),(931,436899197137412125),(932,15436791927),(933,436899197540114461),(934,4353683833214512390166),(935,128655075172406),(936,12214788183),(937,14362787959),(938,15436529783),(939,761200153763561526),(940,1035946125889749142),(941,120960977592518),(942,1040440377856114857),(943,1094498968963571890),(944,172126347857264552868958615090708728988425778513575952),(945,1058460825156141226),(946,1040450275608510671),(947,995415378108162204),(948,34156212980577554080808998),(949,118211527385238),(950,4464643552723061112888),(951,8744301688622559010863),(952,1044962122311065775),(953,292766964349403167),(954,73148055412097236794327070),(955,292766965087731744),(956,86322065391674),(957,1040449725382910154),(958,68916852360328629752225946),(959,133606435152087),(960,113261912449102),(961,117659958960192),(962,117659958960158),(963,4464621029225822289967),(964,995357646566055968),(965,1040432131183337622),(966,125359158419656),(967,117659958714422),(968,12214599737),(969,14362271840),(970,14362271774),(971,7986405406),(972,12214788126),(973,13825335326),(974,13825335360),(975,1067415241476603952),(976,96218677297307),(977,12416393279),(978,120960977592474),(979,12416606375),(980,8966135553749580988598),(981,8486340010515347980382),(982,133606032556210),(983,16309330098),(984,12617998514),(985,4353927056184646000702),(986,927794302950825999),(987,8670811988390934077609),(988,28412671625756449282711574),(989,1062978718233223343),(990,16241320000),(991,12214788160),(992,12214788192),(993,133055269232704),(994,1094504467595583658),(995,1040449725382910094),(996,968388282987126926),(997,124807925784691),(998,15704383518),(999,1044962120432017583),(1000,1040432130981970062),(1001,7896143326083057901743),(1002,8486340029205837258813),(1003,8929061886975671803965),(1004,113261375512640),(1005,1425471),(1006,1089973926376104090),(1007,13960339627),(1008,1040432681274695830),(1009,116560246309013),(1010,968388282986971311),(1011,16309330130),(1012,113812004274351),(1013,4058499894839288782862),(1014,15704383591),(1015,1035930179346415643),(1016,977394931881607310),(1017,15704899695),(1018,36876185524866912287866959),(1019,126456051916854),(1020,14295900304),(1021,103916131229862),(1022,792727553399988360),(1023,990912328505090250),(1024,941314451910262832),(1025,113812742193233),(1026,102816753819802),(1027,6161744005855072501830),(1028,55617229250801190030196872),(1029,4464503913093844484121),(1030,797172872333721632),(1031,851233660249505823),(1032,83567246254135),(1033,1053944579064004651),(1034,1058470169864003759),(1035,15772434587),(1036,1058466322848465038),(1037,15772434575),(1038,4464404833902042415136),(1039,292766414593564689),(1040,1040450824424702118),(1041,96216797241383),(1042,4169459615996366561327),(1043,66524279136286),(1044,36876591447815424003498039),(1045,1067415241476407344),(1046,1040455773166624934),(1047,1026941125658230984),(1048,5313171251669196079134),(1049,463901001410535438),(1050,4353683833214512390169),(1051,2914864804417272758289),(1052,3357663238224448061471),(1053,3357699267022003896351),(1054,8523422700980582056135),(1055,103915594293390),(1056,96218677321870),(1057,851216067862069280),(1058,56523849801464235422056480),(1059,95667175825457),(1060,128656685785135),(1061,972895730905194646),(1062,1094495120404332698),(1063,1040449725315760270),(1064,13960339611),(1065,8412710711340798935190),(1066,8412710711340798976150),(1067,118211594494102),(1068,99517681959056),(1069,12416557208),(1070,8929061902373466005673),(1071,8523413693780991590574),(1072,8929260061856581927062),(1073,120960977617099),(1074,14765744338),(1075,73450877653768491484414152),(1076,4243192539750297198647),(1077,126456253759655),(1078,1035928531555958934),(1079,1103448437078818872),(1080,73449991975806942420074552),(1081,1094477526070509718),(1082,4169256927623446388768),(1083,1094477526070542490),(1084,4169459615996299313169),(1085,896278454763905098),(1086,119311374598343),(1087,4169401061505165950993),(1088,113812742299790),(1089,1094495120471548054),(1090,129207314784410),(1091,292766414593589277),(1092,553978492321464352),(1093,1058466322915647686),(1094,6715263390866586460175),(1095,927841582420713487),(1096,968389930844643440),(1097,553960348433203222),(1099,3579060197554175295513),(1100,1094498968359362743),(1101,1044962122311000233),(1102,4464630040274307604542),(1103,127007620407462),(1104,120410617757883),(1105,36876185524866361928048666),(1106,3578947591070816616470),(1107,806210858115325990),(1108,3948040130970779901981),(1109,481939042305957930),(1110,129204495949967),(1111,1094500068475076762),(1112,3468253615829677219862),(1113,3357699264821437128733),(1114,1040449725517127830),(1115,1094490172064940138),(1116,133606502392039),(1117,4464548950739855573017),(1118,4501550550020094935102),(1119,129207784661197),(1120,129207784562893),(1121,4501537039220809932831),(1122,1099011914909311159),(1123,113812809629815),(1124,15705358447),(1125,133604756594739),(1126,3579078211952684802070),(1127,33249039131134402605867025),(1128,28412671625748202878320657),(1129,28412671639259001760432145),(1130,4464404833902378016800),(1131,8486326499165166354495),(1132,4464503914743112024095),(1133,1094503914618151066),(1134,995348850271780896),(1135,126455716888743),(1136,544997684231815238),(1137,4169256924873861890073),(1138,8560329705972183711912),(1139,103366643802266),(1140,531483586009358398),(1141,1089973376687325334),(1142,133605830910133),(1143,819740898450939932),(1144,355810761995763743),(1145,36574249276421277017948207),(1146,11812593830),(1147,3579091739248066830361),(1148,16241320023),(1149,3579091739248066830365),(1150,3468235600881277681689),(1151,584378730387581885042152300558),(1152,8486475169637500305608),(1153,69519654644284510375231550),(1154,4169450602749730758703),(1155,100065759207481),(1156,2398355985748245848089),(1157,1067482319605629128),(1158,36875705900513246224801823),(1159,837748699420827695),(1160,824256049930616982),(1161,4169401061505434845263),(1162,4243233073796210999343),(1163,129758144315579),(1164,1094492921246490777),(1165,64987511112390551941013536),(1166,6604483882421463040082),(1167,1058448728716075162),(1168,15839617250),(1169,1094503917571096746),(1170,133603280773303),(1171,4501550550019490693175),(1172,508963937799503889),(1173,113811198918825),(1174,3468402267056396263453),(1175,65890811118574222657175614),(1176,206915607646266465093958075554471428218902),(1177,66499000144567690397483039),(1178,517972787932676158),(1179,118761684787223),(1180,4353949575832922734654),(1181,8929264565456276480169),(1182,833201669352587296),(1183,4353949575832050057275),(1184,481935193277063238),(1185,129207382007995),(1186,4353895520541424107599),(1187,8929215044004330725581),(1188,120410079993883),(1189,698105774689484831),(1190,534855082268661278025188073498),(1191,5571340082712265613338),(1192,2398355985197953187869),(1193,133605831139541),(1194,8929070911221921120426),(1195,65288746528717261354746001),(1197,125359158263965),(1198,7785075489943191248922),(1199,28412671625756449282711578),(1200,972895730301067417),(1201,824258249557745814),(1202,1094504467595583690),(1203,797172872199495712),(1204,133605830860978),(1205,133605830877365),(1206,129207448977578),(1207,67959012582317134502898406325194252306),(1208,4169256928723025125408),(1209,680086977596620831),(1210,5571353593511147724826),(1211,1094495120404332701),(1212,8966104026902921928857),(1213,1058466322512830634),(1214,15772377275),(1215,125908511481958),(1216,534855084556336815274632355976),(1217,129207784521915),(1218,127008761258150),(1219,4169401061505166336032),(1220,8966113030801762697370),(1221,833201669352685600),(1222,986391685037965469),(1223,1089973926376063130),(1224,1094478076094898330),(1225,391843957598208031),(1226,3210089283435748392991),(1227,1035927981598785678),(1228,1058466323519676623),(1229,113813011087505),(1230,8412692696942356586638),(1231,4243246591742388658238),(1232,508960090113040416),(1233,127008023118031),(1235,1040456873416532166),(1236,1026941125121343645),(1237,1058472920455176334),(1238,62266099600464606927257622),(1239,15772377231),(1240,13893156945),(1241,2398355985747708993565),(1242,129206576603278),(1243,129206576603281),(1244,102816485294234),(1245,133055538471123),(1246,8523368657784717893785),(1247,6715425585332478287929),(1248,129206509420686),(1249,119854217388122),(1250,120409073991837),(1251,4169401061505165942801),(1252,1040428282691272873),(1253,133605831155925),(1254,33551270572527260010799121),(1255,113813011087535),(1256,1058449279075868826),(1257,1090000317876617386),(1258,1094503917571219669),(1259,436884901942657053),(1260,3357586662186302021646),(1261,8523422699330979070151),(1262,69823878784447326914666650),(1263,1040450275608436886),(1264,8412701704141745504456),(1265,3468280645673778593809),(1266,4169459592354651783182),(1267,120410080518298),(1268,129208119345182),(1269,8929210537655118815386),(1270,133055739773139),(1271,1035927976296177703),(1272,126458401571015),(1273,129207784546474),(1274,129200737411102),(1275,4058576456583313965070),(1276,65889777875697522023071775),(1277,396364601467789343),(1278,1179681),(1279,102265051283483),(1280,113253993013263),(1281,1089970077414260850),(1282,8929061900173704495227),(1283,96768768688283),(1284,846779546095444138),(1285,1035945567341568064),(1286,6899915550115629490349),(1287,133055739748507),(1288,69823878640316744065187990),(1289,98967590600768),(1290,98967590600734),(1291,1094503917638443174),(1292,102816753819818),(1293,101716571013289),(1294,8929066404873380405418),(1295,121510666354899),(1296,532543),(1297,129207784300717),(1298,842269349196808334),(1299,833262149740863630),(1300,4464575989929940025369),(1301,702645111263797276),(1302,981868288160776281),(1303,644062579161038879),(1304,1094500066327453871),(1305,103366643630223),(1306,7600878270131204579382),(1307,1094495120403939471),(1308,102816485359786),(1309,13825335403),(1310,100066027626524),(1311,1058470170803527855),(1312,7785075489943124000794),(1313,102816149790865),(1314,126456051982423),(1315,508963937866612783),(1316,842269349196734606),(1317,133055537700894),(1318,436899747295928345),(1319,1094503917571219657),(1320,129207784562858),(1321,4746593934770265498480691198484502),(1322,6715051740377945391136),(1323,7600567518458448183328),(1324,355810211233259542),(1325,517963990832963606),(1326,508942495779250208),(1327,436899747497443360),(1328,11812593819),(1329,515045623493308057539496787994),(1330,127008760987814),(1331,12550791325),(1332,1035941169831927838),(1333,927820695659610193),(1334,98967590600824),(1335,1058472370632253582),(1336,8634098664021563957402),(1337,8486448143087906242624),(1338,968375087236792473),(1339,124806650757288),(1340,8412557571359201657000),(1341,111613048217770),(1342,1058449279075877039),(1343,1099011914909573335),(1344,16617053857906804222867422093523476498),(1345,990912328102273181),(1346,3579091739247529959453),(1347,129207314825403),(1348,8929246549407895470222),(1349,1094478076094898346),(1350,103366643761295),(1351,968374535332282392),(1352,127001244287006),(1353,102816283967631),(1354,127008761110703),(1355,1058470169796796582),(1356,1040432130981970075),(1357,8375664084311025746090),(1358,102816485359770),(1359,133605361377451),(1360,120410617364623),(1361,1053941280395296874),(1362,927840490828922958),(1363,8486430115490425069607),(1364,128658296397871),(1365,981870484633411611),(1366,4058499894839288782865),(1367,981897975645864011),(1368,3948017612972643278879),(1369,128655343706227),(1370,118761685925911),(1371,85768014356507),(1372,6862891406993494630427),(1373,4058549434985549742094),(1374,963869287847886937),(1375,1035926881885814886),(1376,3947868970543292342289),(1377,1035927977906790439),(1378,67078129041470),(1379,8966144560948835467414),(1380,1094495120404390089),(1381,516143),(1382,4501275802401721540637),(1383,34155954712645875041427470),(1384,1099011913835569335),(1385,4464580493531110973495),(1386,4464648029931456340016),(1387,644064778452729887),(1388,133056611442779),(1389,129207784661162),(1390,1089999766509543502),(1391,6715119293819445829646),(1392,7600495459215142551582),(1393,7600707130047299518496),(1394,8043275871476043612208),(1396,133605830910135),(1397,1053962173397557326),(1398,103366643810479),(1399,127005875372207),(1400,6863017558368784269427),(1401,8633607704034765561918),(1402,13825335343),(1403,819734301381173264),(1404,129758144454826),(1405,128658229387379),(1406,8633607701285181046814),(1407,47151464560656416111845390),(1408,2398355983549021290525),(1409,819690870336127006),(1411,806211407535628314),(1412,62679277158430),(1413,3357573159633824243729),(1416,133056612221051),(1417,103366643785882),(1418,73148055830932002139979838),(1421,133605897912431),(1422,6863008500583537827867),(1423,584374197137547170308611612812),(1424,66498779112442267255906444),(1425,65288783485260751829147798),(1426,36223856486804006272795089095499178006),(1427,35968457975834282608156703),(1428,133054732361806),(1429,1094492919233421465),(1430,62264107338591097627869215),(1431,56826413405859704702500895),(1432,7674566196924947480712),(1433,4501501002727008223287),(1434,69517736178391197170778174),(1435,4464575972337149952047),(1436,133056611442718),(1437,73148646144761158475431998),(1438,3579078211952684802062),(1439,128657491189872),(1440,851283145185796126),(1441,927841584031473721),(1442,103915124400186),(1443,292766964349526048),(1444,15436013598),(1445,7600761173241754034209),(1446,2914864813214439653390),(1447,1010189298781447905144931418178),(1448,62871558931740610635374734),(1449,126455515504777),(1450,851283145991192640),(1451,6715164342464264273982),(1452,702614872478982175),(1453,102262836715584),(1454,1026919682966642856),(1455,126456051982451),(1456,8633913994994351669371),(1457,133056611958907),(1458,8486321996116167213118),(1459,1053955574985613390),(1460,119858982215770),(1461,128655343706232),(1462,128655343706142),(1463,927843781712404495),(1464,128657491189880),(1465,1053944579600900150),(1466,1053944574902657067),(1467,133053390217246),(1468,963869287847886967),(1469,119859250683934),(1470,510092655664896689697568440460),(1471,62266394874495866761756734),(1472,102266796171322),(1473,432393396674625562),(1474,83570400698401),(1475,133055538217083),(1476,83569393541151),(1477,83569393803297),(1478,981886983549706264),(1479,12214788208),(1480,1089990966792642584),(1481,981886985562972214),(1482,98967590600816),(1483,510065149576793017750294618134),(1484,927825092632322126),(1485,981883686357368922),(1486,837753100084912186),(1487,1094503917571096749),(1488,15436046432),(1489,8043217315884794765344),(1490,7600743158844318515232),(1491,119861129699418),(1492,117658214129692),(1493,14362271856),(1494,128655343706224),(1495,4929207431702441188973479054270486),(1496,8154384211972057055372),(1497,8966158069548157657238),(1498,126456320417850),(1499,4422025850815476087144288507650070),(1500,133056342990967),(1501,16242229367),(1502,79172824096784),(1503,114363102445713),(1504,129206509420689),(1506,8928737595365431828512),(1507,7986897008),(1508,126451824091248),(1509,1040450275608486038),(1511,981897980947685454),(1512,968390482211307670),(1513,1040450275608436759),(1514,69517736178391197036298270),(1515,8043618117555973234715),(1518,65892212976519090115174422),(1519,73148055398587538497847358),(1520,1040455771018895529),(1521,810742502202245148),(1522,65289853522526062416937096),(1523,117655731068958),(1524,126459206115447),(1525,702640713217220636),(1526,56220363711274331782201376),(1527,128650847273063),(1528,837748703783444496),(1529,1089973374606598168),(1530,1053944577587634200),(1531,981886983012835344),(1532,8043618138446761287702),(1533,70729023284802011896602667),(1534,4169243410226689130510),(1535,1040455771018879144),(1536,4464630033127280664598),(1537,126457662529632),(1538,1035907085977919535),(1539,69517736178392846438219838),(1540,1035947773545898086),(1541,569518308882370977179485323323),(1542,126456320352314),(1543,15435948128),(1544,133053390217312),(1545,102262836715632),(1546,133053390217328),(1547,14362214489),(1548,102262836756595),(1549,133053390217336),(1550,2914851293618390646801),(1551,128651115626555),(1552,128655343706208),(1553,569514681920408661009067868192),(1554,15436013664),(1555,100617126535337),(1556,1058472370631721071),(1557,15436021871),(1558,1094503916765896858),(1559,1094495120404119727),(1560,4464621008332886638617),(1561,10201341985),(1562,56523849801464235421990944),(1563,61579161247777),(1565,1058472370632253585),(1566,69517736178391197036314686),(1567,62263849111214907663581216),(1568,8966153565397432328346),(1571,66194998103981831219773472),(1572,68916852360325877415993489),(1573,119855022694464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561523,get4 s2561523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c28289a115b9 0x1d8444ac9eb05b6 0x1d2446b86f110fe 0x1d8625180871882) (w 0x210c11b816b1675 0x34378819f12b3 0xb4438949a59776 0xed419683b11302)) (q (w 0x271406083eb0eb2 0x2d4c08a8603046e 0x22540fe811f0262 0x67c3788a5d0402) (w 0x1c3c4d28bbb001a 0x235c04184a30ec2 0x110c45287748263 0x1162221c19f00e2))) (q (q (w 0x1bc42828b110ede 0x2eec01480b7001a 0x110c38783d3004e 0x3437880b7004e) (w 0x4c4051808311ae 0x21c6208b148263 0x134c33a44438de2 0x2eec4ac46038d06)) (q (w 0x67c37884430e1e 0x128c46b800d0106 0x19ca221c13106fa 0x17344f587b905ae) (w 0x19ce03880871882 0x26023b0cafb0d79 0x194c3c68215002a 0xcb41e585050ec2)))) (q (q (q (w 0x5ac4f588a10762 0xb6c34840158056 0x179c082469193d6 0x1d822f3c2151646) (w 0x179c329840f15f2 0x1a441ba832d0fc6 0x5411d89c50a0a 0x110c339870f1776)) (q (w 0x128c46b800d0de2 0x56098837d06f6 0x13ba221c0870011 0x8b450784030ede) (w 0xf4c58a886d06ea 0x3405b84430e1e 0x4c41bd837d002a 0x128c04188d70de2))) (q (q (w 0x1ba41eb85ca802b 0x3242ee895b09a2 0x7401181bf0bb2 0x8dc11a802b02d6) (w 0x167c5a485d504a2 0x3c407c80dd11ae 0x167a098c083002a 0x3e407881310162)) (q (w 0x1b2a00ac083002a 0x1a8c4f582db122a 0x1a4c62086d10702 0x2cfc2824083801a) (w 0x23342dc8251086e 0x31245cb41318d46 0x176c4f185790262 0x3437880710106))))) (q (q (q (q (w 0x20e35d86c50962 0x23da098c4b1125d 0x8b601583b1076a 0x4c4116880f046d) (w 0x20c38786d10bb6 0x235c38085990422 0x54362865b0de2 0x27ac16b8b968107)) (q (w 0x305c62085db164a 0x343788071010e 0x23cc36541318cb6 0x8b636889eb05b6) (w 0x22141c0c4d10d95 0xcb44c087130a0a 0x8dc4e280c10eb2 0x1b4425886f1188e))) (q (q (w 0x1c3c11681fd16a6 0x194c10a800d0d8a 0x10dc36540c18d76 0xcb43f1893504a2) (w 0x21b41bd8375013a 0x8b40fe8b530182 0x4c438786d117be 0x1bc43298083042a)) (q (w 0x12c435d88d7001a 0x2332041c0150d8a 0x1a8c5ef870f00e2 0x2c405b85db0b72) (w 0x12c446b80830de2 0x196c61b80150d8a 0x136c45e4015802a 0x27637886570107)))) (q (q (q (w 0xfac32583b50f49 0x2e3445e40c1930e 0x30fa098ca5d0422 0x15ac390864f1892) (w 0x1624258838910fe 0x8b632a86570c5e 0x4c41e9cc0b0c7d 0x2d241fb869e8887)) (q (w 0x110e2218bb50962 0x160462487b90b15 0x111c52e82110b26 0x31245cc444780e2) (w 0x164c2c089310f72 0x110c22380710712 0x34378808b045a 0x8b6038801511ae))) (q (q (w 0x19d2221cb7b1179 0xd5a223c6330e42 0x111c2828bf71876 0xf4c43f84430f72) (w 0x30ec5b643d386fa 0x1412221c83115c2 0xb5c611837d14a6 0xdf41e9860905b6)) (q (w 0x8b404387490012 0x235c00686f100e2 0xc5c5a7422d802a 0x1cc1f783eb0a22) (w 0x20c32743d38712 0x20e37886570c5e 0x342af81310019 0xc3c4db8bce8263)))))) (q (q (q (q (q (w 0x2fdc1ab8a47061a 0x12c40cf887f0a0a 0x26dc5fb4447885e 0x128e1ab830d0632) (w 0xfc4229840f1215 0xa3c16c829711c2 0xe7c5e7455f86ae 0x2e1c5bd832f0abe)) (q (w 0xdd41bb828f117a 0x111c1bd837d0012 0x4c4ad8034873f 0xbc2afc059035a) (w 0xc3439280490202 0xfbc187867d0d6e 0xe822c9c74b0b6a 0xe8631f84db07ce))) (q (q (w 0x67c28284c3148d 0xdd419383a107cf 0x164c1bd837d0012 0x175c34f84db015e) (w 0x20c098839f0c7e 0x8b446b800d0de2 0x24fc32e43a1802a 0x3041be8009158e)) (q (w 0x195432b862f0962 0x164e16b86088183 0xed41e588fb0b55 0x136433f82db0762) (w 0x291c18785930c66 0x10bc258819f0a0a 0xdd419988608b27 0xdec1be80090bcf)))) (q (q (q (w 0x19f22c9c00d0b26 0x23741d882d71342 0x135418783e68ce7 0xccc3be86c70cfa) (w 0x241ba8377065a 0x18fc339837b06fa 0xe8406085930d6e 0x235c00686f1045a)) (q (w 0x2c8414640c1802a 0x157c18e831b12b6 0x175a116c02f0092 0x8b42e5830f0f0e) (w 0x30cc4fe859f0baa 0xe860cf80f901e2 0x20e06e800d0106 0x2df418781990f0d))) (q (q (w 0x8b41d8864b004a 0x3942d383cb005e 0x195c61989fd0b8e 0x20c06e800d0caa) (w 0x3406080dd0742 0x192a041c01511ae 0xfbc186830f136e 0x1622060c87f0ad6)) (q (w 0xdf41c4800912f2 0x196432e80c106f6 0x136c26c84d50c9e 0x22060c62f187a) (w 0xe861bd837d06ea 0x169c059809d0c9d 0x30431785c701ca 0x2d642e3409d8de2))))) (q (q (q (q (w 0xa340bf804e8183 0x17402c81ad12b6 0x19f40808305052e 0x2464186830f0e4a) (w 0x141439d8bb907de 0x1a7c3a585b50262 0x1adc010801b0052 0x1bc4041809d117a)) (q (w 0x2ee2027c01511ae 0xeac282873b0666 0x20c014804f11ba 0x8a2027c8d70de2) (w 0x1b0c43681550362 0xc3c392867d136e 0xf9c0048087061a 0x18fc027837d0dee))) (q (q (w 0x28c00686f1117a 0x235c00a8083013a 0x2e34043839e809f 0x111c1be83890012) (w 0x3542c040e59812 0x110a098ca5d0422 0x1c409880871126 0x13640b185768263)) (q (w 0x16a0d6cbed0ada 0x7ea02dc8df16a6 0xed422d83ab092e 0x135447d867f0d06) (w 0xc1c31985ab09b2 0xc3c09881ad00b6 0x21fc5238201061a 0x67c051842f14ba)))) (q (q (q (w 0x2cc013801b0052 0x274010804f01ca 0x235c378800d002a 0x1f543bb405b8106) (w 0x2cc0cf805b0c7e 0x5404e804f01ca 0x20c46b86f1001a 0x2fcc5d78bf480b7)) (q (w 0x179c03880870b02 0xdec1be83890012 0x1bc402780e500b6 0x54041809d001a) (w 0x1bc45ea404f91ae 0x5404e804f01e2 0x167a02dc08311ae 0x16c072cb7b0166))) (q (q (w 0x27402780f901e2 0x13e00a88d70106 0x237202dc1010459 0xb6c42683b1182e) (w 0x135435186cb0da2 0x1bc445e84db09b2 0x1b1400a864311ae 0x240c3624083809e)) (q (w 0x2b24448882e813b 0x1a8c35d816314de 0x1b4426c86cb09b6 0x1a02098c64309aa) (w 0x2742ed813112be 0x20c05180290042 0x5402788d7001a 0x56027865b186e))))))) (q (q (q (q (q (q (w 0x1962027cc291191 0x11b40938a971272 0xffc32b8a130cba 0x20e0b2823b037e) (w 0x2764648a510dbd 0x1154093840f0ca5 0x23d2098c165152e 0x8dc11e826f0332)) (q (w 0x1d84329812702ca 0x20c04e85050262 0x93c0df83ff1776 0x59411b823b0496) (w 0x35403a83d28107 0x4408e4075815e 0x2afc080803482c7 0x7f443f81270aea))) (q (q (w 0x2cac25882710402 0x15a0d6c73b1772 0xbc080803502c6 0x1adc0cc81a70aea) (w 0x12c401c81ad02c7 0x98c39d8bb91656 0xeec2da80750b2a 0x253c1f583b50772)) (q (w 0x19a42f7869f015e 0x22ea03ac4b10d6a 0x21c1e585950faa 0x1adc1998ac7075e) (w 0x58c0238574835b 0xeec2da8271034e 0xe84193890d076a 0x131437b80871656)))) (q (q (q (w 0x2d240d6869f00ea 0x1cec5dc8bb50962 0x1d60418c3d0a0a 0xb423280510649) (w 0x1340c983070dd2 0x1b7c0b482d908b2 0x5a44b640519192 0x19640b1c2db0762)) (q (w 0x18bc26d84d90c9e 0xc3c2518bce835b 0x120c0cc810c83f7 0x7ec1f7410d8912) (w 0xe7e0b18b6c845b 0xec416d82d716cd 0xfbc1f5830f076a 0x2fcc3bf8bf487a7))) (q (q (w 0x8b61e9822c8887 0x30240fd842f0219 0x5a456d410d86ae 0xccc1ff8b6303f7) (w 0x43422180870742 0x8b41be83890012 0x235c041805100ea 0x214433e4075802a)) (q (w 0x281a041c30d061e 0x141426282710332 0x30f445e808307de 0x1d4013801511ae) (w 0x8b6197849c8107 0x29dc14684ab0376 0x24ac35b846507fe 0x1ba422c845b0a2e))))) (q (q (q (q (w 0x1b7c236804f140e 0x9c01080291192 0x28c44e98b1087a7 0x110e0138029016e) (w 0x1a7422d88c515b1 0x2dc221840b0822 0x2b8a221c0270052 0x2d8c4b58b610352)) (q (w 0x1e7c22c444787fa 0x1cdc0cc8127088e 0x111e2178a07032e 0xa4185828f0839) (w 0x7d43ac441d8042 0xff45b183330ebe 0x116c3bf83fe8907 0x47c20e84830947))) (q (q (w 0x9c0108029032e 0x20c221810d09e2 0x43603a801507a6 0x434004837d088d) (w 0x110c01380210052 0x5403a83d30106 0x281c3ea8966821b 0x18fc32b8c090166)) (q (w 0xf4c0418443021a 0x1d600a8075004e 0x20e1f7848104e1 0x43632c84d10cb9) (w 0x107631784db0c9d 0x1412223c4d50c65 0x3c42cf40838106 0x299c060c0c101f2)))) (q (q (q (w 0x192c07885ca8903 0x157e1e583ae8907 0x175a028c0511179 0x1442c9c65701e2) (w 0x165603a801511ae 0x192a2f3c0b10181 0x17be32c864f1146 0xf4e1e988bd0b25)) (q (w 0x25e04d82bd012d 0x5403a83d30b29 0xe7c5bd42bd91ae 0x6b624081ad01e2) (w 0x3941cfc0f10839 0x6b405d85e70166 0x5403a82bd0182 0x14602886c481cb))) (q (q (w 0x6b632184db0d45 0x14215ec01300b1 0x146072801511ae 0xffc36881310701) (w 0x4c60b2823b037e 0x136435181630d95 0x144098864309b6 0x22da028c0e5002a)) (q (w 0xa3408e81bb065e 0x1ba4232846707fe 0x13c22c845b1256 0x141446487450dbe) (w 0x235c0148021004e 0x1b1425886bb002a 0x2542027c05101ca 0x2cc50385b90332)))))) (q (q (q (q (q (w 0x190c26d86a3004e 0x235c028804f0886 0x30dc072865b002a 0x1b9a00ac0e50cb6) (w 0x6fc61a404f84b6 0x96c364804f1776 0x1463698611033e 0x197c369804f0c21)) (q (w 0x18440cf89d6809f 0x10f418240e58c8e 0xed44ad8297063a 0xbc02d806d0196) (w 0x2b0455d857d0072 0x1b3c409895312d6 0x1b2423686c107fa 0x197c3698611033e))) (q (q (w 0x16e3238bbb0e92 0x254a036cb0b0af9 0x256c14684ef08a2 0x124381802d0dd2) (w 0xb641ce806d005e 0x2eec360805b0876 0x1d2407285bd0bbe 0x184432f8647009e)) (q (w 0x1a1442186d30d92 0x67c12d85df1072 0x14435386110c8e 0x16e00a86d30cbe) (w 0x204c2ef80451699 0x213416b82db0d0a 0x13c3a48bbb00b6 0x18440cf825b0d92)))) (q (q (q (w 0x5432f80510da6 0x197c12e85de809f 0x1b4c364846d0a0a 0x21dc5dd4051802a) (w 0x13c0b2805100b7 0x1b600a87ab00a3 0x62072c8870c8d 0x745368b2b0206)) (q (w 0x64c2be812702b6 0x3940cc81a711ea 0x253200cc65f0b7a 0x95c1f5837b12ea) (w 0x1a9c32385df015e 0xa5c1668866803b 0x3961848307136a 0x474093832303f9))) (q (q (w 0x56c0b483fd12d6 0xbfc1468033005a 0x1dac1ba8377065e 0x1bfa098c04d01ca) (w 0xfbc1bd813100e2 0x134072830d0cbe 0x1b4c02680190d82 0x2eec3a48051009e)) (q (w 0xe2a00cc01500da 0x14cc29f851100e6 0xddc15082a50502 0x1bfc13180710086) (w 0x19c42f983ef06f6 0x1b2425e865f0d7e 0xf241db83b9061e 0x1d242ef80190d0a))))) (q (q (q (q (w 0x1b4c028864700da 0x16f200cc0150d4e 0x1c445280a70796 0x641998ac7075e) (w 0x1b43a48bbb0bbe 0x14432382570d82 0x310436a4019802a 0x13e26d84d30c8e)) (q (w 0x27ac26882db0d9d 0x13c3538c410daa 0x15f4091861080a3 0x275c0cc81a7033e) (w 0xb6c1d883cb0b7a 0x1a9c028864716d6 0x54369865f009e 0x236c36a404f8032))) (q (q (w 0x2dc426d84d30c8e 0x68c36740518d4e 0xb5c42686d509a2 0xccc26886d480db) (w 0x1e244a183af0d9e 0x1b6028806d0d0a 0x1b45b58c2d1835 0x1b4c00c804f00a2)) (q (w 0x257444c4019802a 0x1462738458809f 0x2eec545804f07fa 0x1a9c12e83bb0a0a) (w 0x2c405b85df0b7a 0x1b4c364846d0cbe 0x9c01480a3002a 0x95c088404f8032)))) (q (q (q (w 0x1b4c00e806d8c8e 0x1c8200ec015009e 0x95c364846d1776 0x1a9c369804f0c8e) (w 0x6c439a40e5802a 0x184437f807110da 0x1a9c36785df0c8e 0x44600a865f009e)) (q (w 0xdec038893d0dc1 0x95427783ef0dfe 0x29b40cc8495061a 0x197c495819310a2) (w 0x191c12b80270042 0x1c452083748263 0xc3c1f786ff06f6 0x4c434286a70586))) (q (q (w 0xff4367896b0222 0x197c027806d0146 0xeec2de83b50da6 0x1a9c00e80e50032) (w 0xdec55a4111802a 0xa341f7832f0dfe 0x21443748465061a 0x8401486c108b2)) (q (w 0x191c5968131804e 0x2a020b1c5df0d4e 0x16741f7838700e6 0x1a1437f8b2b061e) (w 0x145c093813114ee 0x184422d8193032e 0x177c072811102c6 0x1a9c00e83b70772)))))))) (q (q (q (q (q (q (q (w 0xa435f86710be6 0x13c03680270042 0x54369865f0032 0x2eec583875e803b) (w 0x1b2423683fd082e 0x191c2de82430da6 0x7405984a30cbe 0xa4013804f00da)) (q (w 0x6405180150da6 0x9c0288232803b 0x1b540df8b710052 0x6400e86a709a6) (w 0x13e00c80b7002a 0x201a036c04507c1 0x184422d819707e2 0x1a14187829100da))) (q (q (w 0x1b24236869714de 0x214c0388bae80db 0xccc41783ab0506 0x8401385df00da) (w 0x1a9c36986c10052 0x191c5b58c1b09b6 0x7427b84f1009e 0x177a00cc0150032)) (q (w 0x197c00c801d81e2 0x11cc32c4015802a 0x2bc4a640198cae 0x1b6080809a809f) (w 0x1b0a039ca0b0c95 0x1cda04dc6c709a2 0x2dea072c0290042 0x3c432a4111873e)))) (q (q (q (w 0x84437a41318baa 0x9760b2823a82c7 0x27aa116c4a90459 0x5544fb42a5816e) (w 0xb4405b83b085ff 0xe0616b87fe863b 0x12121c3c425134d 0x1a2449d438b833e)) (q (w 0xf4e16b82a4873f 0x18ca03dc07b07e9 0x2cdc36243f59286 0x9c2212c60d0c52) (w 0x20f436b443d920e 0x12060b289968887 0x1caa242c6bb0519 0x103c229449585b6))) (q (q (w 0x76403744a38816 0x249a037c099013e 0x82c30a41d98602 0x28ec23786ca8417) (w 0x14fe0aa8b4c8a67 0x15822cac30117b9 0x172a2f3c0ed01c6 0x2432306c5cf15fa)) (q (w 0x2d2430646118602 0x1a14258867c8ce7 0x163c5168a4c8d23 0xc045ab458f8c9e) (w 0x1b86599861e8d6b 0x1ab455785430ba1 0x164407385d08def 0x120c33b40e781f6))))) (q (q (q (q (w 0x1ab4078865881f7 0x173c078864e8907 0x1c8624185d88e03 0x1c962e780e30b5d) (w 0x169c2c480df0b8d 0x1d2e074857e81bf 0x1dbe18084090a09 0xf223bac30107d5)) (q (w 0x11d432c477f81e2 0x1c0434c47878c96 0x1eae18084168f3f 0x2b123dccab10d59) (w 0x1f9c37947ff897e 0x197c25886568de7 0x28ec299867e900f 0x203e308860c8a67))) (q (q (w 0x20c636284bf0c51 0xfb2421c4bf0acd 0x38c3a548538602 0x1ee63dc85d08e97) (w 0x162a433c4b10d89 0x1762449c64b11ee 0xc3c35147f58fea 0xd5c20b48958cea)) (q (w 0x22de18088a38436 0x233633a83f70b95 0x15b2361cbef0d85 0x235e32585cb01da) (w 0xc0410d88390e11 0x1efc07c840891bb 0x103447248f38f82 0x16c247bc40b022a)))) (q (q (q (w 0x1a3c3e043dd87ba 0x1f02347cb8f0812 0x13a481cb8f0792 0x22ec3c0858b010e) (w 0x16ac2e58243082e 0x95c33b864b0d0a 0xc045d2404f8602 0x105c043894c882f)) (q (w 0xd5c34787b90602 0x14cc45b8ab70436 0x16c407185d0882f 0x13a060c0c10ca2) (w 0x14cc10d8357082e 0x2e8c34c404f8182 0xed4060804f0cea 0x2d2455886c2809f))) (q (q (w 0xdd4043871c882f 0x95c407468f864e 0x228a361c21b06ae 0x256a3dcc3010a66) (w 0x203e33d88cd17a6 0x184618086110fe9 0xd5c3798327101e 0xed41e783cd0436)) (q (w 0x1fd420b86908feb 0x184220bc3b50f72 0xf3c1da86f3064e 0x1a3c61943cd879a) (w 0x184610d86f70d86 0x2d2440380f11849 0x3ec1e683fd0c22 0x86c1ab83b5082e)))))) (q (q (q (q (q (w 0x1c041e4404f809e 0x13c33a86990d46 0x262c3f0404f876a 0x35618080d4879b) (w 0x22e220bc8670da5 0xc0428f461189ca 0x18446018b348a3f 0xc04359804f04ae)) (q (w 0x254c1e8468f89b6 0xbbe45c83fb05de 0x1a621c1c2430705 0xa0c3b3468f8d1e) (w 0x1b0e18080148507 0x2b1426d8ba3179d 0x184436f86c30eaa 0x13c10d8257076a))) (q (q (w 0xc3c2ed46f38d1e 0x2fa436046f78b96 0x1ee61e486d28ecf 0x1fd6180892d0b61) (w 0x1b7c26d86c316c9 0x13c12b868f0c22 0x1bcc34787010602 0xf761ee8676809f)) (q (w 0xfaa308cb4b0c95 0x95c474468f8182 0x162a379c6ad0cee 0x1ae2407c64b149a) (w 0x163a433c67b11d2 0x163e34e86990e26 0xf761da83dd0d59 0xf5c32d80f90b71)))) (q (q (q (w 0x184618083eb0c22 0xf7239ec73d0cb5 0x13c1bd83b50d1e 0x232c11343dd8602) (w 0x2ac12183270e16 0x16c435787f50d56 0x2ae26d86b30ca2 0x89e20b89130d21)) (q (w 0xf7417780ab0c22 0xdec12b83b509b6 0x16ba055c301009e 0x2ac327869911f6) (w 0xc04027837b076a 0x174407488388157 0x12c435587cf0e12 0x19dc10d86f30f82))) (q (q (w 0xf7618086b30b22 0xabc1ee8a4f180d 0x1abc4ad87130576 0x95c35486b30ca2) (w 0x136c05583cf009e 0xf5c44943dd8602 0xfac3898611970a 0x1a3e180837b10ce)) (q (w 0xc043c08913171d 0xc043e780148d23 0xed45c583ea802b 0x280429c46f38602) (w 0x1bcc32c865b0586 0x1a4440780150e12 0xed41c882bb055e 0xc041a7837b0436))))) (q (q (q (q (w 0x1d9c1b58386802b 0x54389840b0fce 0x13c12b83b50d1e 0xf7426d80ab079e) (w 0xdec30883ea802b 0xf5c35d42bb8602 0xaee15d87130cf6 0xed41c88a4f044d)) (q (w 0x89e180834f06f6 0x1c4c20788b90ecd 0xf7400a82bb044e 0x13c12b83b509b6) (w 0xf3c2c780ab079e 0x5602783b50156 0x1d2c2c080f30b3d 0x96c4b8404f81be))) (q (q (w 0x37e18088ce8157 0x35a079c3010dc1 0x3c42e240d78602 0x2d32113c62f0c72) (w 0x28c06b42bb82a2 0x66411e8a0886d7 0xd3c480439184da 0xb9c48b434f8692)) (q (w 0x187c3bf85c285cf 0x18a21e7c6190c52 0x190a1ebc6c50242 0x23f21eec2270792) (w 0xed41ee43eb8602 0x5600a86390c66 0xf7632788e90cb1 0x2dfa2c7c30111a5)))) (q (q (q (w 0x1846180853315d6 0x23a436583c90d59 0x3e4356468f876a 0x1a3c47485b70d23) (w 0xc045b885048d1f 0x1a641878a848a0b 0xed434785af0d46 0x240a1eec3dd0602)) (q (w 0xed430883dd11e6 0x184618087b287bb 0x1a3e30e88e90c4d 0x158a1eec6eb07b9) (w 0x1a0207ac59f01ea 0x1bce5a186e194ba 0x9c2384c3c90d65 0xb9c1e843918722))) (q (q (w 0x13941778283069e 0x1aba141c01507ba 0x1b2a173c6b3041a 0xf24177c6a311d2) (w 0x2bcc34c434f896a 0x1bcc16985fc87bb 0xbbe10682ee8bfb 0x1832384c7090da5)) (q (w 0x3ec25a83dd01e2 0x7600e86b28c1b 0x1c2e30f80f10b85 0xd3e1a7820d0d01) (w 0xb9c1a787b90d09 0x9441da82d3001a 0xf3c18084e51172 0xb9e1418015076a))))))) (q (q (q (q (q (q (w 0xb4c00682ef0e11 0x94417387550bfa 0xc041da80150506 0x5412885fd0d1e) (w 0x10dc17387550506 0xb9e141801504a2 0x7427288b90c19 0x19ca177c2e70e16)) (q (w 0x12d407d83dd01e2 0x1c2c1778437003a 0xa0c00a825105ce 0x184421b865885cf) (w 0x193c3df82d30fb2 0xa0c00a825105ce 0xb9c169871485cf 0xa0e00a828304a2))) (q (q (w 0x172a173c6070c39 0xbbe180864b0e46 0x540df84e90f61 0x179c07a40158506) (w 0x12d425d86d481eb 0x18ac257862c8507 0x11d4367434f8506 0xbd41f643cf8d0a)) (q (w 0xbd618083a30602 0xd8206cc30101b1 0xc041f743618602 0x36e18080da8747) (w 0xda21b3c30106cd 0xc041b243698602 0xe9618083a486cb 0xbe21b1c30106c5)))) (q (q (q (w 0xc0417d42f98602 0xbde18082f685f7 0x1c8a17ec30105f9 0xc0443f43dd8602) (w 0xfbe18088b087db 0x22722f3c30112dd 0xc042f545fd8602 0x36180800c8bd7)) (q (w 0x267a303c3011269 0xc042a3460d8602 0x6de18081b68a8f 0x278a308c3011359) (w 0xc0446846738602 0xdfe180837e8d1f 0x1b9a384c3011179 0xc0406946e78602))) (q (q (w 0x1c8e1808bb681a7 0x1d22f7c3010bdd 0xc0404140758602 0xf9e18083e68107) (w 0x271a304c3010c11 0x64c00643018602 0x1ece05380d68e97 0x1ee2c6807b0b85)) (q (w 0xda23dcc32706c9 0x1c406c47d98522 0x1fd616082f88fcf 0x2ae2407c2c30c4d) (w 0x362433c0d507ee 0x1dc1ee487f8076 0x227614782fa9127 0x228e0cf8b2714b9))))) (q (q (q (q (w 0x312458c93705f5 0x6ac08e48b7805e 0x69c3b948b98352 0x232e02283dc917b) (w 0x1ac2466c4fd04e1 0x28c06a48cf8792 0x664577800c91a3 0x23a601c80d891a7)) (q (w 0x234e13780ab11a5 0x1f44479c03907b9 0x1a243db840091f7 0x7fc42d8a79028a) (w 0x36242dc12d0fc2 0x22c627c84fd1162 0xe402287c70d05 0x23f60cf865c8f8f))) (q (q (w 0xc3c2cd89bd0d05 0x2eec36a83e70712 0xdec27884f909fa 0x18ac32e88f90d2a) (w 0xbea480c6b10506 0x24043684903808a 0x242e03883dc9203 0xf72486c14510b9)) (q (w 0x1c404385dd1866 0x197435887e11227 0x2eec3e880390bfe 0x18aa48ac2830c56) (w 0x197435882831226 0x15ec07f82709227 0x5140e78a030352 0x2454100891303fe)))) (q (q (q (w 0x1f440c880390332 0x17fc32e86b109fa 0xa0c3158bbb025a 0x24342008bfe9227) (w 0x244c0b2816911ea 0xa0c3158bbb025a 0x240648083a28507 0x1772489c30d0745)) (q (w 0x1974358891581e2 0x249e47c8694922f 0x245c358830d1201 0x2eea480c2830c1e) (w 0xa0c30789010f8e 0x13f406c89270bba 0x1f1e2ee891700e2 0x23e434a837b1161))) (q (q (w 0x1774141860f008a 0x13f41f383a29163 0x23321f3c4f109f2 0x494389859b0422) (w 0x50c14e8bcb0802 0x17fc186830f0d06 0x1ac435e86d50746 0x1b4447e87c70cba)) (q (w 0x22c2141c2830c1e 0xa0c36886b1061e 0x1a0c5e589269163 0x1f1c141837b1162) (w 0x1ac432e89151776 0x1f1e2388ac48507 0x2b12458c2831589 0x1b9405048fd88fa)))))) (q (q (q (q (q (w 0x11bc5624901818a 0x249e0248b30922b 0x24b6006819914c1 0x2b12465c0851195) (w 0x1141aa492f84b6 0x10fc47f86cc86ab 0x2b1422e82690582 0xbe424382690506)) (q (w 0x67c368443f88de 0x24c6238892e91ff 0x24d615a82af1115 0x24de2388acb06fd) (w 0x97a49cc37b0ee9 0x28e212fcacb08e2 0x24ee35e8a0314f2 0xbcc27b80d10bdd))) (q (q (w 0xe4c2e384fd06d2 0x2922068c2910876 0xca41b445ef808e 0x24fe18982fa927b) (w 0x1eec2b5845d10f1 0x1edc01280470332 0x192c09385010aa2 0x18bc0b2865b1256)) (q (w 0x21e637587db04ae 0x193c1d884e911cd 0x15ac18982f90586 0x6ac01c8021004a) (w 0x49c2808191032e 0x59432d892b0c96 0x1bac3ed82570c5e 0x194a43cc8790cb2)))) (q (q (q (w 0x95c31786eb0caa 0x253e1258b54929b 0x34a4a8c2570c5e 0x63c0d4856b007a) (w 0x254411981f514f2 0x8405885a7009e 0x1bac2e38655129a 0x1f6c12b862f02ca)) (q (w 0x2dc32940d380e2 0x21c069864f031f 0x18bc43c86eb0caa 0x1f4432b40d384ae) (w 0xca44a680d10042 0x34c326818f0c9e 0x59443c86eb0caa 0x19743ed82570c5e))) (q (q (w 0x18bc4a7823281a3 0x22b40cb40d384ae 0x5940fa8a790322 0x845448816831f) (w 0x34432c818f0476 0x59443c86eb0caa 0x3463ed82570c5e 0x123c193832914e5)) (q (w 0x193c22d865907e6 0x13f427b80b70052 0x1f841ff865705e6 0x197406881f90362) (w 0x1f6c12b862f02ca 0x195437586530dd6 0x34612b862f10f2 0x59406881bf01a5))))) (q (q (q (q (w 0x1bac3ed82570c5e 0x7d406940d190f2 0x18bc0b2804d032e 0x21e437587db04ae) (w 0x1942068c0d10c96 0x3443f0818f8d86 0x63a068c6eb0fb6 0x95c317865510b6)) (q (w 0x3443d187db0dd6 0x1bac3ed816510ee 0xfce12b862f0042 0x1bac0cb81ef01a5) (w 0x59406883f3144e 0x34e3ed82570c5e 0x7c412b8a930c5d 0x65c06886eb01a6))) (q (q (w 0x1bac06981f30fb6 0x95c317816501a2 0x59c4cb40d18fb6 0x7be18982f881a7) (w 0x7c632f820b0ab5 0x25021f9c2c30749 0x2b042e8455b861a 0x264a375c5730d5a)) (q (w 0x13401647a38366 0x1f6e16b88510fbe 0x15aa105c9070415 0xf417c41ef83de) (w 0x21e63b8800c90b7 0x2b12456c03b01ad 0x324a6c00d1552 0x2884068494f8e46)))) (q (q (q (w 0x1654433863692a3 0x219e23986ac8b2b 0x256612b84d51589 0x192a4aec1670721) (w 0xfec36f495f9686 0x254456249678a66 0x25b63a98ac492d7 0x23324b7c3b50ee9)) (q (w 0xc6442941e583ca 0x25c60ac8390919b 0x52401c889d0851 0x227609489c9032e) (w 0x1faa4bcc3bb10a5 0xb244ed498188e2 0xb2639983070612 0x261e06b80390aa1))) (q (q (w 0x243a4c5c4771589 0x8ec0c5818d17f6 0x3444f8b1b023e 0x248c38a841914e2) (w 0x8c0248021025e 0xc2c01c830311ee 0x1974269864e8e2b 0x264e3f086c2921f)) (q (w 0x4b44cfc6c30d5d 0x92c1278b94934b 0x7f64d281fc934f 0x15e432d80ed04e1) (w 0x65c0c880470332 0x5940fe85db0402 0x23d20fec951134a 0x11c0d749a5828a))))))))) (q (q (q (q (q (q (q (q (w 0x26ca4d6c8f5032e 0x281c0cc865b12a2 0x2c42dc85db047a 0x3b43b949b38476) (w 0x6642bc865b0bb6 0x7d40cb8191008e 0x1dce0fe823d1366 0x8dc3d0c1f50f41)) (q (w 0x5940fe87730466 0x1dce07180d483fb 0x18ba4d9c7250c9d 0x2b124dac6470412) (w 0x16f24dec9510f9a 0x2b124e3c65f01c6 0x2bc32149d38966 0x83436a49d78d46))) (q (q (w 0x19424edc62b0cba 0xad419249e39712 0x27ae25b8282864b 0x1a524fbc37d0ee9) (w 0x1f1c0064a0b8e5e 0x1c40428a0a9443 0x5a422d4a0b8d7a 0x2141b44a2785b2)) (q (w 0x28ee27981889473 0x11451d821f0eed 0x29061338502843f 0x87a415c82b08a5) (w 0xb54289421f833e 0x293612b80d68a27 0x268210fc257043d 0xf2c5414a5186fa)))) (q (q (q (w 0x10dc11b8b110056 0x1502529c0b104a2 0x2e1c5b18a738796 0x20940064a5394a6) (w 0x2a0e16a86e89503 0x280e50184d31735 0x2f121cbc39705f1 0x10fa542c60309a6)) (q (w 0x4f42a8443f808a 0x16ea549c1670326 0x13dc59e8a9794a6 0x18aa557c6b10d4a) (w 0x24ec11986d5114e 0x59c54981170496 0x2abc01c8551023e 0x2872453cb871622))) (q (q (w 0x229c08e8a231512 0x1af455780391526 0x17745c38b1102ce 0x3c44bc86a4914f) (w 0x9ba49dc6b10bba 0x8da4bcc0f109ee 0xc344bc823d10a2 0x2e1c1dd8a851276)) (q (w 0x229c00688ff0d4a 0x1ac42ee80f109ee 0x2c445c3816b152e 0x844e846a5921e) (w 0x14e416087bb09ce 0x1a643518b871622 0x229e01c86a509a6 0x229e453804d0c05))))) (q (q (q (q (w 0x2e1c125824f1405 0x18743d0899291ff 0x8cc0d887a70a52 0x154408f88ff13a2) (w 0x243c0b388a71526 0x1a9c34c8b871622 0x29723d3c6a509a6 0x27e2453c6a30f3e)) (q (w 0x8dc11e82510e4a 0x3435284d30042 0x2e1c48784f70f4e 0x2e1c588816b1496) (w 0x13dc1b586f88e4b 0x2b9237cc19f09e6 0xbe4160845908ba 0x1a942698b1109e6))) (q (q (w 0x8541098b9a91ff 0x11418788fe9277 0x292c27b87a7001a 0x1a9c10488a691ff) (w 0x243c27b87a7001a 0x229e35284d30c3a 0xc3c2b889b70c05 0x2c4438d8301061a)) (q (w 0xdf448786a31496 0x1a9426986990d4e 0x119c49d8a108603 0x2e1c0b582d908b2) (w 0x134c453869d1622 0x3402286030d4a 0x1b0c52584f70f4e 0x1a942698699114e)))) (q (q (q (w 0x1a8c0cf87169277 0x13dc3d3800d121e 0x1a9426986990e02 0x25e639780748e2f) (w 0x11741da822b09dd 0x180c48283c911fe 0x1be40dc834b12f2 0x1c5c5c880871276)) (q (w 0x67c38083010d0e 0x229c35186990d4e 0x343928a4b121e 0x1a94269869d0f4e) (w 0x2522180c4f7170e 0x14e41e480d70582 0xa6c03a44d3808a 0xf1c3c6871306ee))) (q (q (w 0x13541fa4075810e 0x13dc269868315ba 0xfd6180800900ea 0x5fc0bc8a0916c5) (w 0x47441f84ef08ce 0x264c10a82130696 0x250c5bb4213810e 0x84c00683f51672)) (q (w 0x2418084f700ea 0x134c0b3800c80eb 0x19ec2ea8455140a 0x45408c840f0ec2) (w 0xc0427b811b0816 0xd2e54a86c28427 0x100456e84d3001a 0xfd618084f7135e)))))) (q (q (q (q (q (w 0xc041fa89af1671 0x268203ac21300ea 0x3b445e421386f6 0x14e613480d887eb) (w 0x2b12301c9eb1589 0x1bc456246878602 0x174407489e28d4b 0x2b122c8cc330b22)) (q (w 0xb943b1471791f2 0x1d8e5658ac48e4b 0x1aa23d3ca590d01 0x29ac35741318262) (w 0xb6420043118622 0x1aaa453c82d109e 0x59c22a46038c06 0x23fe2578ac4917b))) (q (q (w 0x1a62482c4b10dcd 0x203c37d490f89b6 0x4fc402811c8df7 0x34216838a900b) (w 0x36e52080da8717 0x392407c1690fa1 0x214249dc0270fa2 0x47202aca6100aa)) (q (w 0xb941844949984e 0x26042e849798616 0x17124c0c6af0db2 0x22ea4c9c569155a) (w 0x214411d48bb847a 0xdf41d149e38fbe 0x19da4fcc00913d7 0x9ac4924a038d86)))) (q (q (q (w 0x1e2c006819f0402 0x192c4a881f3037e 0x2a920f9ca030d02 0x4ac492824f0496) (w 0x16ac3b985ca84d7 0x254411d80a30162 0x1dce038864b037e 0x235e06e87fd11ad)) (q (w 0x2d4c46f819f04de 0x8f43b98165001a 0x7e4325868112a2 0x1ec413581bf03e6) (w 0x2ac00641f3837e 0x5140a589a511ae 0x75c3b98177154a 0x21cc37687b1047a))) (q (q (w 0x2544340864b03e6 0xc9c1b1414b837e 0x2413084e315a2 0x1c457483fd109e) (w 0x109c15141f3924a 0x8540438a770872 0xc2c374828f03e6 0x5dc0b580230056)) (q (w 0x7ce49287fb0dda 0x9b4135c0d50b8d 0x8ec05180b10182 0x8f4376820103e6) (w 0x7ce03881bf124a 0x176c13780ab1259 0x249411e80c101aa 0x9aa151c0b10146))))) (q (q (q (q (w 0x28c05882a30182 0xdc444c426b80e2 0xa8e185873707fa 0x126c0ee84110239) (w 0xa8c095842303bb 0x5dc011802b0616 0x7cc135887711b6 0x1eb20f9c925037e)) (q (w 0x5dc402826b94ee 0x75c09f81bf10ee 0xd8e271849a8547 0x54c43544e3837e) (w 0xc2c271842314ee 0x75c15180290042 0x7cc0ff81f9027e 0x25440a581bf124a))) (q (q (w 0x7fc15189908297 0x15aa0f9c1bf03f2 0x45c50e42a390fe 0x1dce27b881c89c7) (w 0x1d23d6c0450df1 0x166c00480871796 0x13d41bd838906fa 0x79a03ac6d1122e)) (q (w 0xf4c0a1809b0d86 0x2c445b181e78802 0x1b0c187807489eb 0x13d456e86d50da2) (w 0x299404d40758d62 0x14a4089811f0242 0x26e20081b10386 0x245c368807513b5)))) (q (q (q (w 0x1b441da88ce80eb 0x940cb44f5922e 0x24ac56e84f50762 0x1f740b28653024e) (w 0x3458880b70ec2 0x1d65b184f700ea 0x1ab436188d30d95 0x16dc348823d09ee)) (q (w 0x43403a84d104a2 0xa141d644f596c6 0x824348826c875b 0x43411e84f70d9e) (w 0x189c5b182510b6e 0x13d603a84d109ea 0x29722cdc4f711a9 0x189c1048b390906))) (q (q (w 0x43427b800d0d9e 0x1a4603a84d10d96 0x19fa269c4f709a5 0x2c4424184d303ce) (w 0x134436586ad16c6 0x1a440f3cb3900ea 0x11a2348c4f7001a 0x56420184ef05d2)) (q (w 0x8dc11a83af0762 0x11a6200834a85d3 0x2c4434880b705d1 0x2552174c4f516c6) (w 0xd2c27a8b6302ca 0x1d426886ad0802 0xd2c0f3800c8697 0x83431341e789ee))))))) (q (q (q (q (q (q (w 0x3e41a5800d03ce 0x13dc17483cb0b6e 0x1b3c365810d1622 0x79e03a84d10d5a) (w 0x1ab408680f11671 0x1ec2174c07509a2 0x1b3c27a8b630136 0x26e03a84d10c4e)) (q (w 0x1344367881d0c4d 0x1d627b810d00ea 0x3403a819915d9 0x13d45b184f70136) (w 0x1ec203ac2e9021a 0x2d8c0f380750372 0x92c492807589ea 0x4361fe83628137))) (q (q (w 0x80410a89090b2d 0x4ac08641e789ee 0x2a8c2db81e70dda 0x1d412782510cb2) (w 0x1d4492823d0136 0x13dc07183e48137 0x8bc2058652821b 0x7740958075124a)) (q (w 0x5dc11786ed0256 0x52a0eec075124a 0x16bc32785cf021a 0x126c12884eb0762) (w 0xac00681dd07fa 0x135c27b822f02ca 0x7e449280710136 0x21c081410d80ea)))) (q (q (q (w 0xff42b884cb00ae 0x4f40a0812b0216 0x28c408e864f001a 0x173c34e824b049e) (w 0x1de405b80210036 0x249411e810d10ee 0x1d427b86ed03f2 0x40e04d84d70436)) (q (w 0x13dc32789b304d9 0x86c3bc80b7047a 0x135c03a8a8b10ee 0x42e08182010136) (w 0x193a086c40f02f1 0x13dc0458a9f04da 0x40c100809b09ae 0x42c03a8925047a))) (q (q (w 0x1d44928251009e 0x5e6135811c809f 0x5dc0bc8215009d 0x1d4085892503ae) (w 0x13dc2a4404f8206 0x1cfc328410b89e6 0x13c05b81f282ef 0x93c5cd41d780ea)) (q (w 0x52a0eeca8b1432 0x47c27b800d0216 0x4fc0ee81510b9e 0x1d4027810310e6) (w 0x42e0eb809b09ae 0x4b40bc83fd12d1 0x13c439813f02b2 0x774085810300ea))))) (q (q (q (q (w 0x13c439813f03ae 0x1d404d84d70206 0x18bc26c8658809f 0x40e19388708137) (w 0x241be8c1f0c69 0x4fe27883648217 0xff414d878d10c9 0x1d7c19986d70816)) (q (w 0x13c1ab807502b3 0x12741bd886e82f3 0x62c0cf8b7483af 0x63627984f7031a) (w 0x1145b382d70615 0x108c0c683570072 0x26c5b681f7023e 0xff438c800d009e))) (q (q (w 0x136431c418d89ee 0x77604d848301e2 0x79e2b484d90aed 0x2dac1bd81790215) (w 0x13c42664179809e 0x2dac0c681f78402 0x2d9a0c6c179009e 0x3421184d30eb6)) (q (w 0x77427b878b03fe 0xff45d68b6d1842 0xd920fcc04f06ae 0x5e427881f900e2) (w 0x12741998521064e 0x1d41ab818d0942 0x30840ee896f009e 0x5e60bc804f16da)))) (q (q (q (w 0x42c25081f70e85 0x5e43af8b6b0936 0x636027807506ae 0x2dac278810b06c9) (w 0x1d7c290849f064e 0x13c03a835702f2 0x7745b6404f831a 0x169426c85b682f3)) (q (w 0x304128898c831b 0x131c34c417982f2 0x1c0426b872083bb 0x5e60bc81dd03ef) (w 0xd520fcc47d1205 0x95c3d9421588fa 0x9ae237893e845f 0x1da2174c0e91125))) (q (q (w 0x3b437a425b84b6 0xd5614583ac8697 0x1c8a0c4c2690311 0x99c06a436384d2) (w 0xeb612b853e84cf 0x1e821f2c4b906cd 0x8449d44838462 0x6de12b81b68937)) (q (w 0x28ea1bfc0eb06fd 0x34430844c784ae 0x134e0688afe89a3 0x96a1e6c2570799) (w 0x3b42c7425b88e2 0x1486075893689eb 0x278a29fc0d10d69 0x312c32c45498e66)))))) (q (q (q (q (q (w 0x4fe1be813e8ad3 0x15c633584d90c61 0x30822bbc5350c59 0x2db40428327027e) (w 0x42a09fc04f16e6 0x127425084cd06b6 0x1d42788209027e 0x2dac0278b730136)) (q (w 0x93c1258a768217 0x1a142a4857c827f 0x1b0437c80450076 0x3405b825c8a93) (w 0x5e427b86d30a92 0xcc432f85df0216 0x185212ec07516e2 0x1dd4359454993f6))) (q (q (w 0x2dc40bc8865076a 0x21945b8458f86f6 0x1d412e849d09c2 0x138639f85d084bb) (w 0x9741be81791341 0x165e3c882090c52 0x196a308c25d009e 0x5e4308837d1342)) (q (w 0x184612e804f0f22 0x652348c8270b85 0x29dc09481ab11e6 0xdf427a857312e2) (w 0x34266808509ee 0x13d627884f7132a 0x5dc27a878f0999 0x1844270835b09e2)))) (q (q (q (w 0x12840bc804f09e2 0x1274255849f07fa 0x5de03a810b04ba 0x194224fc9f70c3d) (w 0x13c41b284a186fa 0x28c42244ab810a 0x5e425584f70a6a 0x5dc193825d0216)) (q (w 0x138652a861e8957 0x13c255835b0f1e 0x26842e844ab82f2 0xdf42e844f58bb6) (w 0x9740bc84ab09ea 0x13c12e85970957 0x19441be89fa89eb 0x12ac34884f50c2a))) (q (q (w 0x9740278177064e 0x18540bc893282ef 0x27dc32844ab809e 0x12ac12e8179076a) (w 0x12ac02785488957 0x1e92250c25d0942 0x5e4027878f1296 0x9741be867706b6)) (q (w 0x24cc1b244ab82ee 0x13c30c808509e2 0x13d6255817702f2 0x1d4278810313f5) (w 0x1526255825d0207 0x128438d830d0701 0x1522255c4f50956 0x187c250825d0412))))) (q (q (q (q (w 0x127a255c04f0956 0xed412e8179009e 0x824081449f8956 0x40e12e84a1093e) (w 0x28c37483a71311 0x1d41ef85350072 0x1e3424f810b02f2 0x974081837d0d52)) (q (w 0x27dc33b41038956 0x5e425583b50206 0x1292081c17704ba 0x14c41e085531602) (w 0x133417083430552 0x13dc4fb83a3099e 0x5e403a848b09e2 0x174c2e485c70726))) (q (q (w 0xdf402781030d22 0x40e08185d104ba 0x5de2ec84d70b9d 0x16dc154c251165d) (w 0xb9c08581791166 0x135c0818177009e 0x17b4580850c85c3 0x122c10d82090d36)) (q (w 0x13c43a684f700ea 0x4721a1c0850412 0x66c0068971153a 0x42c0bc84f7026e) (w 0xb9c12e85690412 0x40c170869d009e 0x13dc123826c826f 0x1dcc09b83428337)))) (q (q (q (w 0x14d405180a50336 0xb9c104810b02f2 0x5dc12e8569009e 0x16ba09bc10305c2) (w 0x42c0bc81370552 0xb8402782e702ee 0x56400441038206 0xd5a085c0750206)) (q (w 0x5e427b826d08c2 0x1c4c3c6831c826f 0x2dcc173810b071e 0x243d7820b0412) (w 0x56603a804f0206 0x13c419981d70215 0x56403a81030012 0x5dc0ac813682ef))) (q (q (w 0x16dc26b85ae826f 0x5de09b856882b3 0x5e60bb80b70469 0x12740bc84eb10c9) (w 0x1d408180090666 0x4de09b809b02ee 0x24199858f0215 0x4dc5b880750206)) (q (w 0x1ba438283068217 0x5de0388538826f 0x16f42be82950d4d 0x13c0df835682f3) (w 0x66e5558bd6809f 0x17320ebc42d1251 0xb7211ac5d7097a 0x1d4301425d85ca)))))))) (q (q (q (q (q (q (w 0x840128418852b 0xb76269864e8553 0x332170c81b1525 0x272205cc0b90036) (w 0x18ca172c89b0292 0xc762e58675015e 0x26821a1c0af07e5 0x210c2ba43a7973a)) (q (w 0xfce09e89108783 0x30220cc07714b1 0x197a230c0dd0192 0x1a442ef401d803a) (w 0x127e4da8612893b 0x18a432d82090da5 0x197c51485888943 0x1aba252c6510cae))) (q (q (w 0x29ac42d44ab94ba 0x174433b86af0ae6 0x1a6433b86ad0586 0x254424e8270899b) (w 0x51437644cf8b8e 0x1742093c1270f6e 0x67c26744d38f6a 0x13d60828808899f)) (q (w 0x143630c88e30b15 0x15262ed80450d01 0x1b2205cc0b9018d 0x1ae22a9c68508f2) (w 0x2cfa2c7c69d09ae 0xb9c2b4820914ba 0x7740fb8b71037e 0x165e18083570216)))) (q (q (q (w 0x15a410481650721 0x7dc5b881bf05ce 0xc041ab810b03ba 0x77627b8597001a) (w 0x7de59f820d16e1 0x165e1d889ed0765 0x436229810d08b5 0x1eaa2e7c2d71351)) (q (w 0x11b432b460388ee 0x2142eb46118cb6 0x135431546918c4a 0x46450246b58c26) (w 0x1972376c11b022a 0x18f237ac62f09aa 0x192a34ec69d09b6 0x25da37cc65b061e))) (q (q (w 0xfec40b470585b6 0x27ec51a86908e37 0xd84534836506c2 0x191c26d86a68d23) (w 0x1cfe0b489ac8e47 0x1d0e2c082110bbd 0x28523adc20114ea 0x290c3b0c1a90356)) (q (w 0x1d456247698226 0x1de603a88fe8ee7 0x1da40608b4105a5 0x1da623686b685a7) (w 0x1bee31486fb0acd 0x1e86321846b0c81 0x18dc0548ab70b49 0x23e434347a59556))))) (q (q (q (q (w 0x16ac121864a8f67 0x1ede0768c1c8f6b 0x169a402cb1d0c39 0x213400a42118422) (w 0x846108857e9013 0x122209cc4c30271 0x1c6c3a444c38556 0xe341ba457f8bfe)) (q (w 0x2e0c30f471b865e 0x266449a828c903b 0xd961be8364904f 0x2a82421c3fb1035) (w 0x12f451c48458042 0x21ae361861490b7 0xd6c2e3807310b6 0x21aa1adc6510826))) (q (q (w 0xd6c02489fd07be 0xe442283270ca2 0x195a1adc4130b8e 0x19321adc35b1086) (w 0xd6e010835b146e 0x193a421c0490db5 0x273a422c0d10bfa 0x21ae14e885b85b2)) (q (w 0x21be4ea8a4f0519 0xe92438c9eb0cbd 0xbcc0a543a5815e 0x2661a3809890e7) (w 0x1a921a3c37d06c1 0xec2ed48938306 0x13c18048998af2 0x226e0cf8a46809f)))) (q (q (q (w 0x262459c2231159 0x88c5264099869a 0x174431c84c70447 0x1dd41118634898f) (w 0x1c9c25385da8447 0x131c11185df0bae 0x88e0068039108e 0x15f432388b30bbd)) (q (w 0x2d82253ca3b13ee 0x18e2263c1150232 0x231434e48b3921e 0x13a44a148cf8602) (w 0x112443980750602 0x1126439830100ea 0x96a439c6c31165 0x112443948d7823e))) (q (q (w 0x845e5859691bf 0x23e616b8a83126a 0x23fe22e8a811829 0x842a2830d0fa2) (w 0x1e341d88381004e 0x1bd428983ff11f2 0x13cc4a880750dda 0x29ba47cc2d70892)) (q (w 0xec0f349039246 0x38c1c0873301ae 0x240c04d8b6d031a 0x2cc0138021001a) (w 0xec424d83310146 0x11244a8872b0756 0x129c00441e785ae 0x1245d9800d108e)))))) (q (q (q (q (q (w 0xa6437489cf0072 0x63461080f90d86 0x42c04d878d0796 0xed416b844912a2) (w 0x28ea1c0c8f903ce 0xf2c42180f50446 0x340248039076a 0x2b1c07ac951009a)) (q (w 0x144c1fd802106b6 0x29bc1d488548447 0xfec1118711060e 0x11240f383810a26) (w 0x2d82111c8f905ae 0x45408c840f08a6 0xb5c111811b0816 0x20042f042238892))) (q (q (w 0x3422e81ad033e 0x13cc4a88a2708a6 0x13c16c8449083a 0xfec43943818446) (w 0x88c02783010702 0x2bbc1c542238892 0x4740958be1142e 0x13cc4a883fb0d16)) (q (w 0x1174180869d083a 0x112402781ad08ce 0x237a1c0c44910e6 0xc0402783810a36) (w 0xd6c0b980f48703 0xfec3c68a83126a 0x79c16a84a30a26 0xe0416a84a30892)))) (q (q (q (w 0xe2e4d7884e81eb 0xc3447f44a785aa 0x165c42885450936 0x3d437a83ff094e) (w 0x254416a84a30a26 0x3d61c0844909e6 0x1b0c14c889f0605 0x11240f3878d1842)) (q (w 0xe0411182d703ea 0x131c07a80750216 0x3d403a810b0376 0x13424040f58892) (w 0xc43ef802c83cf 0xc60248851059a 0x1d2a111cba91589 0x1ffa1c0c199033e))) (q (q (w 0x304137444988da 0x12060b280210702 0x1dba251c11310b1 0x2dc0dc81bd0602) (w 0x254412582370f62 0x11640128a92894f 0x137c0cb451b82ca 0x6fc01285a309bf)) (q (w 0x16f40ac80750762 0x17860b2823b0362 0x17843b78a3108d1 0x139c2748be30a36) (w 0x129c2408237049e 0x25442d885b302ca 0x2aac42685ba88d3 0x2b143db84af1752))))) (q (q (q (q (w 0x94023859f0ac2 0x1dbc36187d10042 0x16944a885b10b7a 0x1802240c46f08d2) (w 0x11640cb819308ce 0x6342d782db135e 0x16942d9848109b6 0x1c62233c46f08d2)) (q (w 0x1dbc19186c3044a 0x5a40ad818d17c6 0x25442d8846702a2 0x56e23784690b4a) (w 0x2b142d7884d1751 0x2a541f884011156 0x16dc0c6876f0d86 0x544013802b02d2))) (q (q (w 0x11bc23489510b62 0x248c3618132844b 0x16ec2d7873f05b6 0x120426a84db031a) (w 0x56c0898117044a 0x16c423784690b4a 0x117424c85b48227 0x16bc16d84591246)) (q (w 0x63426a84db0b76 0x29ea0adc5bd0b4a 0x8963e2892309ce 0x44c00680c10155) (w 0x304106411392a2 0x24ba233c5a30b7a 0x7e42cf446987ce 0x240438377051e)))) (q (q (q (w 0x16f41bd837d1456 0x119c2d880c11342 0x119c18785b088cf 0x6c401084de88cf) (w 0x16f40b287b1046e 0x6340b4815a8903 0x8f42408ac502b7 0x16842048a3d0b46)) (q (w 0x1206237811308ce 0x290c091818d1589 0x12040cc81a70ac2 0x16842378a3d0812) (w 0x21c3f0448188ce 0x2ea413882010422 0x2a6447344998b7a 0x1264562815b02ca))) (w 0x1b0c09688f50332 0x11bc4a885b10182 0x119c2d08113047a 0x89c5a70902)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1787965338231652358),(4,1753174),(6,11677450286),(7,113811266068650),(10,1094496220117393614),(12,128658296397888),(14,983073),(24,114363102503057),(26,8117346603139205382289),(31,16308363294),(39,128657491681403),(40,129206173802666),(42,932341340938920081),(45,8486344547653435736183),(50,34456821090472030252523526),(54,65288783368158364753363089),(55,65289816399338940839149704),(57,1035945575864393792),(58,16242262139),(60,684612570140893207),(61,117659959230487),(65,2474746159650508610282520186388512),(75,55616786528941771532173456),(76,7859263322892843270280),(77,128655343706176),(78,126459005190255),(85,508942496047685664),(92,66498963705999737239085204),(95,4243188036150737166358),(96,1277985),(104,524351),(105,8671005645374336917646),(106,279240771163602966),(107,279240771163602958),(108,279240771163570190),(109,247715023680618510),(111,4058720588815631900689),(112,10470162465),(114,126458200187035),(115,10201727009),(121,819722209773486142),(122,13893034107),(123,1058472370632253615),(125,13825064993),(129,128654806835287),(131,914292853273387022),(132,6044430440735662447284741625708582),(133,15704932475),(134,1058470170803470504),(135,8194393095520625958989047787683869),(136,981886981603336225),(137,85769490915356),(145,129204428857489),(146,1058460275534569670),(147,8966176068551893704873),(151,1040455772025569454),(152,1876001),(155,8744783628215493673102),(156,13282191719156867989543),(159,124807254859944),(161,1089998118585032911),(165,133603213631566),(169,102816284008621),(171,13282196222757367775272),(172,1053962170042114076),(176,129207784399021),(177,4464404825654161514513),(185,8966104026902922125513),(187,680069384403935246),(188,539789010548593539012337336351),(192,129206173802669),(194,33550089850289508216733711),(195,549504033309417534),(196,4058499894839557218318),(198,1053944577856069660),(199,15436537920),(205,8043618171432042995739),(209,129208053096635),(214,119859250684016),(218,11289920813158069854226),(219,272376128488520100196657659935),(229,2454463750349346649189708462620738),(230,11745468561),(234,1040455772025569327),(235,1049400840886288401),(236,549505682375163959),(237,13960339654),(238,15705260155),(242,4390617853758443618327),(243,1035941726299537583),(247,43525498965726703334719502),(248,55011733111627424404602905),(249,1094477526070411414),(251,70730203781850436070662176),(252,360331405596942367),(253,129207784661167),(254,102816619552880),(261,12215058489),(262,4464621008333423632416),(263,15369650290),(264,702645112874147868),(265,977343248056573984),(266,355825057190502431),(271,304567404733485990960005644319),(273,7895909092167149666332),(274,1094503917570973866),(275,12482723873),(276,549471593488007194),(278,133605092925618),(279,265729972281516046),(282,126458199466014),(299,516155),(300,544971292731113504),(301,508942495175229478),(302,1053962173599563979),(303,508932599234945041),(304,10201276503),(305,409860003831472142),(307,247715573772009494),(309,508950193299922958),(320,14499591248083033849922),(321,16241320050),(329,129206509232294),(330,8929278100439447633982),(335,73450914556265487358607560),(337,43523690968617102679990294),(338,1089991520709853371),(340,1026941125591105679),(344,1094502817254269082),(349,6309142291667310993422),(350,62871558931738411075223692),(354,32039412254177977467813894),(355,1486246157188956235),(356,69823878784447326914224270),(361,842269347316768798),(366,8043483012865754128398),(368,1058470169796796585),(369,32947139713123221101887532),(370,1040455770481967273),(371,1053962171786944566),(372,292764214429425678),(375,927784406339469326),(378,302090920856209824533436432410),(379,495439944778072134),(380,495439944778072078),(381,495439944778039310),(382,495439394686681102),(383,33249407935400490742177806),(384,16242131067),(392,13825605713),(398,981897980947316763),(400,14027440272),(401,12416573609),(402,119311039037584),(405,12470512451469814947858),(415,1360508812254935739502189928356846109486022690),(417,36876185511350615042121759),(419,4464643543925894299718),(421,292764765259030545),(423,16241836151),(426,120410953392282),(427,128657491705979),(429,1094503916765306944),(432,531473140380483654),(433,65893320006336896987029526),(434,4464643543925894299670),(435,531473140380385302),(436,531472590289027094),(437,698092029250625550),(447,292187098310467372877158277145),(448,6272532558335103713329),(449,292766415130460189),(451,127008761389254),(453,8671010166568365187274),(456,56523739193057387202674720),(459,37178527655730861717446670),(462,134706483552362),(463,8929264587446643253417),(464,945838393240854617),(465,53332220182560),(466,4501415426636164587551),(467,56220658931238753836417056),(470,3947959048583220944910),(480,1035927979517992976),(482,1026942225773822109),(484,508960090381475872),(486,571983612963129057768741756960),(487,128656685858927),(489,1089991520709894331),(490,36574359938868021761269782),(491,1035927977369919527),(492,436881601528569878),(493,4501523517975896342554),(494,292751570045681678),(495,391843406298734606),(496,463918595744325646),(497,3210012709596625575950),(498,517962341498273814),(499,299617459219596615550576746528),(500,1058472919918108847),(501,247715023881977881),(502,508960090112655377),(503,265729972281516054),(505,100617193595030),(506,508942496047554577),(507,409860003831472150),(508,3579078213603831308302),(510,15705358563),(511,16242229475),(512,16242262243),(513,16443400371),(514,1099011915513651410),(516,100066028085276),(523,15436013680),(524,2914833287466285522969),(525,129206509478058),(526,119859250683968),(528,391843957598109727),(530,69519950026376870955065394),(533,14362542169),(538,517946946456313882),(539,129205234262173),(540,15638003880),(542,6715299425711926149152),(543,599197437569307562045134463007),(545,601708682971479263127449272524),(546,8966135553199758074039),(547,927843786075037774),(548,549501283858890807),(549,3984978655114472939567),(555,119309226336310),(560,990895282450432033),(561,1062978719374221482),(564,2474753587291223978450729214271520),(577,6899906540717217112215),(578,116561924391024),(582,851243555451494426),(586,1094503916833038551),(589,963884131993116827),(590,12214280222),(591,102266795671609),(592,12214730809),(593,12148154512),(594,126454038265912),(597,432381302113951776),(598,134706416484532),(609,4169459605551006162992),(611,1053968219369799803),(612,3579060199205053390874),(613,1094498968896454834),(614,8634058124474199162976),(615,6715123785325451935774),(616,927837185045168150),(617,113256140496911),(622,14610375311811408511034),(624,819703515995095072),(625,1089973926376087722),(634,55617229232785142051897480),(637,14351864157160289329175),(639,8412701699742960402574),(641,516126),(642,8634058077193454338110),(643,1751936541212688390),(644,544999333096251417),(645,14315123789751604543522),(646,510086307918688286936800813088),(647,1823994135250616326),(648,1842008533760098310),(649,1058471271926030543),(651,129206173704365),(652,963869287847886934),(654,113811198918822),(655,64878568759355),(656,292188005004832083848032673817),(657,11031603344631304355874),(658,14315123807345938333762),(660,544971292731129894),(661,117660227395642),(662,120960977551517),(663,1089988770051088473),(664,14942313105852063088706),(665,15705161839),(666,391843406298734618),(667,8929206035155875692742),(668,211686776753012750),(671,100063746310208),(672,129207382007965),(673,414381198463688735),(674,133056746512539),(675,64878367170607),(676,113257214238735),(677,9664208929),(680,1058448728514674830),(681,126457662603375),(682,680093575471693855),(683,3579024168757156331537),(684,396364600662482975),(685,941311152100073542),(686,963872580207853600),(687,120410617389210),(690,120410416423054),(692,128657491189824),(695,117657408823312),(696,128655343706179),(699,6715155322616464793626),(703,129206978830455),(705,8375353294700285845542),(710,963870386016215063),(711,128658230165627),(712,1245217),(713,126450683093025),(714,65893320060388338852683798),(715,1089991520709853338),(717,4538444013425616412704),(726,1035945572509343772),(736,684613670324084766),(743,1026941125456887965),(755,8295777898883607280199393268129810),(757,63229301415995),(759,102816082665617),(762,63173938059685388611739663),(763,8929264583050610270409),(766,544998784213147710),(767,16242098295),(769,549504032906371119),(770,927841585306673206),(771,63229100089406),(772,8080583716078418067488),(773,113261912383542),(774,517974437468495934),(776,15435948096),(781,126458199982199),(794,117660227149882),(809,1026923531659968666),(825,292759816382890001),(835,1089990964510834750),(836,1040455771153162409),(837,1094503917570941109),(839,2914864804417272725521),(840,69520835506119555154632786),(846,125908712636539),(850,1035923579995078718),(858,1089973376619864118),(865,15436537953),(875,1094495120471548102),(876,783705507583754289),(877,9664077871),(878,508960089509019718),(879,15436726383),(880,7600409874877156548640),(881,299617156619161784526542594073),(882,125359158403281),(883,549504033309384766),(884,113813011112078),(885,8633724797622929457199),(886,133056276414587),(887,4464643520833666670617),(888,15436464239),(889,7600878256385832640544),(891,113256207884318),(892,113256207884352),(893,70728875710867016419557407),(894,1044962122311327951),(895,8043618151645263175702),(896,119853277724705),(897,1058459725644046478),(898,1094503916765896861),(899,1058459725644292241),(900,549505682375499838),(901,100059920646177),(902,837722313356206107),(903,8966153550553756844182),(904,8670996655768945770638),(905,1026940026482163865),(906,601708682639383818907426406574),(907,1089938187415642174),(908,1040432681274720431),(909,1094492921246458006),(910,1094498968359354550),(911,1040456873416392902),(912,15704342561),(913,119859250684024),(914,129206643695786),(915,79171347423262),(916,1035927981598662798),(917,1094495670428688586),(918,1040449725382910150),(919,8523422700980246069390),(920,8412692695292820635790),(921,1026937277300465809),(922,3948013091778883608607),(923,1035945575932575886),(924,981870488190722141),(925,126458199482487),(926,85769423659067),(927,1058442131243597990),(928,932355637073027214),(929,83567246254110),(930,15435948139),(931,436899197137412125),(932,15436791927),(934,4353683833214512390166),(935,128655075172406),(936,12214788183),(937,14362787959),(938,15436529783),(939,761200153763561526),(940,1035946125889749142),(941,7932924208287813410846),(942,1040440377856114857),(943,1094498968963571890),(944,810745251450986526),(945,67078129041455),(946,1040450275608510671),(947,15436914807),(948,126459206049903),(949,118211527385238),(950,4464643552723061112888),(952,1044962122311065775),(953,1089999760603856958),(954,53332488683552),(955,292766965087731744),(956,8929278040516399579198),(957,1040449725382910154),(958,68916852360328629752225946),(959,4169401060405050613791),(960,113261912449102),(961,117659958960192),(962,117659958960158),(963,128656685785152),(964,995357646566055968),(965,1040432131183337622),(966,125359158419656),(967,117659958714422),(968,12214599737),(969,14362271840),(970,14362271774),(971,7986405406),(972,12214788126),(973,13825335326),(974,13825335360),(975,14630469665),(976,128655343607866),(977,4243142982560129671199),(978,981886983817388059),(979,7600562987367271751702),(980,8966135553749580988598),(981,67078129041467),(982,3793251339715486237786613404139551),(983,16309330098),(985,1089990963973775422),(986,927827290380279867),(988,950324398467506198),(989,1062978718233223343),(990,16241320000),(991,12214788160),(992,12214788192),(993,133055269232704),(994,1094504467595583658),(995,549504033309048879),(996,968388282987126926),(997,124807925784691),(998,15704383518),(999,1044962120432017583),(1000,1040432130981970062),(1001,7896143326083057901743),(1002,8486340029205837258813),(1003,8929061886975671803965),(1004,4353895519991332724758),(1005,986402681496395916),(1006,1089973926376104090),(1008,1040432681274695830),(1009,116560246309013),(1010,968388282986971311),(1011,680077630741143566),(1012,113812004274351),(1013,4058499894839288782862),(1014,15704383591),(1015,1035930179346415643),(1016,977394931881607310),(1017,15704899695),(1018,914291202865094670),(1019,126456051916854),(1020,14295900304),(1021,103916131229862),(1022,792727553399988360),(1025,113812742193233),(1026,8043618185727237677083),(1027,15436013632),(1028,8966113033551817031834),(1029,4464503913093844484121),(1030,797172872333721632),(1031,1058472918307430542),(1032,83567246254135),(1033,1053944579064004651),(1034,1058470169864003759),(1035,15772434587),(1036,1058466322848465038),(1037,15772434575),(1038,819707914578296858),(1039,292766414593564689),(1040,1040450824424702118),(1041,96216797241383),(1042,4169459615996366561327),(1043,8670996655769617293516),(1044,36876591447815424003498039),(1045,71032730740470035249758256),(1046,1040455773166624934),(1047,1026941125658230984),(1048,126456051982448),(1049,463901001410535438),(1050,4353683833214512390169),(1051,2914864804417272758289),(1052,3357663238224448061471),(1053,3357699267022003896351),(1054,8523422700980582056135),(1055,103915594293390),(1056,96218677321870),(1058,981851246938669120),(1059,95667175825457),(1060,128656685785135),(1061,972895730905194646),(1062,1094495120404332698),(1063,1040449725315760270),(1064,13960339611),(1065,53332488618016),(1066,8412710711340798976150),(1067,118211594494102),(1069,129206509420719),(1070,8929061902373466005673),(1071,8523413693780991590574),(1072,8929260061856581927062),(1073,120960977617099),(1074,14765744338),(1075,128650310377568),(1076,4243192539750297198647),(1077,1058472920455176367),(1078,1035928531555958934),(1079,8966176092744169758924),(1080,436896997979979808),(1081,1035947773546389627),(1082,4169256927623446388768),(1083,1094477526070542490),(1084,8560329705972249903150),(1085,896278454763905098),(1086,119311374598343),(1087,2287607951916737413137),(1088,113812742299790),(1089,1094495120471548054),(1090,129207314784410),(1091,292766414593589277),(1092,553978492321464352),(1093,1058466322915647686),(1094,6715263390866586460175),(1095,927841582420713487),(1096,968389930844643440),(1097,1035894992423862319),(1098,981897974974726225),(1099,3579060197554175295513),(1100,79172353777679),(1101,508963937866752047),(1102,69821923208875485950509135),(1103,127007620407462),(1104,120410617757883),(1105,294663884419202946561789394975),(1106,3578947591070816616470),(1107,8929264581400738447502),(1108,3948040130970779901981),(1109,481939042305957930),(1110,2287607951916737445905),(1111,1094500068475076762),(1112,1089938187684266046),(1113,119859250684000),(1114,1040449725517127830),(1115,8117288054694580748433),(1116,1026919682966675601),(1117,6973414248747798872089),(1118,1062978719843836079),(1119,129207784661197),(1120,129207784562893),(1121,4501537039220809932831),(1122,1099011914909311159),(1123,113812809629815),(1124,15705358447),(1125,26297051454946046162239519),(1126,508960090381090833),(1127,9003042556544374202491),(1128,698092029250625558),(1129,69822218100018308717183008),(1130,4464404833902378016800),(1131,752163264540303402),(1132,4464503914743112024095),(1133,1094503914618151066),(1134,6419876808651683659807),(1136,544997684231815238),(1137,4169256924873861890073),(1138,8560329705972183711912),(1139,103366643802266),(1140,644048833722179606),(1141,1089973376687325334),(1142,133605830910133),(1143,819740898450939932),(1144,355810761995763743),(1145,644050482989621270),(1146,11812593830),(1147,127008962429102),(1149,571983612963219129759409889302),(1150,549504031027347503),(1152,37887237359087562859652910133361606792),(1154,549505682576826430),(1155,100065759207481),(1157,680079280008585230),(1158,8929061901823307538601),(1161,114905475383328),(1162,549504033309188158),(1163,16241279009),(1164,1094492921246490777),(1165,64987511112390551941013536),(1166,6604483882421463040082),(1167,1058448728716075162),(1168,15839617250),(1169,1094503917571096746),(1170,133603280773303),(1171,7674777867757506666632),(1173,113811198918825),(1175,549504033107746863),(1176,549504033309073455),(1178,1058466323519627465),(1180,119303521927200),(1182,4353949565386219896854),(1184,481935193277063238),(1185,129207382007995),(1186,4353895520541424107599),(1187,8929215044004330725581),(1188,8412539555311223431340),(1189,698105774689484831),(1190,8634112150076065235006),(1191,539798078599153370196915511318),(1192,63),(1193,133605831139541),(1195,65288746528717261354746001),(1196,64878904459323),(1197,125359158263965),(1198,71031291772808704465240096),(1199,113261912113209),(1200,972895730301067417),(1201,824258249557745814),(1202,1094504467595583690),(1203,133605898174575),(1205,8188248174),(1206,963870384003596350),(1209,680086977596620831),(1210,5571353593511147724826),(1212,113813212414094),(1213,1058466322512830634),(1214,15772377275),(1215,125908511481958),(1216,6420115508776977874958),(1217,129207784521915),(1218,127008761258150),(1219,581888342203303770540000665626),(1221,549504032906395695),(1223,1089973926376063130),(1225,56220363769801333044273190),(1227,1035927981598785678),(1229,113813011087505),(1230,8412692696942356586638),(1231,15436537968),(1232,508960090113040416),(1233,127008023118031),(1235,103916399558768),(1237,1058472920455176334),(1239,15772377231),(1240,13893156945),(1243,129206576603281),(1244,102816485294234),(1245,133055538471123),(1246,128651048697886),(1247,6715425585332478287929),(1248,129206509420686),(1249,119854217388122),(1250,120409073991837),(1251,85769960300575),(1252,1040428282691272873),(1253,133605831155925),(1254,33551270572527260010799121),(1255,113813011087535),(1256,1058449279075868826),(1257,549505682375368766),(1258,1094503917571219669),(1259,981886980864598043),(1260,3357586662186302021646),(1262,69823878784447326914666650),(1263,1040450275608436886),(1264,8412701704141745504456),(1266,4169459592354651783182),(1267,120410080518298),(1268,129208119345182),(1269,544988887064903712),(1271,1035927976296177703),(1272,126458401571015),(1273,129207784546474),(1274,129200737411102),(1275,544988887400505376),(1276,963836847220981792),(1277,396364601467789343),(1278,1179681),(1279,102265051283483),(1280,113253993013263),(1283,96768768688283),(1284,846779546095444138),(1285,599232802117798418224710410263),(1286,6899915550115629490349),(1287,133055739748507),(1289,98967590600768),(1290,98967590600734),(1291,1094503917638443174),(1293,101716571013289),(1295,121510666354899),(1296,783693413291532350),(1298,842269349196808334),(1299,129207784562863),(1302,981868288160776281),(1303,644062579161038879),(1304,1094500066327453871),(1305,103366643630223),(1311,1058470170803527855),(1312,516151),(1313,102816149790865),(1314,126456051982423),(1315,508963937866612783),(1316,842269349196734606),(1318,265729972281491470),(1320,4464621025927757422624),(1321,16241631355),(1323,7600567518458448183328),(1324,355810211233259542),(1325,517963990832963606),(1326,508942495779250208),(1327,436899747497443360),(1328,11812593819),(1329,515045623493308057539496787994),(1330,127008760987814),(1331,12550791325),(1334,98967590600824),(1335,1058472370632253582),(1336,8634098664021563957402),(1337,15772377245),(1339,124806650757288),(1340,8412557571359201657000),(1341,111613048217770),(1342,1058449279075877039),(1343,1099011914909573335),(1347,129207314825403),(1349,1094478076094898346),(1350,103366643761295),(1351,968374535332282392),(1352,127001244287006),(1353,1058448728514699406),(1354,127008761110703),(1355,133049162285084),(1357,8375664084311025746090),(1359,133605361377451),(1363,8486430115490425069607),(1364,128658296397871),(1366,4058499894839288782865),(1369,128655343706227),(1374,963869287847886937),(1375,1035926881885814886),(1377,1035927977906790439),(1378,67078129041470),(1379,8966144560948835467414),(1380,1094495120404390089),(1382,4501275802401721540637),(1383,34155954712645875041427470),(1385,4464580493531110973495),(1386,4464648029931456340016),(1387,644064778452729887),(1391,6715119293819445829646),(1399,127005875372207),(1400,6863017558368784269427),(1402,13825335343),(1403,819734301381173264),(1409,819690870336127006),(1412,62679277158430),(1413,3357573159633824243729),(1417,103366643785882),(1421,133605897912431),(1423,584374197137547170308611612812),(1428,133054732361806),(1432,7674566196924947480712),(1438,3579078211952684802062),(1439,128657491189872),(1442,103915124400186),(1443,292766964349526048),(1446,2914864813214439653390),(1448,62871558931740610635374734),(1453,102262836715584),(1454,1026919682966642856),(1455,126456051982451),(1459,1053955574985613390),(1460,119858982215770),(1461,128655343706232),(1462,128655343706142),(1463,927843781712404495),(1465,1053944579600900150),(1467,133053390217246),(1468,963869287847886967),(1469,119859250683934),(1472,102266796171322),(1479,12214788208),(1481,981886985562972214),(1484,927825092632322126),(1486,837753100084912186),(1487,1094503917571096749),(1488,15436046432),(1491,119861129699418),(1492,117658214129692),(1493,14362271856),(1494,128655343706224),(1496,8154384211972057055372),(1498,126456320417850),(1501,16242229367),(1502,79172824096784),(1503,114363102445713),(1504,129206509420689),(1507,7986897008),(1508,126451824091248),(1509,1040450275608486038),(1511,981897980947685454),(1512,968390482211307670),(1522,65289853522526062416937096),(1523,117655731068958),(1525,702640713217220636),(1528,837748703783444496),(1531,981886983012835344),(1532,8043618138446761287702),(1534,4169243410226689130510),(1535,1040455771018879144),(1536,4464630033127280664598),(1538,1035907085977919535),(1542,126456320352314),(1543,15435948128),(1544,133053390217312),(1545,102262836715632),(1547,14362214489),(1548,102262836756595),(1552,128655343706208),(1557,15436021871),(1559,1094495120404119727),(1560,4464621008332886638617),(1563,61579161247777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56e16b82d902b1 0x79c00680c114b9 0x136c2d2816b044a 0x25442d781590602) (w 0x16ac07a85a711de 0x30413841598226 0x26bc27f80270702 0x169c47789510b66)) (q (w 0x44c2d5815b01ea 0x13a4519438182b2 0x63405b83b109fe 0x16cc0ad81590702) (w 0x11a20acc1130b56 0x12400680e117d6 0x16ac4a885bd009a 0x169c2d881590226))) (q (q (w 0xa4c2118a2682b7 0x11b42d085b70b6a 0x44c2d5847108d6 0x16f438485b4831b) (w 0x6340ac89510527 0xe0608985ab0616 0x6341c0884f0445 0x44c2d589510616)) (q (w 0x11c4006418d82b2 0x25440c6804d02b6 0xa4a0adc1130b56 0x5644b5418d88d6) (w 0x56c16c85b708d6 0x1652111c1130b56 0x1c42cf82938182 0x2ea42dd872f10ee)))) (q (q (q (w 0x63411184af0812 0x9416b82d90b6e 0x5640ad80290056 0x16cc08989510b56) (w 0x2992089c5b90b7a 0x10e20acc427029a 0x8da0a7c2bf029e 0xebc38e8a7f09d6)) (q (w 0x25e4146415b8666 0x88e56b8308831b 0x63215fc1e10ea9 0x1d94197829d12fe) (w 0xe060dd84ca831b 0x1972204c6c30d65 0x2544458446784de 0x1d44c586cc8903))) (q (q (w 0x126630789510506 0x58a253c7c70da1 0x3d456240fd81fa 0x1ac4187843e82c7) (w 0x10fe307865d033e 0x293401c8a0b07b1 0x191428980a707fe 0x1d448b86b10d7a)) (q (w 0x1a0c07a862b0602 0x2dc38843d9887e 0x1a0c03a83010d7a 0x1a0c02483d9087e) (w 0x11c45628a97087e 0xf6630789510506 0x10fe1b587f50765 0xec21ecc3d90da1))))) (q (q (q (q (w 0x20941da845d0a8a 0x11c416a882b119a 0x1ac418686d10642 0x15ec32e819d122e) (w 0x132e24c860f07b2 0xd04171816f04bd 0xfb446688250986 0x19bc368819d0632)) (q (w 0x197448b86b10c1e 0x126421d83d90af6 0x1dec428859682df 0x11f4363868305aa) (w 0x183c265816f08f6 0xc04253416f8932 0x183c4a8828302de 0x294c3eb416f8bba))) (q (q (w 0xf661c4808285c7 0x5bc1be886b0d29 0x11bc34189170746 0x1b4423686c70daa) (w 0xcf41be81ca8933 0xa6414e828d0d2a 0x15ec02587070612 0xc6418b831508fe)) (q (w 0x1af43378499061a 0x1b5423786830506 0x5bc368846d0d8e 0x274223fc6b1067b) (w 0xc041718499816e 0x2b140b7865d047a 0x9bc23f89510506 0x1eaa171c65d12a2)))) (q (q (q (w 0x1d4366847f88d6 0x664368828305c6 0x73e0e7878a8507 0x1b0a171c02b0615) (w 0xe0c104862b15de 0x16ec36a891702de 0x1974240864514a6 0x70c09681a28707)) (q (w 0x281c0c8891f03a2 0xc041c18a7d02ce 0x70e0b7848100ea 0x66448b895108cd) (w 0x5bc24c823d0386 0x5be240830100ea 0x19140e189170505 0x11ac368416f82de))) (q (q (w 0xcf40b741c38d9a 0x10a20b7c16f0386 0x1ac20e1c149027a 0x5ec54d416f82de) (w 0x4b40c887190466 0x6a416081ee83a3 0x19540a28a790a2e 0x11bc0c885510072)) (q (w 0x196c096851d0c96 0x38434741ef82ce 0x274402382510ad6 0x7bc3f080710906) (w 0x34428e864b0b8e 0x7be0b3812d0aa2 0x7bc48f81d1102d 0x145c0d741ef82ce)))))) (q (q (q (q (q (w 0x1c6450d812d0322 0x5a43e88025008e 0xcf623787aa8507 0x71408bc1170e7d) (w 0x7bc141812d121a 0x7162fc8aef0bf2 0x2d74509817f0f89 0x285c0dd8aef0292)) (q (w 0x714141812d0caa 0xe7c53241c58bf2 0x17e40e28401025a 0x8ac11888e683df) (w 0x1c620f7c5f903de 0x71420081ef02b2 0x29920f7c5f9025a 0x7bc0e2840105ca))) (q (q (w 0x17e20f7c5f9025a 0x2bbc2fc422b809a 0x15ac0eb865a8507 0x9ae147826a83af) (w 0x17e40cc81d70f9e 0x15ac115864b0cb6 0x27f443841d78506 0x19342b586510632)) (q (w 0x1f3c135864b053a 0x15ac32d81af0292 0x75c0ca87d102ea 0x192a0ebc5f9025a) (w 0x11fc32d422b807a 0x59404d862f0cb2 0x17e40eb80390fa2 0x61c32d426b838a)))) (q (q (q (w 0x9aa0c3c65901a2 0x9ae32f864d0966 0x1f3c2e3829d0455 0x4b401c81950292) (w 0x6540ba826b035e 0x15ac0eb80390fa2 0x192a0bac5f9025a 0x2a7c427864f1156)) (q (w 0x11c3e881510056 0x5641f881c50cb2 0x7bc0dd8719025a 0x17e40d481ab1426) (w 0x274c32641d782ea 0x6ec085865f03ae 0x6ac32d8a1308d6 0x19642fc80d10352))) (q (q (w 0x2bbc0ba81ef038a 0x12cc3b140d18bf2 0x11c4068861082eb 0x75e3bc816e838b) (w 0x1492115c4bb1589 0x5ba135c3b70772 0xf434242838ebe 0x3bc359403d8afa)) (q (w 0x26021c1c5df0afa 0x10a64f785730076 0x2215dc2bb08a9 0xa44e744558a6a) (w 0x271c2bb4467853a 0x177c058849b0d2e 0x1b3a233c0a308ce 0x5bc1ff8607147e))))) (q (q (q (q (w 0x254401481e70296 0x119e23386c905e6 0x8dc536817b001d 0x3e233892b1372) (w 0x119e43b87d11775 0x16f435388a90f81 0x1f441a789230d9e 0x2dc010800f0d0a)) (q (w 0x11fe2ef80290162 0x197c11e880d14c1 0x1d545dd8a8b003a 0x29b223fc4fd08fe) (w 0x1f9c1f987e1141a 0x15f407680390372 0x60c06885df008e 0x4b40c8823b0373))) (q (q (w 0x119e23f84fd08ce 0x17bc61789c702f1 0x5e6536817b049a 0x1b4c2be83131139) (w 0x8dc0bc89c90356 0xd3c3a987971372 0x3c34284670c5a 0x5e623f84f909fa)) (q (w 0x11fc0bc805b0ea9 0x197c1fa86d280b7 0x8f40cb80470afa 0x14120bcc5df046e) (w 0x1c43ac849705c2 0x2134007855300b6 0x3b434780850d2e 0x29042ef823b0d0a)))) (q (q (q (w 0x15f40c980250c5a 0x21dc099813d1486 0x3b632f800f02f2 0x154c4a8805b0d0d) (w 0x1dca099c0ed001e 0x16c4a8813303f6 0x3b41ff800f0aa6 0x2a4c5128a6c81db)) (q (w 0x602099c1671372 0x26e411b8a6d004a 0x6e209ec13302ce 0x52450b87dd12a2) (w 0x4cc09e89c90252 0x840b380ed0476 0x4f6306816e8267 0x52619980251141))) (q (q (w 0x2b1402dc16500b5 0xf3c4a8814900ea 0x4f436741498266 0x1a5c09983cf12a2) (w 0x7cc316413d8292 0xdac3478071010a 0xe0c0a48697027a 0x254401c80470afa)) (q (w 0x141209ec6850bbe 0x4cc1e7895100b6 0x28202dc04d027a 0x2860a78439029a) (w 0x1c6457781bb0ec1 0x1ba44f087328267 0x12435b8737060e 0x5ba09ec67d05ae))))))) (q (q (q (q (q (q (w 0x17042ef41498f8a 0x5e6199816e829b 0x5ba0bdc1bb02dd 0xfec0b74181837a) (w 0x6e624584ac8327 0x5ba0ddc48b0801 0x125c0b741bd8926 0xc4e248816e85c3)) (q (w 0x5ba199c48b0671 0xe740b743398952 0xcbe197816e86d7 0xcda198c33102dd) (w 0x122c19d43378916 0x6fe0df816e8677 0x1ef21c1c48b0f85 0x21340b7439d8916))) (q (q (w 0xfee24583fe87eb 0x14da1ffc8db02dd 0x254c0b744018916 0x119e48c816e8873) (w 0x17da23fc96502dd 0x1b5c0b744818916 0x12464e5816e8907 0x5ba0b9c17302dd)) (q (w 0x1ea40b7449393aa 0x12662458860892f 0x1f72253c48b11d5 0x122c50744a98916) (w 0xa7e14f816e895b 0x5ba265ca7f02dd 0x23140b744df915e 0x13f6545816e89d3)))) (q (q (q (w 0x5ba282c71d02dd 0x220c0b74517953e 0xac6158816e8a37 0x5ba292cac902dd) (w 0x23b40b74537958e 0x154e345816e8a8b 0x5ba2b0c92302dd 0x2c6c0b7403f807e)) (q (w 0x15ee24585fe8aef 0x2eea2d0cb9f02dd 0x122c0a145af8916 0x16de2458b288287) (w 0x2172202c40502dd 0x122c60845bb8916 0x8b6116816e8b83 0x5ba2eec48b16ed))) (q (q (w 0x30bc0b745e19462 0xe7e245839e8bdf 0xa92297c48b0a5d 0x122c1e942a58916) (w 0xd3e245834e87a7 0x5ba00ac01502dd 0x24940b745f78e56 0x110e221816e8bf3)) (q (w 0x24322ffc87702dd 0x285c0b746018916 0x183638a816e8c0f 0x1c5a307c48b128d) (w 0x52c0b7462b8916 0x7ce0f9816e8297 0x26ea322c48b131d 0x122c14a464d8916))))) (q (q (q (q (w 0xc062458300852b 0x229a03ac48b00e9 0x1ebc0b746558916 0x138e24584e28cbb) (w 0x5ba2cbc48b0b2d 0x20240b74495892a 0x19f624586b48cdf 0x1eca341c48b14a5)) (q (w 0x1c140b7468b8916 0x1a5e387816e8d2b 0x5ba358c48b0dd9 0x8940b74127824e) (w 0xe061c0816e844b 0x5ba35ac86f02dd 0x6340b7435b86b6 0x1af638d816e831b))) (q (q (w 0x1a1a222c44502dd 0x56c0b746878916 0x7be24581ee82b7 0x5ba0ebc48b03ad) (w 0x259c0b741338266 0x122e57b856a82df 0x1b1e5c982090e45 0xb2c24287690519)) (q (w 0x121646486df021a 0x2b12366c4b71589 0x11d432046d180ea 0xd3c56246418c66) (w 0x1a641be86a68dab 0x140423b800c8daf 0x1bb61dd89f68a03 0x200a350c9c30d41)))) (q (q (q (w 0x1dd430f46f58072 0x186418687e48e0b 0x18a41bd89a10746 0x168c2e180e30c3e) (w 0xc5c523470f8c2a 0x14c408744318862 0x18a430a819f0862 0x18b430b85e30c42)) (q (w 0x168c49c83bf077a 0x43e4a8870f001a 0x43c1dec0f90c29 0x1b52087c61f0b46) (w 0x1b421dfc95108ae 0x268430c860f104e 0x115c1bd86230c52 0x43c00484b912a2))) (q (q (w 0x168c1dd861d076a 0x1dd2087c5a3077a 0x43c2d1837b077a 0x43e1df86830c3e) (w 0x185204ac09500b1 0xf7c00443bd8e16 0x4844c285d6877f 0x20f40974431823e)) (q (w 0xabe157882088af 0x56a307c0b7092d 0x17da0adc60f0a2e 0x1c12307c17910c6) (w 0x183c1da837b077a 0x170c1f785a28c43 0xef454386950c26 0x5e4310851b00e2)))))) (q (q (q (q (q (w 0xff414d878c87df 0x183c0ad862307de 0xf220adc6210906 0x179c29d82c705be) (w 0xef430b85e30dba 0xc3c237843b0726 0x56c004807f0c52 0xef427042c78c3e)) (q (w 0xb1c0ad800906ba 0xb7e42f8b5e858f 0xd7631989150c85 0x1e3c1de84e10c31) (w 0x13863b886b687df 0x14ee208840b119d 0x103c20582d508a5 0xaec02285d488a7))) (q (q (w 0x102c45e800d033e 0x4545098951081e 0x114c33d81190236 0x251455f42bb8d76) (w 0x70407a867b053e 0x83c28c8abd064e 0xaec35884cb0cba 0x103420882870816)) (q (w 0x13c408c811b022a 0x48429486c0853f 0x23dc0d8800d157e 0x14ec32e88bd0c46) (w 0x102c14f83010d3a 0x46c08a8a13081e 0x1db214fc9510232 0x284c36089bf157a)))) (q (q (q (w 0x2afc08a811b0232 0x163c26586bb09e2 0x1d427481150232 0xa7c263840b0822) (w 0x3e446a42bb8236 0x254411e8b450b66 0x188c35c84d90d52 0x131c2748a130d82)) (q (w 0xa7c20880750236 0x3e608a81190816 0x13bc1d488e711c9 0x83c27482bb01f2) (w 0xa7c2c78075098e 0x104408a840b0236 0x197207cc40f081a 0x32107c11b0382))) (q (q (w 0x21e214fc9510a8e 0x102c08d848508e2 0x10341458115050e 0x109a143c6bb12a2) (w 0x1034205828b91ae 0x46408d81151426 0x1d9c2a342bb8d76 0x248435c81550576)) (q (w 0x3431e840f0816 0x1d9c56242bb92a2 0x83c14382bb0ee2 0x3e44a8840d0816) (w 0x2afc48286c0841f 0x454205811b0ee2 0x3e44a8840d0232 0xdf404142bb8d76))))) (q (q (q (q (w 0x11bc33d44278412 0x25442248ac512fe 0x112625d86bb01f2 0xa1c3b885eb157d) (w 0x46c34684490c46 0x103408c81150816 0x1b02143c20f0c7a 0x46c08a8a13084e)) (q (w 0x3e435489510232 0x188c09884b90d76 0x4c6143820f0576 0x1ada143c4b7053d) (w 0x103420582870516 0x46408d81151426 0x254400681550d76 0x102c09889210d72))) (q (q (w 0x4c6107863d081e 0x12ec25b84e10c45 0x1b02107c40d0816 0x104420584e9095e) (w 0x23dc35b42878262 0xa1e1438623097e 0x13a431184b50d81 0x10442058287041e)) (q (w 0x11ac461420f8262 0x102c45e86b9142a 0x46c08a8a13081e 0x1aec07c86a90232) (w 0x1aec510820f0262 0x3e607c8951041e 0x171208ac04913f9 0x2f9c0a58a9105fe)))) (q (q (q (w 0x171c2b1819d12d6 0x2a442cb833a8233 0x8401c81190a02 0x4664a8800d004a) (w 0x46454780fd0bbd 0x158c2e380f50d86 0x1341798951001a 0x52c1e9833a81fb)) (q (w 0x1e541b2411985e6 0xc9c03885cd0bbe 0x3d44b5411b8ba2 0x67625785de8263) (w 0x176c2ef874307b1 0x2a3c2e380f512a2 0x67404385910ba2 0x2efa0cec11b065e))) (q (q (w 0xa1e07c820f8e66 0x1f4400684690bbd 0x1f3414387270d86 0x254416c802b004a) (w 0x16442e885c701ea 0xdc40ce85db010e 0x3f4185428b8236 0x46c1b8828b0ba2)) (q (w 0x124399830481fb 0x67414580fd053f 0x3f607c811b06e2 0x14e208dc95111d1) (w 0xe404380710b22 0x3f40268951001a 0x1b340a5419d8616 0x15d416b847b06c6)))))))) (q (q (q (q (q (q (q (w 0x19cc07a82f312a2 0x632145c9510546 0xa8e2098655113e 0xa8c0fa823b06c5) (w 0xa2c16b802b0052 0xdb40ce830913fa 0x1a9a145c07101fa 0x254434f8ac50962)) (q (w 0x25aa15dc0f50547 0x27f41fb82ff976a 0x24ac15d865301ea 0xb5c01580290fa2) (w 0x6744a8828b001a 0xaee07c807101fa 0xaea182c8670d55 0xb6401587d11192))) (q (q (w 0x6744a8828b001a 0xa52145c19d004a 0x25440a188c90d86 0xc24399832f0376) (w 0x67416c828b0092 0x454185419d81f2 0x2204062428b85ae 0x37408a89fd005e)) (q (w 0xa406242958182 0xd3414a42bb803e 0xa2e1458a1f066a 0x1c43e886c317f1) (w 0x67408c80fd0516 0xd8a14ac0250056 0x342ca82bb0202 0xa2c0388951052a)))) (q (q (q (w 0xd3450f80fd0116 0xa560ce8119066a 0x273c006899b06c5 0x23a4185436392a2) (w 0x46414a836286cb 0x3f40ce828b00e2 0xa5607c829e8233 0xa2c038895106c9)) (q (w 0x46416b819d01fa 0xb5c08d84fe8233 0x27f208dc0f90752 0x173c15682b3124e) (w 0x3e408d80dd0182 0x2cc06080d48237 0x254408d83b10146 0x46407e807105ae))) (q (q (w 0x67608088b68237 0x28c0ce814b0b29 0xa7e179895101aa 0xa7a1b1c2f30295) (w 0x241a684b3003a 0xda450f833b066a 0xa7e0048327051e 0x1fe44a887d3129d)) (q (w 0xa7c1b189fd050a 0x1c408d83350676 0x4641b8808b01fa 0x466438865081fb) (w 0x46e351846d0d3d 0x232142c6ff0cbd 0xdc4107429f81fa 0x83e07c829f065e))))) (q (q (q (q (w 0xef407788330ae9 0x3be01c895101b2 0x170c2eb8acf0bb5 0x1b6c01c895101de) (w 0x3be4a8804d001a 0x4be4358193025d 0x1abc4f786d917f9 0x2544026800d01de)) (q (w 0xdc4097820f00e2 0x270401c80fd053e 0x76a077c29f06e2 0xdc407784010ff2) (w 0xdc45e0829f06da 0x214c4c040ef853e 0xed408f83cb01c2 0xfec00683b1113e))) (q (q (w 0x144c42d80210552 0x206401c82d512a2 0x1ccc07c888b061a 0x3bc0bc832d1116) (w 0x3be07c829f06e2 0x273c3f982df1589 0x1d41b880fd12a2 0x3bc14f81790376)) (q (w 0x1e5c562412f85ae 0x7743e6820f92a2 0x3bc07e85c3025e 0x12a442f81348553) (w 0xc2c014819d0526 0x2240ed87f90092 0xaa407e807112a2 0xd241a680ef0376)))) (q (q (q (w 0xa7c1b683710802 0xaec060419d825e 0xb8c0cb429381ba 0x7744a8894d009a) (w 0x20b45af812f06e2 0x3bc0dd829f033a 0x21fc1e0419d81fa 0x25440f3800d158a)) (q (w 0xb8411d42bb9192 0xac15b86fd05bf 0x1cb4209830b031a 0x8c16f885e831b) (w 0x22020c6c18d009a 0xa1c15d818d0042 0x4bc0ee836d00e2 0x67419782a901de))) (q (q (w 0x63607e829f06e2 0xa1e35083f70f41 0xade07e812f16d1 0xadc15dc3f71701) (w 0x1c407e82a9031a 0x25441438ac4856f 0x1c40c682b703ba 0x3be15480ef025e)) (q (w 0xb3400f82bd0519 0x3e43998049052a 0x3bc06e89fd025f 0xcbc1b880fd0112) (w 0x171a077c29f033a 0xe34398418d9606 0xdca0cec0f906de 0x2ec4064428781de)))))) (q (q (q (q (q (w 0x1a0c56240338066 0xa3607c828c852b 0x215214fc0f90e25 0x3e43c642a981f2) (w 0xaf607c871e856f 0x1b9208ec0f90239 0x3e41e242cd81f2 0xcd607c895a85bf)) (q (w 0x13fa19dc0f90e5d 0x3e4417436381f2 0xda607c899c86cb 0x137a1b6c0f913b9) (w 0x3e429b436f81f2 0xea607c865286e3 0x110a1e0c0f90ef9 0x3e448043c581f2))) (q (q (w 0x100607c8b5c87b3 0x144a205c0f90e65 0x3e44a4440d81f2 0x4de07c8136881f) (w 0xb22208c0f90b9d 0x3e438842c981f2 0x112607c86b48887 0x22e2229c0f90bc1)) (q (w 0x3e422b448581f2 0x115e03480c281f3 0x131e61087ab0c71 0x34280847b1611) (w 0x110456244df8a06 0x15340c5825f0272 0x291c203845f0502 0x6842618341090e)))) (q (q (q (w 0x209cc3ed10a6 0xf9c20a8a5d03c6 0x291c2208ac50c92 0x9f40c18501090e) (w 0x62c12f827f04f6 0x60c28082690272 0x19c2000c0390342 0x3bc5e5418b895e)) (q (w 0x8542e441a18eca 0x20a20f1c27504e6 0x97e13b827909aa 0x9a613b82750749) (w 0x198413a82730429 0x9dc1398346842b 0x9a626d826884f7 0x172213ec9750551))) (q (q (w 0x2384338426984d2 0xa06078866684ff 0x9c2154c4b50ce1 0x19b40cf82650502) (w 0x192433882090b92 0x9cc36e42658bf6 0x1b74333428184ea 0xd841be8666868f)) (q (w 0x198c260827704e6 0xe960c9885e86c3 0xb541b2893502e5 0x9cc13f417382f2) (w 0x9fe334866d04f2 0xd1a203c6e70cd1 0xd1e336827504e6 0x21ac15244158cc2))))) (q (q (q (q (w 0x18c41a3866105aa 0x99426a80750602 0xb9408e42a584fe 0x64c0b3854502c2) (w 0x199424b836082c3 0x58431884db0ce2 0xd8613281e10326 0x192406082090721)) (q (w 0x19c41328a6702ca 0x13dc15283610ae2 0x64c51342a584fe 0x9fc237866104ca) (w 0x97c336846b0cd6 0x97e52082a5158a 0x8cc513892b027d 0x59c0b0848f0362))) (q (q (w 0x19ac330825f0c62 0x9e4562846b08de 0x9fc520866d04ee 0x125a12fc2a504ca) (w 0x97a132c19302c2 0x221c2d4425f8552 0x2dc05980c10c62 0xa040a542a58c92)) (q (w 0xaa6333825f0c2e 0x58e12f81630c2d 0x11ac2fd83e90cd5 0x97c30b816308e2) (w 0xa0433080f5080e 0x185c154863104ae 0x19c20b1c66704be 0x198c33681630966)))) (q (q (q (w 0x17ec0cf82a482c7 0x1724060827d0fb6 0xfd4051801b0166 0x254433082d710ca) (w 0x19b40b18179068e 0x185a00dc6670c92 0x58e1a3825f0296 0x19940b182690c61)) (q (w 0x11c4336401b8036 0x9dc13c848e82c7 0x9ec33842578036 0x2b3213dc4f90cc6) (w 0xe2c33142818486 0x9fc00d896b0972 0x58c134866505aa 0x9a62e482150c62))) (q (q (w 0xa960d082cd0ef5 0xb5400d83b107a6 0x9fc0f18661016e 0x193445a42a984d2) (w 0x9fc00d83478342 0x16a4128843686c3 0x172407886710dda 0x198c33286670c92)) (q (w 0xaa40f1866106c2 0x12419241e384d2 0x106c18581db0553 0x9fc0d0829d05b2) (w 0x3c452c436182d6 0xe2e33386490b92 0x198c25c81631589 0x9a44a8801b06c2))))))) (q (q (q (q (q (q (w 0x78c038838b0cc2 0x78e315801a82c7 0x10b4186889b0cd9 0x198c14e86fd03b6) (w 0x1404324895103c6 0x6ec13f81830cd6 0x172410a801b02c6 0x62e0c5801a82c7)) (q (w 0x1e2c3e8807111d1 0x95c22681b102a2 0x254413c82750316 0x185c32485c901e2) (w 0x17ec13f866704be 0x20b413d418b82c6 0x6ec0c584750cc2 0x4b4333801b0876))) (q (q (w 0x185c13f81630bf6 0x9e448e418b84be 0x6e27c801b04ee 0x1e2c038816911f5) (w 0x19242e480f10036 0x17ec12f86170cce 0x62c335827f02c6 0x13417e86608037)) (q (w 0x9cc0b487d10072 0x17ec12f861704ea 0x62c335827f02c6 0x3d420a401b8036) (w 0x6e12f86170036 0x11fa0b1c2cb0519 0x7f4321402b8056 0x78e09689868317)))) (q (q (q (w 0x85618081fb00e9 0x85212bc6c30b81 0x21c253421587f6 0x26842978b9d04bf) (w 0x78c223818b0b82 0x135403a8215025a 0x2dbc06b41e381ea 0x78c00680f509aa)) (q (w 0x8561d089a083c7 0xb54206884f07f5 0xc0427b800d16de 0x9a601c84d500ea) (w 0x1d4180846508c5 0x141c052826684e7 0x9140d2850b09f6 0x10c46a827102e2))) (q (q (w 0x127c33e844701c6 0x1f444278c1316b6 0x9a40b481fb07f6 0xb6c01c84f70b8a) (w 0x179460c80750602 0x135434185a50c76 0x257c52e41718036 0x5c40b5897a84d3)) (q (w 0x5c603a830105b6 0x2a4c51289b90239 0x10e4146416782ce 0xfd213ac46508a2) (w 0x114485427785aa 0x3fe07f88cc84f3 0xa3c14e85590011 0x215c014836484f7))))) (q (q (q (q (w 0x9fe0ee817906e2 0xb2e146844913bd 0xb2c232802b13e5 0x9fc015c1930872) (w 0xe8c1dd889484ff 0x244c35742cb8eea 0xa741bd829f024a 0x2142cc80091796)) (q (w 0x364314807100ee 0x60c56287f3030a 0x1dd2092c8930942 0x21452d41858736) (w 0xd863c3896a85fb 0xffa0f4c95103d1 0x27fc06a438b91a2 0x176c07481ad0d2a))) (q (q (w 0x1c41c589510cb6 0x166432d85db01d2 0x304a1c5c951010e 0xe2c1c8c30112fa) (w 0x42c0df8bac8717 0x7f443643a180ea 0xe841c5802b037e 0x113c45d84ee87ff)) (q (w 0xa7c24883510b32 0xd9435782cf051a 0x1b4c28d8857056e 0x196c1ff81ad1122) (w 0xe444a883a10716 0x34c09a43518742 0x2dc01483010ac2 0xd440b5823b0042)))) (q (q (q (w 0x8e42768458826b 0x5ac05b894305b6 0x102c4db42398602 0xe464a889d88717) (w 0xe442a4838b1131 0x16e40608551001a 0x176c11d80b10042 0xcbc0bc86a302d6)) (q (w 0xe2c2a443ff92a2 0x341a583910af2 0x842dc80c10aa2 0x8ec250865b0162) (w 0x2a1c2ed86a3045a 0x25441ff835102d6 0xdca09ac1350472 0x8e618583030552))) (q (q (w 0x64c232843901f1 0x1b4a07cc1610292 0xd4407c865b084a 0x2a3209ac1350362) (w 0x4d4069802500a2 0x2cfc180816b01f2 0x2e3c562405186a2 0x14423e80f992a2)) (q (w 0xe1a09ac951001a 0x254444b4149853a 0xd2e23d896a8553 0x1aba1a8c9510c55) (w 0xffe2ed839181e2 0x101e2ed854915bd 0x110a20ac22f0b71 0x23244b54425945e)))))) (q (q (q (q (q (w 0x11065e4896a885b 0x2352221c9510dc5 0x2544345444792a2 0x3444c80d6889b) (w 0x1a92227c9510bb6 0x6cc0f4445192a2 0x121e25d864308c7 0x124631484c90cb5)) (q (w 0x6b206ac95101a9 0x2544138405180a2 0x9be4a8826e84e3 0x35a06cc95101b1) (w 0x25440f540d792a2 0x9b64a8826c83d7 0x155a0f6c95103d9 0x254445244c392a2))) (q (q (w 0xe00d80028993 0x1442270c01b0a1d 0x6c29844e98036 0x13de00d850689db) (w 0x17f227fc951106d 0x2544006450392a2 0x72e00d81ca801b 0x202a1f1c95107c5)) (q (w 0x2544084450792a2 0x143e4a88b4c8213 0x19227dc01b09f5 0x254434740658036) (w 0xdfe4a8837e8a23 0x1c22289c9511679 0x2544482451992a2 0x20e4a880828a5f)))) (q (q (q (w 0x234a21ec9510879 0x25444e9453192a2 0x14e64a888ac8a6f 0x1b9a29dc95112b9) (w 0x25440ec454592a2 0x3ce4a880f283b3 0x1a1a2a3c9510f8d 0x254421f454d92a2)) (q (w 0x155e4a88914887f 0x9aa2b8c95111f9 0x25440eb426b8036 0x163e4a886d483af) (w 0xd72213c951084d 0x254414a435d92a2 0x8ae4a8822a852b 0x4e22cac95112d9))) (q (q (w 0x9f200dc01b12a2 0x25440f1413992a2 0x9f64a8889283c7 0x1142092c9510249) (w 0x16ce41885a983ce 0x25aa2e0c83108a1 0x1444b545c98a66 0x175605b83708b9f)) (q (w 0x7a22f0c07101a9 0x12142f745e38362 0x15e452c800d1372 0x1a042ed83ff01be) (w 0x2a1c16082d70a66 0x17541d980710a2e 0x5e432d86af016e 0xb060a585b281bf))))) (q (q (q (q (w 0xb021ffc41712d5 0x196a160c2f30342 0x16ce3578417986e 0xb0606f80510581) (w 0x7fc2fc8757134d 0x104c5c784b5037e 0xac299896b0da6 0xb0406f80510542)) (q (w 0x1b7c1ff41ff86ee 0xb0402881ff0536 0x4d20ffc0df06ee 0x16e40588a6703e6) (w 0x16cc35780df0596 0x4d634081ff06f6 0x1342ed81250019 0x320ffcb8f0676))) (q (q (w 0x7fc2d442c183ce 0x52c5c780510cb6 0x16cc06f813505e6 0xbcc0a581e6826b) (w 0x52c06f80510b82 0x15dc07c41e785e6 0x52c06f805110be 0x672165c1e705e6)) (q (w 0x6841658089009a 0x4d4179814b03ce 0x1b7c0b0853283cf 0x37c02880f88597) (w 0x173a028c1e70596 0x79c340847d01be 0x146028800d171e 0x176c2a480e901b1)))) (q (q (q (w 0x7f4043800d0b32 0x4d403881e700a2 0x1e9c00640518cb6 0x196c2ed80e903fa) (w 0x8e206fc0710b32 0x6ec0b582d90e4a 0x3bc14e81db0286 0x66a06fc05101be)) (q (w 0x5ac11240bb8176 0x3e625883d481d3 0x110a09ac4bb0c05 0x2914348419b8962) (w 0x8e623782fa844b 0x26f217dc4b3084d 0x11d44b543d58f32 0x37c378844087ff))) (q (q (w 0x79c0fe80f5010e 0xd1e1a381e681bf 0xd1c3788bc90ec5 0x79c0fe800d01ea) (w 0x3dc46440df81be 0x8440c40f78de2 0x1fcc20685970846 0x3de07b82d7025a)) (q (w 0x14e42bc840b10a1 0x126c00680a30bb6 0x301440f857483cf 0x18fc32b85b5027a) (w 0x126c00680b305e6 0x7f6055800c827b 0x7f408982430c8d 0x6a089c0090966))))))))) (q (q (q (q (q (q (q (q (w 0x19642e386510076 0xc34089801b8ad6 0x4f42b083070592 0x9c00482d7097a) (w 0x3040f384710042 0xbcc0a583310166 0xee0bc849b001a 0x25aa00dc4710035)) (q (w 0x3040f384710076 0x126c00683310166 0x169a01dc0f502f2 0xd2c2da4113845e) (w 0x12f44b5413d8b5a 0x4f4117863f08f6 0x8d44b5413d8012 0x34060813d09be))) (q (q (w 0x196c0e28130827b 0x15ac18c801a83cf 0x3441b1804906b6 0x19440f384bd0cae) (w 0x196c16b83f50012 0xbc15980588037 0xa2c08a840b0822 0x6c06e89fd0182)) (q (w 0xb5c1d9833107ea 0x4542058b508037 0x304208854b0b22 0xb5c1b141e781ba) (w 0x8be16b89e683fb 0x90c52e82110b79 0x47c4c98b470e7a 0xb3415c889f00de)))) (q (q (q (w 0xa642b083030fe6 0x134006813d108e 0x52c07a80390046 0x7f4024810505e6) (w 0x79c07e83f5045e 0xec41d983310036 0x159200dc36f05ae 0xec1b2801b0042)) (q (w 0x6ba00dc2d70036 0xd44004403b8c02 0x4f6077849881fb 0x11420d7c76b0605) (w 0xfcc15287e90b5e 0x22841d483b101de 0x3d416b83d3016e 0xf040d741e78036))) (q (q (w 0xec41aa80ef056e 0x6c16b85970766 0xc2415a8372835f 0x84625682b7052e) (w 0x213c108813d0755 0x840f3801b05ae 0x3dc4b5413d835e 0x2425c80f5094e)) (q (w 0x79c09e83ab01de 0xada077c2d70036 0x6bc01080ef0dd2 0x16bc4b540ef85ae) (w 0x1f441fd809d01ef 0x3bc0268363004e 0x6e16b80f50036 0x13416b884f0e51))))) (q (q (q (q (w 0x13416b83630036 0x13d42c680d4813b 0x70410b810307aa 0x102c07080170946) (w 0x28c00483070dd2 0x6c04680b70166 0x108c2068a611082 0x1cdc4e78027032e)) (q (w 0x5e16b804d013a 0x26403d826107c9 0x14c00483650662 0x1ba400b87f900aa) (w 0x6c0468307051e 0x13404e89cf14c2 0x14d43a7401785ae 0x11ac4b5405392d6))) (q (q (w 0x13400b836280ab 0x23342b3401785ae 0x25aa04cc6290c3e 0x10a42e8409d80ea) (w 0x8ac1de40e1801a 0x4f608a81fc81df 0x2d7c0d7caa90139 0xec415283fb081a)) (q (w 0x5c00682d707ea 0xc6400041e78036 0x62b386290c4e 0x98430480d90ba1) (w 0x27c4159806f00f6 0x2409e803906da 0x79c0fe801b011a 0xf2c15b83b30692)))) (q (q (q (w 0x158a037c2d70762 0x2108c5db119a 0x18340708211145e 0x341e5810500de) (w 0x4f40fe8049002e 0x79c2cb801b0012 0x616b83b1076a 0x262037c2110ba1)) (q (w 0x40378009084a 0x4f40f383b1076a 0xb5c00d81fd0092 0x4dc1e185f68003) (w 0x103422c8a6f07f6 0x4010802705ae 0x266559896a80df 0x6c04c849701c9))) (q (q (w 0x2aa41fe8001016e 0x26600b800d00de 0x2645af84970c35 0x405b806f07fa) (w 0x2db43d5406f8036 0x302070c5c50133 0xd92072c0010166 0x10341f8848f064e)) (q (w 0x177409a81b30bb2 0x170c3748017001a 0x1bc427801b0f0a 0x2dc2e2802105ae) (w 0x137c04c41358002 0x1e142e281350ac2 0x2dc01380170036 0x4010806f109e)))))) (q (q (q (q (q (w 0x14043d5401785ae 0x5c072894a8133 0x8416b884f0012 0xe8a00bc06f0002) (w 0x5c30f81358f1e 0x213c183830d01ca 0x6c000802100de 0x5e41d7400185ae)) (q (w 0x1343e883fa802f 0x35a00dc169144e 0x13b42a7406f8146 0xe406b40e582ae) (w 0x55e3a4896a827b 0x25aa0f3c79b12d5 0x1fb44b541fd88f2 0x1dc24342118976))) (q (q (w 0xcec004422f840e 0x121c29a823580e2 0x844362426193ae 0x8440a185c88423) (w 0x2460981bb0976 0x1452108c9d70a6a 0x1841a2806709ee 0x3ac048808f000a)) (q (w 0x20d428481eb0392 0x1a4a002c38900ee 0x296434080df017e 0xe4c4eb838901d6) (w 0x176c057818b001a 0x2eac2bb837e80c3 0x18402884450d26 0x176c05789d70316)))) (q (q (q (w 0x176c07584c90726 0xfc4434819280c3 0x23e0c9850480cf 0x241de806708b5) (w 0xb6414e87d10e02 0x171442d81690002 0x105c238800d05a6 0x24f42b0406793fa)) (q (w 0x416c80850e02 0xa3c14e800902d2 0x7141de885b09f2 0x11c4006806701e2) (w 0x19e4fe8049082e 0x3ec048c46f082d 0x29dc086406780ce 0x114187843e817f))) (q (q (w 0x3ae0428c0081bf 0x1a8a086c08d013d 0x15ca0c5c67508de 0x73c3f041c989fe) (w 0x14a44118228839f 0xa2e27f85788453 0x9aa14cc1b30ddd 0x10c06c42a589f6)) (q (w 0x193c057862e8087 0xa9c27b826a8567 0xe6417b82f90016 0x1ac146400b815a) (w 0xa9e2a3800c815b 0x25aa15ccaf512d5 0xadc43242c983ba 0xb5e0bc84830536))))) (q (q (q (q (w 0x68217bc47112b1 0xef20cec33b033a 0xa6c146430383b2 0xd162c986aa8663) (w 0x6540cb81450801 0x44608888b2868f 0x1aba1a4c52d0181 0x3ec113895908de)) (q (w 0xd2c04889588697 0x433780fb044e 0x24606080b30692 0x19bc04884af0039) (w 0xd2406080010166 0x6cc21881ec8123 0x143c1de80450976 0x27c0aa8071010e))) (q (q (w 0x6642428145001a 0xa3408e801300ae 0xd439081bb053e 0x5c034806b01f6) (w 0x2cc16d802505a2 0xf2c01782930002 0x27f4060859101ba 0x682048c091044e)) (q (w 0x215c14640b386f6 0x169407185c48527 0xb46144833281c7 0xac1998289063d) (w 0x954129811c8513 0xa244a0872084a7 0x3ec048879f061a 0x21c15682a1051e)))) (q (q (q (w 0x156c3cf42558b22 0xa2614780fb0122 0xd264908423094d 0xaa1a5c46f0a05) (w 0xbb414487210692 0x21c12a8375053e 0x95615682a10b22 0x16ca144c4b50039)) (q (w 0x64c14a834988de 0xa244a087211242 0x3ec186828f077a 0x30415682a10f3e) (w 0xbb418f42958122 0x9561568255052a 0xc4c3ae825309dd 0x267a14ac38705c2))) (q (q (w 0xa5400e83450a5e 0xde416881d9077a 0xbb4166801d0182 0xc0a14ac591053e) (w 0x9540488295010e 0x3ec1a48591003a 0xa861a480fa852b 0x25aa156c32f06e5)) (q (w 0x25841de82890542 0x95612a82950b22 0x12dc1de80870d79 0x151420b4289897e) (w 0x16440d083450512 0xa542a286ae852b 0xa7c0d083450512 0x16444fe831b0816))))))) (q (q (q (q (q (q (w 0x12c006425584aa 0xd1428c801c8513 0x11cc4db8720852b 0xd1412a89fd052a) (w 0xd1425881fc8543 0x7f615080fb003a 0x68400a84810669 0xa8606081fd0122)) (q (w 0x2e2168c55701f5 0xdd4199806b04a6 0x24406e808712ae 0xbb615089fd0182) (w 0x31405c80a30919 0xbc427380c88607 0x24c02c80250042 0x1ac199828d06ea))) (q (q (w 0x304017825501ba 0x24424082a113fa 0xbb41de830303fa 0xbc113809101ba) (w 0xbb615089fd0182 0xc0e02c801104a5 0x37406280b90042 0x304017809104aa)) (q (w 0x1c82062c2a113fa 0x8c0068561075a 0x6642428039004a 0x374049805f00b2) (w 0x68407d822704aa 0xbb44fe802f03fa 0x24e06080c500d2 0x4402f8145013d)))) (q (q (q (w 0x95406e809304a6 0x17e06089fd005e 0x474146817f163d 0x16402e80110026) (w 0x1ac02f84610042 0xbc15080c500d2 0x95406e80c113fa 0x334010809480bb)) (q (w 0x27f406080dd08c2 0x3041c7833480bf 0x304017825500be 0x30202fc05d13fa) (w 0x112c3904093866a 0x24c178845d08ca 0x27f4060802f044e 0x9402380fb001a))) (q (q (w 0x2443cf8255022a 0x27f41c6838f051a 0xbc02f830300ba 0x95406e80c113fa) (w 0x38c5ad405d8b22 0x1c8202fc68309aa 0x89c08884d90d2a 0x17602e805f0182)) (q (w 0x4c29280251661 0x2d400b83f505be 0x27f4060859101ba 0x54064401380ba) (w 0x374058838b005e 0x27f4009825100ba 0x1644233805d0182 0x944230405f8182))))) (q (q (q (q (w 0x454049c0150123 0xbc0588013005a 0xb6060805d13fa 0x1a603482490185) (w 0xf64035840b0125 0x443fe8059028a 0x4c0af8023023a 0x2c44fe802f00d2)) (q (w 0x37402e85910182 0x102c03583d88127 0x16402b825d028a 0xa5c14640578022) (w 0xcc00a806b025e 0x47412680c90186 0x24c016802500ae 0x2c4017805f00d2))) (q (q (w 0x164402e80dd0026 0x2c4a009c9fd0182 0x30402e824d0162 0xce11b805c805b) (w 0x15e060825100b9 0xca02fc08712ad 0x17406080b100ae 0xad402f80ee8067)) (q (w 0x4c4fe859101ba 0xbac048405788ee 0xf640358057051a 0x1c8403a8059028a) (w 0x5ac01187fd001a 0x474008803302ca 0x17406e80b100d2 0x4c4fe80c10b22)))) (q (q (q (w 0x3044fe802f005a 0x4e10381ea8023 0x8e1bb836906f1 0x8aa016cad70339) (w 0x2974006403380ea 0x166512800c80af 0x25aa02ec3230431 0x124401f405f8f26)) (q (w 0x24629d800c80d3 0x32049c1670019 0x1134004409582c2 0x30e3868698813f) (w 0x305c1be846b0d9d 0x3261cf8bfe818b 0x243c7883b0dad 0x127404185da81c7))) (q (q (w 0x30344b540ef8b8e 0x4be350896a822b 0x1a9c2de83bb036d 0x12cc27c87930c8e) (w 0x1e844b541458012 0x586121853082bf 0x25aa0b3c3470fc1 0xb1c30c41fd8c22)) (q (w 0xd7c1d14207810a 0x4b40e781668433 0x926281864682cf 0x59a129c01101f9) (w 0x2212ac071027a 0x97603880850056 0xad605782a181aa 0x2e62059c0b30011)))))) (q (q (q (q (q (w 0x15540b3425f84be 0xa7c03b859c858f 0x1322175c6b30992 0xdf440e42ed80e2) (w 0x8d601c82348607 0xb641c085a1017d 0xb8c3e843138326 0xa7411142e3809a)) (q (w 0xc7e259851e8447 0x190a171c29d05c5 0x18dc31986470696 0xf601e80d6868f) (w 0x25ac23789cd0af1 0xf6057803d095e 0x11a212ac2550991 0x954006434995ea))) (q (q (w 0xf434086850692 0x19da01ec311015e 0xf6057803d0392 0x3240dd8047101d) (w 0x6ec56b880e8393 0xa9a12ac8dd0192 0x95434085b70392 0x95625785568393)) (q (w 0x129a01ec1c90079 0x340048087025a 0x26841a489eb145a 0x1a9c3518699061e) (w 0xd1c01e83010cea 0xd3c1ae403d8602 0xc4627d850a8393 0xcf61a7833d0da5)))) (q (q (q (w 0xdd4199834d0171 0x77c0dc40b98202 0x119401b84ef019a 0x40405c829f071a) (w 0xbd41da84c30af2 0x1cf4038800912d6 0x121c29a8599047a 0x128411784350422)) (q (w 0xc04057834f0c52 0xde180833d0696 0x2e42b682a501fd 0xe140388481066a) (w 0x8f43da800906f6 0xbec04181e90b16 0x257c0d98299086a 0x19e42f486850c32))) (q (q (w 0x2bc1a780370d02 0xde180803d0392 0xdc33b85570d5d 0xde01e834f0602) (w 0xdc05cc18b12d5 0xde180803d069e 0xf61bd81a10c69 0x1e84066c3e90019)) (q (w 0x6e6321824908e2 0x72657784a315e1 0x6e601b81b90c6d 0x203a0efc13d0fe1) (w 0x2b5c4d542118096 0x15ec35381430376 0x8be0dc8037095e 0x11ac00683e90d9d))))) (q (q (q (q (w 0x926369851f08e2 0x113c064801b0375 0x12c163401b815e 0x1fc16283da854b) (w 0x297c52d80410772 0x26ac0048c1704c6 0x343f9850115ae 0x17c428f801b054a)) (q (w 0xc0405782f30d5e 0xdf40d080088037 0x15cc152c08306f6 0x722162c271034e) (w 0x84409682c50402 0x11c400680c90376 0xc04124801b0a9a 0x6e11781b9006e))) (q (q (w 0xea0dcc22f0a99 0x1343e8819502ba 0x1a840068211025a 0x6c35181b908e2) (w 0x2b5c130401b806e 0xdc31486430942 0x20c31c403b8036 0xdec28f815d893e)) (q (w 0xdc180809f0342 0x27e01d801b069e 0xcfa0aec03d02b9 0x8d406b41b98366) (w 0x6e4102853503d2 0x69c1378241047e 0x6e60d980af0826 0x18b400480e305f9)))) (q (q (q (w 0x38c17581a081c7 0x6e42be804b0e06 0x1afc2f9862d0d9e 0x27c238800d08d6) (w 0xd3c01d815d015e 0x38e18080370036 0x43c18c81a113f1 0x6e610487910916)) (q (w 0xbec059c0b30105 0x9c20e4c5670ae6 0x6e40e48211834e 0x1ac03641b9869e) (w 0x1d1c038840b0b46 0x1e3c1948a5b14c6 0x1e44087819d0012 0x2bc1008209120e))) (q (q (w 0x43c038846280d7 0x187a036c1a10676 0x2418182fd0106 0x6e4025806b00da) (w 0x340ae80af01c6 0xc0401d809f08e2 0xee00d834f006e 0x187417d82090165)) (q (w 0xec35386a30d32 0x6c1a780370602 0xb4201bc3910037 0x6c008857b0602) (w 0xfa43904037806e 0x94c238846b001a 0x1e8a01dc0f10d5e 0x89c01d83bd0f22)))))))) (q (q (q (q (q (q (w 0x4407880090602 0x192a00dc0370036 0xee18080378aae 0x672035c1c50a3d) (w 0x4f40ce406d8072 0xa642c480eb0012 0x193c328806b0c2a 0xee01d862f0566)) (q (w 0xc040f781c50ec5 0x1ae00d839d0cb6 0x440048c010ca1 0x2403583bd010a) (w 0xe7432d803b0022 0x6e00d864f0cbe 0x17201dc28b0d01 0x20e400687e1039e))) (q (q (w 0x190c2cc806100e2 0x1b4c5c786af0d46 0x34023816680bb 0x17404380619072) (w 0x1a045c78bab0076 0xee4eb86a30c86 0x344b5816f1529 0xad4299405d8ae2)) (q (w 0xec02e86290a3e 0x1a8c0d686430d02 0xb8410a403b8036 0x191c3f0878b02b2) (w 0x21c1d3406b825a 0xc3c1a4800d00d6 0x18cc32386390a56 0xe40b3406b89e2)))) (q (q (q (w 0xb0c41c82f9001a 0xac10c8008813f 0xfdc038809f0d9e 0x13e434286b3061e) (w 0x2ce1fb806a813f 0x474277817f11e9 0x8f40ac8323037a 0xf343f081cf0f16)) (q (w 0xc3c1a4800d025a 0x18426640e389e2 0x2cc038802b01c6 0x12cc004801509f2) (w 0x149a030c06b013e 0x2b5403181b509c2 0x59c006819f0e6a 0x1c038802b0cfe))) (q (q (w 0x17a413183f70072 0x27c259800900c2 0xd0a030c1e100d6 0xedc274853d0656) (w 0x1f436782c30a86 0x18b415d825d0102 0x1f043a884f10be6 0xdda031cb810f02)) (q (w 0xfdc038837b10f6 0xac31382c31342 0x18c25a83f700e2 0x1f043c087531702) (w 0x64c54a406180c2 0x1ae51689a080c7 0x1ac04388f302cd 0x564170891a80d7))))) (q (q (q (q (w 0x1ac03887e10f16 0x22541a4800d025a 0x1a9c34c8ba716d2 0x18627880610cea) (w 0x1ae5b783970efd 0x1741ab8063001a 0x11bc0308639061e 0x176030846f0a3e)) (q (w 0x14cc03ec0630019 0x1745e7896b08e2 0x87c03e405d80c2 0x19d431b80b906ae) (w 0x268202ec06100ba 0x97406a83c90016 0x18e4187855706ae 0x6c31d85e50c26))) (q (q (w 0x184237851f08de 0x2e00d803b00ba 0x14ca03ec51f0c65 0xc7430c807d0542) (w 0xec02e80610016 0x88406a400b8036 0xd5c12e807d888e 0x18dc353861d12d6)) (q (w 0x18402e800b0316 0x59a005c03b0036 0x1c4011403b80e2 0xa7413184c90072) (w 0x190c4eb8bab0d5e 0x1864d8846880bb 0xa741718081801a 0x3d432386390a56)))) (q (q (q (w 0x255c5bc408789f2 0xed40808553006a 0x15fc22481b700f2 0xac3818009028a) (w 0x2c2c03880390afa 0x18c006828507f2 0x17404384f90d66 0x68201ac01b0016)) (q (w 0x12cc00480798292 0x2c00d8193006a 0xc5c219889a806b 0x90411f826b0a16) (w 0x1fc0cf877709ee 0x59c004800d036e 0x1c401c80070676 0x17cc359828507f2))) (q (q (w 0x17404384f90d7e 0x32c2d840078016 0x8f41218029003e 0xd4c01c8777109e) (w 0xb34375840b04c6 0x34186819f07ce 0x240d082e30446 0x21c01a80070966)) (q (w 0x1a62003c00b00ba 0x2e9c14e82e30102 0x13e400386a70d46 0x1662003c00b01ea) (w 0x10140a7807117ca 0xce430384c90552 0x4ac34480090926 0x11fc05f884f026e)))))) (q (q (q (q (q (w 0x154c16c881b0b42 0x35200fc6af0326 0x2644eb804d0076 0x190c4eb801f0d96) (w 0x18c153401f81ea 0x3d40af403581ea 0x8042f087e08077 0x2435680c50106)) (q (w 0x3d44b582e308d6 0xd401d80af054e 0x2c07a801b003e 0xd4351401f800e) (w 0x2c07a801b025e 0x222003c01f000e 0x7e025833b033a 0x18b201ac8c703bd))) (q (q (w 0xc3418d83e705d6 0xd400f800d0446 0x1d4c0d08b8f0f82 0x2c5c08b69015e) (w 0x61406a401f800e 0xf40ae825d006b 0x2c30986430c72 0xee00d801f000e)) (q (w 0x6c00382b50c51 0x289c005403d8076 0x20a026c01b0326 0x3202ec61f0f1e) (w 0x136c01e804d1262 0x57a01dc01f0076 0xf601d8357003e 0x1361fb807103fd)))) (q (q (q (w 0x1abc02684910011 0xec1ab80070016 0x147a026c03d015e 0x206367807f88d6) (w 0x1ab2016c02d120d 0xdec016808300aa 0x1d3c28f402d8342 0x1fc35640878412)) (q (w 0x24043805d05f6 0x2c0268081005a 0xec1ab801f000e 0x1f417d402d807a) (w 0x1a6403c803b8012 0x1a8c31b819304ba 0xd5c097403d8d4e 0x7c016861d007a))) (q (q (w 0x1e00d800b000e 0x18bc327883901a1 0x1074325846f0a7e 0x1942005c0070cb6) (w 0x98c01c833b05da 0x7c18f8008803f 0x18bc159864f038a 0x2c003865b0cbe)) (q (w 0x193c00d82b48017 0x1c00586150c5e 0x7c03f8658803f 0x18bc32d800b0f7e) (w 0x89c003c0070c9e 0x1abc3c985568017 0x7e078801101f6 0xbc04587fb08ad))))) (q (q (q (q (w 0x1f440b38485004e 0x7a013c12d032a 0x1e7c003800b09b6 0x2b4050400b800e) (w 0x11240c98607130a 0xb618d8030803f 0x18c3578793054d 0x1c078801b0022)) (q (w 0x9a018c00b01ea 0x154390403d8096 0x443578793009b 0x2c07a800701e2) (w 0x47c21040318062 0x11c40068707003e 0x27f4357879112d6 0x30406e85910222))) (q (q (w 0x1d4c00580f10036 0x440048031077a 0x134357400b800e 0xd5c008875301e2) (w 0x2e00380310016 0x12cc32d841d006d 0x44004800b0cbe 0x4ac1894031800e)) (q (w 0x4406e802d003e 0x7e4fe85910182 0x9ec01c87410579 0x7c1de808501b6) (w 0x64c4fe865106fa 0x2c32f82b30036 0xc400380110012 0x6c02a86588037)))) (q (q (q (w 0x107432f865b0966 0x1c00880090016 0x2e12a8646800f 0xf2200dc6430c66) (w 0x1a0c2d2801f817a 0x6c298864303c6 0x6e32186330c72 0x142c00f84fb0991)) (q (w 0x9c41238245034a 0x1a0c2d2801f888e 0x6c309849f0016 0x18e432385e50c76) (w 0x16f2005c6430c66 0x1b4c298824314e6 0xb653989fe8037 0x17842534031800e))) (q (w 0xc42b8800d025a 0x155c257800b09aa 0x1354003801b095e 0x29cc39e401b8016) (w 0x1c314802d086a 0x135400d834f0aae 0x1b8016 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1794255),(1,218255339962374),(2,2454463745209640879750179838984217),(3,127008224264223),(4,1753174),(5,571990564692262585521014046751),(6,1425454),(7,932347938948333688),(8,1761313),(9,4353724365610353369110),(10,995415378846400626),(11,990912328974418034),(12,128658296397888),(13,4766938247422834812220822117416991),(14,983073),(15,1349348908758268500905572342088370254193614877),(17,968387732626915470),(19,571992982433491618548195401870),(21,1058472920454709362),(22,1058466321438474267),(25,128650578870327),(26,37178048031376093525303318),(29,35559303338612309180262205563567595542),(30,571992983318971371129811476625),(31,7651319838),(33,355801964828868615),(39,128657491681403),(40,118210050277488),(41,579410949011887460852303126554),(42,67078129066091),(43,783688461931970592),(44,842268248410013742),(45,102816082419832),(47,117655932354656),(48,34397790610130165003265688796475547680),(49,1058472918307430514),(50,4206118886174890352646),(51,1058472913474953249),(52,55010331154578620898009114),(53,18818907717376540521672035279025914819090514829343),(54,1040449725315358735),(55,85214298890254),(57,1035945575864393792),(58,15704481907),(61,117659959230487),(65,302093037066712476841127903264),(71,8671010161618616500338),(72,8670811923511693918240),(73,1058448727105191982),(74,1058472918575366190),(75,55616786528941771532173456),(77,128655343706176),(78,128650780237934),(85,508942496047685664),(93,981886975428763675),(96,1277985),(97,981886979790856219),(100,8523413677836462317683),(102,1058472919918108718),(104,127005874454574),(105,8671005645374336917646),(106,17594266632214),(107,17594266632206),(108,17594266599438),(111,4442367672172428807261993669230623),(112,1053944575305826334),(114,297137347494842347175700660264),(115,10201727009),(116,129208119943282),(118,8486344543255389225080),(119,55010626329497700829233182),(121,100063746310240),(122,13893034107),(123,126452025417838),(124,4464575989931483717654),(125,13825064993),(126,117655932395630),(127,508960090381361169),(129,128654806835287),(131,914292853273387022),(132,737845512785097024938428432422),(133,15704932475),(134,65289890294415920855195784),(135,119309226369078),(136,119859250683937),(137,5755672413811272572942),(138,1035930177064845370),(139,1058445429979807910),(140,47834125041696),(141,126458467835994),(142,12081004712),(145,129204428857489),(146,4198909435006787090463625127919647),(147,8670811988390866919538),(152,113811735363694),(153,69822255308818908762226718),(154,7896026172011552620576),(156,547234484875516184432147161114),(159,124807254859944),(161,1040455773166624883),(165,102816619053134),(166,83569393999902),(169,102816284008621),(171,126458199490670),(173,986406528108871734),(176,69822218100018308515627037),(177,1058462474557808840),(184,118205755318287),(185,1058466323385409650),(186,549505682375368751),(187,680069384403935246),(188,120410953375858),(189,100617462112370),(192,102816485367922),(195,128651048697920),(196,4058499894839557218318),(198,100059584921630),(199,15436537920),(201,129208120270962),(205,4464575984431777832985),(208,127008090284239),(209,129208053096635),(214,119859250684016),(215,1053968764561678383),(221,15705333875),(223,102816619585650),(225,127006882013353),(229,299617157025066729637415583816),(230,11745468561),(232,69823841746828046554751146),(234,1040455772025569327),(235,128650981564526),(236,67078330368055),(237,13960339654),(238,15705260155),(242,4390617853758443618327),(243,113257885909022),(244,531455546046693398),(245,531455546046595094),(246,531454995955236886),(248,55011733111627424404602905),(249,842273745968218226),(251,70730203781850436070662176),(252,360331405596942367),(253,129207784661167),(254,126452025442368),(259,581898014753630906328421752855),(261,12215058489),(262,4464621008333423632416),(263,67077591719966),(264,508942495779127313),(265,977343248056573984),(271,304567404733485990960005644319),(274,8486430115491096485970),(275,12482723873),(276,3549773292486901275267282929860634),(277,67077927714871),(278,118211795632242),(284,508950743660150798),(299,1035930181158527091),(300,544971292731113504),(301,508942495175229478),(302,8671010108833265868823),(303,4361228152303097585893918357790798),(305,409860003831472142),(306,71032915284528045936205938),(307,247715573772009494),(308,62266394833945875982966816),(310,35738154893344),(312,35737886392352),(313,112711351361651),(314,8744815155061682692210),(315,8670956121173276180594),(316,5571272530368129138719),(317,8523328116583991533599),(318,126452025442351),(319,1040449721489907826),(320,4501298320399858393117),(321,1017933926738837618),(323,972895730905170071),(324,113809185431598),(326,14228750536),(329,968390482211733654),(330,126452025376801),(335,119311441690777),(337,1035947769250824282),(338,38385657139171345671491877038555856928),(342,972895731307823218),(343,127008157278374),(344,1049459124130234482),(347,14832853192),(348,113257885909039),(351,15436013623),(352,1035941726299537454),(356,128657491148910),(357,927844339320504431),(361,842269347316768798),(363,1040451924943102066),(366,8043483012865754128398),(367,121510733349021),(369,1040449725315604655),(370,1040455770481967273),(371,1053962171786944566),(372,292764214429425678),(375,927784406339469326),(379,531487985532100655),(381,302093943761077187263253110816),(383,1035930177064779834),(384,14630740083),(386,128658296397920),(392,247604632505755320172889235479),(400,14027440272),(402,119311039037584),(407,118211795902578),(408,1040449725651321031),(410,14832697501),(411,117661972979827),(412,16443416690),(418,15435874337),(420,4178478472296005184516548727267360),(423,12214788211),(427,128657491705979),(430,927843786007953466),(432,1053955570690605120),(434,120410617757896),(435,531473140380385302),(437,134704066871402),(440,986406526230118514),(449,117655731068992),(453,129206845038737),(462,7986896960),(464,128655142379632),(465,53332220182560),(466,71032915266509249380204658),(478,12214255649),(479,963800558974787598),(482,69823546729544850863652978),(484,508960090381475872),(487,128656685858927),(490,128655075262494),(491,1035927977369919527),(494,292751570045681678),(495,391843406298734606),(496,463918595744325646),(497,391830761847857166),(499,299617459219596615550576746528),(501,247715023881977881),(502,508960090112655377),(503,117661570089014),(509,15436898419),(510,15705358563),(511,67078129016911),(513,16443400371),(515,7600878275079006707744),(516,15436537976),(517,116562259992721),(518,129207784661199),(519,824257699667894444),(522,5755888586593386356750),(524,2914833287466285522969),(525,129206509478058),(526,119859250683968),(530,581898014790398278840720031775),(533,14362542169),(534,128658296488054),(539,129205234262173),(540,124259244089458),(542,819738699427610656),(543,542281209871170356056636514318),(547,544971293066715168),(548,1058472920589369458),(553,102816619552882),(554,963800558974787610),(560,990895282450432033),(563,968391028410359922),(564,2474753587291223978450729214271520),(578,98967926202513),(586,1058466873409724530),(587,8338914727845095194738),(590,12214280222),(591,102266795671609),(592,12214730809),(593,12148154512),(594,126454038265912),(596,842273197621723251),(597,432381302113951776),(611,1053944575305826400),(612,436866758121570326),(613,1099002568590942322),(615,6715123785325451935774),(616,927837185045168150),(617,113256140496911),(622,14610375311811408511034),(625,842273197487636595),(638,846779546565165170),(640,11677851755),(643,544983387358937113),(646,510086307918688286936800813088),(648,355801964828868625),(649,436899193714614286),(651,120410953048178),(652,67078330368103),(653,986407080079573106),(654,113811198918822),(656,292188005004832083848032673817),(657,11031603344631304355874),(664,8523219982912391184416),(665,15705161839),(666,391843406298734618),(667,67078330368087),(671,100063746310208),(672,129207382007965),(674,67078129066087),(675,67078129066031),(676,113257214238735),(680,1058448728514674830),(683,67078129066063),(684,396364600662482975),(686,963872580207853600),(687,120410617389210),(692,128657491189824),(695,117657408823312),(696,67078128787503),(701,14362271859),(705,8375353294700285845542),(711,100063746351214),(712,1245217),(714,117659958984814),(717,4538444013425616412704),(727,15436013683),(729,917537),(731,113257684557902),(733,6863017558368448749683),(740,128656685875318),(750,102262836715550),(753,806209208243904534),(757,63229301415995),(762,63173938059685388611739663),(764,103366643867762),(767,842273747041992818),(770,927841585306673206),(771,1058473471284396146),(773,113261912383542),(775,120960977657970),(776,15435948096),(781,126458199982199),(794,117660227149882),(800,1053955574985515066),(802,842273197286178931),(833,10537099379),(843,8486344547653704138866),(862,968391028141899890),(865,15436537953),(867,8043618185731868467257),(879,15436726383),(880,7600409874877156548640),(888,15436464239),(889,7600878256385832640544),(890,113812741693455),(891,113256207884318),(892,113256207884352),(893,70728875710867016419557407),(897,1058459725644046478),(899,1058459725644292241),(912,15704342561),(913,119859250684024),(915,79171347423262),(924,981870488190722141),(925,126458199482487),(926,85769423659067),(929,83567246254110),(930,15435948139),(934,4353683833214512390166),(935,128655075172406),(937,14362787959),(938,15436529783),(940,1035946125889749142),(941,7932924208287813410846),(945,67078129041455),(950,4464643552723061112888),(959,4169401060405050613791),(960,113261912449102),(961,117659958960192),(964,995357646566055968),(967,117659958714422),(968,12214599737),(969,14362271840),(970,14362271774),(971,7986405406),(973,13825335326),(974,13825335360),(975,14630469665),(978,981886983817388059),(982,3793251339715486237786613404139551),(986,927827290380279867),(988,950324398467506198),(989,1062978718233223343),(991,12214788160),(992,12214788192),(996,968388282987126926),(997,124807925784691),(1000,1040432130981970062),(1002,8486340029205837258813),(1004,4353895519991332724758),(1009,116560246309013),(1013,4058499894839288782862),(1015,1035930179346415643),(1017,15704899695),(1019,126456051916854),(1020,14295900304),(1026,8043618185727237677083),(1027,15436013632),(1032,83567246254135),(1033,1053944579064004651),(1034,1058470169864003759),(1035,15772434587),(1037,15772434575),(1038,819707914578296858),(1042,4169459615996366561327),(1045,71032730740470035249758256),(1055,103915594293390),(1056,96218677321870),(1058,981851246938669120),(1060,128656685785135),(1061,972895730905194646),(1063,1040449725315760270),(1064,13960339611),(1065,53332488618016),(1067,118211594494102),(1069,129206509420719),(1074,14765744338),(1081,1035947773546389627),(1082,4169256927623446388768),(1086,119311374598343),(1090,129207314784410),(1092,553978492321464352),(1094,6715263390866586460175),(1095,927841582420713487),(1101,508963937866752047),(1105,294663884419202946561789394975),(1119,129207784661197),(1120,129207784562893),(1123,113812809629815),(1124,15705358447),(1125,26297051454946046162239519),(1132,4464503914743112024095),(1137,4169256924873861890073),(1139,103366643802266),(1143,819740898450939932),(1144,355810761995763743),(1157,680079280008585230),(1173,113811198918825),(1175,549504033107746863),(1176,549504033309073455),(1185,129207382007995),(1189,698105774689484831),(1196,64878904459323),(1199,113261912113209),(1201,824258249557745814),(1205,8188248174),(1209,680086977596620831),(1217,129207784521915),(1227,1035927981598785678),(1232,508960090113040416),(1233,127008023118031),(1237,1058472920455176334),(1243,129206576603281),(1244,102816485294234),(1250,120409073991837),(1252,1040428282691272873),(1255,113813011087535),(1259,981886980864598043),(1266,4169459592354651783182),(1268,129208119345182),(1269,544988887064903712),(1273,129207784546474),(1274,129200737411102),(1275,544988887400505376),(1277,396364601467789343),(1278,1179681),(1280,113253993013263),(1283,96768768688283),(1284,846779546095444138),(1293,101716571013289),(1315,508963937866612783),(1316,842269349196734606),(1320,4464621025927757422624),(1323,7600567518458448183328),(1324,355810211233259542),(1326,508942495779250208),(1327,436899747497443360),(1331,12550791325),(1336,8634098664021563957402),(1337,15772377245),(1341,111613048217770),(1342,1058449279075877039),(1350,103366643761295),(1351,968374535332282392),(1354,127008761110703),(1363,8486430115490425069607),(1364,128658296397871),(1366,4058499894839288782865),(1369,128655343706227),(1377,1035927977906790439),(1385,4464580493531110973495),(1400,6863017558368784269427),(1402,13825335343),(1453,102262836715584),(1455,126456051982451),(1459,1053955574985613390),(1460,119858982215770),(1461,128655343706232),(1462,128655343706142),(1463,927843781712404495),(1465,1053944579600900150),(1469,119859250683934),(1479,12214788208),(1481,981886985562972214),(1488,15436046432),(1498,126456320417850),(1502,79172824096784),(1507,7986897008),(1512,968390482211307670),(1528,837748703783444496),(1531,981886983012835344),(1542,126456320352314),(1543,15435948128),(1547,14362214489),(1548,102262836756595),(1552,128655343706208),(1557,15436021871),(1560,4464621008332886638617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561523 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a141be825f0011 0x2bc42dd81168063 0x4b401880830402 0x16aa018c5b70d02) (w 0x6cc26a828114e6 0xbdc00680310c32 0x1c00d86810b6e 0x3200dc00b09aa)) (q (w 0x12bc4ac40318192 0x1abc359867708de 0x20aa005c00b0036 0x2dbc00dc19f020e) (w 0xe8a01bc46f061e 0x3403182650c6a 0x18e4321830f006e 0xde0058193000e))) (q (q (w 0x14d2026c4b30ae1 0x6a02ec4470442 0x6e02286d3061e 0x35a03cc4390789) (w 0x24026821f005a 0x64c45f844900f2 0x18c0068045000e 0x18c0068af50036)) (q (w 0xb601b800b0326 0x11bc00d81fb0019 0x23a00dc1930da6 0x241be87530f72) (w 0x6c0038193092e 0x125c0048207000e 0x2c0c98007005a 0x1e4c485802a8037)))) (q (q (q (w 0x34022821f0a8e 0x22016c6af00c6 0x187c24b855700ba 0x1acc357802d0f82) (w 0x64c00380370036 0x205c158401b8016 0xac14181f50c0e 0x29cc3da402d8326)) (q (w 0x1c31986810a62 0x97401d40378036 0x1a0401b8619092e 0x6c31986850cee) (w 0x2e003800b0326 0x2a00dc9f70011 0x25aa005c0070002 0x196c2378b5b073a))) (q (q (w 0x2201bc00b0c96 0x1c016803b8232 0xdc00586510df2 0xb424b803a805b) (w 0x1c37c80370326 0x1c000800b0ca2 0xb602e896a8017 0x1c2a083cb0181)) (q (w 0x191a005c00b0182 0x1144f2403782c2 0x3434286d31026 0x6ec06481d70077) (w 0x2c03a858f0016 0xd82026c00b0a66 0x2c03a804d073a 0x1760a180fc809b))))) (q (q (q (q (w 0x18e367846b0da5 0x13600380010099 0x15bc0808047004d 0x241af842b0a22) (w 0xf2c30789a112d6 0x1b4c01d80370b7a 0x1340038685079e 0x2c3598b6b003a)) (q (w 0xb5a013c0070002 0x1e2430740378426 0x155c34286b30ea6 0x13400386850da6) (w 0x9c0058b6b003a 0x9c0008006804f 0x3428b87d0804f 0x5e421f803916de))) (q (q (w 0xc3c2ae86410c66 0x2c31986390c86 0x215a01dc007009a 0x5e443282df12e6) (w 0xf0c15783c4808f 0x5e443283c7056e 0x2d9c4d083a080f3 0x24259837d12d6)) (q (w 0x1f6299812d00f2 0x11421f830f0829 0x1ed443a868080ff 0x219203fc53300fe) (w 0x5e403f81790796 0x20625985c880ff 0x2045b3821f0741 0x1f4006807f0012)))) (q (q (q (w 0x9c026800b000e 0x1e402f407d8076 0x67c0c4405f825a 0x3203cc4d302aa) (w 0x1ab4357807900be 0xec299807d1842 0xee026800b000e 0x3c43c98475098d)) (q (w 0xec008872101f6 0x1c40f4403b8016 0x764085827f0362 0xc3c01b855c80bf) (w 0x13400386330c86 0x12d4104805e806f 0xb41f7405f82b6 0xdc02f80090ea6))) (q (q (w 0xec013804d000e 0x3ca013c00b0a66 0x2c29980271842 0x13641ff40278076) (w 0x89c39080fb0ea6 0x2c01d80270022 0xb629b8008804f 0x9e0038001004d)) (q (w 0xde1ac81d30381 0x1c02680470225 0x344500864b0c5e 0x26c32f802d004e) (w 0x344005865908ee 0x5d4004402d804e 0x26c32f802d0022 0x9c32c80d108ee)))))) (q (q (q (q (q (w 0xb600380010016 0x1efc005809b06c1 0x1c0008027005a 0x9e04d896a800f) (w 0x452016c00701ed 0xee18080070b5e 0x8a2016c3010059 0x1fdc0d982630072)) (q (w 0x2bc37883010d86 0xb46158c0f0236 0x25aa016c0070076 0x7a01dc5af1832) (w 0x169412b8613093e 0x16bc319896b0d06 0x190c2f2863b0076 0xb41fd840d000e))) (q (q (w 0x1c2d78959000e 0x7c4ac8638803f 0x1b7a00fc0070b5e 0xb400f803b8002) (w 0x232404e401f800e 0x1c2d7801f005b 0x1c5ad80f6803f 0x1c3084047803e)) (q (w 0xbfa00fc01f008e 0x2bc1514047800e 0x55a026c007008e 0x28c2de83cb002e) (w 0x157c3f7405f814e 0x28c39d84b102f2 0x134023805f12d6 0x18ca026c01f000e)))) (q (q (q (w 0x5202fc0f50efe 0x1e623383570716 0x119c1e4838b0c65 0x1407f858717ee) (w 0x7c02f8613093e 0x179405d835709e2 0x1e9431b839b13ae 0x1c8c00d804d0e46)) (q (w 0x18e402686370736 0x1c36180c28037 0x17c223880480bf 0x13400d82210e46) (w 0x18cc02180028037 0xff421d827709ba 0x169405286c3092e 0xdc42af80710c72))) (q (q (w 0x1794051839302f2 0x190c52886388007 0xc00480f50c66 0x7c026801b0c8e) (w 0x2b4c31c4043800e 0x10c3098643085e 0x191c31f80030012 0x13400d801f000e)) (q (w 0x10e3618ba08007 0x1f6026805f800e 0x1a1203fc8ef1111 0x18b416a80850fb2) (w 0x20627886c916d6 0x892041c60513d5 0x111c313408786fa 0x187a043c08705aa))))) (q (q (q (q (w 0x2404080870b36 0x157c1d88017064e 0x88403e807f0796 0x6c00184d9014e) (w 0x7c00380a3009a 0x18cc187806a8007 0x69c0918bf6802f 0x5c138800d0332)) (q (w 0x2e8432183570c6e 0x161c1f58004802f 0x26da002c6470bca 0x1e41e8832f0272) (w 0x1f24146401b86ae 0xdc116404d8816 0x6c026832f0672 0xd5c383804b053e))) (q (q (w 0x11541088bf700ae 0x5c31c8613000a 0x2ed4021849f0c86 0x1c023801f0006) (w 0x5e3aa896a800b 0x1aaa00dc0070812 0x1c4b584b10d86 0x6e00380170036)) (q (w 0x7a201bc17b12c5 0x8fc12081a50622 0x13c42238271043a 0x6b426d869b0bda) (w 0x21cc5c986c70e46 0x16002801b000e 0x6a021c2cf06c9 0xed424a404780be)))) (q (q (q (w 0x10c14f404b8792 0x35403887588087 0x352026c2f302f2 0x1340048057840e) (w 0x11c001800705e6 0x162a026c01f000a 0x1dc28d88570086 0x56c0b980d500e2)) (q (w 0x7c02b404382f2 0x13402180090002 0x7c00280470006 0x2dcc24b84548087) (w 0x6c023804307fa 0x7c0038003000a 0xc0038c0c8007 0x10e14b8162800b))) (q (q (w 0x1f52023c6c3181d 0x13ba026c73d08da 0x265c14b8275066a 0x35c03880390046) (w 0x8f4026836b01aa 0x1d1437886df04da 0x1fdc10480af1192 0x2417d80688047)) (q (w 0x30ac2798c0f0046 0xc00387f7003e 0x11c08d8005015e 0xa002c0070006) (w 0xe00280070076 0x1614f884b0519 0xc403841d03f9 0x12c0044023800e))))))) (q (q (q (q (q (q (w 0x192c32d86f913d6 0x1944011865f003e 0x7e01180010006 0x201c00f8019004d) (w 0xa52001c0070006 0x660018111000e 0xc0788ba10035 0x1c0788c0f000e)) (q (w 0x3e432b401b8006 0x33c11c401f8c96 0x1cc32d86f9003e 0x197c32880070c96) (w 0xc00880090036 0x6c30880190002 0x6941384003800e 0x7342074007840a))) (q (q (w 0xcb41984019890a 0xe8a00dc37506ee 0x9ec00fc0d90dea 0x9e14f801a8047) (w 0x1a1201dc85b0019 0x1c82023c6d308de 0x4041404b8a02 0x71c032404d8012)) (q (w 0x48402081ed03d6 0x15e10983768083 0xa5c14f82870009 0x230421c8005851a) (w 0x1963cb81e680bf 0x32034c1690019 0x65c006406b8322 0x1e60b2800c80e7)))) (q (q (q (w 0x1bc203ec12d0019 0x4a4006407f8306 0x21e0d5800c8103 0x1fca045c1a90019) (w 0x20fc006408f8306 0x26e420800c8133 0x3204ec7bb0019 0x2724006409f8952)) (q (w 0x296504800c8143 0x32053ca070019 0x154400640ad9436 0x2ce473800c815f) (w 0x3205cc1830be9 0x2a5400640bb82a6 0x2fe495800c817b 0x32061c18309a1))) (q (q (w 0x273c00640c59492 0x32e091800c8193 0x32067c8150019 0xb4c00640d194fa) (w 0x36e28e800c81ab 0x32071c1830d2d 0x49c00640eb85ca 0x3ce0e8800c81e3)) (q (w 0x32076c0ed0019 0x114c006405b80b6 0x3e007800c81f3 0x3207eca670019) (w 0x60c1d240ff8266 0x34e069800c8203 0x12a083c2cb0019 0xb8c006404b8306))))) (q (q (q (q (w 0x6600c800c8223 0x22006c03d0019 0x17ac2e2403d8022 0xf2c2cf411388da) (w 0x173422384950486 0x2dec3b6837d007a 0xafc2ed81130a8a 0x175c2ef85d10b8a)) (q (w 0x784001849d0b8e 0x45635e80048227 0x45e2eb846d0bb5 0x109208cc94b0011) (w 0x171208dc5350146 0xdf4077411f8016 0xea077c5df0ba2 0x3bc004403b853a))) (q (q (w 0x2c3cb811f09aa 0x44c01d81e10226 0x69c0658bf08077 0x190c1ae82710332) (w 0x192065c62f093e 0x32c26a81130016 0x44c00587970076 0x19c4b5403b83c2)) (q (w 0x177401d87970ba2 0x151a01dc1130016 0xec3cb85db0bba 0x27a201dc1130016) (w 0x2e01d81130016 0xee1b3828f03a9 0xdda032ca570cb5 0x1ab2033c37b051e)))) (q (q (q (w 0x1962065c46b05f6 0xcda077c65b08d6 0xf2c2af80c7069a 0x2324001820e818f) (w 0xc0058b6d0016 0x1e5c00581868227 0xa94356411f8006 0x14cc031846b0412)) (q (w 0x1e5c005811f12d6 0x176a031c1130006 0x152031c0630006 0x18c39080030f2e) (w 0x2db400185db0016 0x17aa005c00b0006 0xc2eb85c5022e 0x18e2d7842c80ab))) (q (q (w 0x175c2ef80f50a31 0xc00585c3007e 0x3342e1403f80aa 0x15601f80030016) (w 0xc4066c74f0b1d 0x2c02a8ab30376 0x80407f4055807e 0x1e544f582a50e4e)) (q (w 0x171c2e881110012 0x170c2ed8b6d0bbe 0xc01f805513d2 0x3406040558016) (w 0xef400880dd13fa 0x3602a803f0016 0x3d44fa89310bb5 0x171c005800d0b86)))))) (q (q (q (q (q (w 0x176a02ac0030bbe 0x1e542e8829d00c2 0x170c07a85df12d6 0x3402a85d908ee) (w 0xc2e3800b007e 0x3d42a3800c807f 0x443ca800b0b86 0xc2ed8003007e)) (q (w 0x17744fa896a801b 0x3400185df0f36 0x17444f486c2807f 0xfc00580030b86) (w 0x2c00185c2807f 0x1861a485de80ab 0xc2e340ff861e 0x174401886c28223))) (q (q (w 0xfc0dd80550006 0x176c2e8830f00c2 0x2acc08880030b96 0x158a018c00d007e) (w 0x84454780370032 0x171c2628389029a 0x177c4f5800912d6 0x172c2ed8b6d061e)) (q (w 0x17444d0800d0a66 0xc402a85cb0bb6 0x66001800d007e 0x176c2e88b6d01fd) (w 0x6400185c70b96 0x4d200cc00d007e 0x1e3c4d040318c0a 0x1b0c2e840378c32)))) (q (q (q (w 0x6400583bd007f 0x25644f4400b8006 0x38400685c50f36 0x1e6c00c80110f2a) (w 0xe005800d0006 0x5c406b400b8436 0x661608002801b 0xb202ac1a30005)) (q (w 0x27c001406196be 0x3860c08002813f 0xa07fc24b0005 0x2dc001411182d6) (w 0x2d605a8002816f 0xa089c2310005 0x8cc00140b18162 0x47e11b8002822f))) (q (q (w 0xa091c2510005 0x6fc00141278476 0x1e603c80028253 0xa095c24f0005) (w 0x250c001412d849a 0x4ce21b8002825f 0xa04ec09d0005 0x2bc00140a5814a)) (q (w 0x16602c8002815f 0xa09ac9c50005 0x29ec00140b38166 0x4e627e8002826f) (w 0xa084c00b0211 0x31400140bb8176 0x4f62fc8002818b 0xa0a2c9830005))))) (q (q (q (q (w 0x33c00141498bfe 0x3460688002819f 0xa048c0910005 0x4fc001414b8296) (w 0x5360f98002827f 0xa0a7c6450005 0x138c00141538f5a 0x35606a800282ab)) (q (w 0xa0acca8d0005 0x3c400140e381c6 0x3a6074800281e3 0xa079c0f30005) (w 0x26e400140ed81da 0x16e02d800282bb 0xa07cc0f90005 0x3f4001400f801e))) (q (q (w 0x25604a800281fb 0xa069c0d30005 0x14400140938126 0xe083800280a3) (w 0x472005c00b0081 0x57402c80418136 0x18602a806080b3 0x15404dc7550859)) (q (w 0x219427580b2820f 0xff40bc84cb016e 0x1db2030c05500c2 0x175c2ef849d06fa) (w 0x166c03240b38bb6 0x3b408f837d047a 0xc405985350146 0x47a018c00909e2)))) (q (q (q (w 0x166c40e823d0146 0xc430f86b30ca2 0x1e408380610012 0x4d406040318002) (w 0x42a018c03100f2 0x18c030c0750252 0x4a4141815680cb 0x1841fe88c900ca)) (q (w 0xc12018c0550062 0x77404d40558d86 0x272032c03100d2 0x24c04dc4e7004a) (w 0xb9c2238568813b 0x6436f8017013a 0x48c060823d01da 0x196032811f0062))) (q (q (w 0x34a048c2090121 0x28c04ec0d70072 0x170c12c85c68167 0x8f40cc80d081a7) (w 0x12742e3844704e2 0x177a059c0b30b86 0x19405180b3013a 0x1b7c3aa80310592)) (q (w 0x156406a40658032 0x3ec4fe837d0522 0xef401e801d068a 0x5a00cc01900ca) (w 0x5e00c8c0f1742 0xfec40b881b0125 0x4e409f88168033 0x1a400c814901e2)))))))) (q (q (q (q (q (q (q (w 0x1544b54019802e 0x5c0188019009e 0x5e00b80f90b5e 0x1aa00cc2890189) (w 0x3ba00ec1470282 0x1e40934031888e 0x1563a985c8809f 0xc64b580310e9d)) (q (w 0x1abc30f80cb12d5 0x4ac08f40658ca2 0x1bec5b4406b80f2 0xb744b582590f02) (w 0x8f407e81dd031a 0x66402d8039023e 0x20406d8003010e 0x164050802514e2))) (q (q (w 0x1ac08e80eb012a 0x5c04f804f01c2 0x21f4086400380f2 0x36c04381c301ce) (w 0x20405080ad003a 0x44060812d023a 0x38408f800301ba 0x5c0278079013e)) (q (w 0x76038874c8007 0x50c004834f00a5 0x1f2c18540258376 0x33c0ac813701b6) (w 0x3fc0108040809f 0x1e4001804f02aa 0x14e05b8002809f 0x182c02380910f39)))) (q (q (q (w 0x14c180834f12d6 0xd3c0184047809e 0xc611e800f00ea 0x294012819901a5) (w 0x11c018800f00ea 0x5c00180a300f2 0xd3c02380750b92 0x1e40538002804b)) (q (w 0x11e05880c08063 0x45a012c0250006 0x104027c0e101fe 0x132200cc0190512) (w 0x1f8c032809700f6 0x231c004808d0176 0x213c02082170ff2 0x8405f88510192))) (q (q (w 0xf5400780a30052 0x2c405384a3020a 0x1e405b81dd0032 0xc00b8025012a) (w 0x22c027811c801f 0x9403c8031010e 0xa6c1c783728033 0xce4149828d0112)) (q (w 0x5417884ef0806 0x2540ee80550642 0x4dc08b817f02fa 0x1cc040811d0132) (w 0x6401080310946 0xc00b80b7001e 0xc0238079004a 0x1a404d811e8007))))) (q (q (q (q (w 0x1f405e81bb015e 0x2bc01080170006 0xc05e807d0376 0x1e4079400f802e) (w 0xc05e800f0252 0x2d7c13e8003802e 0x2d7c088802c801f 0x5e1068002802b)) (q (w 0x5c56188f10d09 0x5600a814e802f 0x660b685230211 0x171a010c123018d) (w 0xa62ed8025899e 0x28c00681190029 0x2aa006c015001e 0x67c003825b0032))) (q (q (w 0x171c2ed8a5d0406 0x174c2eb847b0242 0x10ec001800d0b7e 0x35c000888e800f) (w 0x1c2e1800f0602 0x6bc00a80a30006 0xca003c00316be 0x332006c003011e)) (q (w 0x8aa006c00d00ea 0xa4001400f88e2 0xb6c0888458802b 0xa644280268033) (w 0x2212016c2b90005 0x1664018c02700de 0x1c403b8a5d0602 0x54a019c0d90006)))) (q (q (q (w 0xc0444282730226 0x1040bb80268083 0xc01984a11022 0x9e25d802d0602) (w 0x162c05180710051 0x9c17480d705de 0x12ec00a802d0602 0x541df8007001a)) (q (w 0x1dc0188588804f 0x8ac18080d900e2 0x9c0018af5002a 0x541df8007001a) (w 0x1143798a00804f 0x9e0018015004e 0x196c23880011089 0xa6013865f0006))) (q (q (w 0x4180800f0249 0x9c00a84bb0006 0x242c00d400f8052 0x9e52c80028037) (w 0x151c18080410035 0x187a00dc34f0006 0x18a400d80090106 0x18643168615021e)) (q (w 0x342e18003111e 0xc02003c00f000e 0xd3c00185470002 0x1e0078629000e) (w 0x3609784e50031 0x16f4007c1230265 0xae425786a70a26 0x151a00cc301008a)))))) (q (q (q (q (q (w 0xc00c801b8b6e 0x12bc2a340198602 0xc0400180190d66 0x2f1c4b54019801a) (w 0xc57a80190053 0x19a00cc00d0602 0x29644d081f900e2 0x34180402d861e)) (q (w 0x174437b85df0692 0x642ed85c70006 0xb41c182b88033 0xb603a864b0ca2) (w 0x117c09d82ab01c9 0x214c4128a470682 0x1acc1878a5d0746 0x25ac25786cf0d7e))) (q (q (w 0x6c209819f00ea 0xb4031807515ea 0xa400c80750006 0x6403a800315ea) (w 0x2bd40eb85de8037 0x66001801b0032 0x2ef200dc0070262 0x6841bd83ed0092)) (q (w 0x2f1c2bd86b31356 0x6e00c801b095e 0x3d400d81bb00b9 0x51200dc0070032) (w 0x6c07b402985b2 0x1e003801901ea 0x1240ed841b0649 0x26ac14e81a10222)))) (q (q (q (w 0xc03f808f0032 0x3c39c401b800e 0x1a8c3578c1714be 0x64047801b0002) (w 0x1e001800708e2 0x37406080b50041 0x16ca008c0070022 0xf425c80030a8e)) (q (w 0x1e0088301000e 0x2972008c19f0879 0x4c2c540198f22 0xa6c0ea4013954e) (w 0x6e00380030326 0x1292010c0890055 0x144010802b94ba 0xc2c8820b000e))) (q (q (w 0xc0c9803a8043 0xb63a98009000e 0x82c2528a5d080d 0x1ec215802d0b22) (w 0x8600180210012 0x171c30a84190c95 0x1c074402d8b12 0xce52e80028063)) (q (w 0xcc3a1827901c5 0xce003814b0006 0x15242cc83e30d25 0x63c01980510bb6) (w 0xce00380030b22 0x35c03880a30299 0x1c0a5800314b2 0x8401880328077))))) (q (q (q (q (w 0xc022803a8043 0xa019c0070296 0x9c370403b8186 0x1c4f480030076) (w 0x164401680028077 0x6c400e815a805b 0x25ac08581dd04fe 0x1c00188490416)) (q (w 0x18644718680803b 0x7403d80270b16 0xb42c880030042 0x18b430283e6803b) (w 0x14400188a30f82 0xc028850d000e 0x223c06c4041800e 0x104004807b0982))) (q (q (w 0xb42c88003003a 0x1060448370803b 0x1c45e881790591 0xff421c8849004e) (w 0xc0038021003a 0x1040ee40458b22 0x1dc13380a312d6 0x1c022858b0c32)) (q (w 0x164400180211092 0x9a020c01d0eaa 0x4c30c404580f6 0x10403d861b008a) (w 0xb42c88003003a 0x170c47185da8027 0x164401680130b02 0x1842e440138006)))) (q (q (q (w 0x4a00ec0210026 0x176a010c5910066 0x4a4001875b14ba 0x171c2c880070026) (w 0x7401087950042 0x195c0f886508027 0xbcc0a581010b12 0x440098003000e)) (q (w 0xbcc0a5800300a2 0xc22008c0070026 0x193a00ec3070086 0x19443c185210236) (w 0x171c2c486150cb6 0xbcc0a580090006 0x141a010c0070026 0x18a42cc86d307ae))) (q (q (w 0x1060048a5d005b 0xa600381930051 0xc010820b0081 0xa400382f30296) (w 0x197a008c0110026 0x162430a86570336 0x86004820b14ba 0x18543288077003d)) (q (w 0xbcc0a585c70b12 0x29740d0837b053a 0x52c105800300a2 0x7e003801305e6) (w 0x52c105802b0005 0x7c003801305e6 0x194200fc00700a2 0x52c2e386150046))))))) (q (q (q (q (q (w 0x178c081402385e6 0xae001808f125e 0x16143148c310c59 0x10ac011802b0006) (w 0x82c008807b0012 0xbcc0a5801f0ea6 0xb2008c0070026 0x2400180110042)) (q (w 0x4c179814b003e 0x14fa008c591000e 0x2b0c0f6401383ba 0x7b200fc7550006) (w 0x29644af40218362 0x12aa011c0030076 0x2c29a402b8f22 0x2e04280070006))) (q (q (w 0x18141f0402d8fd6 0x187c30c8625111e 0xa3408889f28083 0x1c0c984390036) (w 0x27a404280228037 0x6c0048029000e 0x8c01b861e8047 0xea011c01b0052)) (q (w 0x8c31484a1010a 0x27a4014801b0012 0x1c402b401b800e 0x1be411c828f01b2) (w 0x17a011ca010c96 0x10bc00880230b06 0x1fc00386570242 0xe544fb40238006)))) (q (q (q (w 0x8c004837d13f6 0x194432f864f12d6 0xc03f800d0c2a 0x5a011c01b0eaa) (w 0xab40024017833e 0x107c381828f053e 0x2ab43f5857d0072 0x4400186c91586)) (q (w 0xfc410680070eaa 0x67c008801700be 0x6c03f80070006 0xb200bc0030046) (w 0x67c3aa86c91586 0x5c004820d0006 0xc011801b00fe 0x67c3028488802f))) (q (q (w 0x168c05484c88053 0x44003800508ce 0x143c78034800b 0xf7401c888d0e06) (w 0xa002c61f0006 0x2e400e402d8312 0x106c0a8802d0072 0x1c00186bd022a)) (q (w 0x72a00ec0710022 0xc5c18a89f7076e 0x74004878f1136 0x1d8c2178029000a) (w 0x187c30e86250c5a 0x1c011819f002e 0x1d54001807f001a 0x1600180250036))))) (q (q (q (q (w 0x1b14004800b07bd 0x1c2ed80510c52 0x1600d80050eaa 0x140188033007d) (w 0x1400780c0800b 0x2e06f8002800b 0xf72006c92f0005 0x4325400f83ca)) (q (w 0x1c0bc800b002f 0x21452c80168037 0xc047801b0012 0x257a00dc6510cb6) (w 0x67c00582710002 0x1c001805102f2 0x9c4465895e803b 0x9c3404023833e))) (q (q (w 0x404280030046 0xc047801d0012 0x6e00d80030056 0x14001808f0025) (w 0x1e04036800e8027 0x1d4c5c788a3033e 0x6c00981f7001a 0x14001808f0022)) (q (w 0x1c0ad804c801b 0x3e006861f0c5a 0xc3430289a30b29 0x18a400782e708d2) (w 0x3430a861f0c5a 0x360028003011e 0x1c0bc800b0cb5 0x9a2007c651002e)))) (q (q (q (w 0x14400c80030016 0x2aa4003800f02f2 0x400680050006 0x484010810a8017) (w 0x2140018657030e 0x6c4042801e801f 0x42c0d888d90216 0x1d540018aa912d6)) (q (w 0x140058009001e 0x102005c00d0eaa 0x56c0048003001a 0x600080070016) (w 0x140018aa90591 0x54000800d0eaa 0x11a2004c0330003 0x11f42ef85db0dee))) (q (q (w 0xc003814b05e6 0x18400485c70ba2 0x1182000c0050002 0x1e7c05a83cb005e) (w 0x1c8406084d70246 0x25ac00089fd000a 0x130400280030096 0xe000803d077a)) (w 0x30400181230279 0x70002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h67 h69 h79 h95 h126 h128 h136
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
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
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2561523 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1394,(R (R Z2539 u81 81) u97 97),Z4024⟩,⟨Z529,(R u34 (R Z1729 u2 2) 34),Z2869,(R Z4110 u120 120)⟩,⟨Z814,Z1997,(R u63 Z3245 63),Z814⟩,⟨(R u82 Z1120 82),Z2233,(R Z3919 u79 79),(R u82 Z1120 82)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1457,Z2623,Z4042⟩,⟨Z617,(R (R Z1795 u67 67) u97 97),Z2965,Z4128⟩,⟨Z935,(R (R Z2061 u112 112) u120 120),Z3506,Z935⟩,⟨Z1192,(R Z2299 u173 173),Z3943,Z1192⟩⟩,⟨⟨Z317,Z1502,Z2709,Z4060⟩,⟨Z716,Z1852,(R u63 Z3037 63),(R Z4150 u124 124)⟩,⟨(R u82 Z999 82),(R u34 Z2128 34),Z3745,(R u82 Z999 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2354 u62 62),(R Z3963 u79 79),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z414 1),(R u63 Z1568 63),Z2757,Z4079⟩,⟨Z779,(R u34 Z1916 34),(R u128 (R u126 Z3215 126) 128),Z779⟩,⟨Z1058,(R Z2191 u171 171),Z3896,Z1058⟩,⟨Z1341,(R u63 Z2399 63),Z3981,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1401,(R u34 (R u18 Z2561 18) 34),Z4028⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u98 Z1739 98),(R (R Z2884 u64 64) u184 184),(R Z4115 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2009 u111 111) u119 119),Z3318,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1153 u151 151),Z2242,(R Z3925 u96 96),(R Z1153 u151 151)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R Z1473 u157 157),(R (R Z2645 u119 119) u123 123),(R Z4046 u120 120)⟩,⟨Z622,(R u34 Z1811 34),(R u126 Z2997 126),(R Z4134 u112 112)⟩,⟨Z950,Z2076,Z3613,Z950⟩,⟨Z1211,Z2309,Z3947,Z1211⟩⟩,⟨⟨(R u69 Z330 69),Z1532,(R Z2722 u181 181),(R Z4065 u96 96)⟩,⟨Z721,Z1880,(R (R Z3092 u64 64) u188 188),(R Z4156 u124 124)⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3774,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2364,(R Z3967 u79 79),(R u18 Z1297 18)⟩⟩,⟨⟨Z497,(R u63 Z1573 63),(R Z2802 u120 120),Z4091⟩,⟨Z783,(R u98 Z1937 98),(R u128 (R u126 Z3219 126) 128),Z783⟩,⟨(R u69 Z1065 69),(R Z2196 u171 171),Z3902,(R u69 Z1065 69)⟩,⟨(R Z1364 u155 155),(R (R Z2456 u64 64) u176 176),Z3993,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨Z184,Z1413,(R u98 (R u82 Z2587 82) 98),(R Z4032 u124 124)⟩,⟨(R Z590 u140 140),Z1763,Z2946,Z4119⟩,⟨(R u82 Z906 82),Z2020,Z3327,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2275 u112 112) u124 124),(R Z3931 u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z277 69),Z1490,Z2664,Z4051⟩,⟨(R u69 Z652 69),(R u98 Z1828 98),(R u63 Z3023 63),(R Z4138 u112 112)⟩,⟨(R (R Z966 u67 67) u81 81),Z2096,Z3639,(R (R Z966 u67 67) u81 81)⟩,⟨Z1235,(R (R Z2326 u111 111) u125 125),(R Z3952 u112 112),Z1235⟩⟩,⟨⟨Z395,(R u126 Z1536 126),Z2733,(R (R Z4070 u96 96) u112 112)⟩,⟨Z736,(R u69 Z1887 69),(R u63 Z3135 63),(R Z4162 u120 120)⟩,⟨Z1023,(R u98 Z2157 98),Z3813,Z1023⟩,⟨(R u82 Z1319 82),(R Z2377 u112 112),(R (R Z3972 u79 79) u112 112),(R u82 Z1319 82)⟩⟩,⟨⟨Z512,(R (R Z1631 u64 64) u160 160),(R u63 Z2815 63),(R Z4099 u124 124)⟩,⟨Z787,Z1955,(R u63 Z3237 63),Z787⟩,⟨(R u18 Z1087 18),Z2211,Z3908,(R u18 Z1087 18)⟩,⟨Z1370,Z2488,(R Z4009 u120 120),Z1370⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1446 u96 96) u124 124),(R Z2615 u179 179),Z4038⟩,⟨Z613,Z1778,(R (R Z2959 u123 123) u125 125),(R Z4124 u112 112)⟩,⟨(R u82 Z912 82),Z2031,Z3493,(R u82 Z912 82)⟩,⟨Z1182,Z2285,(R Z3936 u120 120),Z1182⟩⟩,⟨⟨Z300,(R Z1498 u125 125),(R (R Z2699 u120 120) u124 124),(R Z4056 u112 112)⟩,⟨(R (R Z667 u73 73) u79 79),(R u98 Z1838 98),(R u63 Z3030 63),Z4144⟩,⟨(R u18 Z974 18),(R (R Z2115 u73 73) u97 97),Z3649,(R u18 Z974 18)⟩,⟨Z1262,Z2331,(R Z3957 u120 120),Z1262⟩⟩,⟨⟨Z401,(R u63 Z1560 63),(R (R Z2750 u119 119) u125 125),(R Z4074 u96 96)⟩,⟨(R Z749 u143 143),(R u69 Z1894 69),(R u63 Z3139 63),(R Z749 u143 143)⟩,⟨Z1051,Z2166,Z3866,Z1051⟩,⟨(R u82 Z1328 82),(R u63 Z2392 63),(R Z3976 u79 79),(R u82 Z1328 82)⟩⟩,⟨⟨Z519,(R u34 (R u1 Z1669 1) 34),(R u63 Z2823 63),Z4106⟩,⟨Z793,(R Z1982 u167 167),(R u63 Z3241 63),Z793⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),(R Z3914 u120 120),(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2513,(R Z4019 u96 96),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1395,(R u34 (R u18 Z2551 18) 34),(R Z4025 u112 112)⟩,⟨Z530,(R u98 Z1735 98),(R (R Z2880 u64 64) u184 184),Z4111⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R Z2005 u111 111) u119 119),(R u63 Z3246 63),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨Z1129,Z2235,Z3922,Z1129⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1467,Z2636,Z4043⟩,⟨Z618,(R (R Z1796 u67 67) u97 97),Z2968,(R Z4129 u120 120)⟩,⟨Z938,(R (R Z2062 u112 112) u120 120),Z3517,Z938⟩,⟨Z1197,(R Z2300 u173 173),Z3944,Z1197⟩⟩,⟨⟨Z318,Z1503,Z2717,(R Z4061 u120 120)⟩,⟨Z718,Z1866,Z3079,Z4153⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z3756,(R u82 Z1000 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u126 Z2361 126),(R Z3964 u79 79),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1569 63),(R Z2778 u62 62),Z4081⟩,⟨Z780,(R u34 Z1922 34),(R u128 (R u126 Z3216 126) 128),Z780⟩,⟨(R u69 Z1059 69),(R Z2192 u171 171),(R Z3897 u79 79),(R u69 Z1059 69)⟩,⟨Z1350,(R u63 Z2401 63),Z3983,Z1350⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1404,(R u98 (R u82 Z2577 82) 98),Z4029⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u98 Z1742 98),Z2912,Z4116⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),Z3321,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1154 u151 151),Z2247,Z3928,(R Z1154 u151 151)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1478,(R (R Z2646 u119 119) u123 123),Z4047⟩,⟨Z628,(R u34 Z1813 34),(R u126 Z2998 126),(R Z4135 u112 112)⟩,⟨Z952,Z2088,Z3632,Z952⟩,⟨Z1214,(R (R Z2323 u111 111) u125 125),Z3949,Z1214⟩⟩,⟨⟨Z336,(R u126 Z1533 126),(R Z2724 u181 181),(R Z4067 u96 96)⟩,⟨Z722,Z1881,(R (R Z3093 u64 64) u188 188),(R Z4158 u120 120)⟩,⟨(R u82 Z1010 82),(R u98 Z2151 98),Z3793,(R u82 Z1010 82)⟩,⟨(R u18 Z1303 18),(R u126 Z2365 126),(R Z3969 u79 79),(R u18 Z1303 18)⟩⟩,⟨⟨Z498,(R (R Z1628 u64 64) u160 160),(R u63 Z2808 63),Z4093⟩,⟨Z784,(R u98 Z1942 98),(R u126 Z3222 126),Z784⟩,⟨(R u69 Z1069 69),Z2198,(R Z3903 u96 96),(R u69 Z1069 69)⟩,⟨(R Z1366 u155 155),(R (R Z2458 u64 64) u176 176),Z3995,(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨Z185,Z1423,Z2594,Z4034⟩,⟨Z593,Z1769,Z2947,(R Z4120 u120 120)⟩,⟨(R u82 Z907 82),Z2021,Z3328,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2276,Z3933,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1495 u95 95) u125 125),Z2666,Z4053⟩,⟨(R u69 Z653 69),(R u98 Z1829 98),(R u63 Z3024 63),(R (R Z4139 u112 112) u124 124)⟩,⟨(R (R Z967 u67 67) u81 81),Z2102,Z3641,(R (R Z967 u67 67) u81 81)⟩,⟨Z1248,(R (R Z2328 u111 111) u125 125),Z3954,Z1248⟩⟩,⟨⟨Z398,(R u126 Z1545 126),(R (R Z2747 u119 119) u125 125),(R Z4071 u96 96)⟩,⟨(R Z746 u143 143),(R u69 Z1888 69),(R u63 Z3136 63),(R (R Z4163 u120 120) u124 124)⟩,⟨Z1025,(R u98 Z2158 98),Z3848,Z1025⟩,⟨(R u82 Z1322 82),(R u63 Z2385 63),(R Z3973 u79 79),(R u82 Z1322 82)⟩⟩,⟨⟨Z513,(R u34 (R u1 Z1663 1) 34),(R u63 Z2817 63),Z4103⟩,⟨Z789,Z1958,(R u63 Z3238 63),Z789⟩,⟨(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),(R Z3909 u112 112),(R u18 Z1089 18)⟩,⟨Z1375,Z2499,(R Z4013 u124 124),Z1375⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1447,(R Z2616 u179 179),Z4039⟩,⟨Z614,Z1780,(R (R Z2960 u123 123) u125 125),Z4125⟩,⟨(R u82 Z914 82),Z2041,Z3495,(R u82 Z914 82)⟩,⟨Z1187,Z2286,Z3937,Z1187⟩⟩,⟨⟨Z308,(R (R Z1499 u95 95) u125 125),Z2700,Z4057⟩,⟨Z671,(R u98 Z1839 98),(R u63 Z3031 63),(R Z4146 u120 120)⟩,⟨(R u18 Z985 18),(R (R Z2116 u73 73) u97 97),Z3670,(R u18 Z985 18)⟩,⟨Z1265,Z2333,Z3958,Z1265⟩⟩,⟨⟨Z402,(R u63 Z1562 63),(R (R Z2752 u119 119) u125 125),(R (R Z4075 u96 96) u120 120)⟩,⟨(R Z750 u143 143),(R u69 Z1898 69),(R u63 Z3140 63),(R Z750 u143 143)⟩,⟨(R u69 Z1052 69),Z2170,Z3868,(R u69 Z1052 69)⟩,⟨(R u82 Z1331 82),(R u63 Z2394 63),(R (R Z3977 u79 79) u120 120),(R u82 Z1331 82)⟩⟩,⟨⟨Z522,(R u34 Z1714 34),(R u63 Z2824 63),Z4107⟩,⟨Z795,(R Z1983 u167 167),(R u63 Z3242 63),Z795⟩,⟨(R u82 Z1113 82),Z2223,Z3915,(R u82 Z1113 82)⟩,⟨(R Z1391 u123 123),Z2525,Z4020,(R Z1391 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1399,(R u34 (R u18 Z2557 18) 34),Z4026⟩,⟨Z531,(R u98 Z1736 98),(R (R Z2881 u64 64) u184 184),(R Z4112 u124 124)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R Z2006 u111 111),(R (R (R u63 Z3247 63) u64 64) u191 191),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨Z1139,Z2240,Z3923,Z1139⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z1469 u157 157),(R (R Z2641 u119 119) u123 123),Z4044⟩,⟨Z619,Z1799,(R Z2990 u62 62),Z4130⟩,⟨Z941,(R (R Z2063 u112 112) u120 120),Z3559,Z941⟩,⟨Z1200,(R Z2302 u173 173),Z3945,Z1200⟩⟩,⟨⟨Z320,Z1512,Z2718,Z4062⟩,⟨Z719,(R Z1875 u5 5),Z3081,(R Z4154 u120 120)⟩,⟨(R u82 Z1007 82),(R u34 Z2137 34),Z3765,(R u82 Z1007 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2362,(R Z3965 u79 79),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1571 63),(R u126 Z2787 126),Z4083⟩,⟨Z781,(R u98 Z1932 98),(R u128 (R u126 Z3217 126) 128),Z781⟩,⟨(R u69 Z1063 69),(R Z2193 u171 171),Z3900,(R u69 Z1063 69)⟩,⟨Z1351,(R u63 Z2402 63),Z3985,Z1351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1407,(R u98 (R u82 Z2583 82) 98),(R Z4030 u120 120)⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2934 u185 185),Z4117⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3324,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1155 u151 151),Z2253,Z3929,(R Z1155 u151 151)⟩⟩,⟨⟨(R u69 Z244 69),Z1479,Z2647,(R Z4048 u124 124)⟩,⟨Z631,(R u98 Z1826 98),(R Z3015 u124 124),(R Z4136 u112 112)⟩,⟨Z961,Z2091,Z3633,Z961⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2324 u111 111),Z3950,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z342 69),Z1534,(R Z2726 u181 181),(R Z4068 u96 96)⟩,⟨Z723,(R u69 Z1882 69),(R (R Z3094 u64 64) u188 188),Z4159⟩,⟨(R u82 Z1011 82),(R u98 Z2152 98),Z3794,(R u82 Z1011 82)⟩,⟨(R u18 Z1306 18),(R u126 Z2374 126),(R Z3970 u79 79),(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1629 u64 64) u160 160),(R u63 Z2811 63),(R Z4095 u120 120)⟩,⟨Z785,(R u98 Z1943 98),(R u126 Z3223 126),Z785⟩,⟨(R u18 Z1081 18),Z2200,Z3906,(R u18 Z1081 18)⟩,⟨(R Z1367 u155 155),(R (R Z2459 u64 64) u176 176),Z3997,(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨Z187,Z1428,Z2603,(R Z4035 u96 96)⟩,⟨Z606,Z1770,Z2948,Z4121⟩,⟨(R u82 Z909 82),Z2025,Z3412,(R u82 Z909 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2282,Z3934,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z287,(R (R Z1496 u95 95) u125 125),Z2671,Z4054⟩,⟨Z654,(R u98 Z1836 98),(R u63 Z3025 63),Z4141⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2112 u73 73) u97 97),Z3642,(R (R Z969 u67 67) u81 81)⟩,⟨Z1259,Z2329,Z3955,Z1259⟩⟩,⟨⟨Z399,(R u126 Z1546 126),(R (R Z2748 u119 119) u125 125),(R Z4072 u96 96)⟩,⟨(R Z747 u143 143),Z1892,(R u63 Z3137 63),(R Z4165 u124 124)⟩,⟨Z1038,(R u98 Z2160 98),Z3849,Z1038⟩,⟨(R u82 Z1323 82),(R u63 Z2388 63),(R Z3974 u79 79),(R u82 Z1323 82)⟩⟩,⟨⟨Z517,(R u34 (R u1 Z1666 1) 34),(R u63 Z2820 63),Z4104⟩,⟨Z791,Z1961,(R u63 Z3239 63),Z791⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3912,(R u82 Z1103 82)⟩,⟨Z1381,Z2511,Z4017,Z1381⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1454,(R Z2619 u179 179),Z4040⟩,⟨Z615,Z1789,(R (R Z2961 u123 123) u125 125),Z4126⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2044,Z3496,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1190,Z2295,(R Z3938 u124 124),Z1190⟩⟩,⟨⟨Z309,Z1500,Z2705,Z4058⟩,⟨Z681,(R u98 Z1840 98),(R u63 Z3035 63),Z4148⟩,⟨(R u82 Z997 82),Z2117,Z3706,(R u82 Z997 82)⟩,⟨Z1268,Z2342,(R Z3959 u124 124),Z1268⟩⟩,⟨⟨Z403,(R u63 Z1563 63),Z2753,(R Z4076 u96 96)⟩,⟨Z777,(R Z1899 u97 97),(R Z3149 u62 62),Z777⟩,⟨Z1053,Z2179,Z3869,Z1053⟩,⟨(R u82 Z1332 82),(R u63 Z2396 63),(R Z3978 u79 79),(R u82 Z1332 82)⟩⟩,⟨⟨Z524,(R u34 Z1715 34),(R u63 Z2826 63),Z4108⟩,⟨Z796,(R Z1984 u167 167),(R u63 Z3243 63),Z796⟩,⟨(R u82 Z1114 82),Z2229,(R Z3916 u124 124),(R u82 Z1114 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z4022,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1400,(R u34 (R u18 Z2560 18) 34),Z4027⟩,⟨Z548,(R u98 Z1737 98),(R (R Z2883 u64 64) u184 184),Z4114⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2008 u111 111) u119 119),Z3317,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1151 u151 151),Z2241,Z3924,(R Z1151 u151 151)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z1470 u157 157),(R (R Z2642 u119 119) u123 123),Z4045⟩,⟨Z621,(R u34 Z1801 34),(R Z2991 u62 62),(R Z4131 u124 124)⟩,⟨Z948,Z2064,Z3560,Z948⟩,⟨Z1202,Z2307,(R Z3946 u96 96),Z1202⟩⟩,⟨⟨(R u69 Z329 69),Z1514,(R Z2721 u181 181),(R Z4063 u124 124)⟩,⟨Z720,(R Z1877 u5 5),Z3091,Z4155⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z3773,(R u82 Z1008 82)⟩,⟨(R u18 Z1290 18),(R u126 Z2363 126),(R (R Z3966 u79 79) u96 96),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z484 u2 2),(R u63 Z1572 63),(R u126 Z2788 126),(R Z4085 u112 112)⟩,⟨Z782,(R u98 Z1936 98),(R u128 (R u126 Z3218 126) 128),Z782⟩,⟨Z1064,(R Z2195 u171 171),Z3901,Z1064⟩,⟨(R Z1363 u155 155),Z2446,(R Z3987 u96 96),(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1412,(R u98 (R u82 Z2586 82) 98),Z4031⟩,⟨(R Z588 u140 140),Z1746,(R Z2938 u185 185),Z4118⟩,⟨(R u18 (R Z900 u2 2) 18),Z2019,Z3325,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1176 u95 95),Z2258,Z3930,(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z275 69),Z1481,Z2652,(R Z4050 u96 96)⟩,⟨Z634,(R u98 Z1827 98),(R u63 Z3019 63),(R (R Z4137 u112 112) u120 120)⟩,⟨(R (R Z964 u67 67) u81 81),Z2093,Z3635,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2325 u111 111) u125 125),Z3951,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z391,(R u126 Z1535 126),Z2732,(R Z4069 u96 96)⟩,⟨Z729,Z1886,(R (R Z3096 u64 64) u188 188),(R Z4160 u124 124)⟩,⟨(R u82 Z1012 82),(R u98 Z2154 98),Z3799,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),(R u126 Z2375 126),(R Z3971 u79 79),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1630 u64 64) u160 160),(R u63 Z2814 63),Z4097⟩,⟨Z786,(R u98 Z1948 98),(R u126 (R Z3228 u125 125) 126),Z786⟩,⟨(R u18 Z1083 18),Z2205,Z3907,(R u18 Z1083 18)⟩,⟨Z1369,(R (R Z2460 u64 64) u176 176),Z4005,Z1369⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1442 u96 96) u124 124),Z2604,Z4036⟩,⟨Z612,Z1777,Z2958,(R Z4122 u124 124)⟩,⟨(R u82 Z910 82),Z2028,Z3488,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2284,Z3935,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R (R Z1497 u95 95) u125 125),Z2683,Z4055⟩,⟨(R u69 Z664 69),(R u98 Z1837 98),(R u63 Z3029 63),Z4142⟩,⟨Z970,(R (R Z2114 u73 73) u97 97),Z3644,Z970⟩,⟨Z1260,Z2330,Z3956,Z1260⟩⟩,⟨⟨Z400,(R u63 Z1557 63),(R Z2749 u119 119),(R Z4073 u96 96)⟩,⟨(R Z748 u143 143),(R u69 Z1893 69),(R u63 Z3138 63),(R Z748 u143 143)⟩,⟨(R Z1048 u5 5),(R u98 Z2161 98),Z3854,(R Z1048 u5 5)⟩,⟨(R u82 Z1325 82),(R u63 Z2390 63),(R Z3975 u79 79),(R u82 Z1325 82)⟩⟩,⟨⟨Z518,(R u34 (R u1 Z1668 1) 34),(R u63 Z2821 63),(R Z4105 u112 112)⟩,⟨Z792,(R Z1979 u167 167),(R u63 Z3240 63),Z792⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3913,(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2512,Z4018,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1456,(R Z2620 u179 179),(R Z4041 u112 112)⟩,⟨Z616,(R (R Z1794 u67 67) u97 97),(R (R Z2964 u123 123) u125 125),Z4127⟩,⟨Z917,(R (R Z2058 u112 112) u120 120),Z3498,Z917⟩,⟨Z1191,(R Z2297 u173 173),(R Z3940 u79 79),Z1191⟩⟩,⟨⟨Z310,Z1501,Z2708,Z4059⟩,⟨Z703,(R u98 Z1841 98),(R u63 Z3036 63),(R Z4149 u124 124)⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),Z3726,(R u82 Z998 82)⟩,⟨Z1274,Z2344,(R Z3961 u79 79),Z1274⟩⟩,⟨⟨Z405,(R u63 Z1566 63),Z2756,(R (R Z4077 u96 96) u124 124)⟩,⟨Z778,(R u34 Z1910 34),(R u128 (R u126 Z3214 126) 128),Z778⟩,⟨(R u69 Z1057 69),Z2180,Z3895,(R u69 Z1057 69)⟩,⟨(R u82 Z1334 82),(R u63 Z2398 63),(R (R Z3979 u79 79) u124 124),(R u82 Z1334 82)⟩⟩,⟨⟨Z525,(R u34 Z1716 34),Z2865,Z4109⟩,⟨Z797,Z1985,(R u63 Z3244 63),Z797⟩,⟨(R u82 Z1115 82),Z2230,Z3918,(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z4023,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
