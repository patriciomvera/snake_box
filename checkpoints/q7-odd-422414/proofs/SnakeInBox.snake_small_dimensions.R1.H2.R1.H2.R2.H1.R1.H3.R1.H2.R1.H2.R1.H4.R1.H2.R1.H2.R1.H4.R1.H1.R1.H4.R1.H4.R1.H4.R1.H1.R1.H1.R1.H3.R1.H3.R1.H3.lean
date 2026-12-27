import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241680498) (lf 90119) (lf 90119)) (lf 12416524455) (lf 183623811121166) (lf 136905574121656)) (node (node (lf 1140973579) (lf 14631329882) (lf 1140973579) (lf 1140973579)) (lf 132503030849709) (lf 118211594469526) (lf 3326245)) (node (node (lf 118208171548823) (lf 133057014022256) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184565) (lf 193520556769360) (lf 3309923)) (node (lf 12953313437) (lf 11953940565911115726914) (lf 139104396091565) (lf 15369175064))) (node (node (node (lf 4764803079) (lf 128654538260526) (lf 4764803079) (lf 4764803079)) (lf 102815948431499) (lf 123709085524113) (lf 1711436585663037500)) (node (node (lf 783713206245908614) (lf 119861129461846) (lf 783713206245908614) (lf 783713206245908614)) (lf 1466419) (lf 136903762043033) (lf 3391803)) (node (lf 17044376608787) (lf 12685107371) (lf 2007269) (lf 3457393)) (node (lf 15101075609) (lf 127008023060679) (lf 132506722107568) (lf 123155772080156))) (node (node (node (lf 9740205152083120300038) (lf 16107044918) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686285) (lf 133605361377491) (lf 3482023)) (node (node (lf 5570256915) (lf 133055537627226) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 1810525) (lf 3260741)) (node (lf 87421711769739) (lf 95509714816837451367415836) (lf 132506789404841) (lf 3473789)) (node (lf 368681) (lf 15638077641) (lf 112434528969722038816768052) (lf 119857371365406))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 16443482325) (lf 3244315)) (node (node (lf 46731190542357) (lf 16108003440) (lf 46731190542357) (lf 46731190542357)) (lf 30239992635415) (lf 139103322218709) (lf 3211609)) (node (lf 33537051025429) (lf 175926223011888) (lf 15906726059) (lf 126453501706256)) (node (lf 56628540203047) (lf 7315529805) (lf 843863) (lf 12886237248)))) (node (node (node (node (lf 9518817198302440800262) (lf 16912769148) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 6510223433) (lf 2072811)) (node (node (lf 2080514063) (lf 15435874371) (lf 2080514063) (lf 2080514063)) (lf 106114751783057) (lf 66526963769417) (lf 3309867)) (node (node (lf 711652314142883974) (lf 138554706460786) (lf 711652314142883974) (lf 711652314142883974)) (lf 136901614182553) (lf 123709823844560) (lf 3342697)) (node (lf 15100797081) (lf 1679561) (lf 8855504637150434525356) (lf 133051108442136))) (node (node (node (lf 4764917767) (lf 138550143057966) (lf 4764917767) (lf 4764917767)) (lf 8633913991695816810658) (lf 1080978823225868432) (lf 16980484317)) (node (node (lf 10035389090457605750796) (lf 126458199326806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225878437907) (lf 136904298930329) (lf 3326269)) (node (lf 50029725442067) (lf 35738222026805) (lf 128108608643271) (lf 3277173)) (node (lf 1008911880251703440) (lf 1035937878814244998) (lf 7852679251) (lf 131951865233436))) (node (node (node (lf 5033271307) (lf 105565599039546) (lf 5033271307) (lf 5033271307)) (lf 8707709976289488486540) (lf 8043744303020015894674) (lf 3424519)) (node (node (lf 10403094675) (lf 15369764960) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 53332555816989) (lf 3211591)) (node (lf 102814874558603) (lf 103916399599773) (lf 136905372803241) (lf 83572547584016)) (node (lf 1482915) (lf 58829979623499) (lf 139104933028053) (lf 126454441230366))) (node (node (node (lf 15944059559947) (lf 117660629778496) (lf 15944059559947) (lf 15944059559947)) (lf 35737416622097) (lf 1761367) (lf 3522845)) (node (node (lf 954862087519248530) (lf 16644874360) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437233557518980268054) (lf 139103053717661) (lf 3490139)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 68727060930667) (lf 136349106503696)) (node (lf 127005338427527) (lf 14832738507) (lf 2039929) (lf 14630469667)))) (node (node (node (node (lf 1597575) (lf 11677491246) (lf 1597575) (lf 1597575)) (lf 58827831877675) (lf 7583965201) (lf 1990875)) (node (node (lf 3154370575) (lf 16107044931) (lf 3154370575) (lf 3154370575)) (lf 132504104607917) (lf 123709622509781) (lf 3506479)) (node (lf 10330573028832560988180) (lf 1116998273120665752) (lf 8929278099347788546210) (lf 3506539)) (node (lf 10537345169) (lf 1876173) (lf 1657386792527921200) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 1597494) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 63228026200147) (lf 3162371)) (node (node (lf 14027202705) (lf 136353804124246) (lf 14027202705) (lf 14027202705)) (lf 837768498751226002) (lf 1794139) (lf 3440961)) (node (lf 50029859659795) (lf 68723570860085) (lf 127558852821190) (lf 3252619)) (node (lf 417827) (lf 7047094345) (lf 16443662563) (lf 10603487262))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (lf 1360113478899384334) (lf 6241853525) (lf 3326221)) (node (node (lf 14161207443) (lf 133055940280416) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 68725987057693) (lf 3408207)) (node (lf 120407194820755) (lf 139101174472877) (lf 1925227) (lf 95667175669776)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 9298276040562678857908) (lf 136350046027806))) (node (node (node (lf 112710479093899) (lf 128655746220096) (lf 112710479093899) (lf 112710479093899)) (lf 62126769446957) (lf 5839151127) (lf 3473695)) (node (node (lf 30238650343447) (lf 131956831289446) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558553) (lf 9298167940976811344028) (lf 3375457)) (node (lf 157232243326990) (lf 680003) (lf 68727060930637) (lf 95667712540696)) (node (lf 1384489) (lf 14027432077) (lf 8121032793) (lf 1876131)))) (node (node (node (node (lf 1335443) (lf 123156980039726) (lf 1335443) (lf 1335443)) (lf 58827831861259) (lf 132506252353741) (lf 1794235)) (node (node (lf 96217938911367) (lf 16643981379) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607889) (lf 136904298930391) (lf 3473717)) (node (lf 14563877013) (lf 1414163272303001642) (lf 958565) (lf 3285391)) (node (lf 15100780689) (lf 4899528711) (lf 132507057856689) (lf 105563585773596))) (node (node (node (lf 13356032135) (lf 827446) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 102158438002440724053245970) (lf 3260675)) (node (node (lf 1812127763) (lf 15369715802) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 1558296054712647706) (lf 3547567)) (node (lf 50031738707987) (lf 68723839311925) (lf 1908841) (lf 3219847)) (node (lf 1466531) (lf 14027399367) (lf 1099011914909499570) (lf 102265185058846))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 14832804051) (lf 3326229)) (node (node (lf 1220629) (lf 15436914790) (lf 1220629) (lf 1220629)) (lf 9002857885867424759956) (lf 139103322218715) (lf 3162451)) (node (lf 8043618172539944263826) (lf 1581121) (lf 1630362445917274154) (lf 13087408144)) (node (lf 1368103) (lf 1053962173196812426) (lf 991287) (lf 442403))) (node (node (node (lf 774704907479523466) (lf 138551351017536) (lf 774704907479523466) (lf 774704907479523466)) (lf 62125695639569) (lf 118211661586583) (lf 3195173)) (node (node (lf 30238650327047) (lf 131957099724906) (lf 30238650327047) (lf 30238650327047)) (lf 35737953443865) (lf 1585320401323098192) (lf 3514795)) (node (lf 10671546511) (lf 1728707) (lf 139104396091627) (lf 13087473688)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 136905641238745) (lf 15704809578))))) (node (node (node (node (node (lf 155655) (lf 16643981347) (lf 155655) (lf 155655)) (lf 15637749927) (lf 183623408467982) (lf 136905573990584)) (node (node (lf 17043571204103) (lf 15033172035) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783081) (lf 1777753) (lf 3162407)) (node (node (lf 118207768879239) (lf 136355548954736) (lf 118207768879239) (lf 118207768879239)) (lf 136901614280857) (lf 123709890961617) (lf 3178857)) (node (lf 15100797085) (lf 1646787) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 1543626759) (lf 131953073193006) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 132505178546321) (lf 1711436585662906428)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 136904298930389) (lf 3473723)) (node (lf 17044376608779) (lf 12550758555) (lf 1892455) (lf 3482023)) (node (lf 15101075601) (lf 118210990497927) (lf 1085497268139327664) (lf 15369207836))) (node (node (node (lf 900812294115631238) (lf 16241279030) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906250925) (lf 120410953375891) (lf 3514795)) (node (node (lf 5570453523) (lf 136354072559706) (lf 5570453523) (lf 5570453523)) (lf 4094074901) (lf 53332555817045) (lf 3293509)) (node (lf 120407194837147) (lf 106115557187765) (lf 136904835915977) (lf 3506557)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 139104933028083) (lf 123155906297886))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 14832803989) (lf 3375389)) (node (node (lf 10182981059645553156114) (lf 16241279077) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3691405351) (lf 123709890928797) (lf 3359067)) (node (lf 51131384569883) (lf 175926222979120) (lf 15772442827) (lf 128652524994576)) (node (lf 56628003266567) (lf 5436448781) (lf 843831) (lf 1597603)))) (node (node (node (node (lf 1138823) (lf 11677384750) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 5436416017) (lf 2072795)) (node (node (lf 3154255887) (lf 15436636262) (lf 3154255887) (lf 3154255887)) (lf 132504104607919) (lf 53332287234073) (lf 3359023)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 864792845361676440) (lf 1859683) (lf 3359083)) (node (lf 12953313425) (lf 1745097) (lf 9298226494919463764140) (lf 136349643374616))) (node (node (node (lf 4765048839) (lf 12482723894) (lf 4765048839) (lf 4765048839)) (lf 8633913990596238000266) (lf 1080987069898653840) (lf 139104664527069)) (node (node (lf 10035389090457605750792) (lf 128657222615126) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3350935)) (node (lf 32437539397643) (lf 35738222026797) (lf 128108608643239) (lf 3309941)) (node (lf 1008911880117485712) (lf 5973286983) (lf 7852679219) (lf 133051376877596))) (node (node (node (lf 1812062219) (lf 12482797626) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 8929206032956583854226) (lf 3326217)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 68725718605853) (lf 3342663)) (node (lf 120407060603019) (lf 106115557138589) (lf 8855486620552901755048) (lf 85771570872336)) (node (lf 1417385) (lf 7181393995) (lf 139104933028021) (lf 128653464518686))) (node (node (node (lf 24740957921293) (lf 119859653066816) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446959) (lf 5973401683) (lf 3359007)) (node (node (lf 1237015) (lf 16912449637) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 139103053652125) (lf 3539291)) (node (lf 1302559) (lf 106115490054320) (lf 62129722712141) (lf 138548129792016)) (node (lf 783718705347707014) (lf 13758980237) (lf 8121131113) (lf 14631067738)))) (node (node (node (node (lf 1204363) (lf 13087653934) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 62128917192781) (lf 1990843)) (node (node (lf 96216999387275) (lf 16107724912) (lf 96216999387275) (lf 96216999387275)) (lf 132503030833297) (lf 136903762043093) (lf 3522863)) (node (lf 10330573028832560988168) (lf 1531963) (lf 827491) (lf 3539307)) (node (lf 12953297049) (lf 1876181) (lf 1657386792527724592) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 14362001462) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 63228026216531) (lf 3187075)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 1089970077883973778) (lf 51133398212635) (lf 3473729)) (node (lf 32437673615371) (lf 33539064438813) (lf 127558852821158) (lf 3342711)) (node (lf 811043) (lf 7047159881) (lf 16443662547) (lf 10940039198))) (node (node (node (lf 9597722763) (lf 123157785346106) (lf 9597722763) (lf 9597722763)) (lf 1360112928808026126) (lf 7852466261) (lf 3457297)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 102815008776331) (lf 139100905906333) (lf 59930564976683) (lf 9664118800)) (node (lf 1876141) (lf 129207314784459) (lf 991347) (lf 138549069316126))) (node (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672337) (lf 119311441748167) (lf 3490079)) (node (node (lf 47830836387863) (lf 133056342933606) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023607) (lf 9298167940976811278492) (lf 3408225)) (node (lf 1288046537603203086) (lf 811075) (lf 68727060930605) (lf 10200989720)) (node (lf 3288670247) (lf 15906611405) (lf 8121032761) (lf 15435874339)))) (node (node (node (node (lf 1597587) (lf 11677769774) (lf 1597587) (lf 1597587)) (lf 90068884478223274941366282) (lf 123709085556881) (lf 1135040162709586106)) (node (node (lf 711647915559436422) (lf 16644595832) (lf 711647915559436422) (lf 711647915559436422)) (lf 7084346957107568115856) (lf 123709622509721) (lf 3359031)) (node (lf 14564139161) (lf 1414163272303001626) (lf 1876195) (lf 3375473)) (node (lf 15101075613) (lf 6912925767) (lf 132506990739664) (lf 13087506460))) (node (node (node (lf 13745036271623) (lf 1876022) (lf 13745036271623) (lf 13745036271623)) (lf 12684992683) (lf 120410953392339) (lf 3293443)) (node (node (lf 3422740499) (lf 126458467762266) (lf 3422740499) (lf 3422740499)) (lf 4094074931) (lf 1558296054712582170) (lf 3178821)) (node (lf 50031738707979) (lf 68723839311917) (lf 108807751456828358694338600) (lf 3375485)) (node (lf 1859747) (lf 14564270279) (lf 2007157) (lf 105563719991326))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 96768768688294) (lf 16443416787) (lf 3211543)) (node (node (lf 15944596496403) (lf 15704342629) (lf 15944596496403) (lf 15944596496403)) (lf 3825655859) (lf 123709890977949) (lf 3277139)) (node (lf 8043618172539944263818) (lf 1441187618913452080) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 30239724216359) (lf 1679437) (lf 942183) (lf 1335350))) (node (node (node (lf 918828892453732493) (lf 14362001475) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446929) (lf 118761685926086) (lf 3227941)) (node (node (lf 47832447049751) (lf 133056611369066) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023593) (lf 1585320401323098192) (lf 3539297)) (node (lf 87421510402190) (lf 1859779) (lf 132507057873101) (lf 117657945423896)) (node (lf 7046832169) (lf 5436432399) (lf 136905641238713) (lf 16107044899))))) (node (node (node (node (node (lf 286727) (lf 16644333688) (lf 286727) (lf 286727)) (lf 12416589993) (lf 1712209) (lf 136904768684216)) (node (node (lf 1140973575) (lf 15033983072) (lf 1140973575) (lf 1140973575)) (lf 97318524493969) (lf 66526963769429) (lf 3211559)) (node (node (lf 118208171532435) (lf 138554572243056) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184553) (lf 15101305049) (lf 3211625)) (node (lf 10671562897) (lf 1679555) (lf 139104127393965) (lf 128653061865496))) (node (node (node (lf 4764852231) (lf 133052584837166) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 132506252353681) (lf 1711436585126035516)) (node (node (lf 44533509398541) (lf 14362124374) (lf 44533509398541) (lf 44533509398541)) (lf 32439284424723) (lf 136903762026649) (lf 3506491)) (node (lf 32437673631771) (lf 846779546229620890) (lf 7047274567) (lf 3506545)) (node (lf 864778000343957648) (lf 127008023044231) (lf 1990771) (lf 126454307012636))) (node (node (node (lf 1138699) (lf 16643981366) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 133605092909203) (lf 3547567)) (node (node (lf 82814444134824463330082835) (lf 138553095848026) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852236853) (lf 53332555817037) (lf 3342661)) (node (lf 102814874558611) (lf 106115557187757) (lf 136904835915945) (lf 3539325)) (node (lf 1384611) (lf 1663051) (lf 136905641320661) (lf 10604027934))) (node (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 16443416725) (lf 3391773)) (node (node (lf 99516339626131) (lf 16242221170) (lf 99516339626131) (lf 99516339626131)) (lf 3691405335) (lf 139103322218701) (lf 3391835)) (node (lf 10478164998020038606868) (lf 1441187618913452080) (lf 15772442795) (lf 131951059927056)) (node (lf 88859811120682653817520134) (lf 7315628109) (lf 712759) (lf 14362001443)))) (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 7584096337) (lf 2072763)) (node (node (lf 2080497675) (lf 15704342595) (lf 2080497675) (lf 2080497675)) (lf 132503030849681) (lf 66526963769369) (lf 3408175)) (node (lf 48932092846103) (lf 1116998273120764056) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 15100797073) (lf 1876169) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 79187223900077411688054791) (lf 12885426230) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288703019) (lf 1080987069898621072) (lf 139104664395965)) (node (node (lf 11879456911) (lf 131955757547606) (lf 11879456911) (lf 11879456911)) (lf 102816485367955) (lf 8265118743802991411352) (lf 3375425)) (node (lf 50031738724379) (lf 35738222026781) (lf 128108608413863) (lf 3342709)) (node (lf 319523) (lf 7047028807) (lf 64329148424243) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 13087752250) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417126) (lf 5973385299) (lf 3195149)) (node (node (lf 10403111059) (lf 128657893703776) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 68725987057749) (lf 3162443)) (node (lf 120409073885339) (lf 139101174472885) (lf 9150634525732254580904) (lf 86871082516496)) (node (lf 1482921) (lf 6107521035) (lf 136905641074869) (lf 131951999451166))) (node (node (node (lf 9887797121270329483274) (lf 123158187999296) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62125695688721) (lf 5973401623) (lf 3408159)) (node (node (lf 17044108140563) (lf 16913309820) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558581) (lf 9298167940976811344076) (lf 3244381)) (node (lf 157232243359766) (lf 581699) (lf 68726792478797) (lf 85772107743256)) (node (lf 1035920284480454790) (lf 14832771277) (lf 8121131097) (lf 15033172003)))) (node (node (node (node (lf 1335435) (lf 117659421818926) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 62128917192777) (lf 1925339)) (node (node (lf 96217938927759) (lf 16241279043) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607913) (lf 119311441764505) (lf 3162419)) (node (lf 12416393367) (lf 33539064487963) (lf 860261) (lf 3244397)) (node (lf 15100780697) (lf 1026937276964864194) (lf 1657386792259289136) (lf 10469425180))) (node (node (node (lf 11208417415) (lf 14630469686) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 50033618214931) (lf 3195139)) (node (node (lf 1543675923) (lf 123159932829786) (lf 1543675923) (lf 1543675923)) (lf 1089973376418857106) (lf 50033349713947) (lf 3506497)) (node (lf 50029859659787) (lf 68723570860077) (lf 127558852591782) (lf 3449251)) (node (lf 1368227) (lf 5973286921) (lf 134706483716307) (lf 95668115193886))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 7852433429) (lf 3522833)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 123709890978005) (lf 3490127)) (node (lf 120407194820747) (lf 9298023808194401697948) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 1876149) (lf 1053962173263995074) (lf 991335) (lf 11677319203))) (node (node (node (lf 112711552868493) (lf 133053792796736) (lf 112711552868493) (lf 112711552868493)) (lf 35737416572945) (lf 119311441748119) (lf 3522847)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 9298154428528259072156) (lf 3473761)) (node (lf 10671579287) (lf 1630403) (lf 110016824868412175078228012) (lf 102264782405656)) (node (lf 3825541159) (lf 14832738445) (lf 8120901689) (lf 15436374118)))) (node (node (node (node (lf 873787397950750854) (lf 15369355310) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082665643) (lf 132505178579089) (lf 2072701)) (node (node (lf 783705509597364358) (lf 16912449603) (lf 783705509597364358) (lf 783705509597364358)) (lf 8855234388183685070992) (lf 136903762043081) (lf 3211577)) (node (lf 7969822186296669536392) (lf 1414163272302936090) (lf 1908965) (lf 3408241)) (node (lf 12953264273) (lf 6912794631) (lf 132506990739632) (lf 117658213859356))) (node (node (node (lf 22541666230281) (lf 15435874358) (lf 22541666230281) (lf 22541666230281)) (lf 15906218155) (lf 133605092925651) (lf 3326211)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 3557187605) (lf 1558295504352788506) (lf 3195205)) (node (lf 85231410240267290920763402) (lf 68723839311901) (lf 136905372803303) (lf 3391869)) (node (lf 368675) (lf 15638012103) (lf 68727597867123) (lf 13087522846))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 14832836821) (lf 3424537)) (node (node (lf 29138736029715) (lf 15705350250) (lf 29138736029715) (lf 29138736029715)) (lf 3825655847) (lf 121510733455517) (lf 3293523)) (node (lf 8043618171440365453450) (lf 1441187618913452080) (lf 15906726115) (lf 119856431841296)) (node (lf 56628003282983) (lf 6241755211) (lf 942167) (lf 12482723875))) (node (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (lf 106114751783085) (lf 118761685926038) (lf 3260709)) (node (node (lf 84023517546404981246148614) (lf 136355146301546) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524816023577) (lf 193520556802136) (lf 3162467)) (node (lf 10671595673) (lf 630857) (lf 132507057873069) (lf 119856968712216)) (node (lf 7046897705) (lf 183623811153990) (lf 136904835801273) (lf 16107462768))))) (node (node (node (node (node (lf 548871) (lf 16912449571) (lf 548871) (lf 548871)) (lf 15637815465) (lf 6510223437) (lf 2072819)) (node (node (lf 25840603766799) (lf 1876163) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 53332287332377) (lf 3244331)) (node (node (lf 118208171532423) (lf 136355683172466) (lf 118208171532423) (lf 118208171532423)) (lf 136902151184537) (lf 15101305041) (lf 3309929)) (node (lf 12953313433) (lf 1745091) (lf 9298240007368016167084) (lf 131951596797976))) (node (node (node (lf 2617434119) (lf 136351119769646) (lf 2617434119) (lf 2617434119)) (lf 129204361715851) (lf 1008921229187940496) (lf 16980549821)) (node (node (lf 10035389073414974177288) (lf 15369683030) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 63225878470707) (lf 136904298930377) (lf 3522875)) (node (lf 50029859676187) (lf 1548349) (lf 7047274535) (lf 3539313)) (node (lf 1008893188419813520) (lf 963880284776317062) (lf 7852679267) (lf 128653330300956))) (node (node (node (lf 1006739467) (lf 16912449590) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 8929206034056162730178) (lf 3383707)) (node (node (lf 10134659219) (lf 15033213024) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337364) (lf 68725987057755) (lf 3162439)) (node (lf 120407060603027) (lf 103916399665309) (lf 136905372803273) (lf 3383707)) (node (lf 1417379) (lf 6107537483) (lf 136905641320629) (lf 15369224222))) (node (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 9003002018649834406036) (lf 3490077)) (node (node (lf 954848893111279762) (lf 16643981413) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691307031) (lf 123709890863261) (lf 3473755)) (node (lf 10478164998020038606860) (lf 12953559225) (lf 1941613) (lf 133050571571216)) (node (lf 127005338443943) (lf 14027432139) (lf 13798705061769037660214) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 105564793733166) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 6510223377) (lf 1990891)) (node (node (lf 2080497671) (lf 15705071722) (lf 2080497671) (lf 2080497671)) (lf 106114751766673) (lf 103972048106303450790821912) (lf 3457327)) (node (lf 10330428896601853558792) (lf 1116994424494424216) (lf 133606435250403) (lf 3457387)) (node (lf 15101075615) (lf 1745101) (lf 1657386792527921232) (lf 86871887822876))) (node (node (node (lf 10134610055) (lf 548918) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 1728595) (lf 1139544861982818492)) (node (node (lf 14026940559) (lf 133055269191766) (lf 14026940559) (lf 14026940559)) (lf 133602810945683) (lf 9150593986187708924056) (lf 3408193)) (node (lf 32437673615379) (lf 68723839311931) (lf 127008828350631) (lf 3211639)) (node (lf 352291) (lf 5973352521) (lf 7718199347) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417102) (lf 7852433491) (lf 3293453)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 68725987057741) (lf 3359055)) (node (lf 102815008776339) (lf 106115557073053) (lf 9150666052578913616040) (lf 10939924496)) (node (lf 1876137) (lf 58829979607051) (lf 9298262528114529304756) (lf 133051511095326))) (node (node (node (lf 9887797121271134789642) (lf 126456722931776) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416605713) (lf 47834326425623) (lf 3440927)) (node (node (lf 17044108140551) (lf 128658296356966) (lf 17044108140551) (lf 17044108140551)) (lf 35737953558569) (lf 8265136760400524181660) (lf 3318163)) (node (lf 157232243359758) (lf 614467) (lf 68726792478765) (lf 86871619387416)) (node (lf 1035923583015338118) (lf 15906513101) (lf 8121131065) (lf 15033720928)))) (node (node (node (node (lf 1597579) (lf 119858445107246) (lf 1597579) (lf 1597579)) (lf 58827026554891) (lf 62128917192721) (lf 1925307)) (node (node (lf 96217938911371) (lf 16241942642) (lf 96217938911371) (lf 96217938911371)) (lf 132503030800529) (lf 123709622509769) (lf 3309875)) (node (lf 12416393365) (lf 33539064422427) (lf 893029) (lf 3342701)) (node (lf 12953297041) (lf 1630279) (lf 132507057856721) (lf 102265050841116))) (node (node (node (lf 13355901063) (lf 15033172022) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 63228026183699) (lf 3227907)) (node (node (lf 1812111379) (lf 14630559834) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 1558296054712647754) (lf 3522881)) (node (lf 50031738740763) (lf 68723570860061) (lf 127008761233574) (lf 3187075)) (node (lf 1400995) (lf 7047028745) (lf 16309313747) (lf 10603642910))) (node (node (node (lf 11476770955) (lf 15369453626) (lf 11476770955) (lf 11476770955)) (lf 97318524477583) (lf 14564368595) (lf 3424531)) (node (node (lf 7748434236364146507923) (lf 15435874405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154581) (lf 123709890977997) (lf 3539279)) (node (lf 120409073901723) (lf 9298023808194401632412) (lf 1630362445917470762) (lf 105562780467216)) (node (lf 1026919682631073954) (lf 1053954476615417994) (lf 991319) (lf 11678277678))) (node (node (node (lf 112711552966797) (lf 136352327729216) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446953) (lf 119311441649815) (lf 3178789)) (node (node (lf 30238650327059) (lf 138553901154406) (lf 30238650327059) (lf 30238650327059)) (lf 35737953542169) (lf 1843297) (lf 3490145)) (node (lf 10671579279) (lf 1663171) (lf 110016824881924623227781164) (lf 105563317338136)) (node (lf 7046766631) (lf 15906480269) (lf 66527500640313) (lf 15704342563)))) (node (node (node (node (lf 1105927) (lf 126455514972206) (lf 1105927) (lf 1105927)) (lf 96218878664843) (lf 132506252353737) (lf 1711436585663037532)) (node (node (lf 783713206245908618) (lf 16913031292) (lf 783713206245908618) (lf 783713206245908618)) (lf 8855301943827363070096) (lf 119311441666201) (lf 3359035)) (node (lf 1269787) (lf 1414162721943142426) (lf 1941733) (lf 3441009)) (node (lf 15100747921) (lf 98531217821732469624815622) (lf 132506990543024) (lf 119857237147676))) (node (node (node (lf 40133852274697) (lf 15704342582) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 118211795902611) (lf 3350935)) (node (node (lf 3422773267) (lf 131956025983066) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 990912328639266970) (lf 3227973)) (node (lf 87421711769747) (lf 68723570810909) (lf 132506789404873) (lf 3416479)) (node (lf 434211) (lf 14564335817) (lf 68727329415221) (lf 117658348077086))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 16443449557) (lf 3522841)) (node (node (lf 29139004497941) (lf 16107044965) (lf 29139004497941) (lf 29139004497941)) (lf 3825655831) (lf 121510733389981) (lf 3342675)) (node (lf 1286173) (lf 175926223011896) (lf 130307900334251) (lf 123154966773776)) (node (lf 30239724199943) (lf 7315497035) (lf 942135) (lf 12483584058))) (node (node (node (lf 25839664226315) (lf 14630469699) (lf 25839664226315) (lf 25839664226315)) (lf 97318524526737) (lf 118761685827734) (lf 3309861)) (node (node (lf 118207768879251) (lf 138554169589866) (lf 118207768879251) (lf 118207768879251)) (lf 94300641405253634983526424) (lf 193520556802128) (lf 3195235)) (node (lf 10671595665) (lf 696393) (lf 139104396091597) (lf 123155503644696)) (node (lf 11879653543) (lf 183623811153934) (lf 136905574121688) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2062486c44108f5 0x203a487c75f04da 0x1d5a488c26d04f6 0x2446488875104d6) (w 0xe52489c40d07f9 0xe5c23d4915877e 0x24663a3866a922f 0x24760b6891b8d5a)) (q (w 0xd8248fc7470d59 0x4dc0b649219236 0x1ade32286b69247 0x19cc1b186430d69) (w 0x249e09b8852924b 0x1a2a24fc49f0729 0x246437849298e8e 0x1a7a496c1711257))) (q (q (w 0x105c3a6469f8e8e 0x247c345492f8f9a 0x24c63a3871a8d17 0x1c52499c6450ce9) (w 0xe042ba86bf0e62 0x1c5611282628aeb 0xd8a49ac9290e35 0x1c8c338493784d6)) (q (w 0xcb43d449398d1e 0x24f620b85009277 0x5ba49fc10308fd 0x175c40a4941826e) (w 0x17944224943904e 0x176441949458bae 0x20f24a3c9451162 0x23d24a4c5d50bb2)))) (q (q (q (w 0x23d64a488450bc6 0x16524a5c215049d 0x1c6c1b185010bee 0x1a522fbc6ad0de2) (w 0xaac33b86958e6e 0x14b42a6494d8386 0xcbc1ae494f877a 0x254e16985d092a3)) (q (w 0x25562d083ef0b39 0x255e1dc83bf08fd 0x5c24acc93902dd 0xb24158495b81e2) (w 0x257e34f86ac92bb 0x2586197835f0632 0x258e39e873f0de5 0x191c39d496589fe))) (q (q (w 0x25a637c86f692cf 0x25b627f896b8d6a 0x1b52369c7230da5 0x25be34886d58df2) (w 0x1aba4b8c92b09fd 0xd844b9c73d0e7e 0x51c0a5801c92eb 0x25e63a386e292ef)) (q (w 0x190c352497b8de2 0x25fe39f86a092fb 0x25f437449818cda 0x1f7c4bb885092fb) (w 0x1fac00e4977909a 0x5140a487eb9102 0x1cea0a6c977029a 0x227c00e488192f2))))) (q (q (q (q (w 0x1f8400e489f9012 0x221400e47e190ce 0x1f7c00e47ef8fde 0x13841ca47df909a) (w 0x125424f484d89ca 0x127e4b58360892b 0x944347c6410d1d 0x4c0ac48678d66)) (q (w 0x1fc400e415982b6 0x1a6e3a3869a82b7 0x1c9a335c9310cd5 0x723f8c5950c8a) (w 0x1a4a3edc8310fb6 0x87c12f48858c8a 0x20cc17988b092ef 0x179442348b190d2))) (q (q (w 0x261639f873c9307 0x75a321c6430ce5 0xbcc46946738406 0x75a4c3c83710da) (w 0xe023f3c8a70fce 0x20240eb49898d76 0x17643e8480991da 0x18fc340498b8f6e)) (q (w 0x170c301463f8386 0x14842e386728d03 0x19ce0da86030c0a 0x54c4c6c09702f5) (w 0xdd41bc8480931f 0x20b42ec88769323 0x20dc2ec88d29327 0x265e145836a932b)))) (q (q (q (w 0xd824b3c9670d9d 0x1d1c367486790ce 0x10044cdc6f11333 0x267e39f86e4933b) (w 0x268647b853d1209 0x268e414828b1209 0x19c24d2c5c30bfd 0x26a620089a78da6)) (q (w 0x26ae456853d1151 0xfa426b815900c9 0xcbc19687ae935b 0x1eac196885e935f) (w 0x1e4c19e88289363 0x26d649281709367 0x1f5e3eb88130039 0x5c24dbc22304bd))) (q (q (w 0x5a24dcc2511272 0x22ba1a9c4eb06a6 0x1e924ddc5e10bb6 0x26f642c87c9024a) (w 0x26fe28e85210c01 0x27061df83c30b41 0x22d24e1c6410e41 0x27163d088d50996)) (q (w 0xc723a3c7470e15 0xc324e3c337042a 0xc3a186c311039a 0xd8a187c1cb03a2) (w 0x159c2ce431184d2 0x272e102829a9393 0x162a4e6c97306bd 0x1ab41af49cf8a3e)))))) (q (q (q (q (q (w 0x274e4af831a93a3 0x1cdc31849d586be 0x70c004867713af 0x83e107821713b3) (w 0x94a10bc2650b3d 0x1a2c1b049db842a 0x18c4004468b849e 0x1c2c2ac46318c66)) (q (w 0x1c2e4c2871c8c67 0x8aa319c6470c65 0x1cfc34649dd8472 0xbcc3c546a18d42) (w 0x257c18e49df85e2 0x218410a882693c3 0x2796178882a93c7 0x1892322c6450d4d))) (q (q (w 0xcdc3cf46a78ace 0x27a619b862293cf 0x187a4f5c69f0e75 0x24c436749ed89a2) (w 0x190632086b28d9f 0x1c82498c20b04c5 0x1c8c38746418c82 0x1c860ff825e8e1f)) (q (w 0x93a386c73f0e19 0x1cdc36c4935926a 0x1cdc36646d98d76 0x208c13487648d9b) (w 0x27c6125826b13df 0x18924f7c91113dd 0xbd443b49f38ad2 0x27d62b4859285eb)))) (q (q (q (w 0x1e624fbc4d70729 0x74414f49f9866e 0x167c103854c93f7 0x125c1ca49fd8b36) (w 0x129c1ca49ff8922 0x85e2b382169403 0x17fc30282d30b9d 0x27de26a89f69407)) (q (w 0x281629c85bb0bfd 0x17fc30182090a95 0x81410386048a97 0x984131821f053e) (w 0x89e1138262940f 0x1892349c7f10d25 0x1aea323c6470e76 0x1aee1c0800913ae))) (q (q (w 0x38406d803f0076 0x276201dc1110226 0x174201fc2a3054a 0x72152c62d05aa) (w 0x107c1ca41c5838a 0x17fc2908a028c5b 0x2284096879c8fe3 0x28261dd83a693af)) (q (w 0x13ca24fc49f09f9 0x1c92278c4f1071e 0x110423e44f38df2 0x125624a893e8e4b) (w 0x24fe2ff82090c05 0x13f2505c28904bd 0x5b2506c16d1256 0x1cfc3364a0f81e6))))) (q (q (q (q (w 0x284e4c0816e9423 0x1aea50ac32f0636 0x14d250bc3c7079a 0xc7250cc3c10772) (w 0x126423e4a1b9302 0x287e19e835e943b 0xe2c28481990851 0xfcc2c54a21871e)) (q (w 0x12dc32386e28b17 0xffc4cd84f88c8f 0x1552512c40d1447 0x14f42d04a278ad2) (w 0x1b9650886e49453 0x284609b84bb1246 0x18b2500c4a31401 0x49c25d462d8832))) (q (q (w 0x90c2c54a2b8796 0x75a2c5c5a10b36 0x7a40f3801d043e 0x16742c18394945b) (w 0x183c2254a2f9382 0x24ac2804a318c2a 0x103c51ac16f1467 0x4940b64a378112)) (q (w 0x28ee26384ba9473 0x13f2390c72104c5 0x28fe25c8a3d92f6 0x1bda520c91106c5) (w 0x10342c944f389e6 0x290e20684fe8def 0x1404522c99b07f9 0x28ce519816c948f)))) (q (q (q (w 0x1402524c40d0b1d 0x10344114a4b8812 0x293e2f08814949b 0x14ca362c6c50701) (w 0x25cc3124a518072 0x165e2cb85fe94a7 0x11ea52ac9630c3d 0x24ac0b64a578752)) (q (w 0x1bec35b8a1e9257 0x11ec01b847c94b3 0x296652c84fc94b7 0x207a52ec3370635) (w 0x13e252fc8150bc2 0x298e2c78a6189e6 0xdaa532c6cf0b1d 0x296c52b4a67852a))) (q (q (w 0x29a624184fc94af 0x14222a5c4990a95 0x25ec27f4a6b8932 0xfcc1f7850894db) (w 0x165e2cb850894df 0x151429982010c09 0x29ce20684f894e3 0x29ca35fc6bf0701)) (q (w 0x1cf639e873f0de6 0x29ce2c7870b0c3d 0x14c42998039074d 0x29de29e85fe94eb) (w 0x295a53cc6f109fd 0x4dc18f4a7b8932 0x29fe2dd862294fb 0x12ea540c1990ea1))))))) (q (q (q (q (q (q (w 0x10445404a83826e 0x1b0e36183809503 0x1ae4075867502e1 0xffc4cd84fe8ceb) (w 0xe02542c40f0112 0x267428046d98db2 0x1ba637c86e8933b 0x1b8e1af891f0dc5)) (q (w 0x188a1cdc39b07f9 0x14f42cd491f93d6 0x2a26044816e950f 0xd8a545c3970801) (w 0x26a40b74a8d85e2 0x6d40f549a98112 0x7be0da81ee83d7 0x173a224c3790891))) (q (q (w 0x6ec28845cf8a42 0xe9e1ba83a68a23 0x112a159c1b90565 0x6dc114444b86f2) (w 0x8ae0db822a8453 0x7b2223c379088d 0x6e415a41ed836a 0x253e28e894e856b)) (q (w 0xac21d4c3750751 0x14844a942b18372 0x174629085d092a7 0xf5a2c4c51f0b11) (w 0xddc1ea43d786ee 0xdde1bb83d887ab 0x161a1ecc51d0a9d 0x14742a6454f8a3e)))) (q (q (q (w 0x161e0dc895c8a9b 0x27724aec35913dd 0xdd450449dd836e 0xa9623082a493df) (w 0x86a504c3791461 0xdb41cf421b835e 0xf461b783d0873f 0x170229dc5150a75)) (q (w 0x6c415545c18a32 0x15de28b85768557 0x79221cc3710871 0x6cc28641e5835a) (w 0x1de03b83528a1b 0x2532113c097044d 0x138c51043538362 0x28860db8a2c929b))) (q (q (w 0x83a4d6c4e71359 0xdbc50b420f835e 0x281e04b8a06942f 0x2231dc63b0011) (w 0x18d4004463d8c7a 0x18de31b80088c6b 0xb2004c6390011 0x195c062402d8c92)) (q (w 0x18e633b81c2818b 0x70a324c6790385 0x19f40e146578cf6 0x70e33f81c28cef) (w 0xe02163c699058d 0x1b041c046798d7a 0x19ee39785e68703 0x19922f3c7330bcd))))) (q (q (q (q (w 0x1cd432e46658e7e 0xb639a802c8cbb 0x194a062c7350189 0x1be433346538e46) (w 0x195635c86548ccf 0x19a232fc6b90cbd 0x1cdc37e46698d72 0x19fe39b86c68cfb)) (q (w 0x1bfa341c7370d05 0x1ce432646998e72 0x18d639c86348c9b 0x19e2324c7390c91) (w 0x1cc431b46798e72 0x195e39886568c6f 0x2235cc7310d7d 0x1c6433b40098e32))) (q (q (w 0xe0638c83808cef 0x1b72327c6ef0c9d 0x1bbc31d46bd8dde 0x1afe37786c28c77) (w 0x1942325c6ab0c95 0x1aac32c46518d56 0x1aa635586a88cb3 0x7231ec6ab0c79)) (q (w 0x72400e41b5836a 0x6ee0dd801c8393 0x720dbc1b70039 0x71c00e41b98372) (w 0x1aae3d9801c838f 0x72360c7f50039 0x1ff400e46c39002 0x1b763c8801c8d8f)))) (q (q (q (w 0x72377c8050039 0x1d3c00e46f98ff2 0x3e00781d6803b 0x75a00ac01503ad) (w 0x1f8c0eb40198032 0x144c1b9850c83af 0x56e443815a8a1b 0x253a288c51b0a21)) (q (w 0x148415246fd8406 0x6ee1bd81ba854b 0x1aaa0ebc88703ad 0x222c36046ab8f7a) (w 0x1b0e44b86c28d83 0x1b72363c8930d8d 0x226c37746dd8f36 0x1be644786f88ddf))) (q (q (w 0x26b200ec7590039 0xf2c1cd46ff87ea 0x1c664cf86d08737 0x2972391c97f0635) (w 0x24cc491472f825a 0x3c0dc47318e4e 0x4dc5074733802a 0x6540c187710f6a)) (q (w 0x1cde1e584bc8e6b 0x202a39cc32d06bd 0x1d3e40f873f8bc6 0xda43acc3f30b3d) (w 0x1e6e1e58a108f23 0x164a3d9c3170ab1 0x5ba3f1c3610c82 0x1fe604487f58dca)))))) (q (q (q (q (q (w 0x19b23feca6b149d 0x269c0b747238e46 0x250a402c4031003 0x273a443c4911402) (w 0x250e2cd85a10486 0x18fa4a7c6e50979 0x220425d433b8676 0xcdc265812d0c4a)) (q (w 0x1e4c443894c934f 0x20344118569134e 0x20a430888170796 0x20741ca86130c0e) (w 0x253630788211026 0x1dc426580f31421 0x63c0d087930f6a 0x171453b49ad8336))) (q (q (w 0x209c2ec880a941f 0x25344438a0f104f 0x204c40e83950e9e 0xcbc3208360910f) (w 0x28b62658a2a929b 0xd82518c9c30b25 0x2a043c94a5394a6 0x2a06385862094bb)) (q (w 0xc72547c26506c1 0x3c3eb4a139426 0x164a3ebc0150032 0x20041ff4a918822) (w 0x572549c0891003 0x10444004a95801a 0xf2c4104a978112 0x2a6e09b8a969533)))) (q (q (q (w 0x2a7640a85e51015 0x1e4c0c18a9b0f69 0x208c2b483cb134e 0x208420d84190ea2) (w 0x184c40688290c1e 0x162a20cc8870c0e 0xf2c4d34a9f8a7a 0x9945294aa18ad2)) (q (w 0x14f42cd85a10ace 0x2a8e2b489a694a7 0x139c54f87931046 0x2a964148821103a) (w 0x269c52985691045 0xd4a553c32f0996 0x10d417882f705f2 0xc6c25e835f0422))) (q (q (w 0x25fc4cf86ad063a 0x1ed43368919026e 0x2a9c3c981830e6a 0x1dc44d6880f065e) (w 0x142453584a9102a 0x209c20c8a99154a 0x181c3098829101a 0x183c41085a51036)) (q (w 0x205a20cc8870e9e 0x106620c84358c22 0x100239ac4a3141d 0x285a1cec085073a) (w 0x1c6425b4887886e 0x285e35b835e935b 0xff254cc8810971 0x15a41e5861f12ce))))) (q (q (q (q (w 0x15a41e5864692cf 0x2a9637284b88c8f 0x99431285670b3d 0x4b454c8622954f) (w 0x100a554c3371533 0xf2c25b4aab8da6 0x1d1435b8364955b 0x1cbc2d684b886cb)) (q (w 0x246c1af45ad8c46 0x177c4054aaf82da 0x2ace20c8ab1904a 0x132c19e89750c45) (w 0x3ac23f49758b7a 0x2ade01881b4956b 0x2aa255cc4290a11 0x26143104aa98996))) (q (q (w 0x2af62b4858e9577 0x16bc2d4891f0e5d 0x10bc23e491f8996 0x2b0609b8a88957f) (w 0x2b0e17585bb0c05 0x16b6265812d0b59 0x2b161b186410b29 0x2b1e09384cb0971)) (q (w 0x10e23ebc81d0fad 0x10bc55646d98db2 0x2b26012839e955b 0xe52565c10108f9) (w 0x1c5a274c4e909d6 0x15a430f44eb8c7e 0xe5c217847a8e2f 0x112a567c4b7159b)))) (q (q (q (w 0x2b4623f847b01a2 0x2b4e1d0853f0a61 0x14c256ac42f0971 0x30421c4ad78742) (w 0x167c1e0859c95b3 0x10e435e870095b7 0x12dc2aa80c10a1a 0x1cec4bc87471476)) (q (w 0xd8c4074add8c3e 0x12da56fc2650532 0xff256cca3b15b2 0x1d42564c3ff1592) (w 0x1014207859f15be 0x1b9c35b86d31592 0x1b2436d8ad90dd6 0x2b742b686790702))) (q (q (w 0xe061e588111036 0x2b222b6c2990b41 0x1b6c364843906fe 0x206e06080090c6a) (w 0x12ec25b804b004a 0x26644bc83fd07fe 0x134a56cc4f90de2 0xf42269c6b90dda)) (q (w 0x13620083fd009a 0x13f21e8c63f0e11 0x13f235cc62312c6 0x1bea376c35f12d6) (w 0x14ca4b5c32f142e 0x11fa50bc537077a 0x25c40b64adf874a 0x142420f8ab295c3)))))))) (q (q (q (q (q (q (q (w 0xe2c1dc8ad095c7 0xe2c1d08ad095cb 0xe2429f894295cf 0x2bae1e58a9695d3) (w 0x1cb2552caa502d9 0x9944e44aed8c7e 0x2bbe175835e9393 0x137626f84dd0729)) (q (w 0xbac578c5bb0c01 0x1adc4c2835f0c46 0x101427f86fb0de6 0x1a1c10d4a5394a6) (w 0x41c56f4af38cae 0x294e29e8a5295eb 0x13602686cd1311 0x1b361ff86cf0b25))) (q (q (w 0xcdc27f89630c49 0x1f420046cf89a2 0x14c401c81ea95ef 0x127423f4af98a66) (w 0xbac1b14afb8742 0x11fc03e8a8a95fb 0x151c1ca4aff82f6 0x127424983949603)) (q (w 0x2b5e2a18ad69607 0x2c1629883bb14e9 0xe5257ec6b715f9 0x280a255c4ab094a) (w 0x14f453b8b0788c2 0x11741f689149613 0xe2c2a38a02922b 0x2c362bd859a9617)))) (q (q (q (w 0x1812587c2050fad 0x29c457c4b11860e 0x2c56197835e9627 0xd8258bc7070a75) (w 0xf045014b19865e 0x2244da4b1b8716 0x2c7e29c8530963b 0x12d423d83971225)) (q (w 0x28142c744b5885e 0x261437a89c30c3e 0x17242ff4a058de6 0x167410286049643) (w 0x2aca2bcc5790a92 0x25f425c4ab38716 0x25364a685949647 0x13fa520ca41101d))) (q (q (w 0x2c9e2b48b25940a 0x12da594c5c915a1 0x12d64bc84bb096a 0x221a52ec4cb14b9) (w 0xcbc24f44318862 0x2cae4bd84ba910f 0x2ac2586c62d1619 0x27343114b2d8c1e)) (q (w 0x2b6429e8a4c939b 0x29363ea8811103e 0x298e206856914c5 0x1694234873f1499) (w 0x120c26383cb1562 0x297a526c8271042 0x298c4118a4d0a7a 0x120c41088270a72))))) (q (q (q (q (w 0x2bf43004a4d898e 0x1f5c27e85c70df6 0x203c1328293052e 0x208c3a8856d0b42) (w 0x2b64202840d081e 0x2ac42d287d51022 0x11a439f87d5904e 0x20461e58483098e)) (q (w 0x168a371c32f0dc5 0x20822d1c5830526 0x294a408ca4d1022 0xefc5744a4d865e) (w 0x20a44088a9c94bf 0x2ac43038819165a 0x1c6c4cc84b49023 0xf2c20685690b1e))) (q (q (w 0x14f43a744b5898e 0x208441384b51046 0x13cc27f474f8a72 0x25e422684b694c7) (w 0x149427c873b15ba 0x12d44b38a050c3e 0x131c1e5840d0ad2 0xf2c3ea44b588d2)) (q (w 0x1f5641484c71042 0x121c56e85670701 0xf2c55885a50916 0x27242aa4381898e) (w 0x1bc435b874706c6 0x168c3a849c98df6 0x13fc202840f1286 0x1f5c407850b1392)))) (q (q (q (w 0x1dc4184830715f2 0xf2c40f87d50702 0xbac2e38469098e 0x16ec25a88230c0a) (w 0x2084414874f0bfe 0x1cfc4138ab10b4a 0x2ac44088607153a 0x14ea1c0cb2d1032)) (q (w 0x5b225ac5c106fe 0xe0421a45a381e2 0x103455e43819562 0x16842be8b0e886b) (w 0x2a6c3a8473f8b36 0xf2c0c181990f6a 0x1424406882109ea 0x10641c486130c1e))) (q (q (w 0x2434527474f8962 0xf043a747b5902e 0x209c5598419094e 0x129c3da8ab10702) (w 0x10642a1881f077a 0x1ed64138ab10702 0x14c45398525103d 0x20841dc856912ce)) (q (w 0x2acc30785b10e9e 0x1ed42ff85bb1052 0xe045588419094e 0x143c56b4525904e) (w 0x149629288168e9f 0x1f5640789b31399 0x149629286111561 0x1d440cc81a30fa9)))))) (q (q (q (q (q (w 0x16ec41485250822 0x1ed430282eb0bfe 0x2ac41c08419094e 0x66c5204525904e) (w 0x171c39f89428ea3 0x18b42a385ff0c0a 0x207440985251046 0x106425383891566)) (q (w 0x149641383811562 0x150c1e087fd103d 0x209c1c08ab10832 0x142421087508e7f) (w 0x1acc4888a308ea3 0x14243a884210336 0xbac59688210ad2 0x129c52e873f0c0a))) (q (q (w 0x132c3c984c1104e 0x205c55883810832 0x2b8a39fc5251052 0x1cfa253c419094e) (w 0x130425388230c22 0x209c1c08ab10a4a 0x16b21c0cab10c0e 0x15ec1ca44a7866e)) (q (w 0x16b62e686028a4b 0x188a39fc4f30b25 0x9dc31f45bd8b7a 0xae41a9475184e2) (w 0x1ed601881ea8f27 0xdac29c82650b21 0x1cb425a47d58c02 0x170225ac63f0e12)))) (q (q (q (w 0x170231fc6bf0e56 0x114c31f472b95da 0xb16312861f058a 0x1682229c44508f9) (w 0x13cc280472d840a 0x115c22547fd8b1e 0x15141848604901b 0x20460ff81ea901f)) (q (w 0x24f440bc4f30b29 0x25f418e4819882e 0x207e0788a10903b 0xe6e1e589ad0735) (w 0x14c2410c7f51459 0x184450148238a7a 0x20a61828604904f 0x173a029c05300f1))) (q (q (w 0x25f6300896788be 0x1cfe20b873f1279 0x165240bc8170a01 0x4b425c493d881a) (w 0x26ce29c8594935b 0x6d24e4c9691485 0x221a520c03501a2 0x4fc3ed4887898e)) (q (w 0x29662688a58949f 0x297619e84d1093d 0x272539c2fd1089 0xcb41b04a9b8496) (w 0x131c4b68b18953b 0x2ace19b86249563 0x12ea56cc20b04bd 0x5045274add8796))))) (q (q (q (q (w 0x2b8e32089f4949f 0x2bb624682fd0dd9 0x2bf609781330c79 0xce41af82c10c45) (w 0xcbc4f08b188583 0x4c409a863a961f 0x139c2718394965b 0xca417b835e89c7)) (q (w 0x6400a87da965f 0x95c4084b319076 0x3c59848118062 0x2cce2858b1e9663) (w 0x2ac259ac28d04bd 0x2cac27c4b3784d2 0x27741314b2b826e 0xabc2dc49dd84c2))) (q (q (w 0x128c5868a00855f 0x2ce60f38532961b 0x12da59dc3cb0ab5 0x1f6a59ec4fd12f6) (w 0xffa0a9c153029e 0x20ec5984b3f9336 0xd2e1a7834b1663 0x96a1a7c20303d9)) (q (w 0xd0c5984b4183ce 0x4b44e34b43868a 0x2d1e093816e968b 0xbc44c384a10efd) (w 0x271c4f589f2930f 0x2c1c2ff49eb866e 0x2d2616682b2960f 0x290623d8a4108fd)))) (q (q (q (w 0x9425a5c885049d 0x85449a46938d26 0x203423f493593ea 0x6e606781b8969b) (w 0xea25a7c3690355 0x120423e83bb8776 0x2d4e11789d896a3 0x2b8e13d8ae31631)) (q (w 0x98a1ebc3d7097d 0x2d3a5aac1b7036a 0x4143f5411b8236 0x80c0f54b4f820e) (w 0x20da5abc5310a6e 0x1a8418c4987930e 0x2d365a6848096b3 0x2d6e0f181dd13b1))) (q (q (w 0x1d52530ca6113e9 0x2a042c84b5d84da 0x181430185390b76 0x2d7e4df88e89503) (w 0x27625b0c26b1519 0x9425b1c3730a26 0xd9c1854b658116 0x2d9e301893f059e)) (q (w 0x91e11e824700c9 0x120423e80330775 0xc401985368777 0x2dae06a847c96d3) (w 0xc625b6c53d0a65 0x1492151c2a30662 0x1ac4ec45259382 0x36c0b2406980d2))))))) (q (q (q (q (q (q (w 0x2443a6406b8252 0x178c41640db8116 0x178c4654b6f90de 0x10442ca4b71906e) (w 0x21042f188f096e7 0x1ff620687fc91e3 0x14025bac4110ebd 0x236259fc40d167e)) (q (w 0x178c4194b778bc6 0x179441e4b798bc2 0x13f25bccb791152 0x3c44da4b7b89a2) (w 0x20d42f288a096fb 0x23dc2f1884696ff 0x2e0e20683fe9703 0x1b0a5c2c0910f75))) (q (q (w 0x2e1e4728015001e 0x2e26141827d001d 0x215c00a800f0fbd 0x12ec38c83fe9717) (w 0x6dc0da825a971b 0x2e3e0eb8015001e 0x97c12d8059156d 0x2ade00c8b8a80b3)) (q (w 0x2e2e19286130565 0x27ca5c7c019171d 0x2e4619e84cb06ca 0x16844e7c3ef139d) (w 0xc8412d4b938b3a 0x25c04c81c8972b 0x2e6650b83a6972f 0x96a5cdc50f0a65)))) (q (q (q (w 0x14da5cec2050402 0x13243d74b9f872e 0x298c2ca4ba1898e 0x2e8e206850094c7) (w 0x1df25d2c38f084d 0x16825d3c8c3091a 0xd942de4ba98c5a 0x16f64cc83fe86cb)) (q (w 0xffa5d5c3cb07f9 0x11145a84bad8796 0x25404b801c96a3 0x2640bd4baf8132) (w 0x2aac3734bb1820e 0x1402555c4b7072e 0x14b42ff4bb3881e 0x41c019817a976b))) (q (q (w 0x1e7c26888c4976f 0x184c5a64ba19742 0xc940678b8a969b 0x1a9e4c286a69773) (w 0x13d25ddc32304c5 0x27125dec3890716 0x15a43e549c59742 0x96c1128b92977f)) (q (w 0x11f452d81089783 0x184c288853294b7 0x10841ca4bc38c2e 0xe2c5d244218836) (w 0x10ac1c4842c974b 0x10b62f287b68857 0x2e74130805b0455 0x2f1610282010396))))) (q (q (q (q (w 0xe2c1c1862d15d1 0x2f2629e859c978f 0x11ea591c12d1645 0x177c3db4bcb8a52) (w 0x14225e7c7cf179b 0x165c3174bd18c5a 0xb3c3004597909a 0x2f56182860097a7)) (q (w 0x2f4e2e58bd30c5d 0xe525ebc3cb0f81 0x14f43e44bd98846 0x2b4400683a897b7) (w 0xf0c1ec4bdd8896 0x155a104c5fd0412 0x131c3e043c3842a 0x2f7e2a285328aaf))) (q (q (w 0x11261d3800d0891 0xd561aa81d106ad 0x10a21abc0391481 0x1424214c38b071e) (w 0x6d25f0cb071406 0x23fa0a8c15102aa 0xef452b41558796 0x16c12d4be388f6)) (q (w 0x13842c4862e80b7 0x16c13044e1871e 0x262c2f18bda80b7 0x117c29245898f6e) (w 0x14963028b930c02 0x2f6e103820304c1 0x26da5f2c5491725 0x1c0f249b7812e)))) (q (q (q (w 0x1c0c38286830cf2 0x1e28a81f70a76 0x1a0e14a82911661 0x5c25f3c40d1081) (w 0x16ec16c4be98122 0xc6c31180d90542 0x19944bf898502ca 0xdec2884beb866e)) (q (w 0x1cce00c87328a23 0x2b9a572c3bf15c9 0xe34585449d893a 0x261e1ac89869617) (w 0x12525b1c1b316c5 0xdc436c44958022 0x18fe28c863e8db3 0x28ba5f2c1cb17c9))) (q (q (w 0x6b45ad4a2f83a6 0x27c00580a096b7 0x2860eb8732813f 0x209a399c6191699) (w 0xcdc48f48278c16 0x2d3613d8b90923f 0x2ea255bc857156d 0x29441d34b91851a)) (q (w 0x2a560058a9494a3 0xd3a187c30f06d5 0x13f25f6c0390a5a 0x103c3b54bef92d2) (w 0x16c11e822a97e3 0x1b3c4594bf384b6 0x16725fac79d1146 0x27ca5fbc51d0a3e)))))) (q (q (q (q (q (w 0x14425fcc6f3130a 0x116455c45658aca 0x14ea55cc38b071e 0x144429843d187a2) (w 0xb5616a860097f7 0x545fec01916a9 0x9f414181d71712 0x2e665cc85369713)) (q (w 0xfde2cd83f71285 0x2e3a5ffc4c710f1 0x28b2600c3450686 0x27fa601c73b12f2) (w 0x640dd4c0589ce 0x301e28d800f002a 0x173a604c0190369 0x10443b345cf88b6))) (q (q (w 0x1eb426588c29817 0x48c090863c981b 0x30465fc8a42981f 0x180a609c0ef0c79) (w 0x1c2c4fa4a7f94fe 0x1174301470b93e6 0xefc3024c158b92 0x183c3e54c178782)) (q (w 0x181260dc7cf1833 0x1514300896792ce 0x4b45c64c1d860a 0xc046034b8d8796) (w 0x1be25eac60117aa 0x237400c8015001e 0x6400781b6983f 0x16662cc86009843)))) (q (q (q (w 0x103c04583cb1445 0x1fac24185050fde 0x182c2608603111e 0x742cc862f0c12) (w 0x4400b801b1026 0x1b0c2ed86c0803b 0x85404587549027 0x13ea447c24d04a2)) (q (w 0x4b418f44fb881e 0x1e944798215054e 0x1a344bf85e310b2 0x176c41e488f911e) (w 0x223c611c8431447 0x1fc1998b5a911f 0x2214334894b02ce 0x6b40ee81e300d2))) (q (q (w 0x1a43758adc80d3 0x20e43a9883d025a 0x1a63ca882b105e 0x1a8c347808b1295) (w 0x83c153812d063e 0x22243b088f311ae 0x77c0ed88590f4a 0x1a6447806903c2)) (q (w 0x1a446085db1175 0x1a444b484fa80d3 0x20fc46681e116ca 0x1a6034876311de) (w 0x1fe16c811901cd 0x46640982b5001e 0x2cc00c82b700d1 0x1a61c084830232))))) (q (q (q (q (w 0x250408cc1250f3d 0x99403441dd82de 0x130430586090c0e 0x18042a384e90a7a) (w 0x7460a85e916be 0x141453382990522 0x18341b5862f0c06 0xad403f4069932e)) (q (w 0x13a40348013002a 0x2d7c30086030a8e 0x1834303862f182a 0xa64148801d0bd2) (w 0x16644cb8a6706d6 0x14f457c401d86d6 0x2e1c2ef868280d3 0x14842e185cb0032))) (q (q (w 0xdac1488a67003a 0x1fe29c8af0803b 0x6430385df170d 0xd341a885e916be) (w 0xd341a88b31003a 0x189c30041e3803a 0x760f1801d0a92 0x4620f1c3cb1169)) (q (w 0xd9c00e4119826e 0xa9e2ef87da841f 0x4400b801b0d86 0x17ec2a385fd0b2e) (w 0x167215ac6070a3a 0x7410782b506d2 0x17243158bd0841f 0x147c2bf8a010bfe)))) (q (q (q (w 0xc14107858103ae 0x165a15ac01d0602 0xad42fd854706ce 0x16042bf81d71402) (w 0xc14180820f0a3e 0x177c598420f803a 0x6400786c3056b 0x147c3038333802a)) (q (w 0x7418283010b02 0x2cc42f186c0869b 0xd9e00e8301060a 0xc14274c5e31661) (w 0x3c46c801d0602 0x74182830106ce 0xd9c5bb801486cf 0x7418083051662))) (q (q (w 0x6427488d886cf 0x74180830506ce 0xc14603824b00d2 0x2e3a1b3c01d0602) (w 0xd9c3eb828b17ee 0xd9e00e83050602 0x13a645785df1065 0x308c2ef85e311e5)) (q (w 0x3ec078877a8b2f 0x16664dd88f281f7 0x1e0a313c5e31151 0x178c45d462b8bc6) (w 0x20cc219839a8d87 0x177c41f8835107a 0xe1c22c8a570b32 0x1014260819709de))))))))) (q (q (q (q (q (q (q (q (w 0x85441f439b87da 0xfb421344ef9056 0x167c29e85fd0736 0x1824305859d15b6) (w 0x181c148820f003a 0x1672107c34d06ce 0xd44107862f0bf6 0x741a683670522)) (q (w 0x83e2ef8834803b 0x21121a6c5df106d 0x210a1a8c9070bbe 0xd461a885d30bb2) (w 0xd5e005801106ad 0xd9e09681370f1d 0x20ca1cdc1270f2d 0x3ce07d877301e6))) (q (q (w 0x25022cccbad107d 0x1b022fdc24f1272 0x236400a8019001e 0x93c4b783fe8c5f) (w 0x204e04385fa8faf 0x24b2447cbef0d21 0xd82479ca430122 0xbc41af496f84d6)) (q (w 0xc6c027821a9377 0x7dc29d4a678632 0x151441441f78a4e 0x26e604889b88a4f) (w 0x2b6e13480871369 0x2bc62ef85e5115d 0x2dde290851d0bfd 0x2e1e4f8891110e5)))) (q (q (q (w 0x252c41f81e111dd 0x254443841e184a2 0x25459a4c1591fe 0x207640e84ba9847) (w 0x27d219cc3390675 0x1334362433b881a 0x12245254c25899e 0x2d665ac824c9497)) (q (w 0x309e29883b914e9 0x10542c783b30a01 0x1acc4e1833a9853 0x82c18f433b86c2) (w 0x15d61f285749857 0xe7a616c4c709fd 0x2be2617c63d0d96 0x17d45f74af983fe))) (q (q (w 0x2fbe31189cd0e86 0x2fbc2f785ed0dd9 0x4ce09986308ddb 0x2f7a5f7c53d0c01) (w 0x85c1b04bdf83ce 0x8f45c942178c4a 0x22b44d58c319792 0x1a1c5334c338a46)) (q (w 0x299e31388328d0f 0x1a7c18d82e51245 0x20cc1af86ad1232 0x248a61ac137065e) (w 0x30d416f82db0e46 0x20cc30888a1026e 0x2bc43df8869065e 0x275a391c84f1066))))) (q (q (q (q (w 0x294c4564c358306 0x30e608f817a986f 0x1a1a61dc27b16e5 0x19144c2865713e6) (w 0x1bec379827105b6 0x22b42068a431562 0xcbc3f288a514a6 0x195e17682ef098e)) (q (w 0x1a1e26389f3186d 0x30de31285530975 0x30dc26581830f39 0x1a1c4518c35063a) (w 0x1a7c4bc8985128e 0xcbc1af86ad0d5e 0x195c45146879142 0x22c4178877b0312))) (q (q (w 0x21a412588330d0e 0x183c45586111142 0x2bc4391884f14ce 0x82c50546579066) (w 0x1c8e39a862c8d0f 0x22c6491819301e5 0x5bc18e807d15b1 0x299e3788a429417)) (q (w 0xf841d784550c7d 0x189427f81650c46 0x1c2a1f0c4d109fa 0xa24456875b082e) (w 0x282a61ac2650516 0x22a2505c9330c8a 0x120c45685bb14ee 0x27cc31189470bc6)))) (q (q (q (w 0x282c37d874509fa 0x4dc41984c7186a 0x3cc3988590986b 0x2a0430084a90a72) (w 0x15a44a385c70602 0xa0c13e88ad0fce 0x1e72398c2650516 0x282c375819b145a)) (q (w 0x22ac61a88a30e62 0x183c30888a1026e 0x15a454388ac8e63 0x178c16288a90ace) (w 0xebc20289470bb2 0x28ec27e84ff0792 0x20cc452887b098e 0xf240cd88a28793))) (q (q (w 0x24644cf89850de2 0xcdc3ce88b10cda 0x228445581370e62 0x213c2d286110c1e) (w 0x20cc57887bf0cae 0x1cc64c081728793 0xc0430148b1863a 0x251c2418a0b8b8e)) (q (w 0x15a40c788a30e7e 0x9941e4860f1156 0x9f43f382890eb6 0x195c14588ad0506) (w 0x1f9e20b8c2c8507 0xa0e419828315e1 0x2a0603e840f1719 0x30cc20b856917e9)))))) (q (q (q (q (q (w 0x22844558a8104be 0x134445486110c1e 0x1e744a385e315e2 0x62c0c088a30eb6) (w 0x213c30e8833031e 0xa0e14183c90cae 0xe521e4c0f90c61 0x18c232bc4ab141e)) (q (w 0xb7c1af4a81811e 0x275e30889d6971b 0x1aea5fac60f1155 0x115405a8023075e) (w 0x13fc31183e3008e 0x5940b7816d09fa 0x190c4b4873b02ce 0xc6c352869f0cce))) (q (q (w 0x11e19b812509a2 0xebe09b84c715c1 0xf8e09b86111141 0x1cec0b280df07c1) (w 0x1a9434f866712d2 0xa0c30388b281bf 0x2a243728a2a8507 0x1ab448c8a8887c3)) (q (w 0x1aee13d83610ccf 0x26b2450c031069d 0xa0c2744c2d8992 0x30ce092831a8507) (w 0xc6a61ac5471751 0x30fe1af8c3d85b6 0x1bec620c9331511 0x10145434c4389fe)))) (q (q (q (w 0x9341718318988b 0x181422f8a2e988f 0x26ac5e48bef0a4a 0x22a443e88a7115a) (w 0x312610a8bf49153 0x312e419860f15e1 0x311e494869f188d 0x254416d82dd16b1)) (q (w 0x2d661978c470d5a 0x74421186570615 0x2f945c985a107de 0x22b44d5875b1792) (w 0x99413582691152 0x312c455821516b2 0x251c313852315e2 0x20cc427887d114e))) (q (q (w 0x21a44598283102a 0x27041f983948c4f 0x4bc09946578b3e 0x4bc398831e825f) (w 0xb9c17181db0c72 0xb940b9413383be 0x3dc1e44173862a 0xb9c3478252862b)) (q (w 0xf2618e88b10d46 0x25fc3218173063d 0x4cc129868d0d22 0x2441e483350662) (w 0x20cc3f288a510f6 0x205462487bf07c6 0x13a442782831166 0x213c0c089d68267))))) (q (q (q (q (w 0x37a0b9c6270266 0x271c5fa40df89a2 0x1e743bd833701be 0x169443d8181030e) (w 0xf26263862281bf 0x2054427817301bd 0x189c09988b30506 0x37e4a385e91146)) (q (w 0x2bc20b9c5671791 0x189a06fc83301be 0x181c09980df031e 0x14ea06fc83315e2) (w 0x8d42c985910762 0x3cc3df41338462 0xec622e86568507 0xc721f1c3cb1039))) (q (q (w 0x1a7c4bc8985186e 0x16461e58a8289d3 0x123e33c86e1091d 0xcea03fc07f0c41) (w 0x2c0219dc32f04d6 0x160e2cf85a10b06 0x160c313c41d17b1 0x195e10a83188b07)) (q (w 0xc7418c80bf0f25 0x1a362638a42817f 0x1a8e02d822b04b5 0x15da370c08b07fd) (w 0x108c2d044eb89d6 0x2444a0453f8a7e 0x1cc613d89f48aef 0xc723adc0910bf5)))) (q (q (q (w 0x1a8610a894b0d42 0x93a292c5250b39 0x230a3bdc2690116 0x14023c9c90b098e) (w 0xe5c29a479d925a 0x5c449c82528f7f 0x205613083808fcb 0x28fc27e84711255)) (q (w 0x11ac2368aa4909f 0x8fc5e4446d909e 0x2bc59a423f848a 0x20f429e8840815f) (w 0x103c2068764909f 0x228e0938a0c90d3 0x2102452c5450a69 0x9fc12f48a98bca))) (q (q (w 0x2443db48b1843a 0x277c53987729257 0x277c17a8776925b 0x1efe0ec87be85eb) (w 0x11a407980f50edd 0x75c00a8c2081eb 0x172c18186029273 0xc4416e82509357)) (q (w 0x228a4e3c6b7110a 0x22c3b348a38992 0x1da4179875293af 0x2836518867093bf) (w 0x21ca37bc26b0ded 0x13cc5214a31881a 0x13cc5244a3f8dee 0x11940744a739486))))))) (q (q (q (q (q (q (w 0x103453140c98192 0x11961e58a3a81d3 0x298e3b584c70eb9 0x9422abc5570fa5) (w 0x2a96356892905ce 0x2c063d4833d1209 0x2f663d48127117d 0x2fd63a985e30ec1)) (q (w 0x20d2610c5d90ed1 0x211a623c8c30bb2 0x1eb2624c90b0bb2 0x24cc5a34c4b8bb2) (w 0x11b609b846c989b 0x1d4c423840f166d 0x313e29c8818966f 0x2162610cc210ea5))) (q (q (w 0x312c3ca4c518bc6 0x314e29e86049897 0x31561bd83750a61 0x315e1af89371601) (w 0x1eaa62cc3391849 0x4dc4154c5b89a2 0x317e2e4860298bb 0x23f2236c4c708d9)) (q (w 0xb7c4dc49e393c6 0x2a944da4c6185ba 0x3184631c363154b 0x2bbe3568aee98cb) (w 0x1bb2633c65b01f9 0x6b41294c69898e 0x1ab461f4c6b835e 0x30fe336891912fe)))) (q (q (q (w 0x31b61b6836f1009 0x4f631b86610279 0xf2c3d346378182 0x22ce4c188b28cc3) (w 0x10c625d84310971 0x26ca4c1c303001d 0x6436e49b38e36 0x2e4a637c015001e)) (q (w 0x22f2122c59d048a 0x1802638c8ff098e 0x1c645414c738b8e 0x29f610a8a7c98eb) (w 0x187a63bc57f150d 0x8e449c4c799102 0x288e2ef8a2298f7 0x1baa63ec12502dd))) (q (q (w 0x49c54b4c4d989a 0xa446034c7f8796 0x13244b88b469903 0x1eb45a288c29907) (w 0x321643088fd1216 0x321e42e821511f1 0x322643189410fa5 0x1d7c5ba808b1269)) (q (w 0x31366268a2c9917 0x1f4a646c0910f71 0x2d7442e4c8f8122 0x1a9e353859e96bb) (w 0x324641585d910c1 0x324e42085d91205 0x1faa315c62b0ee5 0x325600c8015001e))))) (q (q (q (q (w 0x325e461813710c1 0x1d2264ac8b91929 0x13fc2078769091a 0x12344854c9989fa) (w 0x131c5f84c9b8f1a 0x326a64ec50109fa 0x326e64e8c99098e 0x21c264fc08b0eb9)) (q (w 0x1b9456e4ca18c1e 0x2d7c0504ca382de 0x2d7e5d9875c8143 0x2e9c5d94c9d993a) (w 0x2e9e64c8c9b14c6 0x2312644cc891189 0x13b264dc863026e 0x4dc3aa4ca587da))) (q (q (w 0x5c40b680870eba 0x32a61c784ae994f 0x2cfa655c40f0ecd 0x85447f4cad8122) (w 0x10343ce4caf90c6 0x2fe427e479d8122 0x103c2de4bf989a2 0x3c60445bd8de2)) (q (w 0x2e4a604c01503ae 0x72c14a8cb18a82 0x32ce20687cc852b 0x27cc2dd83270fa9) (w 0x1bcc4e189850c3e 0x27ba3eac4fd0dea 0x1df24f7c03708ee 0x49c4284cb58c22)))) (q (q (q (w 0x174c3c54cb78f2e 0x1e2c2ea87829973 0x206613688189977 0x32f651c89230f3d) (w 0x31ba4acc959049d 0x27cc45f47a38f46 0x1b3e2b486ce98df 0x32265fc08b0ed1)) (q (w 0x92c5c340c985ae 0x209e5bb8826970f 0x30725e3c38d178d 0xe3458d4c1d839a) (w 0xf4628a83d09637 0x30d222bc4571571 0x145c2ba45158716 0x13ae28b84ea8aeb))) (q (q (w 0xfa099c1c10265 0x74c2c1403f8362 0x14965fb85248b07 0x14521dfc3bf1635) (w 0x2fdc1d843838706 0xa4e14985828763 0x24e228ac40f07fd 0x15a4466423d847a)) (q (w 0x14f452888228b07 0x321c136876294a3 0x4b43d74ab9842a 0x214426587969637) (w 0x24d62088934986b 0x22ea660c12d13d5 0x13f245dc7a5025a 0x243c4674cc3898e)))))) (q (q (q (q (q (w 0x2ad61cb8ab4998b 0x331e4288a2d0f2d 0x33263e980890ed5 0x2b72665c6111819) (w 0x18644604ccd825a 0x24d61368934999f 0x3302619c3371865 0x1f2c3c787c10996)) (q (w 0x2312668c7cd0f72 0x1ebc3e9876b18fe 0x2afa669c90511fe 0x2f1c1ca4cd58906) (w 0x135630a84d509ae 0xcdc1b384cb07c5 0x1f4c3e587c1042a 0x7921f1c7b90f1e))) (q (q (w 0x19241a986850006 0x145c1e141e58362 0xaec0f981e50a26 0x29f418e82530462) (w 0x1c3434782151296 0x4dc336867112fe 0x7ce105831883cb 0x2b7215dc28906d5)) (q (w 0x4b42648a4312f6 0xd9c08c87c08787 0x1f2451c87a489af 0x2440f285768a27) (w 0x1a162bb87c283cb 0x29f64318cc710b5 0x24da663c40d1755 0x205c37d85f30d6e)))) (q (q (q (w 0x24da40bc26b0a02 0x17c42fa85950c82 0x25e45334cd784d6 0x1bb266dc4b919b3) (w 0x295a66ec4c7065e 0x8545874cdf88ba 0x2e244bb801499c3 0x2e262e2854a92ef)) (q (w 0x11ea671c49916ed 0x25721bcc37906ea 0x166a672c26504be 0x2fea28fc51d0a3e) (w 0x3341eb4bfb8c2a 0x82c31943d78026 0x339e08a81088c67 0xe5207ac0f50505))) (q (q (w 0x126424b88e91136 0x33a62088ae28507 0x211c41f87531056 0x22c49a4ceb9082) (w 0x22c19686a0926b 0x20fc3a9880b1056 0x15403c4ced8f2a 0xf601e803e80ab)) (q (w 0x1c2a03cc10508a5 0x9ec548445384f6 0x2a4619e89f28e17 0x17fc17585bb1399) (w 0x161c2dc4cef8c0a 0x33c62e2843d0c06 0x7540e7830b137d 0x1d4c61d8840937f))))) (q (q (q (q (w 0x33d629e8b0499e7 0x216c42e8a9110c5 0x7fc5f24cf78f2e 0x33ee29e853319f3) (w 0x22c3504cfd80d2 0x283c21e8a7a99ff 0xc2c3024a7b8932 0x29dc538853d0b9a)) (q (w 0x116423085b89a03 0x34161dc847a9a07 0x2b12683c27b0ea9 0x114a684c27b05e2) (w 0x278c5874453867a 0x98c2ec890b10c2 0x162c2cf8bed04ca 0x25e425c8c469a17))) (q (q (w 0x342c67283630d5a 0x33b2672c4c105ea 0x167c5f6826504c6 0x184c30786070b16) (w 0x183c6728ceb08fe 0xe44217847f0c26 0x181c23e845909ea 0x327c4a54ce59326)) (q (w 0x261425c8cf7117a 0x1ab4357892912f2 0x24dc580835a99db 0x27ac4394b0199da) (w 0x21243cc887110f2 0x281c1c08b871602 0x180c2ff82eb17da 0x29bc1d48ce514ee)))) (q (q (q (w 0x57427a800b00be 0x10bc22284590b66 0x5d45de847d08fe 0x6240c6818f02ee) (w 0x183c30384c10306 0x207202fc11f0c26 0x1d541e58215065e 0x9a43b1875d0ed6)) (q (w 0x5d6132825f0702 0x1a82580c5d9107d 0x1d4a350c8fd197e 0x1a842ec883f19fe) (w 0x312c19b8c488d43 0x20b2672c6a1197f 0x27ac3d64ced85ea 0x240e47e890b1206))) (q (q (w 0x20fc3ca89eb1081 0x2b7446249eb908e 0x17644f54cff91fe 0x141c02f49039206) (w 0xe040ba8ce080bf 0x1f8437c889f025a 0x1f7c0db86dd16aa 0x5e40828107169e)) (q (w 0x1f6c2ec86ee8dbb 0x5ec22280330ddf 0x181c36e847d08fe 0x6340c786130c1e) (w 0x24fc0e4830a8fbf 0x11142d980330c06 0x1b7423e847f02f6 0x6240c6818f0fbe)))))))) (q (q (q (q (q (q (q (w 0x184c30786070982 0x278236ec18300be 0x19413283630416 0x29bc1fa83e90b3e) (w 0xd8a3efc9af0a0e 0x16c150826513a6 0x11ec29486fd1a06 0x15343ef84f508b2)) (q (w 0x147c2c58bbd17b6 0x181c4d785070c1e 0x18c12382288a9b 0x1a8413281750b3e) (w 0x13044d7854d0702 0x141c309860f0c0e 0x2312123c6131922 0xa840f946fd9636))) (q (q (w 0xfa40f9c2d900ca 0x4c27a80e707ea 0xf5403d81f281cf 0x54073838f08c6) (w 0xf52073cbdb0502 0x8e403241f387d2 0x81c073829b0482 0x261431285670b3e)) (q (w 0x16ec35686af0d3e 0x26bc37e89cd06be 0x147c2c581f30982 0x183c49682471922) (w 0x184c30383550a0e 0x90412f40e7861a 0xfd4350807b0702 0xc74105806502ea)))) (q (q (q (w 0x1ee4d781f30982 0x1ec623812d1895 0x26bc1af86ad0d3e 0x1e5c5a6885c80f7) (w 0x214442d875510c6 0x24b4073807b048f 0x183c30381791326 0x63c0c4818d0c26)) (q (w 0x252c5808c8480f7 0xd6c35689290d3e 0x27c2073cc91135e 0x24b407382650b3e) (w 0x106427a8a6f1326 0x5ec4c6845900fa 0x184c307807b08fa 0x141c3038bbd031a))) (q (q (w 0x1e5203dc18f0312 0x22ec2f18835135a 0x1ab434f8979063a 0x20aa14dc9af06b6) (w 0x82c14d830d98a2 0x167c03282eb04ca 0x16cc53783f50c06 0x29ec52b84f5085e)) (q (w 0x183c0f984c1153e 0x2ddc2838607177a 0x184c02f86dd00f6 0x1c84120829e8537) (w 0x2742120c06504be 0x22f21aac31d0d3e 0x4b4330435b98de 0x25e44c2835b096e))))) (q (q (q (q (w 0x10bc1af86ad0d5e 0xd5429686fd08f6 0xc2c0f685c70bfe 0x82c10f86730402) (w 0x26bc0058a070482 0x19e03381668483 0x82c10a80650f4e 0x1ea21eac9af06aa)) (q (w 0xd6c09687a713e6 0x19944c283d50dfa 0x10644ae835d0d5e 0x91c0c689af0482) (w 0x33a43ba4241831a 0x1e143c687870e92 0xa6c675824105e2 0x183c0f986130982))) (q (q (w 0x6243038bbd031a 0x17c36e807b031e 0x19a403380648483 0x2b7440e86eb0416) (w 0x21e409683370796 0x2124435879910e2 0x184c30384c10482 0x1b7402f860f03e6)) (q (w 0x2dcc3b14067831e 0x1a2c4e18215190e 0x91c4d7835d0d66 0x21e4660887283e7) (w 0x2124435879910e2 0xbac29c8b8703e6 0xea430185ff14ee 0x11f423f84190b66)))) (q (q (q (w 0x19c03e8179012e 0x2c309860f0982 0x63c3038bbd031a 0x17e02f86dd00f6) (w 0x19e1e582150fad 0x33fc03dc4b906b5 0x17a0f9c985133e 0x2fb4520405f8306)) (q (w 0x40c07f86ee8483 0x9946724247834a 0xa944a9811906d6 0x6e42dc83e31a06) (w 0xdc23c83a90a52 0x184c3038bbd0c1e 0x14dc53789fc8537 0x11ec22c85b709ea))) (q (q (w 0xf5628f8607177a 0x162c1c0829b048d 0x181c283860f0a3e 0x273464780e6848f) (w 0xa644c9892d135e 0x184c1c084c1048e 0x17440e480ff0b76 0x14a468184790b72)) (q (w 0x147c2c58bbd0752 0x181c0dc85070c1e 0x167c6488265006e 0x14a468184f514de) (w 0x2ef401b81b90752 0x147c2c5824107aa 0x184c02f85070c0e 0x2b7c37740e78c1e)))))) (q (q (q (q (q (w 0x116427a8a6f13fa 0x181c5de847d088a 0x2fcc2cf42478a3e 0x39c4ee809b015a) (w 0x17c1ea8247006e 0x147c2c582410c26 0xde283860f0c0e 0x1ab40ee89510f75)) (q (w 0x78434889290c86 0x2b40488588815b 0x2314657875a815b 0x2b618680ad0fa6) (w 0xa340d289830135 0x2b41c089dd0502 0x180c13282eb06d2 0x295c53785b30b3e))) (q (q (w 0x29ec54f854909ea 0x147c2c58241006e 0x2ef402f86130c1e 0x312201bc5070c0e) (w 0x2b649689af139a 0x4643368beb1895 0x1daa073c98b197a 0x231448286fd15d6)) (q (w 0x68c07387d311fe 0x254c2e880ad1326 0x16e468185bb054a 0x11f407581b901fe) (w 0x6d41d484450a5e 0x13044ee8a4106ae 0x17c3038bbd0c1e 0x240a056c0370c26)))) (q (q (q (w 0x2b41c0898b0232 0x17c30786070982 0x7e433b40ad806e 0xb0411685190db6) (w 0x188c22784391632 0x6c467f80e786be 0x1ab418d831d0186 0x25fc4cf898503e6)) (q (w 0x4640ee866d1232 0x32442d289af1316 0x6c6303860f0c26 0xce019802f08fd) (w 0x6c44c981a30136 0x11a464880ad00fa 0xdc02f86130982 0x24642bb88bc815b))) (q (q (w 0xd8458786ad042a 0x321c17883548373 0x27c4135819f0f0e 0x334408c89eb0372) (w 0x33bc12089dd0702 0x1adc5c64247935e 0x33fc1e586eb1422 0x211c47f88c50dfa)) (q (w 0x91e4d782470fa6 0x21ac4388aa110f1 0x1e9a14dc8730f32 0xc7419b879f15ba) (w 0x32f4336897f133e 0x2a843e642a58232 0xf563e087cb0f1e 0x97c075820b0549))))) (q (q (q (q (w 0x1814222836908fa 0x27741ab8241036a 0x1cba120c6130c1e 0x236c45e87a7007e) (w 0x76c106821318da 0x9444ac894b03be 0x1a3c336897f0232 0xc7a01fc1dd0ce2)) (q (w 0x2ae412982a505c2 0x19c44bf868f007e 0x36c4f581dd0cda 0xf5408c82410702) (w 0x334c309860f0c0e 0x181c123829b0346 0x39a01fc6130c1e 0x7cc18d81af0186))) (q (q (w 0x26144bf89af063a 0x77433689190d5a 0x3222106c3d50232 0x84e37e8cff0dca) (w 0x26c0d1829b041a 0x11a401f807d0066 0x184c30786070b4a 0x24cc2d18774807f)) (q (w 0x9063aa86eb033e 0x21740938c7f1456 0x20ac428885b0f2e 0xdc056803f0f72) (w 0x184c02f860f0982 0x2c641058174806f 0x24644bf86ad063a 0x2a244ef403f8cda)))) (q (q (q (w 0x77406d83810a9a 0x56430784c1007e 0x26bc4c581190c26 0x1bfc27a40ad8c0e) (w 0xd5422c81598416 0x2b40cf892d14b6 0x181c4d7898b0232 0x8a2056c0130c26)) (q (w 0x1bfc2cf82390516 0x296c22c84f514de 0x5d600985070342 0x5d44c980ad1891) (w 0x2b6309860f0c0e 0x24644c286ad042d 0x26bc4c581dd0cda 0x2fb402d41758c0e))) (q (q (w 0x42404f847f0516 0x4c00581a10346 0x264c0ba8212813f 0x1304056807d013e) (w 0x181c28f858b0c26 0x180a04fc5070c1e 0xea42d9847f19ce 0x183c3038a9f14ae)) (q (w 0x27c64840ad8a3e 0x141c3038bbd015a 0x4c005861300be 0x2244ef409f806e) (w 0x10bc0f986af06be 0xfc65e80eb08fa 0x1aba056c9af0232 0xd7c217817583e6))))))) (q (q (q (q (q (q (w 0x2b40cf892d14b6 0x181c23489af0362 0x183c1ea81190c26 0x7cc25c89e6815b) (w 0x1cec03d4213933e 0xc74352869f0dd2 0xcdc044874a80f7 0x84c33681dd00f6)) (q (w 0x116427a86ff0416 0x6840d18a5b085e 0x181c26080ad1326 0xf5408c80130c26) (w 0x10bc52d40ad8c1e 0x264c33681a10426 0x2b403e81b103ba 0x130423483d50232))) (q (q (w 0x3124009860f0c0e 0x24c403d40ad8c0e 0x11f423f842f17da 0x36c65e838101d6) (w 0x26bc1ea8119007e 0x11640ac807a807f 0xfc0cf8a5b085e 0x11a44d7820d19de)) (q (w 0x184c30385a50982 0xf5408c80ad0026 0x36c1c0403f8c1e 0x19b41b481dd00b6) (w 0x84c30185ff17da 0x42421785b308fe 0x181c0d081a314b6 0xf5408c80130016)))) (q (q (q (w 0x1f401f407b8c1e 0x11a403d829b041a 0x183c30385a50982 0x67c3c6403f815a) (w 0x31fc508876b01e2 0x23143d789050796 0xfc3e9884711fe 0xfe30786070982)) (q (w 0x31fc51681270481 0x216c431879710ba 0xfc3dc882b10a2 0x183c3038037013e) (w 0x85a01bc05f0c26 0x1ab43368985135e 0x33c681403f9232 0x184c2ff852919e2))) (q (q (w 0x1ee22c847d08f6 0x138c2a38bc711e9 0x181c283851f0b16 0x1eea04fc0370c1e) (w 0x1f2c3e6874d19d2 0x22e43cd88dc815b 0x6c62ec88fc82b3 0x264c5088ceb0796)) (q (w 0x1a3c0f0420d988e 0x36c6538b870ce2 0xc2c5e282138702 0xef430285ff0b8e) (w 0x85e309860f0742 0xd5c01789dd0425 0x16dc0848ad70016 0x83410b847b088a))))) (q (q (q (q (w 0x1304075815909c6 0x2b40ca86130c0e 0x27c01b819b0332 0x1e020acc60f00be) (w 0x23d2109c83b01e2 0x83410984e30742 0xef4271420d8982 0x16cc1068b770bfe)) (q (w 0x2b40ac847d08fe 0x181c0cd81950332 0x184c02f80370c1e 0x4dc25c40ad813e) (w 0x66454b876a82b3 0x231448283cb026e 0x27c05687d311fe 0x17c01b860f0c0e))) (q (q (w 0x138c5e38c50813f 0xbc458e40ad90ae 0x1dd43aa827b01e2 0x66c0ca81991092) (w 0x20ac056885d041b 0x183c303809f0f72 0xde01b805f0c26 0x1ad44b48ba71329)) (q (w 0x1a9c357405f9632 0x24b402f835f04ca 0x2bb202fc993065e 0x23f43c2809f865e) (w 0x17a056c8cd10e2 0x2c645b7405f8c0e 0xf2c25b86eb0d6e 0x1d8c2078ab08427)))) (q (q (q (w 0x84c10bc8cd10e2 0x8e636188348453 0xfcc2cf82650452 0x295c217845909da) (w 0x17c114ca9f0a8e 0x183c260851f0b16 0x13c40c0817d02fe 0x329202fc607006e)) (q (w 0x5fc02f8241974a 0x17e303803709e2 0x1ab439d8aa712a1 0x6c441f4247865e) (w 0x25e45678baa8363 0xa9653c83cb1332 0x23fc46a84c117e2 0x183c02f817f118a))) (q (q (w 0x17e303803709e2 0x33743758c410ed1 0x264c4c581371506 0x91a170c3cb132a) (w 0x4dc1798a891232 0x20fc43888fd0ec6 0x8a462382e10f96 0x183c260851f0b16)) (q (w 0x8a601b805f0c0e 0x1dfc0f1881f0f85 0x1622123c837119a 0x1d8a170c3cb1506) (w 0x25e417087cb1582 0x326437d86f11266 0x180a123cc47048e 0x11642d984ed0f22)))))) (q (q (q (q (q (w 0x162c01b8a9f17c6 0x91c30786070a3e 0x13c426082290326 0x90428f858b00be) (w 0x8a63078607006e 0x1eec3e8809f0edd 0x8542fd409f8f86 0x22463a85148483)) (q (w 0x23fc462876b0796 0x130411488d50fa6 0x17c01b860f0c0e 0x2114078879a8453) (w 0xcbc3768c470f16 0x2b404f8993132a 0x20fc2f188ee813f 0x2b41098238815b))) (q (q (w 0x13b41f9859f04ca 0x2a7c5f1842f08b2 0x13c42608191013e 0x162c01b805f0452) (w 0x27e30786070a3e 0x311c3cd83af1199 0x295c075807b1316 0x13b422c846108fa)) (q (w 0x27c20283ed0846 0x8a402f860f0982 0x1d6203dc0370c0e 0xe0420284ed051a) (w 0x11f42bb84ff08b2 0x25e407589330de2 0xf2c5418a110dd6 0x23543e988ff118a)))) (q (q (q (w 0x17c114819700f6 0xdc278860f0982 0x2dd4571405f8c0e 0x1ee43688cf0ebe) (w 0x1ee03d88690549 0x23e43b1827b042d 0x2b8a03dc07b10e2 0x1d7445f886b10d2)) (q (w 0x5fc03d88b5117a 0x17c278860f0982 0x27ca03dc0370c0e 0x1f0c1978a831102) (w 0x233c45a88cd03c6 0x2c54439409f90da 0x2a0c37582df0d6e 0x10343e688410f36))) (q (q (w 0x311a109c3cb054a 0x290c10bc569140a 0x84e10988bf081a 0x1bcc0758abf03e5) (w 0xcbc2068a4315c2 0x22f443888f9026e 0x27c30382130f96 0x17c260807b0c1e)) (q (w 0x1034152407b806e 0x23fc4628905013f 0x130403d81f391aa 0x17c30380370c1e) (w 0xa9410b88be80f7 0x10bc0ac421389fe 0x3ac378847d12f2 0xe0210bc3af09fe))))) (q (q (q (q (w 0x15dc2ac807d0d0e 0x24cc387875f1282 0x4dc37586e7152e 0x78c3e185691506) (w 0x8a646788b5119a 0x1304152819710d1 0x1034109424789e2 0x84e2608247117e)) (q (w 0x22f447c840d042d 0x60411482130f96 0x181c278860f0982 0x130402f807b03e6) (w 0x17e30380370c1e 0x176442c8a9f10c1 0x1ee41588570bc6 0x214426082a5080a))) (q (q (w 0xdc429860f10b6 0x7ce309860700be 0x216c0f9809f10b9 0xdc02f885310a2) (w 0xde309860f0982 0x1ab4096897915b9 0x264c6248b191896 0x147c1d884e304ca)) (q (w 0x13042818499092e 0x1d7a02fc0370c0e 0xe645d5840b02fe 0x10e436c86db0012) (w 0x188c09d8139089e 0x25e44c28add096e 0x2c6435686af1332 0xfb419783b104ca)))) (q (q (q (w 0x220c3f6886d07b6 0x13c427688d5118e 0x130423483cb00be 0x181c01b845d0b4a) (w 0x22d424c8c468013 0x6c2004c0370012 0x2430788cd0932 0xa343ab4009806e)) (q (w 0x1eec5a28a890702 0xd9c1328b190f32 0x1ebc54e887880bf 0x1adc499864500be) (w 0x9941b38add0dd6 0xe04146875c80bf 0xcbc01f81b91512 0x1f04462886b0232))) (q (q (w 0xa343b1409f84ca 0xfc0dc8a890702 0x1f2c47f8871065e 0x99404f836700be) (w 0x125c28f83b109c6 0x2c6201fc4c10a06 0xec437582650d6e 0x78c3e183ed1506)) (q (w 0x235445a88cd10da 0x1304004803f09da 0x181c307803708ba 0xfe28280368013) (w 0x1d1435b89871629 0x21b4467832f13e6 0x130401f88d5119a 0x24303860f006e)))))))))) (q (q (w 0x311c6668c4a8013 0x1cec4f98c9280bf 0x176441d409f92f2 0x4e627384e30506) (w 0xf2c09683371039 0x6e66258c470277 0x2b740458b4b0dd5 0x6e446286fd0ed6)) (q (w 0xa2c1c081b1042a 0xec427182650532 0x140c24c84970a3e 0xdc30786070982) (w 0x7ce0c084f08373 0x6e600486070372 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,297137347494770285183347638311),(4,601705660287977318585639632955),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,139104932995265),(22,127242025229758921382625287),(25,118761685377159),(27,8966113035201755668674),(29,3122240455364105195389349438561857214248787978),(30,136123914096138966376498872388426949271558),(31,8966131051249666810050),(35,2535548817783202240660741470543901),(38,55497419007053436558229601451265015874),(41,774704907479539853),(42,774704908217745549),(44,7158129430352400441490),(45,96768768655499),(47,104581233963596471404822587),(51,32342123342433154566053902),(52,9187564043226314031272),(53,85837127803408787347546131),(59,9334975834338937225364),(60,1094493471136538771),(61,76171219020328988810100794),(63,114857140170669537115316284),(79,104883465517562278070419516),(80,6789212565475876470904),(86,15705358442),(87,1085482420906836113),(95,52174511276858908223245567086349860904),(98,127242468005662085500534803),(100,134700644655253),(109,86871082655759),(111,14362820694),(115,34714232176000836032643961585131396813145961152530),(116,508963939007823920),(121,117657944973335),(122,963857191876878359),(125,963853886832238615),(140,981870484633411611),(141,8265118727857723637904),(151,117570471193471488694116358),(153,111234457600773039487164461),(156,557139818836810150437994381469),(157,37782879880570133010530333),(158,1338782645162543749576811622776838),(166,707150362641645626),(168,8080547694432385982598),(169,842260551895662646),(170,1135035757280059467),(172,12765561280206010277919),(173,125903880405126),(185,1121528813869989997),(186,6511277477096169272685165179011098),(216,16644915306),(218,873790146729820294),(219,873792345753075846),(220,4929222287587486748816665891045435),(221,124804368777350),(225,14905419600110310195234),(226,873791246241448070),(227,873793445264703622),(228,873797843311214726),(235,107214464712872),(238,10552519480646496935950),(240,91282533492991351870316558),(241,1008926170479853643),(242,282282671486287045049480241183),(245,95668787273862),(246,126455112851590),(247,126455515504774),(249,9298167940976811188383),(251,1621361843598065703),(260,131957033476281),(262,68008940249245578827325471),(263,14630674522),(269,10994736874783114616842),(275,1058442130840871051),(277,1053944578930204810),(284,15436824666),(286,1067478468093370536),(287,1121528813870096557),(288,32342123247851515010080782),(290,9298244509318241558704),(321,8302012232500166361208),(329,9187564032778806075537),(330,9298244509318174482601),(333,623994323983066653078063677499),(337,11585118260682304167978),(339,80273610948723),(341,11289920813158069854226),(343,9003105606938620502163),(344,102266662445202),(345,133052988022930),(346,98967590600819),(349,869298094524981393),(352,14020966716625669070901),(354,517249969341432039186687935647780430217282),(355,128150416794022560659816468),(362,1121523863249158325),(378,1116998270905163831),(390,15436562490),(391,9150454358653925695640),(392,1441187618644942865),(394,117570471175457090184601610),(409,1089996466230231208),(412,123617277192009961460531234),(413,37783101309056310873382959),(421,869298643206905910),(422,15033327712),(423,128108541042822),(424,2031858),(425,282280554095039643588122443794),(427,118761685573767),(429,940906974040123966614305194044),(434,309521584070553915114385768496),(435,711654509138894875),(443,128657491845258),(444,14497276099),(448,1425454),(449,9187564041576979701936),(461,6862891406993494630427),(462,1504258905759424519),(463,12027736550504451858438),(467,117661167575174),(471,37782510941179011878084630),(472,8892326058356624605360),(477,1035946125889290383),(479,1135044011537080521),(481,4169446099150908645405),(484,14020088509750865256508),(488,297137347494716228791800496162),(491,70730278001252019729522835),(492,1117024664621220008),(496,32342160285445503448203281),(507,9298244509318241714317),(528,8412728724089973784721),(532,131955691233424),(533,131956429430928),(534,10603913246),(536,7017998479299053705291418459914246),(538,13577366650333239771233),(540,12470512451469814947858),(547,1089990970954121427),(548,8043744303020015943879),(549,1089990970819895442),(553,309519165923766788923356061713),(555,1080987619922960528),(562,12765709907790813421594),(566,4612122917624860860447),(583,2434136767347830231678982132613144),(586,8412683683694915035271),(590,9187568546825404866761),(591,3579082729848245289008),(595,940939013525403965817992208413),(597,9187505488733100589209),(602,19940793260979432362414474015183011874),(617,2515266406971510306941989988876316),(618,623994626103886146435678953666),(619,981871590654828571),(622,8412710713539151020189),(624,626471413208890032881357258924),(625,8412728729037172129949),(628,8458787380978076171463203540656154),(629,307042983687456028022492430370),(631,1053944571010342955),(632,1135030266232520860),(633,3023201),(637,1585320401323098129),(646,194621209362531),(648,16242262243),(649,86446682316374402262327318),(650,1504255606821888014),(655,16175112400),(658,623997044324478254521815269548),(659,1121523315305357481),(669,13282196222757367775272),(671,1085494517279621265),(677,616567892894588977933727752392),(679,1135039063399415980),(683,9298140884736309698590),(690,16242204843),(694,1085495067505336465),(698,307042076882487431396084695084),(699,1288079525166833695),(700,9335174030111171870889),(705,8634085101539662078048),(707,102266997989522),(709,76171219020335037466517712),(712,12765628834750780629023),(715,1982694),(716,12323478933583933390862),(721,1288059732078313497),(726,1121515068766748853),(734,1589823999741927438),(736,13724918087124272185396),(743,1135041812513841332),(755,15053083658781287170102),(763,124523824041332732282282032),(765,27505239328232134907518990),(787,8892357580805304238225),(789,15436283928),(790,8892357587952331268290),(791,1035926881885814886),(792,14351864145614343323654),(793,1860080661596823626),(794,14499438098204019736582),(795,1683603422718953213516427619811334),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(799,297140974714950986839901093940),(800,3023169),(801,3514655),(802,3547451),(803,37783101309053563839332412),(804,14499591230488700059682),(805,3350793),(806,3219725),(807,3318029),(808,3350797),(809,3481873),(810,3547409),(811,11585037196439035723823),(812,3350805),(814,3449113),(815,3547417),(819,176473696845841),(820,3547421),(821,3023135),(826,238054401105934),(827,14794739135668052885538),(828,14499591248083033849922),(829,14462787848422581518390),(830,3187043),(831,3187015),(832,1139547611231617208),(833,1085473625149415478),(834,86446460955412531660677167),(838,1585335795895246939),(839,3481903),(841,34155991687194967395319822),(842,3186995),(844,3219811),(845,3383607),(847,3383611),(849,8633913992795529773222),(852,3350845),(853,711649014735487006),(859,3547457),(860,4612208489316651565116),(861,4169256927621567168529),(862,3318099),(863,14942313105852063088706),(864,1035908187906162790),(866,15052993570294320398402),(867,1080944184179867760),(870,4169450593403546238990),(871,37783101309056311880015901),(873,3481935),(874,3514703),(876,282280555275775397087943393298),(880,1504246260973297681),(881,1562817794536857656),(891,13577312604388260847663),(892,1053922586415644778),(901,1657386792527601681),(902,3416427),(903,3481963),(906,1058448728514674830),(907,14020088509751939129436),(908,2842959),(912,96218677321870),(913,616567590700032066023480500418),(914,1094495120471548054),(917,2434178864865468816020628893401122),(918,1085495067505270953),(919,11585118278274758623261),(920,111225787599529898595065873),(921,968382784086392978),(922,9187573055923462873301),(923,1558304301049856026),(924,1441187618846343197),(926,1715933586945441880),(927,4169450602750334599185),(931,3383659),(935,9187573052624927908041),(936,123616834470152191827386402),(957,1360122824748253201),(969,9298276025712023183453),(973,3948017612971300872214),(974,4169401058203879596054),(977,810742502202245148),(985,109411771653769707727052827),(986,95668787273871),(991,127558851551271),(1002,41376136329458728874856323143808286808),(1005,80273610948662),(1009,4169450593402942357552),(1010,1734183115005848895502),(1011,12987070839973862924305),(1013,981864992377716826),(1015,1008886590141939808),(1016,9298280542513307254996),(1018,190767348006926),(1020,190767348006929),(1022,508966138500882520),(1024,360328654200455182),(1026,333304857412976654),(1028,1135006073687965820),(1030,1089990971155439762),(1031,1121523315305160857),(1032,11879637135),(1033,27505239328232134907518993),(1034,96768164479022),(1035,36574175444400738629328943),(1036,4169432588351825109009),(1037,3724379633863331451581623441714062134666674182),(1038,27808651491857247890653210),(1040,37782879876033546020929550),(1041,1121528813870399686),(1043,1121523865262686420),(1044,1121523865061171369),(1062,9335079445721964413122),(1063,1121524407836917814),(1075,2398346971951317434382),(1076,131951059804241),(1088,3121499),(1090,3547439),(1091,37782510941183410327478320),(1095,166582521921624),(1103,1134987379708313724),(1104,128108541042831),(1105,3579078226246335963158),(1106,1121523314097201318),(1108,16107044951),(1112,842269349196734606),(1113,16913186940),(1117,8486484144393913065499),(1144,16108011632),(1145,4169401060402902851606),(1146,2031846),(1158,1094495120471548102),(1159,8264925050529462878257),(1160,864786795631353905),(1161,1504264404458881094),(1162,1026942225639678146),(1163,118761685925959),(1164,3383583),(1165,2629919),(1166,176473696845846),(1167,4612203982417885093917),(1168,157784281153584),(1169,1288079525166702614),(1170,157784281120816),(1171,8264979067335235330075),(1172,3383599),(1173,86865042857999),(1174,136349642924089),(1175,8855148803293056737310),(1177,3547423),(1178,4612194984013112664081),(1179,1441214007528063023),(1180,1026919682631098536),(1181,8855139778499468304443),(1182,1657386792259428400),(1184,1288079525166702606),(1185,9298244509318241714380),(1186,2031703),(1187,2031830),(1188,1884281),(1190,37783101295536166142435376),(1191,1292583126337929242),(1192,11806479192865622130736),(1194,132506722082992),(1195,118211527385238),(1197,1288059732078305294),(1199,2629947),(1200,4611978784842518511658),(1201,3121505),(1202,209463475404880),(1203,76171514217785310546690228),(1204,3514721),(1205,1589839392301080632),(1206,176478126571600),(1207,1441214007528095791),(1208,157786428899408),(1209,3121473),(1210,37783396492986988710199325),(1211,68915892971990466314748043),(1212,3383643),(1213,2892123),(1214,76171514204269013099806900),(1215,3416379),(1216,2580767),(1218,3416445),(1220,14315123807345938333762),(1221,16644292638),(1222,788217356300238987),(1223,842269348257251467),(1224,14430003350),(1225,16644571200),(1226,16644833376),(1227,1085473625686343855),(1228,3383631),(1229,2892111),(1230,436897547735842830),(1231,3416411),(1232,9298280537558256320614),(1233,9298028305192797995054),(1234,1139547611231748312),(1235,4612172457219889520669),(1236,360326455177199633),(1237,1139547609419391129),(1239,1134992872366907451),(1240,8929061886975671803965),(1241,1855611147165237296),(1242,2398328957551734079502),(1243,842269899086880907),(1244,216198623187427350),(1245,1441187618913443865),(1246,8486340030308973068315),(1247,136904567160984),(1248,132505715417264),(1249,3481969),(1250,1135030266030686301),(1251,130868618297737561342353422),(1252,235852828254300),(1253,7084382987553988771984),(1254,4612208486566060326968),(1255,1135037413930442924),(1258,2398346977999235465242),(1259,1089950282311655439),(1260,2028404384168011861222355525255174),(1261,11142315338119445266446),(1262,8633913992245169733770),(1265,9150639005139001606187),(1266,837705268711596057),(1268,14020088509750529450013),(1269,5111761502066994175337067939487770),(1270,14020088509751603503133),(1271,14564253847),(1272,1080943079768596527),(1273,14020088508102268911676),(1274,13577366650333239574576),(1275,8412728729038447247554),(1276,7084252354570109820987),(1277,8855301946026721869968),(1279,8412728726839155589314),(1280,9187505493132019597506),(1281,76171514204269013838266580),(1282,874060931337305936670510252112),(1284,129206845071506),(1285,1121529912375124149),(1286,1292595222710714416),(1287,9187573055923462799573),(1289,2213875024314985824270),(1290,37781330205426611837419534),(1291,127008761258150),(1292,127007620407462),(1293,1292566082363932698),(1294,1121520016703504534),(1295,1441220604597829661),(1296,571997214079711165617330774162),(1297,1884275),(1298,4169401060405654667278),(1299,13356005721448725102666),(1300,1121528813870252208),(1302,12765709907790410276893),(1303,72846340898429289400500397),(1304,1080969470195408960),(1305,3579064711049407315990),(1306,3579064711049407315982),(1307,436897544447148049),(1308,1288061931101593622),(1309,12765709902292852490266),(1310,190771777732696),(1311,4169450602750603173935),(1312,7969961822627082592394),(1313,193521630584924),(1314,194069171617862),(1315,436897547735875654),(1316,1657386792527921249),(1317,193522167455817),(1318,616566985867709923647262564411),(1319,716158662817660982),(1320,9187564043226314358984),(1321,616566985867709923647262564412),(1322,1589839395724034140),(1323,8486475169637500256450),(1324,4612122915974116999197),(1325,7969961829221736317074),(1326,4612122915974116933661),(1327,9298244509318174679241),(1328,309519165923789313520106602544),(1329,9298140877039728304144),(1330,1508768004824694864),(1331,226506979418204),(1332,193528609906780),(1333,1121520017039089872),(1334,190771777732688),(1336,1121523315976634537),(1337,508966138500882524),(1338,8560329705974331408578),(1339,1121530463808970968),(1342,856730678146176985348088217631),(1343,114857140314817161924935740),(1344,117570471080879847869898762),(1345,12765561280205473407007),(1346,436899746356125713),(1347,1121528814205984976),(1348,157232243359761),(1349,183631797157902),(1350,1441187618577842201),(1351,175933739245628),(1352,114852565058373786924490781),(1353,360328654200455185),(1354,981886983818403975),(1355,508947441903681553),(1356,309520072064724675183499501597),(1357,648596970684858415),(1358,1441187618846277661),(1359,623997044324487282064988283088),(1361,37783101309053012942479389),(1362,794777152332065934835735322638),(1364,4612208486017445355549),(1365,7342218522535402225678),(1366,1558361476728324187),(1367,2398346976348290105366),(1368,37782510941179012280967216),(1369,14020088505352482938909),(1370,118761684787223),(1371,837768498281513018),(1372,594281947880267333963476230187),(1373,1878069771875745852),(1374,13577366650333239771216),(1377,136903694131257),(1378,4169432579004432842800),(1379,12765709898993713274909),(1380,100957333674372041076719688),(1381,972895731106177177),(1382,118761684885575),(1384,8929206035155875692742),(1385,1085494518957662409),(1386,1558361475721682970),(1387,1121523315976626377),(1388,96768768458795),(1389,2398328957001978265617),(1390,1558304301117038618),(1391,1040450275608019079),(1392,3579082725447916797974),(1393,37783101309046965024546833),(1394,1089990971021205705),(1395,8929264583050610270409),(1396,9298244509318174605513),(1398,4464548965583463874585),(1399,226511810994236),(1400,16242098231),(1401,2150183021712667094620374800023562),(1402,1040450275608092807),(1403,183628039061574),(1404,8560329705971848167591),(1405,1121523315238314134),(1406,123615100291544634567647238),(1407,100953275899622720009322576),(1409,9187505488733838868674),(1410,8560329705974532849858),(1411,76171514204269013838307544),(1412,623997044361412295409798979800),(1413,9298280542513911234761),(1414,616566986015765833424005963970),(1415,4611978784841981575194),(1416,1121523865061171353),(1417,9187523510829668040878),(1418,1441220604597854264),(1419,14905509701243808317480),(1420,1441220604597854256),(1423,127008761233513),(1424,1139547610493419733),(1425,11621863147636018077725),(1426,616559426170573551440616980560),(1427,616559426170573550890861166672),(1428,626472924550668016853850972358),(1429,240188176272918691969226989599),(1430,122407096840658888262115334),(1431,1441187618846318617),(1432,98967590600758),(1433,127006881423459),(1434,1085463728873414798),(1435,623965304708415998803279527983),(1436,1044962122311000233),(1437,1630361895557619754),(1438,3579082731499056414794),(1439,508960090112999438),(1440,1040428282691272873),(1441,869298644482064438),(1443,1288079523287638030),(1444,134706416214162),(1448,8966153565944704819334),(1449,16616688737389691836617105506075492358),(1450,7158124910807975280774),(1451,1040455772025503878),(1452,37781330205429361757511722),(1453,2089335797133173826439968242941962),(1454,8855274904080005603375),(1455,12987489691781638602840),(1456,11806425149669825175577),(1457,29922832695026112912244742),(1458,1360113478899384337),(1459,1121530462130905240),(1460,127008760782983),(1461,972895729025728659),(1462,1121528813870399654),(1463,15436611648),(1464,15436873824),(1466,1008885488952279121),(1467,16711983320),(1468,1884374),(1469,1585335794821431325),(1470,19647110851798349423779854),(1471,14631485530),(1472,16913318012),(1473,1504264404458881038),(1474,864777994169081871),(1475,1080969473349263407),(1476,5050921702712394336472547949453512),(1477,6936818043812565958802),(1479,8412526042313250930856),(1480,596757225045819665082477830289),(1481,9298244509318241452204),(1482,851283145722814630),(1483,7158151948349799022735),(1484,1040455773099180166),(1485,1094503917638443174),(1486,101716571013289),(1487,127008760971335),(1488,1135026963334570077),(1489,193521630584920),(1490,123159598211216),(1492,72846340947976033335263408),(1493,1504261105521393734),(1494,1504261105521393678),(1495,788217355763310608),(1496,968370137823658119),(1497,193520556769297),(1498,9187577554024525258919),(1499,968383331963191431),(1500,6936818043812565958807),(1501,842269348727054478),(1503,8633787863964255625246),(1504,623994626140594960057253593254),(1505,1044962120163614886),(1508,1121528814205984944),(1509,8597223194671640666322),(1510,10604142622),(1511,16241639454),(1512,72846193360509896266252482),(1513,9335174027362191507637),(1514,9187577554575019221164),(1515,981871587366625310),(1516,8855419025868774957083),(1518,599232500292505206097327055048),(1519,1121523315976298665),(1520,5111783787408652635012525719224464),(1521,8597218685024632193218),(1522,9298280541963685331113),(1523,131947905556534),(1524,157233317142550),(1527,1121530463808970936),(1528,1134986279256858705),(1530,15436218384),(1531,16175112368),(1532,37783101309056312416895005),(1533,1089998668676423878),(1534,4624869764775942602002249773301894),(1535,9298023757610624966720),(1536,68915893012529460567990440),(1537,14056981992950078890013),(1538,68917073748281861346967709),(1539,124806650757288),(1540,1026919682631073959),(1541,1089950282312196177),(1542,9150566931049000927325),(1543,123615100178952994481725446),(1544,4612194984015663169596),(1545,1012654900665982928595003260938),(1546,792357796103220073476047437872),(1547,136903225057464),(1548,133601266843678),(1549,86869069873182),(1550,9298280542513239957673),(1551,1053941280395296874),(1552,16644177936),(1553,1085463728873529489),(1554,123315045737123898500644930),(1555,8560329705974331482306),(1556,13578388967448719925321),(1557,1414224295198343194),(1558,12765583798204147130397),(1559,2069018727022511956627962493747206),(1560,623997044324487282614945054891),(1561,11585118260681968443421),(1562,8043618171438351753274),(1563,7708172341677700124820318760296474),(1564,87421241901083),(1565,1657386792259166225),(1566,11584825526706659319834),(1567,10588723865274370416666),(1569,3579082725447916797969),(1570,1121528814205984849),(1571,16644784218),(1572,16913465468),(1573,16644276252),(1574,4612167953617376223246),(1575,8596691698438763839505),(1577,1121528813870317752),(1578,15571148995),(1579,96723363809133160428929071),(1580,20771215915288153484462613428554760226),(1581,8928926761944420720733),(1582,837719562094108699),(1583,1139547609419653304),(1584,256735418551492639),(1585,19647110851798350497570830),(1586,2398324453953180524558),(1587,118477903405421912725274630),(1588,4612231007314721120316),(1589,166029410197518),(1592,9298212975316300472413),(1593,1121529913448792245),(1595,9335174030110903369933),(1596,1562817797959811164),(1597,1026919682966642856),(1598,1288061931101593614),(1599,4169446095848346984465),(1600,8892353066758370107560),(1601,3579078221848289452046),(1603,8855491099955487432747),(1605,4543616315732389673539115950669871),(1606,837756396002205711),(1608,16644522042),(1609,16644964464),(1610,981883686357368922),(1611,9150566947541339070491),(1612,12987624804171660402780),(1613,9298140900131283918875),(1614,12987642854854053601368),(1615,981863889644150799),(1616,133603548545088),(1617,3948017612969421783054),(1620,9150593986187239162008),(1621,1089950282312065105),(1622,4169401058205691666463),(1623,9298212957725321977899),(1624,76171219020334484220641449),(1625,1080950778497736734),(1626,133600864059416),(1627,8043618171433854951451),(1628,136349643333656),(1629,136354878128152),(1630,10552519480646496935958),(1631,1135043456008691771),(1633,1585335794821455960),(1634,8855446057364291846193),(1635,12322934006826255736902),(1636,1134993977180651535),(1637,9150679521039685189725),(1639,133053457252442),(1640,4868357726708106529163214493966366),(1642,118207567044691),(1643,4464621021529241034799),(1644,190772851515484),(1645,4169401060405856059418),(1646,4612231007314721120315),(1647,69521389057112789134934210),(1649,136904567431383),(1652,4612194984013515415569),(1654,1116998270905221177),(1655,75264192533107112520720444),(1657,13577884581332615962678),(1658,75264524642109967430238402),(1659,7707939643711617683618049972248634),(1660,9298280541963685273767),(1661,76171514199766513923932329),(1662,76171514199766513923932334),(1663,104581381609640741120475162),(1664,616566985868164852638690050200),(1666,972895731106586825),(1667,6862837375893064073265),(1668,34155991687204313780920337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x312402f8cbf013d 0x126424b81390362 0x6e40f9845d0982 0x2401b860f0c0e) (w 0x4dc3fc875e80bf 0x78c3e181971506 0xfc27888b5119a 0x2430786070982)) (q (w 0x2a7c5b7400980be 0x1bec35b8b191326 0xe4424184c109fa 0x117427b84ed07da) (w 0x242c250878c807f 0x156427582fb05f2 0x1d1c1b18cff062e 0xcac19486b712f2))) (q (q (w 0x13f424f86fb0de2 0xf2c40388ff0906 0xfc47f88c510f2 0x13042c683b104ca) (w 0x13b41f683db0c1e 0x2401b845d09ee 0x1034530403f8c0e 0x1caa02fc88710e6)) (q (w 0x1fec46f844f0ade 0x27cc1e4862503f2 0x27e19782c1162a 0x21cc4f985690f65) (w 0xf2c25b805f013e 0x25e437d86b715ba 0x1bcc4c286f10e8e 0xcbc1ad405f89fa)))) (q (q (q (w 0x33744c9409f90d6 0x4e6241805f0bd2 0x221c13d817f0ec5 0x27c09c887111f2) (w 0x120c27e86f3130a 0x22fc39e809e8273 0x84e13d8a8c8373 0x5fc3c6876b108e)) (q (w 0x13e437d86b702fa 0x4e44828879081a 0x183c2d284c1007e 0xdc27b84f10906) (w 0x1eea09cc6070012 0xf2c02f8a8319ba 0x17e27e86f112f2 0xcbc18e80bd01cd))) (q (q (w 0x21c409b892302b2 0x261402f87cb0fee 0x1adc499864512f2 0x13f437d86f10de6) (w 0x39e2068b2a80bf 0x39a02fc05f0371 0x231448287d30796 0xfc02f80e791fe)) (q (w 0x169426084690272 0xdc241860f0c0e 0x13dc0f9403f8012 0x17e01f86070012) (w 0x12bc54f888f03c1 0xa2c1c080db0326 0x13040cb83b104ca 0xe2427884830c1e))))) (q (q (q (q (w 0x13dc27683ed0722 0xdc22e86070012 0x311a09cc05f007e 0x1f320dcc98b0b22) (w 0x2b720f0c8bf0b22 0x1d1c4bc83cb0f66 0x20d4044895a842f 0x1bec49981970eba)) (q (w 0x27cc10b87c10efa 0x6e425081e10ad2 0x1bcc4c286f112f2 0x6e6260848309fa) (w 0x4dc54481970ec5 0x24cc0dc87cb117a 0x120c26084fd0df6 0xfc02f813901ce))) (q (q (w 0x130400484f709e2 0xdc241860f0c0e 0xfe24c8c908013 0x5f4257405f8c26) (w 0xe74040813c81cf 0x1d5209cc40f0a2a 0x2a7c42c813902fe 0x25e425d80c101ce)) (q (w 0x13f459e86f11332 0x1f7422e84830982 0x214c0b583cb1096 0x181c0af885b00be) (w 0x184c42b89150c1e 0x29840bf8d068183 0xe24060885d081a 0x17c27884ed10a6)))) (q (q (q (w 0xdc22e84830982 0x2124307885b10a2 0x184c303800910c6 0x39e14083808183) (w 0xdc42b891500f5 0x184c00486070c1e 0x1e5c6018cf680f7 0x97a09cc86310b6)) (q (w 0x1f437882650c66 0x28945218a610702 0x3014429840d147e 0x1ec42e85690272) (w 0x130442480c10f72 0x218c42b80370906 0x216c42883cb0c0e 0x30630980090c1e))) (q (q (w 0x17e303805f03e5 0x289404481970ea9 0x217401f84f110a6 0x30402f87b900f6) (w 0x24428885b0796 0x181c26080370906 0x1f6a004c6130c1e 0xde427682830bb2)) (q (w 0xe1c00b801b070a 0x2630380090022 0x247200bc2150275 0x13fa01bc9bb01e2) (w 0x171c53b403f8b7a 0x2fc4370876a80bf 0xc6c4af8b1480f7 0x4e62078c428183)))))) (q (q (q (q (q (w 0xe0209ec2eb14fd 0xe5c59941b98122 0x270c5d58555086a 0x1cec3a089990e8e) (w 0xf2c4f98569081a 0x33e067858683c3 0x7ce2b48c7915b9 0x85e4f9888115b9)) (q (w 0x1f32114c0f111e5 0x29b45414247977e 0xb862c188ce854b 0x22fa179c64d0e09) (w 0x65c3b042fb881a 0xd561e58a26862f 0x2a0a1adc6851169 0xe8c24a4387947a))) (q (q (w 0x4b4196881c8723 0xe8e66b8816873b 0xd721d4c28d0a7d 0x24ec439435d84ca) (w 0xf2609383e08763 0xda1eac41108a5 0x25cc4b743e1824e 0x1f345ec882087c7)) (q (w 0x72c65843e991f2 0x12c042863687e7 0x25e41ff84b715ba 0x103c27f86f11332) (w 0x10bc55543f58796 0xd52205c47d08fe 0x23e220cc6e70e1e 0x79c4524423881a)))) (q (q (q (w 0xe940f4853688a7 0x10041e5842288bb 0xb8446a44038806 0xf8e1f189f28847) (w 0x337a0dbc223036d 0x244651446188b2 0x22413d89b488c7 0x12565eb87ca88f3)) (q (w 0x2452b846117b9 0x17642ef890688c3 0x138c6028ae6892f 0x14f42c08966895f) (w 0x1182271cbc917de 0x2c2c584846193ee 0x2394457849914d6 0x97c1c044e7912e))) (q (q (w 0x13b603e808b09d7 0x16b2278c5491051 0x190c54444f58602 0x25f427845038d4a) (w 0x740e68549060a 0x3cc07a87b689e3 0x2841a282b081e7 0x1e62050c36b0596)) (q (w 0xcdc42c40f58306 0xc40f642cb8f4a 0x29d40098a5a8063 0x63c28881e90136) (w 0x116c2be825b04be 0x29dc5888b8f047a 0x2ea42128a0109ea 0x2f2462a85a107de))))) (q (q (q (q (w 0xe0c00e853d183a 0xc045c7438397ee 0x228412f4305860a 0x248c1cd450584b6) (w 0x2240b8439b82da 0x187c1b481728a0f 0x14f448485bb0c0a 0x217a0b9c01d14ee)) (q (w 0x2b840928127199e 0x1eac3c480f1081a 0x65c0ce88d1179e 0x27ca1b4c1a30316) (w 0x242442f88fb066e 0x153630586190c2a 0x160e29c81d90a69 0x161e0c0854d0f55))) (q (q (w 0x161c480853d17f5 0x125c2cb8401072e 0x2e4c2498a2e8b0f 0x240429e81730516) (w 0xe042a6860b0c2a 0x2bc444b858713ae 0x1eac05184970b2e 0x62c21341738302)) (q (w 0xe0c2c4c5a112aa 0x1444034849d0516 0x2b9421345918a7a 0xa2c1c185a112aa) (w 0x27a43d543838a7a 0xa445ea81810b76 0x242429e855d1792 0x165c30b885f003a)))) (q (q (q (w 0x308c1c145ad892e 0x1a41458bc90ac2 0x2ecc468438389e2 0x1734302862d0906) (w 0x1d9c1998bd50602 0x1d0c14c829112d2 0x15742d68bc90b36 0x13c429e85910706)) (q (w 0x125c2cb889711ca 0x1f9c468438395e2 0x2a9449b4561831e 0x2441358c6104d6) (w 0x1c9c4998be88b23 0x9b4349859505ce 0x16b604887671816 0x134442f81250271))) (q (q (w 0x230430589090c32 0x2f3c3d580891906 0x64c3b38c0b11a2 0x24040ce81a1030e) (w 0x12842cb830718a6 0x4722dec49715e2 0x5f457f80430192 0x141c3e78af50202)) (q (w 0x1c6c16f89331332 0x9ec61d8ac50e4e 0x16f443a87671816 0x2bc42508c531202) (w 0x5b2021c4970b2e 0x1adc499836102c6 0x3a4562872705be 0x2422064c40d0b2a))))))) (q (q (q (q (q (q (w 0x132426888c10c16 0x58e19e8622823b 0x18e409181211501 0xb7c176816d02e2) (w 0x26c410e82488243 0x1d4090835f064e 0x17242e583950666 0x163c2b381631212)) (q (w 0x1adc49989c3130a 0x290c37d86f50de6 0x9941388277023a 0x1eac468840d0192) (w 0x6140c8819f179e 0x238c44b88e50086 0x16f443a87ff112a 0x16ec6298901101e))) (q (q (w 0x18142a185390c06 0x165c24b8af10942 0xb9416f89d48087 0x49461f8a3900eb) (w 0x32642f87ab1362 0x1dc35b8b151211 0x10ec20083950dae 0x11fc23e83970742)) (q (w 0x225c47289411182 0x125c57884a10b2e 0x2e2a03bc5bd10ea 0xd2410e832516d6) (w 0x2a2408f807710be 0x22424b8af10942 0xf74228848e80ef 0xffc28084ff0756)))) (q (q (q (w 0x246436986f10802 0x2f3c04480770ce2 0x5f446887671956 0x225447181950322) (w 0x1de08585e50bb2 0x48650f860d1211 0x185c4608a2d11f5 0x25e430689090c32)) (q (w 0x21d406481210d5a 0x13b2090c7ab0b7a 0x100413289b1043a 0x1adc4cc836306be) (w 0x47427f86fb0de2 0x1d9c4688397081e 0x1f3c0c2818908fe 0xccc03b87ab0242))) (q (q (w 0xbac1818115022e 0x16f443a88e50086 0x2bc42508597101e 0x271c36b4043892e) (w 0xe5c20782690802 0x11fc3b389d711a2 0x128408081850312 0x16f443a849715e2)) (q (w 0x2f241328c6280ef 0xbac28883330afa 0x29dc629806905a6 0x2f3c04885911202) (w 0x203c021882500ee 0x2bc4250859711ca 0x10e2de8875092e 0x173a03bcab50801))))) (q (q (q (q (w 0x45653b8c5305a6 0xa04304851100d1 0xccc1ca85851792 0x239453b85cb0b92) (w 0x45e2cb8497112e 0x2394090c4db095d 0x245c2004123912e 0x2f44369845b0493)) (q (w 0x141c480867114ee 0x10143b3808908f2 0x239409185090332 0xbc40788597112e) (w 0x125c24c80430f12 0xcf41f0412395e2 0x183430c89091182 0x1e2409180c90f56))) (q (q (w 0x316448440c98086 0x140453b85c90916 0x1014581839509fe 0x2f242d089bb07de) (w 0x99c35686f10a7e 0x1d9c48c853d04ca 0x2b6c5f48901136a 0x225c47285910122)) (q (w 0x125c3ff889511c6 0xbc4078859715e2 0x32446880430f12 0xc2c2af8b9c8247) (w 0x314c68085cd0a22 0xfbc581839514ee 0xea41468bc90b42 0x125c44b88e50a7a)))) (q (q (q (w 0xe04021835915e2 0x99e2cb8bcf0246 0x3640b081690f55 0x197c4dd8111064e) (w 0xfc408f86fb0d6e 0x2c0c48a8a330a02 0x125c44b88e50906 0x1e2417880f115e2)) (q (w 0x37408740d98086 0x192c3a8863d0082 0x23c243848b0d8a 0x25a44ad8501011a) (w 0x1ac435a89190cba 0x103417880f10d5a 0x122c362416184ee 0x2dc4ec43a9890e))) (q (q (w 0x444046808f0586 0x1bec499865f12b6 0x4460788a330a02 0xca4484860d10bd) (w 0xf863a883390587 0x5844dd81110752 0x2254471827104ee 0x10c3c482f10ffe)) (q (w 0xf6c06488d1081a 0x187409884d287e3 0xea45018c0f0c7a 0x140424184870916) (w 0x24644b4816d1486 0x23c35686b50a72 0x26d41b18ac5011a 0x23941c783db07e2)))))) (q (q (q (q (q (w 0x125c3ff889511c6 0x10c3c482f101e2 0xfc606488d1081a 0xc2c35f81f1162d) (w 0xb4c1f284870916 0x17fc2c98a430a02 0x14e44e189690c0a 0xd8c56286b30d6a)) (q (w 0x26ea0f8c40d06b2 0x1ffc0b083a907c2 0xfc458181f104ee 0x2344578889711ca) (w 0x10c3c482f10192 0x22542f184970bb2 0x15c4592416191c6 0x292219cc339184a))) (q (q (w 0x26644e18ac907be 0xf7e20686f10dea 0xf741f28a651591 0x1c2429d83df1486) (w 0xb0a1efc40d0d96 0x1d4420689bb0672 0x1ffc2f2827707be 0x225c4728b0303e2)) (q (w 0x324468890115e2 0x1764021878905e2 0x238c44a85e3092e 0x10405b810e8587) (w 0x5b4046808f0c7a 0x1ac448c865d12b6 0xf7c32582c30d5a 0x17943ff848b02c2)))) (q (q (q (w 0x2c0c0f8827701e2 0x2bc444b88e507e2 0x1e2417880c911a2 0x178c24b85d90086) (w 0x10648088e3112a 0x44437d86b71375 0x9c413b80410a02 0x10341f88b0303e2)) (q (w 0x239405182671202 0x1ffc44a88e3112e 0x176457884970bc6 0x2344021878905e2) (w 0xc2a020cbcf0192 0x314c22980b785a6 0x100406c839714ee 0x99429e86d30b42))) (q (q (w 0x141c4da89010ce2 0x1d9c655808908f2 0x234409183810082 0x125c1ac82f10192) (w 0x1e245e780f10b2e 0x185428840418086 0xe5c26385311182 0x14f4207840109fe)) (q (w 0x3264848597092e 0x139c08a84050491 0x1bc406488d10932 0x5c433889190da6) (w 0x179457884970112 0x10c3c480f10b2e 0x144405780688193 0x13d4199823d0afa))))) (q (q (q (q (w 0x2f2420e83951606 0x1d9c14c856d0a7e 0x14f400e84f10192 0x2bc424b889711ca) (w 0x316c1b440af8b2e 0x24240d188d1032e 0x10443a80af1202 0x2302064c767179e)) (q (w 0x23443d584c90c16 0x24040d1819706d2 0x2f3c0208875015e 0x1ba064c7670192) (w 0x8405580a704e6 0x1944364839f0002 0x122c1ee86c50cf2 0x1404521815f090e))) (q (q (w 0x225447188d1034e 0x620880a30f12 0x2824084851108b9 0x11ec23f845701a2) (w 0x125c2f180010932 0x28c2cb85e515e2 0xffc48c86f10ca6 0x19c43698401072e)) (q (w 0x10c3c480f102e2 0x240406484110112 0x2f3c0208875015e 0x16b42c189b88003) (w 0xe5c000882504da 0x5c433886d30802 0x32405180890822 0x10443a80af1202)))) (q (q (q (w 0x1e245e780f10b2e 0x14e441340018086 0x13425f84350876 0x50c564839f078a) (w 0x19e43d588c10d92 0x130426884cf098e 0x290c24184870916 0x238c37d87270a02)) (q (w 0x179424b85e3112a 0x2bc400080430f12 0x5fc3b34041881a 0x287c1b187ab04f6) (w 0x4021878905e2 0x18f41d4803a815f 0x1cbc035857105b6 0xb9426883371566))) (q (q (w 0x4a45b1403b8e5e 0x15541398279067e 0x27d44f98add0796 0x217c30b88fb0ad2) (w 0x2040b988c10076 0x270c4c283690ece 0x1bd437989790e8e 0x1eac26884ff0de2)) (q (w 0x191405788750302 0x10435b865f0cd2 0x1e243ff889511c6 0x10620680010086) (w 0x1344040c17f0f55 0x2bc0c588748193 0x32427f86fb0d6e 0x402080850ece)))))))) (q (q (q (q (q (q (q (w 0xf0c0404041881a 0x217c47d860b1182 0x206000860d0c12 0x14e406ccd0910e9) (w 0xe5c3d585310302 0x182c4608bab0786 0x182442f851111f6 0x242404087670c1a)) (q (w 0x1e242cb840d0082 0x2b42020c0010086 0x21341cb85090852 0x23ec460849d1756) (w 0x225c47286090c16 0x63c06c40818932 0x10440408be10a72 0x1e242cb88e50146))) (q (q (w 0x12642c680010086 0x2bc424b804111a2 0x2040c687668103 0x106000804111a2) (w 0x23443d5811d1485 0x1bc4000818d02fe 0x2063b380411332 0xf0c051c18f11a1)) (q (w 0x182c47d885f1182 0x158206cc6090c1a 0x36448489990de2 0x84c43a81810f56) (w 0x1e2436b86b70102 0x44600080410086 0x23042a684d10145 0x1eac06c89090222)))) (q (q (q (w 0x20410988750302 0x1b5c36886b7130a 0x402187890082 0x20654585348083) (w 0x1ac22783990db1 0xcdc616803b0c46 0x182430b890910be 0xf341e583c711f6)) (q (w 0x25e44c2840107fe 0x197c33486451332 0x290c37d86f10de6 0x1ffc44a88e30992) (w 0x10402187890bca 0x302c3b381810f56 0x40c788d10316 0x26644c285868077))) (q (q (w 0x10452186f10de6 0x63c468818b1816 0xec460811d0002 0x6040c787ab11a2) (w 0x5fc4d8403b8002 0x84c3b3861900d7 0x21d4178800106be 0x28e02187890076)) (q (w 0xba415e811d01c5 0xc010802b021e 0x262432c867f073e 0x225447183dd0752) (w 0x122c24385e50bc6 0x11fc07580430f12 0x290c5788483072e 0xec43a82f10a02))))) (q (q (q (q (w 0x197434d80430f12 0x100435a89690d62 0x28c356899907fe 0x2c7c61d40038082) (w 0x1854288818d0ece 0x10041cb800311a2 0x21d402080010b2e 0x270c35689990076)) (q (w 0x2342001c0a30d66 0x86605840d031a 0x2ca2015c18d0001 0x10045f085ff072e) (w 0x1ab456289990a72 0xac3b3821304f6 0x1042c688e50932 0x1e2401d887505e2))) (q (q (w 0x401080030086 0x15d2015c49715e2 0xeb41e582370986 0x164c05487e71486) (w 0x194c4b4840107fe 0x1ad456289991386 0x84c13d86ad0d66 0x2c8448440a385e2)) (q (w 0xe5c263848315a2 0x25a42008a430a02 0x10435686b51332 0x401080031182) (w 0xac468849715e2 0x2424306806a81b3 0x1d9c178835f015e 0x230401588d10146)))) (q (q (q (w 0x10401d88750006 0x10c3c480010042 0x9c42ba406b912a 0xf2c26384c30916) (w 0x29245218501158a 0x270c4b4853907fe 0x1acc35a80d91332 0x10444a806b0d5a)) (q (w 0x1e2401d887505e2 0x8400188c10086 0xe01588d10002 0x1a4569828b0b11) (w 0xe0a010c53d0a22 0x8430a88c1098e 0x2bc400e84f11212 0xc48080010b2e))) (q (q (w 0x2e4a010c4f7092e 0x1d9c14680951162 0x144447d806907ea 0x293419e885f0c2e) (w 0x1ffc44a84c714a6 0x240429e800102d6 0x21d42cb84970006 0x12fa015c9090042)) (q (w 0x14041e28483022a 0x25a40648cab07fa 0x130435686b51332 0x293458a839702a2) (w 0x1a4411845d0a66 0x185430c851110be 0x225c484802b1182 0x8443a82f10a7a)))))) (q (q (q (q (q (w 0x125c00189010b2e 0x10c3c48af10002 0x291c2bf8c448057 0x45c01dc4831606) (w 0x2b4c41183cb072e 0x182c28888fb1182 0x225c472802b0c12 0x125c00189010b2e)) (q (w 0xe5c01d402b95e2 0x23044118a710796 0x1824305851111f6 0x24042cb889711ca) (w 0xac57884970006 0x185c67c8bc28077 0x144467d40418a7a 0x293426388c10c2a))) (q (q (w 0xec484804110be 0x225c01088750056 0x165c0018901092e 0xc2c1028ba88043) (w 0xae169801d0b92 0x814288855d1791 0x280c0c7830b1a02 0x29dc62982d30056)) (q (w 0x14f401088d10932 0x10c00080031202 0x239424b8af10b2e 0x1efc2004003912e) (w 0xae4cc802184a2 0x250401dc91b1629 0x1ae03b81708087 0x28e226846b0db1)))) (q (q (q (w 0x13fa057c0910801 0x18f2064c407098a 0x7d45a940d981da 0x93c05c804f004e) (w 0x22140b8816f04a2 0x29da013c2bf1266 0x90c51440e38b92 0x7f41e8410f950e)) (q (w 0xd8c01383608223 0xc42140278d6e 0x45e206899c8007 0x12da08ec33d12dd) (w 0x10645164123898e 0x21b426580f48253 0x103c01f40f5898e 0x5465dd817a807f))) (q (q (w 0x3e00a800f17f9 0xc2c5b381d109c1 0xc24181893882c3 0x7c629e8c5482e7) (w 0xfe20fac92d19d9 0x21f202bc05700c6 0x2f8c2ff406386f2 0x2f7422341fd94ee)) (q (w 0x29c42bc8510847b 0xffa121c549134a 0x13043698509080a 0xf2c0b78ca30ce2) (w 0x32f41cd88508493 0x99e13d8360849f 0x156a15ec47102d9 0x168a0d9c1af0366))))) (q (q (q (q (w 0xf2c54242c3824e 0x168219cc4c70667 0x179441f43698a82 0xb3c16a43839156) (w 0xb5629485fe859f 0x22141b182dd0499 0x24463243998d6e 0xcf426583e28737)) (q (w 0x20cc3098af0878b 0xc0463943cd81be 0x17fc05b860487a3 0xf7e2658216816f) (w 0x96a1f0c30106d5 0xaca018c25f0062 0x132425d40d581aa 0xace679882c84b7))) (q (q (w 0x9441298ab916b9 0x96e096825a84a7 0x7b6131872103d9 0x2a428086530de9) (w 0x21a41e58a9287cb 0x1e9a1f8c76511f2 0x1f4a20cc8ff0996 0x4dc42e444799a2)) (q (w 0x9ac126444d917e 0x113e2ed8002849b 0x1d4222bc5690fa9 0x190437b446b8652) (w 0x105c506816e88e3 0x11c44b74497810e 0x12be1788b7c88e3 0x22fa269cb8311a9)))) (q (q (q (w 0x9ac4fa43e987d2 0x139e2ee800289c3 0xe021f1c33d07c5 0x116c22544ed84c6) (w 0x241413588788897 0x13d62518c5e89e3 0x233a29fc5570f85 0x1e822a0c86916ea)) (q (w 0x22d446688d5002e 0x21c200bc9c510a6 0x163c278826b0ad2 0x2441f444f18b2a) (w 0xfa648287a90f9a 0x246409382bd158d 0x183c12342bd92f2 0x1abc4c28625057a))) (q (q (w 0x139e26584e70d5a 0x159c251862d0b35 0x189453b853d0f86 0xcf42dd84e714a6) (w 0x1f1c3de87c902c6 0xaf44c287d10f76 0x175c2f086ad0d5e 0x1f6433b44a38996)) (q (w 0x115428c85c10e52 0x58c1608625046e 0x198c39d816702ca 0x17942168127057a) (w 0x7e426585d70bba 0x20b450f833d06c2 0xc2a0b1c5e50946 0x17145078bef094a))))))) (q (q (q (q (q (q (w 0xaf60e581d10526 0x10b60e98723021d 0x1d4a22ac4110801 0x11a45bc44a38112) (w 0x139e0f88892894b 0x117c4e0862d0959 0x2fdc5f78c531452 0x12b614685a088bf)) (q (w 0x228cc0890ed1 0x124414140018bbe 0x10b60f8842c8507 0x4ea248c3791481) (w 0xe241c8413b8996 0x10630680408723 0x295a28fc51f0b15 0x3154582454d86f2))) (q (q (w 0x157e5bb8b068abb 0x2e222b0c37917c5 0x136426a45798716 0xf5e06883d689ab) (w 0x3a2becc55184d 0x6bc579400f83ae 0x75e0f882bc835f 0x125a15ec37908c1)) (q (w 0xe341c8446184da 0x1060f88040871b 0x138a1c8c3930af1 0x7c467a439383a2) (w 0x78626381e0892f 0x5ba1fac33307e9 0x21e04382691242 0x2f2451481d7139d)))) (q (q (q (w 0x9a62da847a83af 0x1eb44618a2d11f9 0xf2447e44e39216 0x1eb43b488c3181a) (w 0x68c66443c99216 0x1d922bcc8d5031e 0x243c5b245838116 0x183c46645858ebe)) (q (w 0x162620686ce8b0f 0x22d40f181371525 0x1e9426881388b17 0x23dc4de87c90ec2) (w 0x126415e8a6a8273 0x162e2c5875e8b1f 0x38403686510d89 0x5940b382110432))) (q (q (w 0x1fd425c406d863a 0x1df4078883481c3 0x7ac0ff83f282cb 0x1e2c2ec877287e7) (w 0x2ce41038b408b23 0x165e4588380840f 0x1cda1f8c3f1117d 0x32dc0b745a3826e)) (q (w 0x131c07441dd83ba 0x23342c588528b5b 0x1741bb458b8f86 0x5560aa88c480bb) (w 0x2a4a1bbc90509a6 0x1f0c467875f16ea 0x6c4263846289a7 0x134a231cc471892))))) (q (q (q (q (w 0x134e45a88cd0796 0x2dd22dec2151675 0xea2e0c3ff1706 0x1df4435817105e2) (w 0xee41a885102ca 0xeba2e5c32f006d 0x29343e845d181e2 0xcbc0f08aed0f9a)) (q (w 0x1ee43dd876f1832 0x1f043e187d30a7e 0x211c257878c8baf 0x17861cc8712895f) (w 0x1802319c42f158d 0xcf443146378606 0x21aa320c9af0f2e 0x103442e464b97fe))) (q (q (w 0x14042048c248c9b 0x8cc31c440989fa 0xd7c0fc86250582 0x8b40d7423386c2) (w 0x189618d8319009e 0xbf63b782fd0fa1 0x147a328c5f90b71 0x186a28fc59b0c52)) (q (w 0x27dc004459b8012 0x1d4c63f883e8c53 0x1e5a329c8410f2a 0x464428812706ce) (w 0xd9e2ee80de8233 0x19663be82f110d5 0x20d232fcc5d1069 0x27fc5734661968e)))) (q (q (q (w 0x19962418cc28cc7 0x2d42339c6110011 0x184c0014677801a 0x1d4c343c5df0d0b) (w 0x167c2b389a68d17 0x97c03e8bad080a 0x1d94373828b0da6 0x85410b8add0702)) (q (w 0x4ec19b812d0416 0x132c1e5868b0eaa 0xb6c1ae8bc88d17 0x1cbc610875317ea) (w 0x1bac3b286b70c8a 0x269c56e82170ace 0xcf426583cb025a 0x28a21aec68b0eae))) (q (q (w 0x7da349cbc907de 0x4dc01b46a18be2 0x21dc17a835e806f 0x21e404884ae85eb) (w 0x178459d44af8fa6 0x1786657884711fe 0x2312353c2951901 0x8545ac45e18bc2)) (q (w 0x2f240ff80688d87 0x81431746cb96da 0x10cc21b8c2e8db3 0x2b7425b80250096) (w 0x26644bc8bad07fa 0x181c32540258796 0x2e1c4fa404b8c22 0x129406f443390e6)))))) (q (q (q (q (q (w 0x2c1a7805a894b 0xc411d822b0a4a 0x8ae4cb828b17ca 0x29ca11dc5391735) (w 0x206c25b434f8ad2 0x7344fd45259476 0x174c07782fe839b 0x19241a9863b0d3a)) (q (w 0xd4e05d82b90386 0x8641a980891429 0x9d441787d91072 0x140c18e45d384de) (w 0x3f2281c32f0ba6 0x1a5c32d82ab0bba 0xd4c31d863505f2 0xc6c04180bb0572))) (q (q (w 0x84448c869f02de 0xd8458786ad0432 0x1f6441c832f0a06 0xcbc333835f105e) (w 0x14f41c98b928107 0x3f62d28a2306a2 0x148c22f84690cf5 0xbfc08580310bd2)) (q (w 0x82c41885e917ca 0x187417580fd0d3a 0x184441a40318aa2 0x17bc3108553097a) (w 0xaac0618031108a 0x210434a80fd0006 0x9ec17586390c92 0x84415c826504ea)))) (q (q (q (w 0xc7418d8b1906be 0x25fc4cf89850d5a 0x20c0b6866d1232 0x18742a888390fb2) (w 0xc619780870702 0xc461f807502d9 0x18440014031865e 0xa041c5df00eb)) (q (w 0x3f62ef80878c1e 0x61443b832d05e9 0x13fc20787690316 0x1bac4bc86b70de2) (w 0x23f41e584c904b6 0x20c62385d901fa 0x7d44b58c98830b 0x6040be817f10ee))) (q (q (w 0x31242ec81850f5a 0x177c00186070f26 0x21820c2c5d90106 0x6162ec81850d0e) (w 0x1ab4357812d09d1 0x184c50f833d10c2 0x21dc0fa8c4b181a 0x26540c781890306)) (q (w 0xc3038c49030a 0x23f40418c470bbe 0xa0c2c5d901fa 0x9d62ef82118c0e) (w 0xaae2ec81850fa1 0x13c3af806f014d 0x12dc25e84c70996 0xdf41bf83b70872))))) (q (q (q (q (w 0x193c35e87030a76 0x7ec11687010cfa 0x2af44fa85590a1a 0x178c2ec8569144e) (w 0x2892027c5df0bca 0x13c30788cd18e2 0x19544cf870d0e36 0x170436b86d11332)) (q (w 0x1e424184990a82 0xc2f283cd0166 0x18742c684b10bbe 0x266413289b2809f) (w 0x10441ff8b8f0a66 0x6d40e381c50d82 0x56c5d781bb172e 0x26442f1809d009e))) (q (q (w 0x102a027c5e5079a 0x12640c7836301ea 0x27d412888cd05ba 0x17941e6826d0fce) (w 0x221438d86f10d5a 0x1d2a04ec3ff0dae 0x1384219868b0302 0x1c6c2c6809d0ec6)) (q (w 0x10145358540813b 0x1064398874a814f 0x60c20580f50996 0x266438d8499031e) (w 0x242c680a707fe 0xf342ef80030962 0x13a07ac61d0bca 0x82c22e825f012e)))) (q (q (q (w 0x27d42ac850b04ca 0x232c4668423144e 0x1c6c368870d0bc6 0x266404e83810c3a) (w 0x242c680a707fe 0xf342ef80030962 0x1bc434680f50bca 0x163405383ff1332)) (q (w 0x177c00184b10012 0xaac30785e5079a 0x21e2027c5df0006 0x26340c7838116c2) (w 0x12f444f878d023e 0x235421783a50312 0x181c23e847f11ee 0x177c00185e300f2))) (q (q (w 0x235204ec5e5079a 0x27424c80f58c0e 0x1b444cf86d70d6e 0x242c680a707fe) (w 0xf342ef80030962 0x120c59f409d8bca 0x183c02e817a82b7 0x9b4366856707f2)) (q (w 0x47c4c680710702 0xe841ca84bd113e 0x2e84217843d074a 0x11fc47b876b11da) (w 0x1e4303840b08fa 0x27427b842b02b6 0x267c2f18991009e 0x163405383ff0da2))))))))) (q (q (q (q (q (q (q (q (w 0x177c00184b10012 0x13e2f283cd0556 0x9b42ca81f704a1 0x6041098878813b) (w 0x1dac3c68a431742 0x1bc436b86b70c0e 0x163405383ff1332 0x177c00184b10012)) (q (w 0x99a0adc5e5079a 0x60c4318879135e 0x1dac46a8613031e 0xc30385df0006) (w 0x1b5c35b815b0bbe 0x242c680a707fe 0xf342ef80030962 0x315c650415b8bca))) (q (q (w 0x24444fa825105ba 0x177c001818f0306 0x7de1c0861d0b1a 0x16540ec823b1199) (w 0x232c487858513ea 0xe042ef80030bc6 0xf342c680a703ee 0x89c43841f78bca)) (q (w 0xbac10081c506c6 0x165429c8605016e 0x9ec43841c593ea 0x2b642ac41fb8ec6) (w 0x183c0fd42138ad2 0x63c0e282650426 0x414080810702f2 0xc2f283cd00c6)))) (q (q (q (w 0x282c51041c58bbe 0x98412f886d0427 0x89e464826504f6 0x25c11389f50b0d) (w 0x7143af88cb0fde 0x177c00185e300c6 0x41408386d10e1a 0x22144cc871b03ee)) (q (w 0x29c1ff86d70d6e 0x7162f283cd0b1a 0x23345138b331579 0x12644f788cb0c1e) (w 0x177c00185e3038a 0x266438d86d10e1a 0xf342c680a707fe 0x4040ad868d0bca))) (q (q (w 0xffc4cc86f1009e 0x24155858d014e 0xc2f283cd0962 0x25e4292404f8bbe) (w 0x1e620adc0851332 0x854361813b02fe 0x99414c828d0702 0x1c444b48cc2838b)) (q (w 0x142c24182151676 0x12c27d875683ef 0x1adc4b4836310da 0x1492113c7130e22) (w 0x56c01f422d810a 0x1d5c43284f90de2 0x17942f1886d0096 0x44a0adc5df0006))))) (q (q (q (q (w 0x76407582e9007a 0x2141cb82630902 0x220c1ff8bab00fa 0x266432e875f0efe) (w 0x1ab435888870d36 0x2a1c202815b12a2 0x145c2b7820b0432 0x15542ad81b30ace)) (q (w 0x16dc5f782eb044e 0x177c001828b0b62 0xf3425084990906 0x142c1e582650bca) (w 0x2160c0886c807b 0xe0436181f7002e 0x177c0018613007a 0x9942f283cd0932))) (q (q (w 0x6d201ec1c50962 0x5ec0d58141027e 0x204401c89ef0516 0xf4299853119fa) (w 0x126429e81f1038a 0xf62f283cd0942 0x1ec4d18a8d10f1 0x1bec37886b71332)) (q (w 0x1ee1328bf10a02 0xe0467e850b0bc1 0x1ec14c828d10f2 0xf2c01e878d11aa) (w 0x120c2c683130aa2 0x181c13284a10932 0xf342ef80030962 0x23fa01ec1850bca)))) (q (q (q (w 0x221c438407b8c1e 0xa4460f4113919a 0x1ec089829507a2 0x12642418607007a) (w 0x61429e860f04ca 0x17941e685df0006 0x1ee30888bc807b 0x1ad4146896916bd)) (q (w 0x21ac3618b190702 0xa4464a411384ca 0x2314089829507a2 0x1ec30888b50c0e) (w 0x183c24c8483007a 0x177c00181850a7a 0x2c0a01ec5e5079a 0xf3401e8bf70d26))) (q (q (w 0xf60c281f10bca 0x1a4c1ca85b115a5 0x9a4569407b83e2 0x44e4a183950772) (w 0x1a9c2da8acb016d 0x183c4d2805f14ee 0x4fe62982050a7a 0x14cc67e82811811)) (q (w 0x314c3078205027e 0x2ddc29e89a500be 0x283c53b8b7700f6 0x17941e68185007a) (w 0x44a01ec5df0006 0x29dc4d283950e9e 0x2fdc3498b03141e 0x2db203dc53d03e2)))))) (q (q (q (q (q (w 0x33f2089cc09180e 0x183c08982810b62 0x17c4d28b77040a 0x4fe29e8c5314ee) (w 0xe6c01d824110e1 0x12bc30885d70122 0xe0418985df0006 0xec1e886a68077)) (q (w 0x128424c82650a1e 0x1ec09f853d0c0e 0xf342ef8003007a 0x2be4299403b8bca) (w 0x1ec29e803b02b7 0x17941e685df0006 0x14c423985b88077 0x12c1998756830b))) (q (q (w 0x18441b18c1510d6 0x1ad44b48c9c8357 0xc20d5c6110356 0x23343af886d026e) (w 0x175c0d588b511aa 0xb240c2850f0c22 0x181c2e38bef05d6 0xa0414589bf0226)) (q (w 0x128401d828d050e 0x99409f84830932 0x17941e6853d00f6 0xf418985df0006) (w 0x4fe30789e28077 0x1da44098611188d 0x4fc5ac89930532 0x177c00186071892)))) (q (q (q (w 0x176401d87d10626 0x4fe1c08265007a 0x181c61f832f1891 0x184462381371512) (w 0xa34145876910ee 0x1f442ef8003027e 0x4fe01e85d90076 0x26520c2c32f187d)) (q (w 0x23f41e483390336 0x2a240c289930c1e 0x4dc2ef80030ed2 0xf42ec87d1188e) (w 0x138a0d5c03b1892 0x97a0d9c5d9032e 0x248c03e82e51856 0x1bac49986451282))) (q (q (w 0x177c001860f0366 0x1f446238137027e 0x4fe01e85d90076 0x248c17282df0181) (w 0x21dc060c32f030a 0x311c09b81ab027e 0x312401e85d90fa2 0x177c00186070076)) (q (w 0x66c2318994827f 0x23f44f1813b0f5a 0xc4c2ef80030c1e 0x1f441c08c47026e) (w 0xec62485d9007a 0x4dc0c289408357 0x6ac2ec88770fa2 0xe0404886071892))))) (q (q (q (q (w 0x311c2ef8003027e 0xf42ec803b0fa2 0xf62ef80030c22 0x33e30180cf0b71) (w 0x17941e680830011 0x11f209fc5df0006 0x6ae21e85c5019e 0x1b620d9c445055d)) (q (w 0x7f430285a10b8e 0x18120e2c88b0ac2 0x18fa0fbc5490e5a 0x25a427e84870916) (w 0xd7c1ed89cd0d6a 0xc0c19783950c56 0x180c437854705d6 0xadc2e38a0b0bfe))) (q (q (w 0x8e426381f70c5e 0x17640e28441087a 0x232c445888911b2 0x23dc2f283cd14d6) (w 0x4fc2ef80030c0e 0x71601e85e311ea 0x3ac082879b0f91 0x103c11641fd8cee)) (q (w 0x1e940bf8bf5007e 0x25e4360825b008a 0x1f2437881071332 0x1fcc444879b09fa) (w 0x181c47b84c70906 0x17941e685df0006 0x3ac2f1803d0796 0x2b7461c87c8808b)))) (q (q (q (w 0x1bc41dd89791506 0xf2c0fe84fd008a 0x18440568239098e 0x23dc24188cb0c1e) (w 0xf342ef80030c0e 0x11601e85e30bca 0x4fc2f283cd14d6 0x2b20fec03d11ea)) (q (w 0x89e1e582198c1e 0x131c2178483167a 0x23dc0fe84410472 0x7142ef80030c0e) (w 0x17941e68a6b1196 0x178c01e88f5027e 0x61c0c98138838b 0x144a09cc5e3033a))) (q (q (w 0x26f4023818505ca 0x235c44483130f4a 0x11e2f187c90fe6 0x61454481910ec1) (w 0x4e443780470f92 0xc30388f70626 0xf3453588cb0bbe 0x178c47a813f0bca)) (q (w 0x184411c4047807a 0x1f24023813703fb 0xf42ef80030bc6 0x8b60be88ba808f) (w 0x1adc3228c3d1629 0x131c11684b90dd6 0x2b2c392842f0472 0x21bc19780470202))))))) (q (q (q (q (q (q (w 0x232c18984a10272 0x23dc2f283cd14d6 0xc47a813f0c0e 0x11e01e85e30bbe) (w 0x16ec4b48a690c05 0xc2c1af89cd0d6a 0x232c1ac832f05e2 0x7442f283cd14d6)) (q (w 0x71430388f70396 0x177c00188f5027e 0xf4023862b0bc6 0x1e94165806c8273) (w 0x324245840f062e 0x191437884fd09fe 0x2b7437589790cd2 0x4e4437860f015a))) (q (q (w 0x235c4448313098e 0x17941e68a6b1196 0x23d409f860711ee 0x18ac2f185df0006) (w 0x22ea036c03d008e 0x4e4437806d0302 0x23dc0418239098e 0x232c2ef80030c0e)) (q (w 0x4fc2f283cd14d6 0x1b601e85e311ea 0x1f24078879b0431 0x20c11c84c700da) (w 0x181c47b80470c56 0x17941e68a6b1196 0x4fc47a85df0006 0x1532023c5e3007a)))) (q (q (q (w 0x18b420f806d887a 0x124c03641398932 0x34142a6406d8716 0x25e411384b6827f) (w 0x4fc21784ff0de2 0x101430388f7098e 0xc47a81391196 0x11c2f283cd0bbe)) (q (w 0xf42f1888b11b2 0x89e19789ba838b 0x183c0568aad0089 0x140426386f112f2) (w 0x714241860711ee 0x11c09c88cb080a 0x23d42f188d91116 0xf342ef8003007a))) (q (q (w 0xc01e81fd0bca 0x132c54c403d8bbe 0x11618987a50596 0x60c43784790f91) (w 0x17fc2dd80450336 0x255c1e082eb01d6 0x8e401e88f1182e 0x4fc217860711ee)) (q (w 0x24535842117ea 0x23d4036888b0106 0x17941e685df0006 0xda023c5e311b2) (w 0x21bc3e4862b065e 0x1140cd8183032a 0x10bc023854b0b76 0x236401e8a6b027e))))) (q (q (q (q (w 0x2430388f70472 0xc2f283cd0106 0xde2f188f50bbe 0x11631189c90e85) (w 0x23c42f1886f065e 0x20c11c84c7007a 0x1f2466c8158808f 0x11a0e2c8cb098e)) (q (w 0x23c40e281810b76 0x181c47b8239007a 0x178c01b88cb0106 0x21ba023c5df0006) (w 0x1bec35b82270302 0x23c4565862b1486 0xdc46584c7007a 0x20c30388f70472))) (q (q (w 0xf34023842f0bc6 0x7162ef80030bca 0x3ac0e283af0f91 0x8e4023842f08fa) (w 0xf34041860711ee 0x10342ef80030bca 0xf447880371196 0xb2c02240478bc6)) (q (w 0x23c418985bb008e 0xdc46584c7007a 0x20c30388f70472 0x1162f185df0006) (w 0xb2c45d82170431 0xc4c2ef80030bc6 0x8e4263803d11e2 0xb6c31240478106)))) (q (q (q (w 0xb044b789f304ee 0x23c41978ab106be 0x131c2f188d7007a 0x1f220e2c0830472) (w 0x158421781590302 0x26140e2886f0bfe 0x1bcc35b864512f2 0x11c52186fb0de2)) (q (w 0x232c20684c7008a 0x23c430388f7006e 0x20c2f18239007a 0xf342ef800311ea) (w 0x60402340378bca 0x89c43785d10f92 0x131c27c86fb0d6e 0x103424180830472))) (q (q (w 0x1264465803d11e2 0x23d401b84a10c56 0xde2f185e5079a 0xc01b86071701) (w 0x3c449140378bbe 0x1e9c1e5879e808b 0xddc35c833707fe 0x271427e86f11332)) (q (w 0x16f40458762808f 0x20643b141c5993e 0x16f445f41fd91f2 0x180429c81fd08ae) (w 0x7f40c08ba083fb 0xddc0ec85350bfa 0xc4c1c081c504a6 0x1d1c4cc86fb110a)))))) (q (q (q (q (q (w 0x120c2a085010de2 0x14ac02b826283b3 0x25dc0e883d10a9e 0x6ec58181d908a6) (w 0x11dc1bd850b0b62 0x166c0bc8105020e 0x183c30383130c22 0xaac24c803d0856)) (q (w 0x177c001803702d6 0x14c202bc5e5079a 0x62c02b41798ca2 0x22fc39787a880af) (w 0x19144e1893d120a 0x150428086fb0dea 0x28413282890302 0x14e42a285fd0542))) (q (q (w 0x15c2988b5702f2 0xf42ec86070c22 0x5ac15584990906 0x11d42ef8003006e) (w 0xf34082810708ee 0xac42dc40578bca 0x15c0ea851b0a42 0x17941e68475020a)) (q (w 0x15e18985df0006 0x32541e181810f45 0x74c46e88e10c22 0x5ea050c1d5039e) (w 0xe5c15880d315ee 0x17941e684810b72 0x34e18985df0006 0x2da43da898d038d)))) (q (q (q (w 0x25dc5ab417782ee 0x5dc0bd8a9502ba 0x14c429b85451812 0x6044c8844508e6) (w 0x266406941778c22 0x2840bb85010de2 0x15c01e84830c1e 0x17941e68313006e)) (q (w 0x177c001816b0556 0xaac24c818b0a82 0x17941e6803d02d6 0x1ea42b487a681a7) (w 0x33fc30f86b9066e 0x11c03e817b023e 0x1bcc2a08979130a 0x271427e818b0de2))) (q (q (w 0x34c2dd85c30302 0x120c30786110932 0x5ac1558057007a 0x177c00185e5079a) (w 0x17402983f8808f 0x57403083f880a7 0x14e029817b00aa 0x10ac02986070a9d)) (q (w 0x171c0c081b30316 0x2c0c004804703a2 0xf418980a10c22 0x5ac155860f0932) (w 0x177c00180571322 0x1202023c5e5079a 0x2052029c5290b6e 0x1504200807d038a))))) (q (q (q (q (w 0x26643a3818b0236 0x120c4e284fd0de2 0x18041cb852f0302 0x181c2db85b10902) (w 0x142c3078499007a 0x15c02380530c22 0xc01b816b0556 0x11e2f283cd0bbe)) (q (w 0xbc418d812d0ed9 0x19141af82db0cb2 0x13f44d786fb0d6e 0x14e01e89c50536) (w 0xd8c482827b0ed5 0x2b8c3a44055962a 0x1e1c3c6878500af 0x17601e805505e2))) (q (q (w 0xf2c51d87b303c1 0x21e4438886b0ad2 0x25e43a3805d10e6 0x140437d86f10d6e) (w 0x5fc01b803d0a82 0x1844307860700a6 0x126424185df0006 0xf340b582ab0942)) (q (w 0x212023c0470bca 0x5fc2a0875f15c6 0x235421189a70f42 0x184445a81e30c0e) (w 0xf446785df0006 0x5ac1558499119a 0x183c02385e5079a 0x1d7a023c5df0006)))) (q (q (q (w 0x27140bf854115c6 0xcbc45a88cf0c8e 0x14e07a88cd10da 0x1b3c3cf817f0eb9) (w 0xdc20681e115c6 0xf2c027405d865e 0x2d543f5807d012a 0x1034592404f82d6)) (q (w 0x2e840c0804a80c3 0x5ac155805d00c2 0x15a42ef8003008e 0x12e2ef80030c22) (w 0x2dc10f852d04c5 0x2b2c2e38977001e 0x2f7c23e847b019e 0x25da007c09716ee))) (q (q (w 0x2c54439805d9416 0x180c37582eb0d6e 0x3c21785b3096e 0x1b1c26380970796) (w 0x2bd401e804b117e 0xc189861100f2 0x17941e68bdf0bbe 0xaac0238b77006e)) (q (w 0xb440b4404b82d6 0x5f40c08b670616 0xf0c3d7814100e2 0x3c2d980090c06) (w 0x12c48288c5113e 0x184403c8af5007a 0xc4c0d5839517be 0x5ac1558ad716ee)))))))) (q (q (q (q (w 0xf340238063006e 0x12e2ef80030bca 0x16c12f821310e1 0x3a435b8265162a) (w 0x290c17585390df6 0x3c2d986030bfe 0x23fc63886f9012e 0x1e4307804b11f2)) (q (w 0x184401e806315ea 0xf342ef80030626 0x11c5bb80370bca 0x1d2a025c16b0556) (w 0x1dac030c75d06ba 0xa6c562827b03f6 0x29ac0c684050306 0x25c004805d00a6))) (q (q (w 0x2f7c308803d0c1e 0xbac217804b16ee 0x16cc2ff85390c06 0x17941e685df0006) (w 0x11c0b582ab006e 0x13e02786f880a7 0x2bd403c860f00a6 0xdc308804700c6)) (q (w 0x17941e685df0006 0x4b4265817480a7 0x21cc3d483b100aa 0x22fc0c78183031a) (w 0xbac0298905119e 0x183c21785b30c06 0x5ac1558611007a 0x12c2ef8003008e)))) (q (q (w 0x3c02786c68097 0x2bd403c860f0096 0x5ac155804700c6 0xc4c01b8611007a) (w 0x17941e685df0006 0x16c416a847a801f 0xaac303800f0b6e 0xc023803702d6)) (w 0x3e2f283cd0bbe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241639479),(1,1982578),(3,297137347494770285183347638311),(4,133605495619799),(7,96217938223159),(10,1026919682631073931),(11,623992510225402346361575964719),(12,1026919682631073939),(14,139104932995265),(16,827035228702344553834146553870),(18,68623728024450701290840126407183974434),(19,8782530966338704686193726175043598),(21,1022629754909434637268208181262),(22,127242025229758921382625287),(24,37782879758955349006303249),(25,118761685377159),(27,15435522103),(29,1121528813869031479),(30,16173719607),(31,436899746356011022),(32,1121528813870080169),(33,37782289463144991978414094),(34,10551947470167238500377),(35,119307682406455),(38,55497419007053436558229601451265015874),(42,96723363809126563359187000),(43,3083282824269469403006118167797784),(44,7158129430352400441490),(45,96768768655499),(47,9187573055923462799541),(48,65892213201735360400810000),(49,14497112150),(51,32342123342433154566053902),(52,9187564043226314031272),(53,100955858448327420332466190),(54,1121529913314828501),(58,1794162),(59,12323397936960361390094),(60,1094493471136538771),(61,9187573055923462791344),(63,114857140170669537115316284),(64,12323470003356264169486),(65,1794103),(67,1925234),(78,61151790221315500427210358911792193550),(79,7707909931336695836263705259753531),(81,34458075608697675058839570),(83,9187559533578634264657),(86,15705358442),(87,1504246260704862239),(91,9187523502581048737944),(95,52174511276858908223245567086349860904),(96,37782289463144991911305242),(98,127242468005662085500534803),(100,193520556793933),(106,133055068405939),(108,1012654900665982928595003195398),(109,86871082655759),(111,14362820694),(112,3394610782210705539086),(113,9335174030110903435477),(115,132503030833198),(121,117658348617751),(122,133605696176224),(125,963853886832238615),(126,1925175),(135,1121528813870252205),(136,297137347494716231541116469282),(137,75264524642111064458494120),(138,76171514204273961841918163),(139,508960090112966670),(140,8043618172539943247899),(142,11806479219254303776797),(144,599232802892935526924194168989),(145,12765709902292852555850),(148,37783101309056862373797917),(151,117570471193471488694116358),(153,111234457600773039487164461),(156,5050921703014625791376205243097282),(157,4612167953619255377949),(158,114857140314784724117061689),(159,1035946675981140177),(166,707150362641645626),(168,6899870504772298784910),(169,842260551895662646),(170,1135035763588563019),(172,12765561280206010277919),(173,1044962122311016622),(176,2821383229397899311282636839930986123060641944),(177,7084261361771176714269),(178,981868287690530839),(185,9187505471138766872729),(194,10588994084000791715866),(213,75264598406562766439227578),(215,262473513392659557448776220682),(216,16644915306),(218,873790146729820294),(219,7158178969948368552070),(220,11677196303),(225,14905419600110310195234),(228,873797843311214726),(230,1080969475833340048),(235,5111783787710920992413176739266705),(238,10552519497145680912398),(240,69820078277728850502443068),(241,1008926170479853643),(242,282282671486287045049480241183),(245,95668787273862),(246,1035924132972314758),(247,126455515504774),(248,136905372786883),(249,37783212016547850265255962),(250,136352327991353),(251,1121528812863619241),(259,1040455770481967273),(260,131957033476281),(262,68008940249245578827325471),(263,14630674522),(264,2072690),(267,37783101309053563839152154),(269,10994736874783114616842),(276,34155733486824979280683033),(277,41875732783973988844782311921958715567),(281,7870515857365382719099762832277538),(284,15436824666),(286,73148498570862451714842824),(287,1121528813870096557),(289,9335174030110903435433),(290,9298244509318241558704),(291,8855491084563197567006),(292,68010046828697923591815182),(294,11142342363015744405542),(295,10552519497145680912406),(314,2072631),(321,1013429227600052344),(329,9187564032778806075537),(330,9298244509318174482601),(333,623994323983066653078063677499),(337,11585118260682304167978),(338,29319845736435871566487583),(339,80273610948723),(341,16643448862),(345,13577884607723579703350),(346,98967590600819),(349,869298094524981393),(350,69521647356570215791648968),(352,14020966716625669070901),(353,10551947467966604615705),(354,517249969341432039186687935647780430217282),(355,128150416794022560659816468),(359,136904768463029),(368,8855491120847081283680),(377,2957581),(381,1080983763846643793),(382,9150296712868308394014),(386,75264044855604722401665196),(390,15436562490),(391,9150454358653925695640),(392,1441187618644942865),(394,117570471175457090184601610),(412,4612167956919937654801),(413,37783101309056310873382959),(421,869298643206905910),(422,15033327712),(423,4612194984016132972636),(424,2031858),(426,13356005721448725102683),(427,118761685573767),(429,86446461225662594498912303),(430,43525941674080269544693776),(434,309521584070553915114385768496),(435,14362820723),(436,1085494517749383337),(443,827020117424760866123944001550),(444,14497276099),(448,1425454),(449,15705227370),(451,29319845736440269612998687),(454,118210990121095),(456,75264598469620858474914005),(460,15975173132048042156074),(462,27808651491859996669722653),(463,12027736550504451858438),(465,4464621025927287545903),(467,117661167575174),(468,123314123386405014953541657),(471,37782510941179011878084630),(479,1135044011537080521),(481,4169446099150908645405),(482,37783101309053012338401309),(486,1753174),(488,1121529913448865973),(490,37783101309053562094067729),(491,8634067138824306352275),(492,1117024664621220008),(495,37783101309053012002709530),(496,1121502422705283248),(497,37783101309053562094215197),(498,29319698112926089977380876),(500,623994323983066634386366398511),(504,594281949060858983821166764058),(505,76171219020334484086382726),(506,2170458015767001554963035999928337),(507,9298244509318241714317),(513,100954161428872561898864654),(516,123323420671525002857349186),(517,65289927034732198289293326),(524,9298212941231439978587),(528,8412728724089973784721),(529,9298240005718076661856),(532,131955691233424),(534,9187573055923462873261),(536,7017998479299053705291418459914246),(538,13577366650333239771233),(540,12470512451469814947858),(547,5111761502069281994995005567393822),(548,8043744303020015943879),(549,1103514964244193426),(550,8855419042361449373723),(551,1982567),(554,1504264402646474766),(558,1040455773166362759),(559,616566985868110797346587410584),(560,34156139337708199907377169),(562,12765709907790813421594),(565,1012669107979486760398422941730),(566,4612122917624860860447),(568,4169450602748791193647),(583,2434136767347830231678982132613144),(584,972895730300936330),(586,1053962170175938590),(587,9187564043226314383574),(590,9187568546825404866761),(591,3579082729848245289008),(593,79168461332495),(594,15436791994),(595,940939013525403965817992208413),(597,9187505488733100589209),(598,1085495067505189009),(602,19940793260979432362414474015183011874),(617,594281949282553204370028888090),(618,72846304054487886520344770),(619,981871590654828571),(622,8412710713539151020189),(625,856730678662757894598180143135),(627,136904701403248),(629,96768432914478),(630,93469629595694),(631,1053944571010342955),(632,7464550728467797665528642026471471),(633,3023201),(634,1139547610023633080),(642,1049465168827113642),(643,157232243326993),(646,194621209362531),(648,16242262243),(650,1504255606821888014),(652,1116971880478400527),(655,1085496168627806416),(659,1121523315305357481),(669,13282196222757367775272),(671,9298167939323516395550),(672,131956428898385),(677,616567892894588977933727752392),(683,9298140884736309698590),(686,1044962122311344342),(687,9298280542513307295960),(690,16242204843),(694,1085495067505336465),(698,307042076882487431396084695084),(699,1288079525166833695),(700,1135013217291730959),(702,1044962122311319761),(705,1080943082922696719),(708,4612194984015662899229),(709,579423646275074560425712156752),(711,75264118800228997047910600),(712,16644243480),(715,842268247806033966),(716,12323478933583933390862),(721,12765628834200420835359),(726,4612194982366395719728),(741,37781330205429360616488985),(743,1135041812513841332),(755,15053083658781287170102),(763,124523824041332732282282032),(765,27505239328232134907518990),(786,52174349017582079009859655311515041832),(787,8892357580805304238225),(788,73450656270317760542212290),(790,8892357587952331268290),(792,14351864145614343323654),(793,12766097227253968789533),(794,14499438098204019736582),(795,1121530463204581529),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(800,1135009371148263485),(801,3514655),(802,3547451),(806,1080966171660525626),(809,72544182955744959366873119),(810,3547409),(811,11585037196439035723823),(815,981886976972283931),(816,10552519424569524854798),(817,4908915121298927823052200421695682),(818,1585386374235431003),(820,3547421),(821,3023135),(825,16309264599),(826,238054401105934),(828,14499591248083033849922),(829,14462787848422581518390),(831,3187015),(832,1139547611231617208),(833,1085473625149415478),(834,1532018),(835,1531959),(838,1585335795895246939),(839,3481903),(841,1121528813870227632),(844,3219811),(847,3383611),(848,1621353596187115559),(849,8633913992795529773222),(852,3350845),(853,711649014735487006),(859,3547457),(860,4612208489316651565116),(861,4169256927621567168529),(863,14942313105852063088706),(865,37782879758955350617096239),(866,15052993570294320398402),(869,9187564045975429071022),(870,4169450593403546238990),(871,37783101309056311880015901),(873,3481935),(874,3514703),(881,1562817794536857656),(891,13577312604388260847663),(892,1053922586415644778),(901,1657386792527601681),(902,3416427),(906,1058448728514674830),(907,14020088509751939129436),(908,2842959),(912,96218677321870),(914,1094495120471548054),(919,11585118278274758623261),(921,968382784086392978),(922,9187573055923462873301),(923,1558304301049856026),(924,1441187618846343197),(927,4169450602750334599185),(931,3383659),(936,123616834470152191827386402),(957,1360122824748253201),(969,9298276025712023183453),(973,3948017612971300872214),(974,4169401058203879596054),(1005,80273610948662),(1009,4169450593402942357552),(1010,1734183115005848895502),(1011,12987070839973862924305),(1013,981864992377716826),(1016,9298280542513307254996),(1022,508966138500882520),(1024,360328654200455182),(1026,333304857412976654),(1028,1135006073687965820),(1030,1089990971155439762),(1031,1121523315305160857),(1034,96768164479022),(1036,4169432588351825109009),(1041,1121528813870399686),(1043,1121523865262686420),(1062,9335079445721964413122),(1063,1121524407836917814),(1075,2398346971951317434382),(1090,3547439),(1091,37782510941183410327478320),(1105,3579078226246335963158),(1108,16107044951),(1113,16913186940),(1145,4169401060402902851606),(1146,2031846),(1158,1094495120471548102),(1161,1504264404458881094),(1164,3383583),(1165,2629919),(1167,4612203982417885093917),(1169,1288079525166702614),(1170,157784281120816),(1171,8264979067335235330075),(1172,3383599),(1173,86865042857999),(1174,136349642924089),(1175,8855148803293056737310),(1177,3547423),(1178,4612194984013112664081),(1180,1026919682631098536),(1182,1657386792259428400),(1184,1288079525166702606),(1186,2031703),(1187,2031830),(1188,1884281),(1190,37783101295536166142435376),(1191,1292583126337929242),(1199,2629947),(1200,4611978784842518511658),(1201,3121505),(1202,209463475404880),(1204,3514721),(1206,176478126571600),(1207,1441214007528095791),(1208,157786428899408),(1210,37783396492986988710199325),(1212,3383643),(1213,2892123),(1215,3416379),(1216,2580767),(1218,3416445),(1220,14315123807345938333762),(1223,842269348257251467),(1224,14430003350),(1225,16644571200),(1226,16644833376),(1227,1085473625686343855),(1228,3383631),(1229,2892111),(1231,3416411),(1232,9298280537558256320614),(1235,4612172457219889520669),(1236,360326455177199633),(1237,1139547609419391129),(1243,842269899086880907),(1245,1441187618913443865),(1249,3481969),(1250,1135030266030686301),(1253,7084382987553988771984),(1254,4612208486566060326968),(1261,11142315338119445266446),(1262,8633913992245169733770),(1266,837705268711596057),(1269,5111761502066994175337067939487770),(1270,14020088509751603503133),(1271,14564253847),(1272,1080943079768596527),(1273,14020088508102268911676),(1274,13577366650333239574576),(1275,8412728729038447247554),(1276,7084252354570109820987),(1280,9187505493132019597506),(1282,874060931337305936670510252112),(1285,1121529912375124149),(1287,9187573055923462799573),(1289,2213875024314985824270),(1291,127008761258150),(1292,127007620407462),(1293,1292566082363932698),(1294,1121520016703504534),(1295,1441220604597829661),(1297,1884275),(1299,13356005721448725102666),(1300,1121528813870252208),(1302,12765709907790410276893),(1304,1080969470195408960),(1305,3579064711049407315990),(1306,3579064711049407315982),(1307,436897544447148049),(1309,12765709902292852490266),(1313,193521630584924),(1314,194069171617862),(1315,436897547735875654),(1316,1657386792527921249),(1317,193522167455817),(1319,716158662817660982),(1320,9187564043226314358984),(1321,616566985867709923647262564412),(1322,1589839395724034140),(1324,4612122915974116999197),(1325,7969961829221736317074),(1326,4612122915974116933661),(1327,9298244509318174679241),(1329,9298140877039728304144),(1331,226506979418204),(1333,1121520017039089872),(1334,190771777732688),(1337,508966138500882524),(1339,1121530463808970968),(1342,856730678146176985348088217631),(1347,1121528814205984976),(1348,157232243359761),(1351,175933739245628),(1352,114852565058373786924490781),(1353,360328654200455185),(1355,508947441903681553),(1357,648596970684858415),(1358,1441187618846277661),(1359,623997044324487282064988283088),(1361,37783101309053012942479389),(1364,4612208486017445355549),(1367,2398346976348290105366),(1368,37782510941179012280967216),(1371,837768498281513018),(1373,1878069771875745852),(1374,13577366650333239771216),(1377,136903694131257),(1378,4169432579004432842800),(1379,12765709898993713274909),(1380,100957333674372041076719688),(1381,972895731106177177),(1382,118761684885575),(1384,8929206035155875692742),(1386,1558361475721682970),(1387,1121523315976626377),(1390,1558304301117038618),(1391,1040450275608019079),(1392,3579082725447916797974),(1393,37783101309046965024546833),(1394,1089990971021205705),(1395,8929264583050610270409),(1396,9298244509318174605513),(1399,226511810994236),(1402,1040450275608092807),(1405,1121523315238314134),(1406,123615100291544634567647238),(1409,9187505488733838868674),(1412,623997044361412295409798979800),(1413,9298280542513911234761),(1414,616566986015765833424005963970),(1417,9187523510829668040878),(1418,1441220604597854264),(1420,1441220604597854256),(1425,11621863147636018077725),(1427,616559426170573550890861166672),(1430,122407096840658888262115334),(1431,1441187618846318617),(1432,98967590600758),(1434,1085463728873414798),(1435,623965304708415998803279527983),(1441,869298644482064438),(1444,134706416214162),(1450,7158124910807975280774),(1451,1040455772025503878),(1453,2089335797133173826439968242941962),(1460,127008760782983),(1462,1121528813870399654),(1464,15436873824),(1467,16711983320),(1468,1884374),(1469,1585335794821431325),(1471,14631485530),(1472,16913318012),(1474,864777994169081871),(1475,1080969473349263407),(1477,6936818043812565958802),(1480,596757225045819665082477830289),(1481,9298244509318241452204),(1482,851283145722814630),(1484,1040455773099180166),(1487,127008760971335),(1489,193521630584920),(1490,123159598211216),(1492,72846340947976033335263408),(1493,1504261105521393734),(1494,1504261105521393678),(1496,968370137823658119),(1498,9187577554024525258919),(1499,968383331963191431),(1500,6936818043812565958807),(1504,623994626140594960057253593254),(1508,1121528814205984944),(1509,8597223194671640666322),(1510,10604142622),(1512,72846193360509896266252482),(1513,9335174027362191507637),(1519,1121523315976298665),(1522,9298280541963685331113),(1523,131947905556534),(1524,157233317142550),(1527,1121530463808970936),(1528,1134986279256858705),(1531,16175112368),(1532,37783101309056312416895005),(1536,68915893012529460567990440),(1540,1026919682631073959),(1544,4612194984015663169596),(1545,1012654900665982928595003260938),(1549,86869069873182),(1550,9298280542513239957673),(1553,1085463728873529489),(1556,13578388967448719925321),(1559,2069018727022511956627962493747206),(1560,623997044324487282614945054891),(1561,11585118260681968443421),(1562,8043618171438351753274),(1563,7708172341677700124820318760296474),(1565,1657386792259166225),(1571,16644784218),(1572,16913465468),(1573,16644276252),(1574,4612167953617376223246),(1575,8596691698438763839505),(1577,1121528813870317752),(1587,118477903405421912725274630),(1588,4612231007314721120316),(1589,166029410197518),(1592,9298212975316300472413),(1595,9335174030110903369933),(1597,1026919682966642856),(1598,1288061931101593614),(1601,3579078221848289452046),(1603,8855491099955487432747),(1605,4543616315732389673539115950669871),(1606,837756396002205711),(1608,16644522042),(1609,16644964464),(1611,9150566947541339070491),(1613,9298140900131283918875),(1617,3948017612969421783054),(1620,9150593986187239162008),(1622,4169401058205691666463),(1623,9298212957725321977899),(1625,1080950778497736734),(1626,133600864059416),(1628,136349643333656),(1629,136354878128152),(1633,1585335794821455960),(1634,8855446057364291846193),(1635,12322934006826255736902),(1636,1134993977180651535),(1637,9150679521039685189725),(1642,118207567044691),(1645,4169401060405856059418),(1649,136904567431383),(1652,4612194984013515415569),(1655,75264192533107112520720444),(1662,76171514199766513923932334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e21e8bcb0355 0x13e422892d06c9 0x20da029c9ef016d 0x95c040405d8932) (w 0xbc38a408180fa 0x260463e402f806a 0x14f42be40359866 0x3641d44085821e)) (q (w 0x33e29e8c308143 0x332a021c0890085 0x287c17585ef0c06 0x16ec55e87270d6e) (w 0x2a4419e85690c42 0x17ac2ff8cca81a7 0x18842dd80d30a72 0x34e19e85691522))) (q (q (w 0x63417e861109c5 0x25e430e8a1f033e 0x18141758a1e81b3 0x3642f98a1e81d3) (w 0x270c55e853901d2 0x1d1439d87410d6e 0x2a3a069c55101a6 0x159c375859f0d6e)) (q (w 0x132c4d3812d0976 0x12642c840d9865e 0x9141878b9281d3 0x10f409f411b8516) (w 0x113c0a0c50917a2 0x1e0c07487790f02 0xaf43398b0a82bb 0x32ec074878102ba)))) (q (q (q (w 0x5d6486800882bb 0x11640ba84d515a1 0x32e20bac50908f6 0x27dc00480031612) (w 0x1e0428481750742 0x5d63bc80e902ba 0x5de00185df0ee5 0x18b40bb8a0f0b21)) (q (w 0x1de43c0815d02ea 0x5d6303815d81d2 0x5d40bcc44f0f05 0x6ce305815c8357) (w 0x21345e880e31971 0x5743bc878115ce 0x6cc00181ab01d2 0x177c001415d82ea))) (q (q (w 0x6ae343877282eb 0x1e1436186070f19 0xc3b8826b0c1e 0x5743c385df001e) (w 0x1dcc0d587750eee 0x33bc2a186288357 0x32d20d9c32f0982 0xbac21087490086)) (q (w 0x1e042ff86050b8a 0x5dc0d5876f0ef2 0x3a428487770eea 0x108413d87488087) (w 0x10c29c804b129a 0x1e340d98509080a 0x1ddc3bc87810c0e 0x5743c381770eea))))) (q (q (q (q (w 0x2c52021c59101d2 0x15a025c32f027a 0x14243c684050842 0x183c3c286730c0e) (w 0x1e042ea878b0722 0x1e1c3ba87770ef2 0x10c3c180e902ba 0x185c3c2404382ee)) (q (w 0x19b44c289f300af 0x3a439280eb02da 0x6ac3b7815d0f0e 0x1e3400484c10086) (w 0x5de0008772827b 0x5743c3821700ad 0x1e343be84c10086 0x424017838080af))) (q (q (w 0x1ab44f9811d0f0a 0x5b43368919130a 0x11fc23d80eb01a2 0x1db422787830742) (w 0x4f402b84db13ee 0x1e1c07487790f02 0x6ac3b7877702ba 0xbe3c684c10086)) (q (w 0x2202bc1ab02ed 0x49c65a40d189b6 0x3440d5876f0eda 0x1db2017c02f00ae) (w 0x1ddc017833d01a2 0x4840bc40578f1a 0xbc19e876d00ae 0x1ddc3bc87810f1a)))) (q (q (q (w 0x13943318178805f 0x13643c08779109a 0xbc26c8009005e 0x15e3068042805f) (w 0x1db2068c6170085 0x5743c3819901a6 0x101402b878d0eee 0x1e14074802f0a12)) (q (w 0x18643be40d381a2 0x9ec04486cd0796 0x1e142b480d30e92 0x1ddc0ae878701a2) (w 0x1e3402181ab0ede 0xbc02b8509080a 0xbe0d5817701d2 0x5da021c6330ef9))) (q (q (w 0x15e309802f031e 0x1de04480770a0d 0x267c23d890d0085 0x2a244d4866d072e) (w 0x1e343a4876f024a 0x181c0d1818f0eda 0x1dd401780e90336 0x1dcc0ba840500ae)) (q (w 0x63c33980008087 0x1dcc07480430a12 0x13144c44001805e 0x291427c402f8986) (w 0x15e07880008087 0x14f467e83d10a21 0x15e02b80fa81a3 0x44a069c5e50799)))))) (q (q (q (q (q (w 0xf32074c10f00be 0x128c2cc40fb8bba 0x103c4b88506823b 0x5762e38002827b) (w 0xa0bac5a50a21 0x16c400141778b6e 0x6ae2da800282f3 0xa0d9c43d0005)) (q (w 0x16cc00141bb888a 0x71e2d2861a838b 0x1fc20ecc5c50005 0x169456841fb8b4a) (w 0x84e39a800283fb 0xa10cc5a515cd 0x16941df4227921a 0x8ee2d28ae4845b))) (q (q (w 0x157a120c5a50939 0x16942b242518b4a 0x95e2d28c1c84a7 0xa12dc6810005) (w 0x16941a842678722 0x26004800284d3 0xa02fc05f0005 0x169408a407980f2)) (q (w 0x8f62d2823c822b 0x2d2214cca0b0005 0x16942e742a18b4a 0xac61e88002855f) (w 0xa0ebc1d70005 0x169440642b7885a 0xaf62d2844a8573 0xa07ac0f50005)))) (q (q (q (w 0x169406a41398272 0x1ee03d800281ab 0x482036c06d0005 0x50400141218b4a) (w 0xe07480028283 0x232c01d868510a5 0xe439940e98bc6 0x264083800d02a2)) (q (w 0x9141018b948073 0x185c1458bf71802 0xfbc11684268133 0x63c2d0859d0236) (w 0x185c14581870316 0xc1410e85048237 0x9a41458bf70a7a 0x2644cb86850236))) (q (q (w 0xeb45d540998c1a 0x1bc45398999004a 0x20fc42384ff0ad2 0x1f6441b88351082) (w 0x27142ed85df105e 0x15040c086170c32 0x264306818f0316 0x1a1c0a940258d0a)) (q (w 0xfc02e40998072 0x60c3ca405d8816 0x17426384cb106e 0x211c41f88350796) (w 0x9a430686170c32 0x5ec04a875300fa 0x1f6c08286850132 0x210202ec0390d0e))))) (q (q (q (q (w 0x13c4c28a5313e6 0x20dc1b084c70d5e 0x20b441f8835108e 0x1a144c781010d0e) (w 0x88c04b81ed0c2e 0x1864012860d0072 0x13e02e89b704ca 0x12644f9884f016d)) (q (w 0x132c3578845130a 0x211c3ca836112ea 0x177c416883f106a 0x263c080804f0306) (w 0x183434286170e42 0x26dc1328619004a 0x88c01c81ed0a46 0x9a2027c05d012e))) (q (q (w 0x7b40c681cd17de 0x25c4db80250072 0x2e2c16486850542 0x13c19383250026) (w 0xe604c805d0446 0x1e540bf83f50ea5 0x211c41b833d098e 0x1f64416883f106a)) (q (w 0x18640128313105e 0xe402786170c1a 0x1cba012c6850bbe 0x3940b440399646) (w 0x2db412a80ce809f 0x25667e826880bb 0x15a04bc42f0b45 0x183435140998342)))) (q (q (q (w 0x120406f40cf8c12 0x3ac217839708de 0x182c13a883481cb 0x5462068a468237) (w 0x21020e6c5df1055 0x9a20f6c83f198e 0xe9451142038942 0x159c31042458902)) (q (w 0xb2e30c88348543 0x1bc42d48979158e 0xcf42688b7b0d72 0x1e54241860d108e) (w 0x126441b80250f6e 0x294c51142d584d2 0x69a16dc33d09a2 0x19820d3c3010576))) (q (q (w 0x9f412f861900fa 0x2d0c0d38b31043a 0x288c37d82571266 0x20b4306884716f6) (w 0x12843ca848305aa 0x126441b80250f6e 0x169c1aa41a784d2 0xb2c30b883f0e2e)) (q (w 0x1a0c30b80d084fb 0x210416d8693105a 0x20ec4188b03034e 0x20dc30688471446) (w 0x261413e87950932 0x2dec37886f30e8e 0x20dc306884709a2 0x9a43ca84830932))))))) (q (q (q (q (q (q (w 0x69e24c826881a3 0x182c41a427d906e 0x46a15dc7950992 0x1a4c42082d58786) (w 0xaec24f8a2304ca 0x1e54196848304d2 0x182441f80d11056 0x9a215dc84704fa)) (q (w 0xba6418883b1606 0x9c44f9812b035d 0x261418c831b04d6 0x16fc2d588410c8a) (w 0x7e416d86fb0de6 0x29741348b7b0d72 0x120c41c84d114b2 0x3444158795065a))) (q (q (w 0x4ae13e82e90576 0x2fe20d7c3891951 0x120c3058847066e 0x69c41b80d11056) (w 0x33f213ec83f0f2a 0xaee00e86930516 0x210413e83c31069 0x20ac41f81750576)) (q (w 0x1e540d3883701a2 0x9a441d88311606 0x4ae511812b105a 0x185441a427d8c12) (w 0x25e44c284a70577 0x1bec37886f30c8a 0x4ac13e884716f6 0x34441587950906)))) (q (q (q (w 0x34607d81a7106e 0x4ae0c7818903e9 0x69e134849901f5 0x20fa101c20301f5) (w 0x19c41f427d810e 0xb6e10b827c80cf 0xba641681f51629 0xbd648c899900ed)) (q (w 0xbe629c853d0565 0x211c5e08b151055 0x9ec40588410486 0x81410083630622) (w 0x181405b82eb0396 0xbd4356871b05f2 0x66c202882d032a 0x6640908a6b0ea6))) (q (q (w 0x20ec13485dd079a 0x69c0c187b71062 0x2aec35741219446 0x484571827c85fb) (w 0x84442342ff8822 0x1d4c09082ff0603 0x66c41642ff8332 0xbfe415884105fe)) (q (w 0xcbc34986ad151d 0x141c4238b791232 0x12a450080f30422 0x6643a988311076) (w 0xc3e0c181210f6e 0x314c5d48205016d 0x6545bc82130a7a 0x20c441d882d061e))))) (q (q (q (q (w 0xc3e17f81211056 0x14f45d482b10d05 0x20ec18784a50426 0xc3e17f81211062) (w 0x502188c4db0011 0x12641888bd10426 0x484418883b061e 0x66425142ff85fe)) (q (w 0x20ac0c187b71282 0x20d40908074861f 0x654174430f861e 0xbfc18789190d5a) (w 0x842174c19b1056 0x1a1417488470242 0x24ac01342e98242 0x12645bc42ff84d6))) (q (q (w 0xf4648430f91ea 0x2f2414080688623 0x187404a43178396 0xf3204ac1751082) (w 0x20c42ee82691606 0x182c42343199076 0x14044cd8598863b 0x1824405840f0116)) (q (w 0x2a1c5114327908e 0x20dc20688410afe 0x9a42028319034e 0x5fc5e64333908e) (w 0x140437d89330aee 0x20d419387530666 0x20dc241882b063a 0x1834068880b034e)))) (q (q (q (w 0x2214015431d908e 0x1d4c37d86f10116 0x2a1c202841d0a02 0x254349857b04ca) (w 0x20dc2418841109e 0xc744058319034e 0xae51185db04d2 0x5fc41682ff0f6d)) (q (w 0x20bc3ec8839032e 0x2562418ba30df6 0x12403782f30139 0x2ac28a83b70ae6) (w 0x9b439f808b0152 0x270c04a87531032 0x1bd444286551332 0x10345d186fb0de2))) (q (q (w 0x20dc068815f0906 0x202c18c83db034e 0xac13485e9063a 0x12629c8abc8057) (w 0x20fc30c83391069 0x183442388370c2e 0x213a037c1970ea6 0x1a4a04ac539086a)) (q (w 0x7b4165409d851a 0x1ff429c8531072e 0x266441f81750ad2 0x185c4208ba30de2) (w 0x18344238a23013a 0x120c0d7806f0352 0xc640d3883701a2 0x1be10187b70056)))))) (q (q (q (q (q (w 0x103c420809d0ea5 0x52c3ed40a9881a 0x3940a840ab828e 0x2e8c3788979097a) (w 0xf2c304883e81cb 0x131c42380e50297 0xc7c117821a81cb 0x56456e85af0636)) (q (w 0x25e431d868901ca 0x1bec37880ed0c8a 0x21042068ba31466 0x128c047808d013a) (w 0x288c09b882f0fb2 0x20ac07d84a10ee6 0xc6412587b700de 0xac24181a7106e))) (q (q (w 0x211c63b8be6813b 0x246420286f11986 0x288c04e8941146a 0x69c41b8483026e) (w 0x1bc41587b70632 0xa2c58c882c813b 0x182c349884704ca 0x20fa072c02b0632)) (q (w 0x57e4fa81598c2a 0x824298839708a9 0xdac0ba87530946 0x95c1a58615032e) (w 0x1fa101c84101a2 0x1bd44e184350ad2 0xfe203fc6f3130a 0x18941e985ab0542)))) (q (q (q (w 0x1cc03f8839107e 0x9dc13d82eb0ea6 0x20b4597832f162a 0x211c0af82650406) (w 0x12843b987b70496 0x266432280d109be 0x261437a89c30de2 0x1adc07288410de6)) (q (w 0x3ec05485010df6 0x20dc24183190056 0x27441a8a23034e 0x20d4305806f1056) (w 0x124420406f813a 0x12fc23988230a62 0x20fc0ba845d0156 0x270c06884df0c2a))) (q (q (w 0xac05485010dea 0x69c41b84830632 0x1bc1f3860b108e 0x27441a83191446) (w 0x6ba024c26901f6 0xae4122406f82fa 0x340838bb10286 0x1fe068802b0092)) (q (w 0x5d4129856300c9 0x11dc3ed853100e2 0x442032c17b020a 0xeb41b183e5046e) (w 0x2104159827b0e16 0x1f404084010d26 0x270c59782f900ca 0x1bc437a86b71332))))) (q (q (q (q (w 0x288c20785010df6 0x20dc3ec84830bb6 0x1dcc012882b0bd2 0xc64015806f0942) (w 0x1d4c03f8a4f034e 0x3440c0882d02fe 0x2412015c0fb0092 0x10145f889a1095a)) (q (w 0x29dc169811280cb 0x1be143828118a6 0x5d2038c79311a5 0x27e443c407f8c2e) (w 0x1cec02540818c82 0x177c41d409d8d6e 0x103402140a98422 0xf2c4708483072e))) (q (q (w 0xec5bb8531098e 0x236442b88b911ba 0x1a1403a808711d2 0x146c2ef85d90bc6) (w 0x2a4404883b0a3a 0xee0ea81d3039e 0x17644538ce311d1 0xec464883b0bca)) (q (w 0x248c09b894e8077 0x20432088488087 0x1d7c53184fe8103 0x231402188628153) (w 0xde01b830c8087 0x21cc42486cf10f1 0x3963cc886d10e2 0x105c4fa84f30fcd)))) (q (q (q (w 0x20ac1d788468287 0x57e3db8837106a 0x6be00581930211 0x21320e7c03b0729) (w 0xec31641d38076 0x80e01d854a83ab 0x6210dc03b153d 0xec00a40198076)) (q (w 0x8be01d8b02802b 0x12aa11bc03b09b9 0xec58642458076 0x9b601d842084a7) (w 0x2e42140c03b1271 0xec4fb42878076 0x5ce01d81728543 0xc12159c03b0c4d))) (q (q (w 0xec63d42cb8076 0xbfe01d8c0885e7 0x44a182c03b0b1d 0xec09c41138076) (w 0x50601d81408273 0x1ba001c03b0005 0x6043d0403b8076 0x1d445a80f5134e)) (q (w 0xf3401288530bbe 0x108c1e588370bca 0x1d410888b501d2 0x20dc46689950bbe) (w 0x177c03d83cc80df 0xa2c41b8b710bca 0x1a1c41b40e9932a 0x134c0cb87a08633)))))))) (q (q (q (q (q (q (q (w 0x22d40f18137134e 0x1f0c07a807505c2 0xc6442985df119a 0x1be074806f106e) (w 0x3a6343803d1095 0x3d61b8836f0245 0x2232091c07510fd 0x1b4c48941e3810e)) (q (w 0x84444e80f50dce 0x3a4448836f06da 0x3d62ef81230bbe 0x1b443868a2703c5) (w 0x24535840507fa 0x22441b9836f06da 0x21ec108889d01d2 0x176444c85df0bca))) (q (q (w 0x177c03a80f51106 0x199402540e9905e 0x3d600481408097 0x5ba091c4730891) (w 0x304a09ac08d026a 0x1a12076c0e901da 0x9b4535407f80fe 0xeb40288c2e8283)) (q (w 0x45c51a80b90052 0x10340488cad0f3a 0x24940b7402981d2 0x1aac5aa81b880a3) (w 0x286c12740b980fa 0x5b20dcc31309ae 0x27943ba41e39436 0x1bec35b888706c6)))) (q (q (q (w 0x295466142e19986 0x8444824319898e 0xc9e1088c70863b 0xcce5148ba503f5) (w 0x210219ec5df1081 0x1e445643518106 0x23e203cc5e5008e 0x177c03c4353975a)) (q (w 0x131c4b68b1480f3 0x1e603c884086ab 0x210403c868710b9 0x6ec24d847c80f3) (w 0x172a07fc8ad01fe 0x2414342885d089a 0x1e1c43988410422 0x1f341a881950336))) (q (q (w 0x3fa1acc33d00f2 0x3b207fc33d1152 0xc721b2c16d026a 0xd643e687a9145a) (w 0xcf404388f900f2 0x210218ec351117e 0xc7437589330586 0xd443e687a9117e)) (q (w 0x3fc03c83590f0e 0x3fe074863c80f3 0x2622161c0e90d7d 0x3a4362431d81d2) (w 0xd66074867886a3 0x18d21b5c0e90c61 0x3a4162436d81d2 0x136074804c858b))))) (q (q (q (q (w 0x2bf21b7c0e91659 0x3a45ad437181d2 0xc56074831486e7 0x15d2097c0e9025d) (w 0x3a4013437b81d2 0xdf607483a8804f 0x10221bfc0e9091d 0x3a4017438981d2)) (q (w 0x28607480a0805f 0x6ba074c16b0231 0xfcc0f741198026 0x7be2c684f0835f) (w 0x20ac4238ae30ea5 0xe46420883f105a 0x1e5442386cf106d 0x1d21c9c83f1056))) (q (q (w 0xb0c38343959446 0xe6e2ef88468587 0xcce29e803b0665 0x25021d4c5d91135) (w 0x2b7a1d8c4c712e2 0xe3408183d90942 0xafc1d981108207 0x1bc41b083631746)) (q (w 0x259430f42bf8d5a 0x1a4c1178a76871b 0xa5e14b8368876f 0x28435481bf0681) (w 0x3bc26384c506fa 0xf1c33f831c837f 0x266420083ff073e 0x9c40df84ff0de2)))) (q (q (q (w 0x3bc086836306be 0x24cc09a894102e2 0x320c24584870d6e 0xdec52440ef881a) (w 0x6fe13b82710a76 0x16542c98235057d 0x1435681bf06c2 0x1c140b7839f1232)) (q (w 0xd6426384b30cfe 0x2eb406484ff063a 0x1bec393840107fe 0x122c24380ef0dae) (w 0xdec2c94005881a 0x32636b87271756 0xbdc08689230681 0x1adc499836106c6))) (q (q (w 0x19ac0b640c98192 0x3fc29d81310b2a 0x3240de81c101da 0x19fc3548705073e) (w 0x1314017837d06b2 0x122c24384c70992 0x14047808d081a 0x13fc4bd84308193)) (q (w 0x374062866e81db 0x159c263838c818b 0x90c5e48405108e 0x2dc2dd820503ee) (w 0x21044278a7718a6 0x100c17d840081bb 0x21ac09b884881df 0x5be1b68c66821b)))))) (q (q (q (q (q (w 0x4d44a08923011e 0x11a41418062837b 0x12844d54063870a 0x7061d081ce837f) (w 0x8d623f82b90901 0x984131820505e5 0x110c0a384be84c3 0x98e6118380828f)) (q (w 0x12da141c26b0d85 0x1b444cf85a30a7e 0x299a15ccbab0796 0x1d8c3d382f509a2) (w 0x23e4206819d0326 0xc1c12d8c5311fe 0x2b41c181b10942 0x61c3e5883f0bbe))) (q (q (w 0xd5c01989dc830f 0x20c41f400b8016 0x3c420683ae8067 0x3c01e87cb11f2) (w 0x1a14108885b11fe 0x20fc01988bd0bbe 0x8a212dc1870f0a 0xcc12d8381064e)) (q (w 0x61e0c38785107e 0x177c01e868510b5 0x1a1c41f4229907e 0x22c0c5876285e7) (w 0x11ec0bb8b5685ef 0x266417b8403072e 0xc9c57a84ff0de2 0x1f2c179885b008e)))) (q (q (q (w 0x8a447c840d030e 0xe0441f85df015a 0xcc1c188bd04b6 0x314c1698a768067) (w 0x87610e8380830f 0x2332114c32b06c1 0x249c45a42f38066 0x20fc2c4884085ef)) (q (w 0x11f218ec82b0f2a 0xc9e015883f012e 0x31241978c691329 0x32441a0c993108a) (w 0xda618882690422 0xdb6429846510b5 0x3621b4c369188d 0xf2c3a98c4b084a))) (q (q (w 0x31240d8803105d2 0x4dc04382111326 0xda413483111922 0x2045574031988e) (w 0xeb4088436981d2 0xcac19489c31876 0x26a435d867100a2 0x1da44a0827b0822)) (q (w 0x44640181370a32 0x1652018c0311925 0x1c215fc40d057e 0x2654038cae10422) (w 0x2e8a195cc91026e 0x1b4c3788bab0756 0x10e42d186e712f2 0xc5407f802f0dbe))))) (q (q (q (q (w 0xa9440084c3011a 0x3e407b88fd0796 0x200c422832b010e 0x2654206894511ce) (w 0xd4207bcc91026e 0x12242fb8aaf08d6 0x246426184c50bea 0x4dc4918ae11466)) (q (w 0x292c05e80a2862b 0x267c37885a31746 0xb1a051c66d1232 0x1d4448983290da6) (w 0xd441cb80bb016a 0x122423f8ac5037a 0x17c42f685f5091a 0xc5407585d90906))) (q (q (w 0x103415284c50986 0x25e404b8480816b 0x2e8c0a886f1072e 0xa9426280a3016a) (w 0x3ac043883f0796 0x176441c87d9062a 0x2514648840d01ee 0x9a46238995128e)) (q (w 0x1ce43d640978062 0x1ab40cf819903ea 0x67c3c540a39232 0x211408880a3008a) (w 0x84455188468147 0x28c2ec82e90f2a 0x6c46238c910796 0x148c0188097010e)))) (q (q (q (w 0x13fa018c99304d2 0xafa04bc407099e 0x28e35682290e36 0x292c1a884850711) (w 0x6140b640b5812e 0x3de07c8170817b 0xc407cc26900e9 0x446264839c8063)) (q (w 0x4dc09788b70c71 0x54617e835e825f 0x1cdc41f41bd8ace 0x246c4b741f5906a) (w 0xc601888f48453 0x1bc425c8cd51985 0x131c3368919133e 0xccc4e58c52854b))) (q (q (w 0x28a4543857b045e 0x28da15fc1f1021e 0xb1e46a876b1936 0xafc5d2802b03f5) (w 0x177c2ee80df0c12 0x61a15fc0310a7a 0xa5c2bd8113045e 0x61e0f8810f150e)) (q (w 0x45423e80eb02bd 0x61c20282b30926 0x5ac2ef85dd01be 0xafc01881f10c12) (w 0x8bc07181ce830f 0xc5c17f42bf83e2 0x15fc1f681ff17a6 0x2b5c15f869318ee))))))) (q (q (q (q (q (q (w 0x7fe0188b6d0a7a 0x28a4629803b1395 0x14f42be8085092e 0x2140ff81c6810b) (w 0x216018818702ea 0x28a414b828d00d1 0x15f424980e283ff 0x7c429e81ff0566)) (q (w 0x20424f801681c7 0x38c0e341ff938a 0xc40c38175010a 0xe0fb8002810b) (w 0x2942071c15d0c6d 0x44c1848bef02f2 0xc0d484a101c6 0x14f40b5810f15d2))) (q (q (w 0x38e0188211010e 0x26644b480770151 0xd8c35686b51232 0x314c175807b04ca) (w 0x1dc0bc857c80ef 0x1014108853d14ee 0x1de018808501c6 0x1d54428833910b5)) (q (w 0x1a4c35b82651632 0xb1c28081cf0df6 0x162c03b848314be 0x8440718405174a) (w 0x21404381f102d6 0xf449540778062 0x5a408f8051191a 0xb4428f83f703fe)))) (q (q (q (w 0xb3c300821105d6 0x44c241838102ba 0xa5c0018265051a 0x14f40b5810f1452) (w 0x1dc0188085010e 0x84405881d680a3 0x214043807700a2 0x17240e740518062)) (q (w 0x1bd44e182f880ef 0x1c6a042c4ff0bbe 0x2c617c875305ea 0x2c2071c44d07e1) (w 0x177406f80310bbe 0x1d4c32f89a88163 0x7f41cb85df02bb 0x2c42ff85c906ce))) (q (q (w 0x2c601880510a82 0x2c40bcc5df0055 0x221463580268163 0x233c19786ba804f) (w 0x214c17b875f11aa 0x20d41d8882a830f 0x61c2ef88470946 0x2c602885410162)) (q (w 0xd340c3c5df17cd 0x177c32f41a980a2 0x10dc15480c4838f 0x2841b583650ea2) (w 0x324262802f06a2 0x121c046808f01da 0x2002002c48b000a 0x18240f640a18296))))) (q (q (q (q (w 0x1314369837f0756 0x248c57086710986 0x1f6c10f825c818b 0x5bc23f80b30a5a) (w 0x23404780c501d6 0xad413f80a100fa 0x143b981bf0206 0x148c2f485df0fb2)) (q (w 0x20e2002c54508d2 0x182419340c98bbe 0x177c37880eb12f2 0x32400285011466) (w 0x160e681c7041e 0x5bc23e80b30579 0x28ca059c46901d6 0x23404780b3018a))) (q (q (w 0x17a405b810b0142 0x1f6441a85ff08d2 0xa14067408d8bbe 0x32404681cb03ce) (w 0xcf400281cd038e 0x14401880b10352 0x20d4033882a800b 0x9ac30480910bbe)) (q (w 0xcf41a680050702 0xd9c0bc80510352 0x19e13b8362800b 0x1bc423e897915a9) (w 0x37c27f80eb0056 0x11b426383af0bbe 0xbb4097408d826e 0xe6c046820e8143)))) (q (q (q (w 0x141a68187039a 0x179406f400580a2 0xb7c3718a3a811b 0x6144a0892307f6) (w 0x193409b840d120a 0x19a058cbe705f6 0x4cc119406785de 0xdbc1b587070386)) (q (w 0x3da059c1310582 0x21c1b640c5811e 0x4d403380c50166 0x24cc4bc89c3130a) (w 0x1bc437a86f30d6e 0x20ac26384ff0df6 0x21543ee886310ba 0x131c16d40678a46))) (q (q (w 0x4dc4238841065e 0xd5416f83ae8167 0x10c56683fc8193 0x120c369808702aa) (w 0x4dc4918a330ce2 0xe5c15c40438192 0x128423e847f085e 0x21c07888ff0f1a)) (q (w 0x3240b5804301d6 0x19c05980c91166 0x10e10880b10bd2 0x19e27f8963013d) (w 0x30a4047802d0e3d 0xdfc09783ab076a 0x2c544dd82ed05ba 0xdc41a8402d865e)))))) (q (q (q (q (q (w 0x24644e180c51852 0x140401686ad0d66 0x2c5406280a0805b 0xb437d86b71266) (w 0x19c26784cd017a 0x15a43f1827704e2 0xc42f48087117a 0xcbc45f88b70fd2)) (q (w 0x962016c46910a2 0x16ec1058093176a 0x9940a889610fd6 0x1d7416f82e50376) (w 0x11f423f87e30702 0x15a419d8ae315be 0x21c0b288bd0942 0x20d4018802d01d6))) (q (q (w 0x2dfc428832f117e 0x8440588043118a 0xb60188051000a 0xbdc46a80c1106d) (w 0x8440168853116a 0x24cc0354005800a 0xb637889990df6 0x21c021c0051445)) (q (w 0x25e4241809c80a3 0x131c51d83870dd6 0x4dc0568b810796 0x10c11c8211061a) (w 0x2dc4002803100a2 0xabc23e4005800a 0x10e34983b7045e 0x1c9a028c60b0009)))) (q (q (q (w 0x25342ca88eb004e 0x11f2013c09104d6 0x100424186d70cea 0x89a033c40d022e) (w 0x18540ba406b872e 0x2f242c08b30811f 0x314c01d80b70606 0x24e29e802b0486)) (q (w 0x16ec04ec1bd1791 0x29dc01d832f05d6 0x27e015884718a6 0x5d467e40a18bbe) (w 0xc430580a10c2a 0x128408440a1839a 0x4400d899106f2 0x1405083948037))) (q (q (w 0x9ec17a80a28143 0xecc2668006815b 0xa443385711486 0x9c1358471005a) (w 0x1e19784690122 0x11f41eb81910211 0x9e11b81cf0876 0x261458a8ac30c41)) (q (w 0x10d4393871d0d6e 0x15a419781fb0a72 0x20fc1c98027071e 0x23c56b845d0c2a) (w 0x2b43a980070702 0xac423884117ce 0x142f4882b0fb2 0x6c29180510142))))) (q (q (q (q (w 0xd9c2ef816b0062 0x12003c005072a 0xa6003802780ea 0x14604c819b049d) (w 0x325c54b81a30ed1 0x17646498c470796 0x9a404383110362 0x31340d184a2811f)) (q (w 0x20fc3ca8211108e 0x21c047883505d2 0xe2047c0f904d2 0xe655484cb0b56) (w 0x740e980a702b9 0xe5c01c88470346 0x69c23e847f085e 0x4843ca88351062))) (q (q (w 0x26641585dd01be 0x574214839703f9 0x740e980a714d6 0x261425388470346) (w 0x93c336897f133e 0x37c10c809901d6 0x20d441587950bba 0x177c09081a71062)) (q (w 0x6ec0844099811e 0x15e2050c47f08f6 0x1d2c3ae876306ba 0x14da056c4011352) (w 0x28423d817706ae 0x21c27b80ad072e 0x29ac202816b0422 0x68c0d0819b01d2)))) (q (q (q (w 0x19c436984990012 0x2642f280df00a2 0x19b44cf8a7d011e 0x21c02882110336) (w 0x2cd442040518132 0x82c10b807d0946 0x4ec19b84cb189a 0x7941c08211108e)) (q (w 0x20ac174883f0f2a 0x21c02888350cbe 0x1d4028c5230132 0x562056c5df0133) (w 0x29ac20288010aa6 0x78c31186210982 0x49401a83370b56 0x1002058c1210f2a))) (q (q (w 0x130408a8397014e 0x3ac311847d08fe 0xd419b80b10b56 0x177406f860b108e) (w 0x19b433889850da6 0x4943a984a31512 0x69c41587950346 0x14404c80ad0242)) (q (w 0x27145704035811e 0x64c050405181d2 0x2a43698455072e 0x5ac0b8802d0ce2) (w 0x33241d7875c811f 0x38c028808f0112 0x23e037816b0a82 0x2714028879b05f5))))))))) (q (q (q (q (q (q (q (q (w 0x1bc12d808f032e 0x24d407140518016 0x15042c580a90066 0x23cc1f4408f82d6) (w 0x65c0b589c5002e 0x1b4c3788377011e 0x2fa404886711232 0xf401a80510702)) (q (w 0xcd40974017810e 0xddc18f86570546 0x6b417181df03b6 0x19c43f2897f0da6) (w 0x2fa404882150cda 0x330c17d4051807a 0x1bc41bb808f8a02 0x5c433889190da6))) (q (q (w 0x93c0cb875c8133 0x23c03240a19246 0x246437885011746 0x1bc04c80890142) (w 0x148c17980510702 0x120c043803d006a 0x3bc1ad4017802e 0x276c34886430daa)) (q (w 0x2502028c16b0122 0x1e3403e8137054a 0x14b4183826102ca 0x1bc0e285ff0c06) (w 0x11fc1cb80510702 0xbcc075829908fa 0x2b744bd8ba280a3 0x1e343c38137098e)))) (q (q (q (w 0x120c25081650efe 0x3c417382f300a2 0xd401e8017010e 0x2c9c42e40178422) (w 0x2adc147807b0c9a 0x1e5a028c2990a4e 0x14424188a3032e 0x131c09e875505e6)) (q (w 0x214c108886310a2 0x1d52032c087006a 0x1dd419c84a100a2 0x19404380f105e6) (w 0x214c4288863098e 0x23400b8211006a 0x26542068070802f 0x2a5c0ce876880a3))) (q (q (w 0x3c447e878b0796 0x324c64b8051010e 0xd418885d9188e 0x120c0014017802e) (w 0x57c661840517ce 0x84441a8837108e 0x248c48c86f102d6 0x3122028c82b106a)) (q (w 0x1963cd84c70422 0x14403280870065 0xce4158835106e 0xd943a9819d0ee5) (w 0x20fc42382a50672 0x11a404385e70422 0x1f6432f88350a46 0x11b418040518bd2))))) (q (q (q (q (w 0x20d441b805101be 0x5c01980eb1056 0x2ec18f4051806a 0x97c05a820b01fe) (w 0x8c14486450de2 0x1d4c375897900fa 0xce451d8ca3026a 0x84442384c7054a)) (q (w 0x20fc0f283cb0702 0x1444228947010e 0x20dc291803301d6 0x20e432f8835006a) (w 0x5e00b87d91056 0x336c42040238bbe 0xac4238115098e 0x1c640f64033885e))) (q (q (w 0x74304883503ea 0x11fc21783970066 0xce015883508fa 0x103c29e856d0ea5) (w 0x472028c40517ce 0x13243ca8609032e 0x1b4c028815f15c2 0xcc07589230ce2)) (q (w 0x20ac13485dd01be 0x8c41b88350cbe 0x5e01a816b002e 0x11f423f843b0381) (w 0xce04180168047 0x1c6c14482f50ea5 0x213c296843500b6 0x20fc41388470a72)))) (q (q (q (w 0x16e29186150c16 0x209c41f8095108d 0x266438d86150c16 0x1f6c02d8381015e) (w 0x11f41c783970886 0x148c56f802308fe 0xd9c02dc0511062 0x9a4015801701d6)) (q (w 0x1960198035106e 0x1c609284d115c1 0x51c1eb83eb02d1 0x8dc08c87db018e) (w 0x1c43ca80ab0696 0x5d4005884715ae 0x20c40b586150c16 0xac29380511056))) (q (q (w 0xe7c00f81088017 0xdfc22186c90216 0xeac1ee847b06b2 0x114405783ff072e) (w 0x19c427f85010da6 0xe044958be9005a 0x5ac234805b0016 0xac41c80170a46)) (q (w 0x20dc13480510bd2 0xd9c0328033006a 0x288c005c01700ea 0x7e0058394802f) (w 0x27ac23081970ea5 0xbcc42384c70ad2 0x197c41a88370702 0x5c1088841003e)))))) (q (q (q (q (q (w 0x128a019c00b006e 0x250419b8795032e 0x197c0058b79054a 0x20d4019806f108e) (w 0x1bc2638c11003e 0x211c00f88350066 0x330a01ac84105e6 0x104c4c286f1058a)) (q (w 0x57c3368919082a 0x15a401a80eb02da 0xbcc0b58847098e 0x210441c803300de) (w 0x176c00f865f106a 0x8440058949107a 0xdc005883d0bb6 0x5c04340338016))) (q (q (w 0xda019c033006b 0x1d432f40518016 0xf2c03a823880b7 0x1d4c02d840f1526) (w 0xbcc005801700a2 0x8ac14982ca80b7 0x23d45bc801d00da 0x5c02888310516)) (q (w 0x5e019800b00b6 0x14400583950cbd 0x30c1e7837280b7 0x1a3c18f8a3b13b6) (w 0x8c4198897f133e 0x384509866d0ce2 0x131c49589410bf6 0xe5400e8835108e)))) (q (q (q (w 0x20f441c805b11ea 0x5c1c0821500a2 0xcc005816b05e6 0x5e0058b71006a) (w 0x5e00b800b0619 0x2c00b803705d1 0x128c18782488067 0x68c028883f106a)) (q (w 0x2c00f803301d2 0x1f4a005c035002e 0x1f043a687cd0fce 0x7e33f8ac8802f) (w 0xaaa019c00b0555 0x32cc3674035803a 0x281400b40518f9a 0x1f4c3e680750aae))) (q (q (w 0xcc425a4017925e 0x1f042ab831913e6 0x270c4c28abd00ea 0x1bd4379827904e6) (w 0x5c24185010e7e 0x1e3c0cb874d125e 0x1f343e9824700a2 0x2c3e287b10f72)) (q (w 0xe0200bc5230bd2 0x1ebc3a5800f126a 0xcfc25a40518f2e 0x27b44f9827904e6) (w 0x270c4c28abd13ea 0x105c27f86f50de6 0x218c3aa856909a2 0x231202dc8550fba))))) (q (q (q (q (w 0x150436783c300ea 0x148c2f4805100b6 0xdc00b818b0302 0x3f4179803304ea) (w 0x1d445f405b8bbe 0xe0410a80658276 0x21743d48905001e 0xdc00b818100b6)) (q (w 0x3f417985df04ea 0x322c46a40178066 0x62c1c08cc504ea 0x1f0c42988cf00de) (w 0x2c07e82f3002e 0xd60058035002f 0xac403d82910225 0x14f42f285df01be))) (q (q (w 0xd414a800b0556 0x5e07e8037002e 0xe0201ac24b03d5 0x7a41c0405b844a) (w 0x1be111838080db 0xa72038c2550701 0x92c58940838496 0x2361258b568113)) (q (w 0x1a202cc0590701 0x92c67e40698496 0x2461438380811f 0xe0204acbdf0701) (w 0x92c0d7409988ba 0x2a610383808143 0xe02055c24b0d95 0x92c0ad400f801e)))) (q (q (q (w 0x2be0db8380815b 0xe0201dc03b0701 0x941c0405d80ba 0x2c61998380804b) (w 0xe02049c0930701 0x1dc301409f813e 0x5c0ac40778a86 0x261425380868167)) (q (w 0x1bc4379864512f2 0x211c20784ff0df6 0x2cc41a84c90c12 0x1e5441b882b107e) (w 0x1edc0c587530302 0x2c2059c0170016 0x5d4068826900d2 0xc741ca8075052a))) (q (q (w 0x15440c0860b108e 0x2c3db818b0166 0x2b72058c017106e 0x4b426480b594da) (w 0x2cc20780b1106a 0x6040c587950ea6 0x5c41587b7106e 0x179443e40178016)) (q (w 0x1f0424a89a68163 0x66c3c785df00ea 0x2c3dc87d3048e 0x63c00b827501fa) (w 0xac408940b3802e 0xa542ef853d056e 0x3f40598037003a 0xf7a00ec033002e))))))) (q (q (q (q (q (q (w 0x247c01c4033825a 0x182441a88470073 0x740c787b68167 0x12a005c00b002e) (w 0x1a7c4b486ad0e76 0x5fc3ab40178d4a 0x91403b8604803b 0x40408a847c8097)) (q (w 0xa442940778942 0xd4a05dc00b1092 0x1d442840bd8b06 0xd8a061c1e10183) (w 0x1c2c17887270d6e 0x5f43aa877504f6 0x1ee4061808102fe 0x21242ef88530176))) (q (q (w 0x9d443185690016 0xc3407e885b10ba 0x3a461a82168177 0x216c005820d0102) (w 0x30e428886301fa 0x1d540288c3507a9 0x30c3dc818d0306 0x9d443180bb00ea)) (q (w 0x212407e885b0bbe 0xffa028c85d0016 0x1c2c04584110aa6 0xc415540bb8ef6) (w 0x2c01440c38016 0x32614188d4818b 0x21ac08684c70169 0x3c3dd8a3100ea)))) (q (q (q (w 0x3f443880510bbe 0x2c436827510f2 0x1d41d8886a816b 0x2d40b58a31170a) (w 0x14413a887910da 0x392067c00b0bbe 0x1eec5188935003a 0x21c44398051019e)) (q (w 0x21b413a887901fa 0x1f4a00ec0b50016 0x7205ac00b0052 0x1d429f40cf818a) (w 0xcbc0678c1b1822 0x7413a85df016a 0x1f3205ac051001e 0x2c00780b50052))) (q (q (w 0x1f0a05ac01d00a2 0x2c05a800f004e 0x2d600e80510bbe 0x114412682c30d41) (w 0x290c2b589290766 0x24f437b80a31746 0x32bc1cc86fb0e4e 0x14447f880711d6)) (q (w 0x3f406185e904ea 0x7413580370a46 0x1ac02640cf816a 0x2ac41d984cd18e2) (w 0x2e8c5218097008e 0x31449e8c1b081a 0x236c4cc89c312d2 0x1b0c35686b30d6a))))) (q (q (q (q (w 0x17941e680cf1632 0x9d402885df04d6 0x13607e80b5003a 0x1f340bf80650f51) (w 0x321c36189f1018a 0x177c026890511f2 0x2d400e827500a2 0x324466404d81fa)) (q (w 0x3f405a804d119e 0x7600e827500a2 0x6641e58a970ead 0x1d4435810d0536) (w 0x21c413a800f0f76 0x177c07e800b10e6 0x2a4a026c01d00a2 0x1963e9876b02aa))) (q (q (w 0xb7c18d895f00a9 0x2b8c3e6406b85ca 0x5b404bc7cb0e9a 0x135c032818500d6) (w 0x2c0cf81950102 0x3c07e8275009a 0x2424c8509080a 0x17941e6805100ea)) (q (w 0x1ae06185df003a 0x1963e98c9b00c9 0x15c02285070eb9 0xbc402a86ad1232) (w 0xf3403a806b0002 0x9d42ef801d0bca 0x19404b804d00a2 0x3c13a804d01fa)))) (q (q (q (w 0x2424c8509080a 0x17941e6805100ea 0x11606185df003a 0x119c50e80c714b5) (w 0x11413681d90366 0x1264004850900d6 0x17941e6806300ea 0x177c06185e9001e)) (q (w 0x772007c01d00a2 0x111c14d84d7030a 0x67c0ca80db00ca 0x84407e800f0016) (w 0x1d40048a6b080a 0x7406185df00a2 0x922022c5e5079a 0x1eec435810d170a))) (q (q (w 0x152026c00b10e2 0xda448c81990d5a 0x844005805717d2 0x1d424c804d05e2) (w 0x3c06185df00a2 0x74022800101fa 0x1f4a022c5e5079a 0x1143e687cb0506)) (q (w 0x1d424c8211009a 0x177c06185e5079a 0x3f4007801d00a2 0x23fc05d876a808b) (w 0x273420c88bc809b 0x17fc2dd804d0d86 0x266449481ef0a72 0xd8435989c30d5a)))))) (q (q (q (q (q (w 0x13405e88be809b 0xd8417886ad1332 0x60c5c380810536 0x6242028001031a) (w 0x84403a800914d6 0x17941558047079a 0x2c007804502d6 0x7402885df01fa)) (q (w 0x12c117845e8003 0x2b42bf82430402 0x14f429980ab00d2 0x2c01e8848801f) (w 0xb84060401d8002 0xec022c4830942 0x218c429807b04ca 0x9d42f2803d079a))) (q (q (w 0x7400080c3006e 0x2b2c18540478bbe 0x29dc02f82050356 0x1ee4022807b18a6) (w 0x214c03d802904ca 0x179401e83cd10c6 0x23c0ba801d0016 0xdc13a8001008e)) (q (w 0x34a00ec0fd0186 0x84c0ea821b14d6 0x139c07e82750bbe 0x401b80c30b1a) (w 0x82c05f4001803a 0x1d4c20b8390803b 0xa600088410016 0x20b43db8007106d)))) (q (q (q (w 0x1eda01bc0010016 0x4005882d004e 0x2c4164027806e 0x5fc3ca40378002) (w 0x2ac413d80390ea6 0x182430a8847106a 0x7a01ec0011056 0x214051802f1332)) (q (w 0x1dcc05b827b0916 0x1e540bf817d0ea6 0x17a400583c30796 0x11a441c87d91056) (w 0xc7200fc0010056 0x4423802902fe 0x9ec6274029804e 0x5fc0be8753016e))) (q (q (w 0x46c1e1801f0f2a 0x288c2ed80950052 0xac41582690016 0x2f9c01e883f02ea) (w 0x401380371082 0x441b401f86ce 0xaea00fc01f005f 0x20ac30488471562)) (q (w 0x20b44208be704d6 0xf6000801f0016 0x1d4c0bf82d50f29 0x13bc41f80290ef6) (w 0x176c0518929007a 0x9ac01387d91056 0x20b400f8be70746 0xbc00088410016))))) (q (q (q (q (w 0x2c1088340803f 0x9e03a88351056 0x7c04382110051 0x50200fc001106e) (w 0x182014c2670012 0x29c1c8402f99d2 0x2de400482110052 0x40058831010e)) (q (w 0x23d41ca8a23003e 0xc400087b68013 0xcc42340298016 0x844196883f106a) (w 0x9a43ca808700ea 0x2c416882b05d2 0x4420801f0002 0xce30a80b28063))) (q (q (w 0x8c150841b14d5 0xcc415402395f6 0xf600082e90f2a 0x424535841b07ad) (w 0x8e0cf80230542 0x9b427a85c902c1 0x211c0cf81d314d6 0x2b5c01188350072)) (q (w 0xf40ba80950132 0x2c01585dd01be 0x1e5441580090062 0x8e000801f05d2) (w 0x1a64423850d0251 0x148c234867b0422 0xe617487950bd2 0xe406f81630601)))) (q (q (q (w 0x21c41f8075106a 0x49435d87530046 0xba43db8795065a 0x4005882d1056) (w 0x8e004801f0062 0x1e54196822918f9 0x20ac17487b71256 0x8c000800b105a)) (q (w 0x44204023803e 0xbe405b40238046 0x1acc0ba89c3012a 0x1e5413d8a9d0066) (w 0x2c416882b0ea6 0x6340c481830002 0x37c24c80230012 0xce00f80310bba))) (q (q (w 0x26644e182f90041 0x2a7435686b31252 0x1d4c3ca84110116 0x4005882d1056) (w 0x8a010cb870306 0x8401cc01f031a 0xc4004800b0066 0x1d4004c023003e)) (q (w 0x9f401788468043 0x2c416882b05d2 0xe401082110002 0x4420801f0012) (w 0x1d2004c0011062 0x2c0028837000e 0x3d2002c0370002 0x20f42ed8b7900ea)))))))) (q (q (q (q (q (w 0x126400280090002 0x1edc25280050052 0x2c04940078002 0x20aa00fc0090002) (w 0xdc0048001013e 0x2464577401f803e 0xac1968c7d18a6 0x20ac174892b0f2a)) (q (w 0x24000800b105a 0xa40038005003e 0x24417481a48043 0x12a429e80010016) (w 0x2410981d50006 0xcbc0dc40238052 0x3cc03a84ef108e 0x2c416882b05d2))) (q (q (w 0x94c10880230002 0x75400184990952 0x14f400280210426 0x1edc00480070052) (w 0x7c51140038002 0x1dc1d3400584d2 0x43c29a8a190c12 0x224089803502ea)) (q (w 0x29dc169853d101e 0x24000802b18a6 0x81430a8be4800f 0x37405b88350486) (w 0x148c29e8c53000e 0x142c6800b1446 0x9a40018183106e 0x7e000802b0012)))) (q (q (q (w 0xac06f8af51445 0x7c00185dd0002 0x81404e8846803f 0x2bd400380b70486) (w 0xbac2dd85dd01be 0x1e541968c5314ee 0x2c416882b0056 0xc004853d0002)) (q (w 0x288c002801f04d2 0x9a003c075000b 0x21a00fc0050002 0x261461b4021800a) (w 0x1abc265813b12f2 0x8441af88470d5a 0x20d413e812d0256 0xba43ca832d000e))) (q (q (w 0x4005882d1056 0x7e00f80050006 0x7e4137801d09d5 0xd54558807d04ca) (w 0x5fc3a9840f007e 0x211c263832f002e 0x21c41f82110796 0x20b4002801f0006)) (q (w 0x20dc41c882b0016 0x5e0008007106a 0xc108817f166d 0x20ac005882d000a) (w 0x40038835106e 0x2943a94017802e 0x98c1b0816709fe 0x13bc35b86690de2))))) (q (q (q (q (w 0x44437589790416 0x8441f83cb15ba 0x1c41a84c9025a 0x20dc00b8795065a) (w 0x2c41680030012 0x2de200bc0011056 0x760ea82130272 0x20b410880d9108d)) (q (w 0x60c3ca882b0016 0x8441f83cb0006 0x740008007106a 0x24002801f002e) (w 0xc4c000c0011062 0x1630680008007 0x2003c2ad0001 0xd1c00040098686))) (q (q (w 0x5e30b80008017 0x200ec05b0001 0x524000401f82ae 0x8e19180008043) (w 0x2013c14f0001 0xc940004029828a 0xc630c8000805f 0x2019c6850001)) (q (w 0x87400040358642 0xe60378000806f 0x201ec3450001 0xd24000403f8442) (w 0xe001814c808b 0x2023c1530001 0x2e2c000404b9772 0x1462cb8000809b)))) (q (q (q (w 0x2020c0410001 0x940004055815e 0x603f8000804b 0x72202bca230065) (w 0x13202dc0210052 0x8f409f403d807a 0x116c101405f8476 0x126411d813f00be)) (q (w 0x9441de81fc80bf 0x17c1828a6b0716 0x9a4019405f8932 0x18e04c80fa80c3) (w 0x12042fc80cb05b1 0x14c407d800708fe 0x740ba80950502 0x15c0308035006e))) (q (w 0x157423980d680cb 0x14b4300860505ae 0x254140800700ca 0x15c030801d02ea) (w 0x65806e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,227),(1,86322065752154),(2,253),(3,12148170899),(4,12953559221),(5,12685058205),(7,76473745654668521614360623),(10,98967590600843),(11,235),(12,98967590600851),(13,136903627661470),(14,15771983918),(15,14698143899),(16,10537361547),(17,1400987),(18,14429708334),(19,10671579283),(20,10537361555),(21,14563565622),(22,13024374211761324417038),(23,103366039781530),(24,219),(25,114),(26,1548459),(27,11611234350),(28,11476754478),(29,9187564043225642967086),(30,7121253955503979184274),(31,11611234443),(32,136905372786857),(33,41875732783973081597015271591294189683),(34,12684992669),(35,87421577379894),(36,119307615756342),(37,846775697401921687),(38,846775697401921682),(39,66497856869814173953056908),(40,95117487751214),(41,75264192456582757595938967),(42,873792345753042990),(43,230),(44,7158129427602614665262),(45,873797844049551494),(46,623997044324487282064853655598),(47,623997044287575776219853676659),(48,248),(49,1040455767797162030),(50,455613622197714623994939727918),(51,64987510945757365056823310),(54,127004801294382),(56,97318256042030),(60,131956496031856),(65,8855234387083904811055),(70,1040455772025176111),(71,76171514199766513923932207),(74,1121523315976249390),(80,9298244509313879031855),(84,1040455770146414638),(88,14362894391),(92,7158048349614041513999),(106,116010557792371),(115,132503030833198),(125,1753203),(135,1121528813870252205),(137,9187564043223227007144),(145,8043757813818898055367),(148,37783101309056862373797917),(161,37783101309056312618123281),(185,1121498023584948377),(186,15705333875),(218,873790146729820294),(231,116561924391106),(249,37783212016547850265255962),(253,9298280537014675341427),(254,8043753311868605218931),(260,131957033476281),(278,1135044009322422387),(282,8043748798918967836787),(287,1121528813870096557),(288,9187519000082476769395),(296,9298280537015010918515),(299,9298280536463375671411),(308,2031731),(320,98967590625448),(339,80273610948723),(346,98967590600819),(372,15100780598),(423,4612194984016132972636),(468,16644595767),(482,37783101309053012338401309),(486,1753174),(496,1121502422705283248),(497,37783101309053562094215197),(532,131955691233424),(584,972895730300936330),(630,93469629595694),(726,4612194982366395719728),(809,72544182955744959366873119),(838,1585335795895246939),(853,711649014735487006),(892,1053922586415644778),(1026,333304857412976654),(1034,96768164479022),(1063,1121524407836917814),(1173,86865042857999),(1271,14564253847),(1291,127008761258150),(1297,1884275),(1320,9187564043226314358984),(1333,1121520017039089872),(1357,648596970684858415),(1460,127008760782983),(1462,1121528813870399654),(1475,1080969473349263407),(1481,9298244509318241452204),(1484,1040455773099180166),(1487,127008760971335),(1499,968383331963191431),(1510,10604142622),(1523,131947905556534),(1574,4612167953617376223246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x14c42fc81fd01f5 0x25414085cd0062 0xdc02b801d02ea 0x27bc302406980c2) (w 0x31c16c80690a5a 0xa0401a800700ca 0xdc02b8175012a 0x11fa032c01d00c2)) (q (w 0x7ea034c5310412 0x10fc034852d0246 0x1242034c24101ae 0x14a035c5310412) (w 0xf34034806b0a5a 0x1940b982d10bba 0xc400380050072 0x254140803507c2))) (q (q (w 0xdc02b801d02ea 0xd3c41b400780c2 0x177c420883f108e 0x664039804f0982) (w 0x5d404a8281000a 0xdc02b8061003a 0x20d46268794809f 0x177c5e6883f108e)) (q (w 0x1262ef804880a7 0x20da029c01d00a5 0x2f3421f884100ce 0x66402781cf0bbe) (w 0xe5c03e809b00a6 0x14dc40a8b990a72 0xd40038533142e 0x15400280390062)))) (q (q (q (w 0x1e02b801d02ea 0x211c41a85ad106d 0xd613285df1082 0xe60cc819b053d) (w 0x49c027c5a703e5 0x20d43ca81290996 0x2f34029c83f108e 0xd403c80390bbe)) (q (w 0x1c429985390062 0x25402a8005000e 0x15c030801d02ea 0x18c02b4007806e) (w 0x1e003801d02ea 0x7607d804908f9 0xad2003c023000d 0x72011c04d008a))) (q (q (w 0x114017804b01aa 0x5d405480230032 0x660038057002e 0x194c626807d00a1) (w 0x20fc42388350f2a 0x762ef8bcd056a 0x6400b81750152 0xc40038057000a)) (q (w 0xb2402486028033 0x184005802f059a 0x2102005c0070032 0x2c2ef8bcd00a6) (w 0x2e0028031002e 0x2e41e58b9f1009 0xc0da86ab0df2 0x47c02b80290042))))) (q (q (q (q (w 0x5c0ba80a9003a 0x2c0188057000a 0x13c0944003800e 0x211c41a87950996) (w 0x177c5e68841107e 0xc4001805b002e 0xe002800b023e 0x1b4276800116d1)) (q (w 0xcc02b80070006 0x12c06680588007 0x39c1168a510086 0x104089810f047e) (w 0x14019817500ba 0xea003c057002e 0x1c0e88b930092 0xc019853d002e))) (q (q (w 0xe02b8061000a 0xcc001802501f5 0x1e00483e08007 0x20dc5f3802d0d19) (w 0x31341e6879505d2 0x210401888350bba 0x5c41f88470056 0x2404782688013)) (q (w 0xc495801702ea 0x142ef87b71446 0x2e2ef80468013 0x8d200cc3a50469) (w 0x9c00583a5020e 0x13441f1401d803e 0x1e544238841107e 0x5c2ef8837105a)))) (q (q (q (w 0x14004800302fe 0x5ec08282a68043 0x8e00480031536 0x1d4c41f81431069) (w 0x177c41b88471082 0xc5c380050062 0x288a010c0170042 0x762ee83cd003a)) (q (w 0x3e001800f011d 0x8400b81751446 0x2edc11a402184d2 0x36018800d020e) (w 0x41c013801f0031 0x3e00782688033 0x95c04180070501 0x74401e401f807e))) (q (q (w 0x20c0038014804f 0x9a412b801f004e 0xc002818b0046 0x5d400780210012) (w 0x2a6a003ca23002e 0x4c082817b0316 0x840048003000e 0x34004400781f6)) (q (w 0x1e07d8007001b 0x288a005c0090016 0x2c00480070032 0x634004400781f6) (w 0x10a4535400b800e 0x3e24c825103f6 0x20fc42383c5109d 0x177c4168795106a)))))) (q (q (q (w 0xc402f8523001e 0x288a007c0070006 0x5d400780a116da 0x140058003002e) (w 0x177c174400384d2 0x3407d80070006 0x63c004400381f6 0x2400e8003000e)) (q (w 0x1600880038066 0xea2003c3750005 0xc2f2887d0036 0x20c2004c0031062) (w 0x14046400b8162 0x2a000c001000e 0x176c0194005804a 0x1400180011116))) (w 0x30012 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h39 h59 h80 h91 h95 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4012,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z998 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u39 Z304 39),Z4084,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1212,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨⟨Z545,Z4162,Z545,Z545⟩,Z1433,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3773⟩,⟨(R u80 Z806 80),(R u34 (R Z1729 u2 2) 34),Z2794,Z3933⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1057,Z2055,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z351 u103 103),Z4114,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1235,Z2259,Z3591⟩,⟨Z619,(R u125 Z1482 125),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨(R u80 Z822 80),Z1780,(R (R Z2910 u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4046 u91 91),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1114 82),Z2102,Z3335⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2329,Z3637⟩,⟨Z646,Z1525,Z2680,Z3877⟩,⟨(R u18 Z890 18),(R u98 Z1837 98),Z2989,Z3971⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3445⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,Z1355,Z2367,Z3726⟩,⟨Z677,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u125 Z2735 125),Z3912⟩,⟨Z935,(R u34 Z1917 34),(R u63 (R u59 Z3035 59) 63),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4016,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),(R u39 Z2016 39),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u39 Z309 39),Z4091,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1216,Z2240,Z3524⟩,⟨⟨(R Z559 u91 91),Z4166,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1440,(R (R Z2482 u111 111) u128 128),Z3800⟩,⟨(R u80 Z810 80),(R u98 Z1735 98),Z2802,Z3937⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1071,(R Z2060 u103 103),(R u125 Z3211 125)⟩,⟨⟨(R Z377 u16 16),Z4118,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1254,Z2268,Z3604⟩,⟨Z625,Z1501,Z2623,Z3847⟩,⟨(R u80 Z828 80),(R Z1795 u103 103),(R u59 Z2915 59),Z3957⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4050,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1126,Z2112,Z3343⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2333,Z3644⟩,⟨Z652,Z1534,Z2691,Z3895⟩,⟨(R u82 Z903 82),Z1860,Z3003,Z3975⟩⟩,⟨⟨⟨Z249,Z4068,Z249,Z249⟩,Z1190,Z2170,Z3458⟩,⟨⟨(R Z510 u66 66),Z4150,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1362 u31 31),Z2374,Z3739⟩,⟨Z722,(R u80 Z1649 80),Z2755,Z3916⟩,⟨Z962,(R u98 Z1936 98),Z3071,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u39 Z2021 39),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u39 Z320 39),Z4095,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1223,Z2250,Z3542⟩,⟨(R Z588 u16 16),(R Z1445 u91 91),Z2539,Z3808⟩,⟨(R u80 Z814 80),(R u98 Z1740 98),(R (R Z2881 u55 55) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4037 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1087 18),Z2070,Z3317⟩,⟨⟨(R u80 Z399 80),Z4122,(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1282 u91 91),Z2276,Z3616⟩,⟨Z631,Z1507,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R u125 Z2943 125),Z3961⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4055,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z3380⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1328 82),Z2345,Z3682⟩,⟨Z657,Z1541,Z2700,Z3900⟩,⟨(R u82 Z910 82),Z1877,Z3017,Z3979⟩⟩,⟨⟨⟨Z282,Z4074,Z282,Z282⟩,Z1197,(R u59 Z2186 59),Z3464⟩,⟨⟨Z518,Z4154,Z518,Z518⟩,Z1400,Z2378,Z3758⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2767,Z3922⟩,⟨Z970,(R u98 Z1944 98),(R u59 Z3079 59),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z2051,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z343,Z4099,Z343,Z343⟩,Z1228,Z2255,Z3568⟩,⟨(R u80 Z604 80),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u80 Z818 80),(R u39 Z1753 39),Z2898,Z3946⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4042 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),Z2088,Z3323⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨Z637,Z1513,Z2647,Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R Z2962 u123 123),Z3965⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3420⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,Z1337,Z2358,Z3697⟩,⟨Z667,Z1606,(R (R Z2724 u55 55) u61 61),Z3905⟩,⟨Z917,(R Z1904 u103 103),(R u63 (R u59 Z3025 59) 63),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4078,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1201,Z2211,Z3489⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,Z1411,(R (R Z2456 u47 47) u64 64),Z3763⟩,⟨(R u80 Z755 80),(R u98 (R u65 Z1694 65) 98),Z2781,Z3927⟩,⟨(R u18 Z981 18),Z1955,Z3111,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4013,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1000 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z305,Z4085,Z305,Z305⟩,Z1213,Z2223,Z3498⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,Z1436,Z2472,Z3793⟩,⟨(R u80 Z807 80),(R u98 Z1730 98),Z2795,Z3934⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,Z2056,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z353,Z4115,Z353,Z353⟩,Z1236,Z2261,Z3594⟩,⟨Z620,(R u125 Z1493 125),Z2594,Z3830⟩,⟨(R u80 Z823 80),Z1781,(R Z2911 u128 128),Z3954⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4047 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1115 82),Z2103,Z3337⟩,⟨⟨(R u1 Z426 1),Z4131,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1305 18),Z2330,Z3639⟩,⟨Z648,Z1527,Z2681,Z3878⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2992,Z3972⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3451⟩,⟨⟨(R Z484 u2 2),Z4147,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u59 Z1356 59),Z2368,Z3733⟩,⟨Z681,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u125 Z2743 125),Z3913⟩,⟨Z936,(R u34 Z1918 34),(R u63 (R u59 Z3036 59) 63),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4017 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u39 Z2018 39),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u39 Z310 39),Z4092,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1217,Z2241,Z3536⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,(R Z1441 u91 91),Z2488,Z3801⟩,⟨(R u80 Z811 80),(R u98 Z1736 98),Z2804,Z3938⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1074,(R Z2061 u103 103),Z3220⟩,⟨⟨(R Z378 u16 16),Z4119,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1259,Z2269,Z3613⟩,⟨Z626,Z1502,Z2624,Z3848⟩,⟨(R u80 Z829 80),(R u34 Z1801 34),(R u59 Z2916 59),Z3958⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4051,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,Z2115,Z3359⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),Z2339,Z3651⟩,⟨Z653,Z1538,Z2696,Z3896⟩,⟨(R u82 Z906 82),(R u39 Z1866 39),Z3004,Z3976⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,Z1191,(R u59 Z2173 59),Z3460⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,Z1394,Z2375,Z3741⟩,⟨Z724,(R (R Z1654 u95 95) u128 128),Z2756,Z3917⟩,⟨(R Z964 u91 91),(R u98 Z1938 98),(R u59 Z3073 59),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4021,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,Z2025,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z329,Z4096,Z329,Z329⟩,Z1224,Z2252,Z3543⟩,⟨(R Z590 u16 16),Z1447,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨(R u80 Z815 80),(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4039 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2076,Z3318⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,(R Z1285 u91 91),Z2285,Z3617⟩,⟨Z632,Z1508,(R (R Z2642 u119 119) u123 123),Z3857⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R u125 Z2944 125),Z3962⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4056,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z3395⟩,⟨⟨(R u65 Z449 65),Z4139,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),Z2354,Z3684⟩,⟨Z658,Z1546,Z2710,(R Z3901 u91 91)⟩,⟨(R u82 Z912 82),Z1886,(R u63 (R u59 Z3019 59) 63),Z3980⟩⟩,⟨⟨⟨Z288,Z4075,Z288,Z288⟩,Z1198,Z2198,Z3465⟩,⟨⟨Z519,Z4155,Z519,Z519⟩,Z1401,Z2379,Z3759⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2768,(R Z3923 u91 91)⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),(R u59 Z3080 59),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1046,Z2052,(R u125 Z3175 125)⟩,⟨⟨(R Z348 u103 103),Z4100,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1229,Z2256,Z3572⟩,⟨(R u80 Z610 80),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R u80 Z819 80),(R u39 Z1763 39),(R (R Z2906 u119 119) u128 128),Z3948⟩⟩,⟨⟨⟨Z146,(R Z4043 u91 91),Z146,Z146⟩,(R u82 Z1107 82),Z2091,Z3325⟩,⟨⟨(R u1 Z420 1),Z4127,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨Z638,Z1515,Z2671,Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z2965,Z3966⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3424⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,(R u59 Z1345 59),Z2359,Z3703⟩,⟨Z668,(R (R Z1627 u16 16) u31 31),(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨Z922,Z1905,(R u63 (R u59 Z3029 59) 63),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4081,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1202,(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,Z1412,(R (R Z2457 u16 16) u47 47),Z3764⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2782,Z3929⟩,⟨(R u18 Z983 18),(R u39 Z1962 39),Z3112,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4014,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1007 82),Z2011,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u39 Z307 39),Z4086,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1214,Z2235,Z3500⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,Z1438,(R u80 Z2474 80),Z3794⟩,⟨(R u80 Z808 80),(R u98 Z1731 98),Z2799,Z3935⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4031,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,Z2057,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z369,Z4116,Z369,Z369⟩,Z1247,Z2265,Z3595⟩,⟨Z621,(R Z1494 u95 95),(R u59 Z2602 59),Z3831⟩,⟨(R u80 Z824 80),Z1792,Z2912,Z3955⟩⟩,⟨⟨⟨Z194,(R Z4048 u91 91),Z194,Z194⟩,(R u82 Z1120 82),Z2106,Z3339⟩,⟨⟨Z429,Z4132,Z429,Z429⟩,(R u18 Z1306 18),Z2331,Z3641⟩,⟨Z650,Z1528,Z2682,Z3879⟩,⟨(R u82 Z901 82),Z1852,Z2994,Z3973⟩⟩,⟨⟨⟨Z244,Z4065,Z244,Z244⟩,Z1182,(R u98 Z2163 98),Z3452⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,(R u59 Z1357 59),Z2369,Z3735⟩,⟨(R Z694 u16 16),(R (R Z1632 u16 16) u64 64),(R u125 Z2744 125),Z3914⟩,⟨Z941,(R u34 Z1922 34),(R u63 (R u59 Z3037 59) 63),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u39 Z2019 39),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u39 Z315 39),Z4093,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1218,Z2242,Z3538⟩,⟨Z575,(R Z1443 u91 91),Z2512,Z3803⟩,⟨(R u80 Z812 80),(R u98 Z1737 98),Z2859,Z3939⟩⟩,⟨⟨⟨Z113,(R Z4035 u91 91),Z113,Z113⟩,(R u18 Z1077 18),(R Z2062 u103 103),Z3222⟩,⟨⟨(R u80 Z387 80),Z4120,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1267,Z2271,Z3614⟩,⟨Z628,Z1503,Z2630,Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),Z2922,Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4052,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3373⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),Z2341,Z3661⟩,⟨Z654,Z1539,Z2697,Z3897⟩,⟨(R u82 Z907 82),(R u39 Z1867 39),Z3007,Z3977⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4070,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1192,(R u59 Z2180 59),Z3462⟩,⟨⟨Z513,Z4152,Z513,Z513⟩,Z1395,Z2376,Z3745⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2761,Z3918⟩,⟨(R Z967 u91 91),(R u98 Z1942 98),(R u59 Z3074 59),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4023,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,Z2028,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,Z1226,Z2253,Z3553⟩,⟨(R u80 Z597 80),Z1453,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R u80 Z816 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2884 u55 55) u64 64),(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4040 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),Z2077,Z3319⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1287 u91 91),Z2294,Z3618⟩,⟨Z633,Z1509,(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1814 34),Z2946,Z3963⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,(R u34 Z2137 34),Z3399⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),Z2356,Z3686⟩,⟨Z659,Z1549,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨(R u82 Z914 82),(R Z1899 u103 103),(R u63 (R u59 Z3023 59) 63),Z3981⟩⟩,⟨⟨⟨Z289,Z4076,Z289,Z289⟩,Z1199,Z2200,Z3467⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,Z1404,Z2380,Z3761⟩,⟨(R u80 Z751 80),(R u98 (R u65 Z1689 65) 98),Z2778,Z3924⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),(R u59 Z3081 59),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4027,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1051,Z2053,Z3177⟩,⟨⟨(R Z349 u103 103),Z4101,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1231,Z2257,Z3582⟩,⟨Z615,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨(R u80 Z820 80),(R u39 Z1765 39),(R (R Z2907 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨Z158,(R Z4044 u91 91),Z158,Z158⟩,(R u82 Z1109 82),Z2093,Z3327⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1296 18),(R (R Z2302 u47 47) u61 61),Z3633⟩,⟨Z639,Z1516,Z2678,Z3874⟩,⟨(R u18 Z886 18),(R u98 Z1828 98),Z2966,Z3968⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),(R u98 Z2154 98),Z3434⟩,⟨⟨Z462,Z4144,Z462,Z462⟩,(R u59 Z1350 59),Z2362,Z3704⟩,⟨Z669,(R (R Z1628 u31 31) u64 64),(R u125 Z2731 125),Z3908⟩,⟨Z924,(R u34 Z1910 34),(R u63 (R u59 Z3030 59) 63),Z3985⟩⟩,⟨⟨⟨Z300,Z4082,Z300,Z300⟩,Z1210,(R (R Z2219 u111 111) u123 123),Z3493⟩,⟨⟨Z536,Z4160,Z536,Z536⟩,Z1413,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3765⟩,⟨(R u80 Z804 80),(R u34 Z1719 34),Z2783,Z3930⟩,⟨(R u18 Z985 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3117,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4015,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1009 82),(R u39 Z2013 39),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z308,Z4090,Z308,Z308⟩,Z1215,Z2236,Z3521⟩,⟨⟨Z556,Z4165,Z556,Z556⟩,Z1439,(R u80 Z2476 80),Z3799⟩,⟨(R u80 Z809 80),(R u98 Z1732 98),Z2801,Z3936⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1065,(R Z2059 u103 103),(R u125 Z3210 125)⟩,⟨⟨(R Z375 u16 16),Z4117,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1248,Z2266,Z3596⟩,⟨Z622,Z1500,(R u59 Z2603 59),Z3832⟩,⟨(R u80 Z825 80),(R Z1794 u103 103),(R u59 Z2914 59),Z3956⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4049 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),Z2111,Z3341⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1311,Z2332,Z3642⟩,⟨Z651,Z1532,Z2690,Z3881⟩,⟨(R u82 Z902 82),(R u39 Z1854 39),Z2995,Z3974⟩⟩,⟨⟨⟨Z247,Z4066,Z247,Z247⟩,Z1187,Z2166,Z3456⟩,⟨⟨(R Z507 u66 66),Z4149,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u59 Z1361 59),Z2370,Z3738⟩,⟨(R Z695 u16 16),(R u80 Z1644 80),Z2753,Z3915⟩,⟨Z950,(R u98 Z1932 98),(R u59 Z3042 59),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,(R u39 Z2020 39),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u39 Z318 39),Z4094,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1222,Z2247,Z3540⟩,⟨(R Z586 u16 16),(R Z1444 u91 91),Z2525,Z3806⟩,⟨(R u80 Z813 80),(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4036 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),Z2064,(R Z3229 u128 128)⟩,⟨⟨(R u80 Z388 80),Z4121,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1271,Z2275,Z3615⟩,⟨Z630,Z1504,Z2636,Z3852⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R u59 Z2928 59),Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3378⟩,⟨⟨(R u65 Z446 65),Z4137,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),Z2343,Z3680⟩,⟨Z656,Z1540,Z2699,Z3899⟩,⟨(R u82 Z909 82),Z1872,Z3016,Z3978⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4073,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1196,Z2185,Z3463⟩,⟨⟨Z517,Z4153,Z517,Z517⟩,Z1399,Z2377,Z3756⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2762,Z3919⟩,⟨(R Z969 u91 91),(R u98 Z1943 98),(R u59 Z3075 59),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4024,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1039,Z2031,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z340,Z4098,Z340,Z340⟩,Z1227,Z2254,Z3560⟩,⟨(R u80 Z603 80),Z1455,(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R u80 Z817 80),Z1746,Z2897,Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4041 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1095 18),Z2083,Z3321⟩,⟨⟨(R u1 Z411 1),Z4125,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1288,(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z634,Z1510,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1815 34),(R u125 Z2955 125),(R Z3964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1161,(R u98 Z2145 98),Z3405⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R u82 Z1334 82),Z2357,Z3688⟩,⟨Z660,Z1550,(R (R Z2722 u55 55) u61 61),Z3903⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1901 u103 103),(R u63 (R u59 Z3024 59) 63),Z3982⟩⟩,⟨⟨⟨Z293,Z4077,Z293,Z293⟩,Z1200,Z2205,Z3488⟩,⟨⟨Z524,Z4157,Z524,Z524⟩,Z1406,Z2435,Z3762⟩,⟨(R u80 Z752 80),(R u98 (R u65 Z1692 65) 98),Z2779,Z3925⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),Z3091,Z4007⟩⟩⟩,⟨⟨⟨⟨Z88,Z4028,Z88,Z88⟩,Z1052,Z2054,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z350 u103 103),Z4102,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1234,Z2258,Z3589⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3828⟩,⟨(R u80 Z821 80),Z1770,(R (R Z2909 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨Z159,(R Z4045 u91 91),Z159,Z159⟩,(R u82 Z1113 82),Z2094,Z3328⟩,⟨⟨(R u1 Z423 1),Z4129,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),(R Z2324 u111 111),Z3635⟩,⟨Z645,Z1519,Z2679,Z3875⟩,⟨(R u18 Z887 18),(R u98 Z1836 98),Z2972,Z3970⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3439⟩,⟨⟨Z471,Z4145,Z471,Z471⟩,(R u59 Z1351 59),Z2364,Z3706⟩,⟨Z671,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2733,Z3909⟩,⟨Z934,(R u34 Z1911 34),(R u63 (R u59 Z3031 59) 63),Z3986⟩⟩,⟨⟨⟨Z303,Z4083,Z303,Z303⟩,Z1211,(R (R Z2221 u111 111) u123 123),Z3495⟩,⟨⟨Z542,Z4161,Z542,Z542⟩,Z1418,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3767⟩,⟨(R u80 Z805 80),(R u34 Z1720 34),Z2793,Z3931⟩,⟨(R u82 Z997 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
