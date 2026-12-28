import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2253949 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1548349) (lf 68727329415221) (lf 13087719478)) (node (lf 1237015) (lf 1679437) (lf 3457327) (lf 15435874400)) (node (lf 96218610196615) (lf 118761685827734) (lf 3375473) (lf 96218610196615)) (node (lf 62125695639569) (lf 66528037642313) (lf 868376) (lf 62125695639569))) (node (node (lf 11208417415) (lf 581699) (lf 136904768684216) (lf 786490)) (node (lf 10330573011789929414664) (lf 100949364644900102929432590) (lf 3506491) (lf 1876092)) (node (lf 11879653543) (lf 1810525) (lf 3449251) (lf 11879653543)) (node (lf 100617462112403) (lf 13355938164705535279146) (lf 15435874332) (lf 100617462112403))) (node (node (lf 42333143965709) (lf 1630279) (lf 8658067553) (lf 1876163)) (node (lf 1269911) (lf 53331750363153) (lf 3162451) (lf 1269911)) (node (lf 95668988559498) (lf 12987084341976450662480) (lf 3441023) (lf 95668988559498)) (node (lf 11437260579666835947558) (lf 7584210991) (lf 786467) (lf 11437260579666835947558))) (node (node (lf 9346855575561) (lf 8486430125394151096454) (lf 3522833) (lf 126457662455886)) (node (lf 1417385) (lf 14832836821) (lf 3162467) (lf 1417385)) (node (lf 91277957943850287122169870) (lf 13208364209916567371846) (lf 868368) (lf 91277957943850287122169870)) (node (lf 66524279136297) (lf 132506789224625) (lf 11677417518) (lf 66524279136297)))) (node (node (node (lf 1597575) (lf 68723570860077) (lf 136905641074869) (lf 12214640694)) (node (lf 47830433718279) (lf 7315628109) (lf 3162419) (lf 16643981408)) (node (lf 127005875364007) (lf 53332287348761) (lf 3482023) (lf 127005875364007)) (node (lf 11879702697) (lf 136905372803303) (lf 1015832) (lf 11879702697))) (node (node (lf 22541666230281) (lf 1630403) (lf 14020102025498824900668) (lf 868410)) (node (lf 1269787) (lf 13960339598) (lf 3178821) (lf 136354877866086)) (node (lf 15637815465) (lf 53332555702301) (lf 3187075) (lf 15637815465)) (node (lf 7852204085) (lf 62129722712141) (lf 16643981340) (lf 7852204085))) (node (node (lf 25839664226311) (lf 47834057990151) (lf 3162371) (lf 1597546)) (node (lf 10335993998) (lf 114912791199944) (lf 3424599) (lf 10335993998)) (node (lf 7315365933) (lf 106993846205060452603936802) (lf 196624) (lf 7315365933)) (node (lf 101717107957927) (lf 7449927759) (lf 15436374118) (lf 101717107957927))) (node (node (lf 1204243) (lf 99135754527527676485877768) (lf 3490077) (lf 136353267253326)) (node (lf 1876141) (lf 1761367) (lf 3408231) (lf 1876141)) (node (lf 97318524477583) (lf 128108608413863) (lf 1015824) (lf 97318524477583)) (node (lf 11511025036863824265240) (lf 132506722107568) (lf 117659421818926) (lf 11511025036863824265240)))) (node (node (node (lf 1335443) (lf 12685050028) (lf 13872528070710125199416) (lf 131953610063926)) (node (lf 14429642899) (lf 14027432077) (lf 3473719) (lf 1876074)) (node (lf 8486285992611741450374) (lf 66526963769417) (lf 3391859) (lf 8486285992611741450374)) (node (lf 16174686377) (lf 136904835915945) (lf 12214255644) (lf 16174686377))) (node (node (lf 5033517067) (lf 11953940565911115726914) (lf 1056863) (lf 1015866)) (node (lf 1269899) (lf 62127843434573) (lf 3424585) (lf 16643981418)) (node (lf 32438747488267) (lf 6510338135) (lf 3416479) (lf 32438747488267)) (node (lf 12685090997) (lf 59930564993069) (lf 12214255651) (lf 12685090997))) (node (node (lf 11745222795) (lf 118211393167559) (lf 3293443) (lf 1597554)) (node (lf 811043) (lf 63227757748243) (lf 3318163) (lf 811043)) (node (lf 12685025453) (lf 860261) (lf 12214255632) (lf 12685025453)) (node (lf 101167352135846) (lf 62129856946281) (lf 16107462768) (lf 101167352135846))) (node (node (lf 10403111059) (lf 14564335817) (lf 3227941) (lf 126458199326806)) (node (lf 30239724216359) (lf 52232641470535) (lf 3539303) (lf 30239724216359)) (node (lf 96768768655502) (lf 127008761233574) (lf 12214255640) (lf 96768768655502)) (node (lf 16711622839) (lf 1666395641519816754) (lf 126455514972206) (lf 16711622839)))) (node (node (node (lf 2617434119) (lf 1548473) (lf 136904835801273) (lf 548922)) (node (lf 963870385950048390) (lf 52232104534087) (lf 3359035) (lf 1876082)) (node (lf 3825541159) (lf 136903762043081) (lf 3252619) (lf 3825541159)) (node (lf 63225878454323) (lf 9150634525732254580904) (lf 13825064988) (lf 63225878454323))) (node (node (lf 11476885643) (lf 1876169) (lf 778303) (lf 14362894422)) (node (lf 10478020865789331144716) (lf 62127843434513) (lf 3359055) (lf 16107143280)) (node (lf 96218878664843) (lf 53332555800657) (lf 3539325) (lf 96218878664843)) (node (lf 16443220149) (lf 130307430383788) (lf 1597603) (lf 16443220149))) (node (node (lf 13892706439) (lf 118211393151111) (lf 3449251) (lf 1597564)) (node (lf 1859747) (lf 7852433491) (lf 3473761) (lf 1859747)) (node (lf 8707709976289488486540) (lf 1908965) (lf 14362001424) (lf 8707709976289488486540)) (node (lf 1515577) (lf 111225898279995991999184976) (lf 16644333688) (lf 1515577))) (node (node (lf 15944596496403) (lf 43435877294091) (lf 3162411) (lf 136353804124246)) (node (lf 56628540203047) (lf 12617996333166656798742) (lf 3391851) (lf 56628540203047)) (node (lf 62125695688749) (lf 62129454243881) (lf 14362001432) (lf 62125695688749)) (node (lf 11584834534455804051498) (lf 68727597867123) (lf 136351119769646) (lf 11584834534455804051498))))) (node (node (node (node (lf 1138823) (lf 33539064504349) (lf 68727597867093) (lf 113261912113206)) (node (lf 30238247673875) (lf 6241755211) (lf 3506479) (lf 868448)) (node (lf 127005338443943) (lf 14430027926) (lf 3408241) (lf 127005338443943)) (node (lf 11215841098488869093392) (lf 66528037642281) (lf 16107044888) (lf 11215841098488869093392))) (node (node (lf 13355901063) (lf 614467) (lf 70926889492541) (lf 827450)) (node (lf 10330573028832560988180) (lf 100949364644899552838074382) (lf 3522875) (lf 15435907174)) (node (lf 12416524455) (lf 68725987057749) (lf 3473785) (lf 12416524455)) (node (lf 98968060313746) (lf 13355938164155175485482) (lf 868380) (lf 98968060313746))) (node (node (lf 13691617421) (lf 47834058006599) (lf 8658034801) (lf 15435874371)) (node (lf 1269903) (lf 62128917192721) (lf 3342675) (lf 1269903)) (node (lf 1417261) (lf 12987084341976316444752) (lf 3473791) (lf 1417261)) (node (lf 11437260579666835947542) (lf 7449960551) (lf 1335392) (lf 11437260579666835947542))) (node (node (lf 44533509398543) (lf 8486466154191170060422) (lf 3277079) (lf 13825294414)) (node (lf 1482921) (lf 16443449557) (lf 3309923) (lf 1482921)) (node (lf 91277957943850287122137102) (lf 13208364209916567371814) (lf 16107044880) (lf 91277957943850287122137102)) (node (lf 66524279136281) (lf 132506990739664) (lf 11677491246) (lf 66524279136281)))) (node (node (node (lf 1204363) (lf 68723570860061) (lf 134705476960436) (lf 15369420854)) (node (lf 47832447000599) (lf 7315496973) (lf 3359031) (lf 1015904)) (node (lf 127005338427527) (lf 66526426882073) (lf 3506545) (lf 127005338427527)) (node (lf 132503030849705) (lf 132506789404873) (lf 286748) (lf 132503030849705))) (node (node (lf 40133852274697) (lf 1859779) (lf 14020102025498824769596) (lf 16107044922)) (node (lf 32437539397651) (lf 114363102445710) (lf 3293509) (lf 15436054630)) (node (lf 15637881001) (lf 68725987057693) (lf 3219847) (lf 15637881001)) (node (lf 12416622771) (lf 62129722712109) (lf 1015836) (lf 12416622771))) (node (node (lf 43431850270727) (lf 56630151012359) (lf 3187075) (lf 16107044931)) (node (lf 319523) (lf 131955422757064) (lf 3473751) (lf 319523)) (node (lf 11879686315) (lf 125359560868002) (lf 229392) (lf 11879686315)) (node (lf 101717107859607) (lf 7449927727) (lf 868387) (lf 101717107859607))) (node (node (lf 5570224147) (lf 14027399367) (lf 3522845) (lf 13825441870)) (node (lf 1876149) (lf 52232775721043) (lf 3424615) (lf 1876149)) (node (lf 96218744414351) (lf 127558852821190) (lf 229400) (lf 96218744414351)) (node (lf 12416639157) (lf 64329148555347) (lf 11677728814) (lf 12416639157)))) (node (node (node (lf 1597587) (lf 4228341815) (lf 13872528070710125068344) (lf 12214747190)) (node (lf 12282159239) (lf 15906611405) (lf 3506487) (lf 16107044965)) (node (lf 8486322021408760414342) (lf 53332287234073) (lf 3424627) (lf 8486322021408760414342)) (node (lf 1080961229026328744) (lf 136905372803273) (lf 475164) (lf 1080961229026328744))) (node (node (lf 9597722763) (lf 1646787) (lf 1056831) (lf 13825065027)) (node (lf 51129237069845) (lf 53331750412361) (lf 3490121) (lf 1015914)) (node (lf 58827831894059) (lf 6510338127) (lf 3441021) (lf 58827831894059)) (node (lf 12416622741) (lf 68727060930637) (lf 12215148598) (lf 12416622741))) (node (node (lf 13892706443) (lf 127007486189767) (lf 3326211) (lf 16643981379)) (node (lf 1368227) (lf 12470386349580669698066) (lf 3375457) (lf 1368227)) (node (lf 15906250925) (lf 893029) (lf 475152) (lf 15906250925)) (node (lf 101167352135830) (lf 62129856946257) (lf 933923) (lf 101167352135830))) (node (node (lf 12013723795) (lf 15638077641) (lf 3309861) (lf 14362165334)) (node (lf 56628003282983) (lf 52232641470487) (lf 3309929) (lf 56628003282983)) (node (lf 96218677297294) (lf 1908841) (lf 475160) (lf 96218677297294)) (node (lf 16711622837) (lf 1666395641519685682) (lf 11677810734) (lf 16711622837)))) (node (node (node (lf 10134610055) (lf 1548465) (lf 136905574121688) (lf 1597498)) (node (lf 31337759301653) (lf 100949364644900102929465414) (lf 3391803) (lf 16643981413)) (node (lf 3825606697) (lf 119311374647496) (lf 3375481) (lf 3825606697)) (node (lf 63225878470707) (lf 9150666052578913616040) (lf 14362001436) (lf 63225878470707))) (node (node (lf 765696608578928779) (lf 1745101) (lf 1720445433782452286) (lf 786499)) (node (lf 10478164980977407000588) (lf 53331750395921) (lf 3440975) (lf 16643981426)) (node (lf 783720904639398026) (lf 106390194929471084095537232) (lf 3359103) (lf 783720904639398026)) (node (lf 1499191) (lf 7584211051) (lf 13825761358) (lf 1499191))) (node (node (lf 113811198697607) (lf 127007486173319) (lf 3482023) (lf 117661569302606)) (node (lf 10773348927599370633250) (lf 5704933397) (lf 3490145) (lf 10773348927599370633250)) (node (lf 1433647) (lf 1941733) (lf 786448) (lf 1433647)) (node (lf 31339772813337) (lf 111225898279995991999184944) (lf 1015843) (lf 31339772813337))) (node (node (lf 29139004497941) (lf 58829174300683) (lf 3359023) (lf 14362312790)) (node (lf 56628003266567) (lf 119311441649815) (lf 3457387) (lf 56628003266567)) (node (lf 26941189333009) (lf 66527500755017) (lf 786456) (lf 26941189333009)) (node (lf 11584834534455804051482) (lf 66528306159701) (lf 11677958190) (lf 11584834534455804051482))))) (node (node (node (node (lf 1204359) (lf 68723570860085) (lf 68727597867061) (lf 117659958689846)) (node (lf 47830433718291) (lf 7315497035) (lf 3522863) (lf 16107044960)) (node (lf 127005875314855) (lf 1777753) (lf 3441009) (lf 127005875314855)) (node (lf 11879702701) (lf 108807456308923179341512744) (lf 933912) (lf 11879702701))) (node (node (lf 13356032135) (lf 680003) (lf 68727329366077) (lf 1876026)) (node (lf 10330573028832560988168) (lf 114912858267791) (lf 3350935) (lf 131956831289446)) (node (lf 15637749927) (lf 53332555767837) (lf 3506553) (lf 15637749927)) (node (lf 1482805) (lf 1941613) (lf 16107044892) (lf 1482805))) (node (node (lf 1171471) (lf 56630151028807) (lf 8658034785) (lf 15436636262)) (node (lf 1237135) (lf 132505178595533) (lf 3391829) (lf 1237135)) (node (lf 4094042157) (lf 1859683) (lf 3506559) (lf 4094042157)) (node (lf 11437260579666835849238) (lf 7449960527) (lf 1876003) (lf 11437260579666835849238))) (node (node (lf 10035389090457605750792) (lf 1646665) (lf 3490073) (lf 131955220676686)) (node (lf 1876137) (lf 14564368533) (lf 3342691) (lf 1876137)) (node (lf 91277957943849737030778894) (lf 13208364209916567142438) (lf 933904) (lf 91277957943849737030778894)) (node (lf 66524279119897) (lf 132506990739632) (lf 13087653934) (lf 66524279119897)))) (node (node (node (lf 1335435) (lf 68723570810909) (lf 2039929) (lf 126456051843126)) (node (lf 10256777044238822162438) (lf 14832771277) (lf 3408183) (lf 15436914790)) (node (lf 127005875298439) (lf 66526963769429) (lf 3539313) (lf 127005875298439)) (node (lf 16174686383) (lf 132506789404841) (lf 1335324) (lf 16174686383))) (node (node (lf 1138699) (lf 630857) (lf 14020102025498287898684) (lf 933946)) (node (lf 32437539397643) (lf 13893157006) (lf 3342661) (lf 16107044970)) (node (lf 1400875) (lf 68725718556701) (lf 3375485) (lf 1400875)) (node (lf 12685058227) (lf 68726792478797) (lf 11677319203) (lf 12685058227))) (node (node (lf 43433863553039) (lf 56630687883271) (lf 3195139) (lf 16107724912)) (node (lf 352291) (lf 63227757764691) (lf 3490135) (lf 352291)) (node (lf 12684992683) (lf 1876069) (lf 1335312) (lf 12684992683)) (node (lf 100617327796375) (lf 7449731119) (lf 1335402) (lf 100617327796375))) (node (node (lf 3422773267) (lf 14564270279) (lf 3178789) (lf 14362083414)) (node (lf 1026919682631073954) (lf 48934106587207) (lf 3457383) (lf 1026919682631073954)) (node (lf 96768768688294) (lf 127558852821158) (lf 1335320) (lf 96768768688294)) (node (lf 136901614297269) (lf 64329148424243) (lf 11677769774) (lf 136901614297269)))) (node (node (node (lf 873787397950750854) (lf 4228341807) (lf 13872528070709319761976) (lf 136351656640566)) (node (lf 14429642887) (lf 14832738445) (lf 3522871) (lf 16108003440)) (node (lf 8486322024707295297670) (lf 66526963769369) (lf 3506547) (lf 8486322024707295297670)) (node (lf 1466419) (lf 136905372803241) (lf 548892) (lf 1466419))) (node (node (lf 10403045515) (lf 1679561) (lf 909407) (lf 13826023502)) (node (lf 51131384569883) (lf 62128917192783) (lf 3244363) (lf 16107061360)) (node (lf 58827831861259) (lf 6376054863) (lf 3473789) (lf 58827831861259)) (node (lf 16443187381) (lf 68727060930605) (lf 475171) (lf 16443187381))) (node (node (lf 113811198697611) (lf 127008023060679) (lf 3350935) (lf 16644595832)) (node (lf 1400995) (lf 12470512450370236071954) (lf 3408225) (lf 1400995)) (node (lf 15906349229) (lf 958565) (lf 1597456) (lf 15906349229)) (node (lf 101167352037526) (lf 62129856913489) (lf 1335410) (lf 101167352037526))) (node (node (lf 12013756563) (lf 15638143177) (lf 3326245) (lf 131955757547606)) (node (lf 56628540153895) (lf 12617996333166656897094) (lf 3342697) (lf 56628540153895)) (node (lf 1450033) (lf 66528037642343) (lf 1597464) (lf 1450033)) (node (lf 16711622825) (lf 1666395090623021106) (lf 131953073193006) (lf 16711622825)))) (node (node (node (lf 11208351879) (lf 1515697) (lf 136905574121656) (lf 13825065018)) (node (lf 31337759301641) (lf 100949364581849158054887438) (lf 3440955) (lf 16644874360)) (node (lf 7046832169) (lf 136354006204616) (lf 3408249) (lf 7046832169)) (node (lf 63225878437907) (lf 13355938164705535475786) (lf 786460) (lf 63225878437907))) (node (node (lf 15944059559947) (lf 1876181) (lf 8658067577) (lf 1597536)) (node (lf 10478164998020038606868) (lf 62127843418129) (lf 3457359) (lf 1015922)) (node (lf 95669055742114) (lf 12987084341976450695256) (lf 3383707) (lf 95669055742114)) (node (lf 34638441930803) (lf 7584211047) (lf 14362001443) (lf 34638441930803))) (node (node (lf 13892968591) (lf 127008023044231) (lf 3547567) (lf 13825212494)) (node (lf 1417379) (lf 7852499029) (lf 3514795) (lf 1417379)) (node (lf 34637770743847) (lf 2007269) (lf 1875984) (lf 34637770743847)) (node (lf 66524279136309) (lf 111225898279995991998988336) (lf 1335420) (lf 66524279136309))) (node (node (lf 46731190542357) (lf 12175202411205714526218) (lf 3408175) (lf 827488)) (node (lf 88858040197222780681601030) (lf 14497276102) (lf 3342701) (lf 88858040197222780681601030)) (node (lf 62125695688721) (lf 66527500754985) (lf 1875992) (lf 62125695688721)) (node (lf 11584834534455803985946) (lf 66528306159669) (lf 12214288438) (lf 11584834534455803985946))))) (node (node (node (node (lf 1335431) (lf 33539064438813) (lf 112434676557187076642734132) (lf 12214599734)) (node (lf 30238247673863) (lf 6241787981) (lf 3211569) (lf 933984)) (node (lf 100617059360903) (lf 66526963769431) (lf 3457393) (lf 100617059360903)) (node (lf 132503030849709) (lf 108807751488355205353373736) (lf 16643981336) (lf 132503030849709))) (node (node (lf 13745036271623) (lf 811075) (lf 14020102025498824900700) (lf 15435874362)) (node (lf 10330573028832560971784) (lf 13960339654) (lf 3547567) (lf 15435972710)) (node (lf 12416589993) (lf 68725987057741) (lf 3539321) (lf 12416589993)) (node (lf 4094074931) (lf 68727060930667) (lf 933916) (lf 4094074931))) (node (node (lf 43431850270731) (lf 56630687948871) (lf 8657969249) (lf 868419)) (node (lf 10403111055) (lf 132505178595529) (lf 3359063) (lf 10403111055)) (node (lf 7315267629) (lf 63229100089443) (lf 3539327) (lf 7315267629)) (node (lf 11437260579116744491030) (lf 7449960495) (lf 1876131) (lf 11437260579116744491030))) (node (node (lf 10035389090457605734408) (lf 7047028807) (lf 3522841) (lf 13825359950)) (node (lf 1482925) (lf 16443482325) (lf 3359079) (lf 1482925)) (node (lf 97318524510375) (lf 13208364209366475784230) (lf 16643981328) (lf 97318524510375)) (node (lf 66524279021593) (lf 132506990543024) (lf 113261375242286) (lf 66524279021593)))) (node (node (node (lf 1597579) (lf 68723570745373) (lf 13872528070710125199448) (lf 12214681654)) (node (lf 12282159251) (lf 15906513101) (lf 3424567) (lf 868453)) (node (lf 6715398561535624495238) (lf 53332287332377) (lf 3359091) (lf 6715398561535624495238)) (node (lf 16174686381) (lf 136904835915977) (lf 11677319196) (lf 16174686381))) (node (node (lf 5033287691) (lf 696393) (lf 1056879) (lf 16643981370)) (node (lf 1269907) (lf 1712209) (lf 3162439) (lf 933994)) (node (lf 58827831877675) (lf 14832795852) (lf 3391869) (lf 58827831877675)) (node (lf 16443154611) (lf 68726792478765) (lf 11678277678) (lf 16443154611))) (node (node (lf 43433863536651) (lf 98531217821732469624815622) (lf 3260675) (lf 933955)) (node (lf 417827) (lf 63227623530515) (lf 3539287) (lf 417827)) (node (lf 15906218155) (lf 827491) (lf 11677319184) (lf 15906218155)) (node (lf 828762948696850582) (lf 1974385) (lf 16107044899) (lf 828762948696850582))) (node (node (lf 5570453523) (lf 15638012103) (lf 3195173) (lf 14362124374)) (node (lf 1368103) (lf 52232775720983) (lf 3506535) (lf 1368103)) (node (lf 96768768688270) (lf 127558852591782) (lf 11677319192) (lf 96768768688270)) (node (lf 12416639145) (lf 1666395641519816786) (lf 15369355310) (lf 12416639145)))) (node (node (node (lf 1543626759) (lf 4228309039) (lf 136905641238745) (lf 12214829110)) (node (lf 14429905047) (lf 1695823) (lf 3211577) (lf 933989)) (node (lf 3288670247) (lf 136903762043093) (lf 3342709) (lf 3288670247)) (node (lf 32439284441139) (lf 8855486620552901755048) (lf 1597468) (lf 32439284441139))) (node (node (lf 11476787339) (lf 1745097) (lf 909375) (lf 14362001475)) (node (lf 33537050976269) (lf 53331750412305) (lf 3342667) (lf 136355548954736)) (node (lf 90067113590792198824411146) (lf 53332690051161) (lf 3506557) (lf 90067113590792198824411146)) (node (lf 12685058197) (lf 110016824868412175078228012) (lf 1335354) (lf 12685058197))) (node (node (lf 11745222791) (lf 127008023109831) (lf 3416479) (lf 1015875)) (node (lf 1466531) (lf 6241820755) (lf 3440993) (lf 1466531)) (node (lf 15906218125) (lf 1876195) (lf 13825064976) (lf 15906218125)) (node (lf 100617260679318) (lf 62129722695761) (lf 16643981347) (lf 100617260679318))) (node (node (lf 801725406134829203) (lf 58829174317131) (lf 3211559) (lf 14362230870)) (node (lf 30239724199943) (lf 12617996333166656897046) (lf 3359083) (lf 30239724199943)) (node (lf 26941189365777) (lf 62129454243913) (lf 13825064984) (lf 26941189365777)) (node (lf 1116994424628740264) (lf 2007157) (lf 11677876270) (lf 1116994424628740264)))) (node (node (node (lf 13355835527) (lf 12617973936) (lf 136905573990584) (lf 14362001466)) (node (lf 48932092846103) (lf 100949364644900102929465358) (lf 3473723) (lf 1015909)) (node (lf 7046897705) (lf 1802394) (lf 3424633) (lf 7046897705)) (node (lf 92484965266054652776169490) (lf 13355938164705535475754) (lf 827420) (lf 92484965266054652776169490))) (node (node (lf 24740957921293) (lf 1026937276964864194) (lf 8658067569) (lf 1876035)) (node (lf 10478164998020038606860) (lf 62128917192777) (lf 3490127) (lf 16644014200)) (node (lf 94569476931722) (lf 12987084341976450695248) (lf 3408255) (lf 94569476931722)) (node (lf 34638441930791) (lf 7584211023) (lf 14362632278) (lf 34638441930791))) (node (node (lf 927837190347636870) (lf 7896134315035445444742) (lf 3383707) (lf 15369617486)) (node (lf 1482915) (lf 102762974726248130400632852) (lf 3539297) (lf 1482915)) (node (lf 91277957943850287122169894) (lf 1892455) (lf 15435874320) (lf 91277957943850287122169894)) (node (lf 31339772715033) (lf 111225898279995991730552880) (lf 100067235512366) (lf 31339772715033))) (node (node (lf 14228553877) (lf 12175328511995280900106) (lf 3440943) (lf 1876064)) (node (lf 100617059377319) (lf 14497276054) (lf 3285391) (lf 100617059377319)) (node (lf 62125695672337) (lf 57731273269289) (lf 15435874328) (lf 62125695672337)) (node (lf 11584834533905444192282) (lf 68727329415253) (lf 12214362166) (lf 11584834533905444192282))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b062ad817d0bd5 0x19821dbc353076d 0xd82361c3bd077e 0xd8a362c221044e) (w 0x8fa363c0cb01a2 0x9ac15446c984e2 0xf042f846cb855a 0xf2c2fa46cd8d4a)) (q (w 0x139a366c6cd077a 0x148423f44e78a7a 0xdd434446cf89d6 0xc542bf46d18d02) (w 0x1a1418a85828da7 0x1b4c34046d58d6e 0x148428f46d38d52 0x147c29085048daf))) (q (q (w 0x11ee29e847a8db3 0x1b6e28f852109ad 0x1b7e20986dd8682 0x10ea370c375081d) (w 0x146a371c45f0a76 0x147c20946e58a7a 0x14f429d451f88b2 0x1ba621d84d30dcf)) (q (w 0x139c28d46eb8682 0x126629e84988ddb 0x1bbe35282c30abd 0xd9c276c45b09d9) (w 0x1b9e373851a8de3 0x1b9424546f38876 0x1bd6092839a8dcb 0x14ee29d853d0a01)))) (q (q (q (w 0x140237bc0f902bd 0x151421d447b88f6 0x1be616183408a8b 0x1bee1dd83c30d49) (w 0x122237ec13302c1 0x25c06444898a52 0x9bc1b483988dff 0xfa414783e48e03)) (q (w 0x9ac13883008e07 0x984162823e8e0b 0xe241f2470784d6 0x14bc29884d48e13) (w 0x18e42df80148e17 0x177c02e86028b7f 0x17ec02880148e1b 0x14b2387c5dd0cb2))) (q (q (w 0x137426d471188be 0x12f628484bc8e27 0x123a25fc4dd097d 0x14c424d448f88b2) (w 0x177432c80148e2b 0x170c31e80148cb3 0x186c2db80148b87 0x8c422a84ac8b6f)) (q (w 0x95c153471788ea 0x15062a0843a8e33 0x197238dc45b0901 0x19b238ec5c300a6) (w 0x17aa38fc333066a 0x17a2390c65d00ba 0x1c84198865b00ba 0x1c9601d85c28e47))))) (q (q (q (q (w 0x1c9e2f483310bd5 0x522e3c5c70029 0x122a394c0af0162 0x1484264448b8a7a) (w 0x131e29e84c68993 0x16ce30085b30029 0x10ec24085090a85 0x121622e84848903)) (q (w 0x134a395c13902dd 0x14c4297472d898e 0x17ec0c280ec8e5f 0x5ba398c6a10bba) (w 0x6242fd473380ba 0x12a411847318e62 0x1a842ee80ec8e6b 0x36c22a84748bbb))) (q (q (w 0x1884198861e88ab 0x34c06b81d688eb 0x1cde02880c88d43 0x32239cc2290605) (w 0x63410f473b80ba 0x1cfe38a848c8e7b 0x523a0c70b0685 0x14f425c4743815e)) (q (w 0xa843a2c4d30973 0x1aac1c486b88e8f 0x17ec0c686b88e93 0x19d41c486708e97) (w 0x110421e86888e9b 0xd9427684ca8e9f 0x76420f475185f2 0x1d5611482628ea7)))) (q (q (q (w 0xdc23abc10906dd 0xd923acc2290456 0x179400a475b86ea 0x1a8400a475d8b5e) (w 0xf2433846a18e72 0x16ec00a475f8cb6 0xd1c34145bb8c6a 0x44606981108ec3)) (q (w 0xf9c1f282730731 0xf0c1de86ac8ec7 0x1d9e0d781a28ecb 0x1da607f818902e1) (w 0x1dae1ac835d0839 0x1db6138827507d1 0x17d222dc45b0a0d 0x17ca283c6ad078e))) (q (q (w 0x141e28383c10776 0x1dbe2f483070bf1 0x1dc62f583c70d05 0x1dce11b823b0595) (w 0x13da3bac3f90825 0x1b6420a44f78a7a 0x1de6185857a8eef 0x5c23bdc25b0555)) (q (w 0x94156477d843a 0x82c09981fc8eff 0x2a4310859d0f03 0x39c0fb47838872) (w 0x1484289478581c2 0x14f629e850e8a27 0xee23c3c3a507c9 0x4ac1f483e5051e)))))) (q (q (q (q (q (w 0x14f4280478981ca 0x1444298848c8f17 0x1c46388850e8f1b 0x66c10583f10856) (w 0x1b6c1a1478f8862 0x1e4e28d84148f23 0xee23cac3e70d59 0x1cbc28e479786b6)) (q (w 0x1e6e0c683e48f33 0x11223cec48b0a59 0x4236879f8a52 0xc5420947a181b6) (w 0x1e9629885108f47 0x1e9e1f8853d0a35 0x10e41f8878d0385 0x104c17781c28f53))) (q (q (w 0x117c22b851b091a 0x10e4218850f0a22 0x70c372841285df 0xbbc1f982f305d6) (w 0xf9a175c4390862 0xc542bc42ef82ea 0x143e099816488bf 0x71a3d5c1e30af5)) (q (w 0x1e3621c83f10f1a 0x23d5c7ab0d11 0x1d52224c44b0892 0x147c299444b84d6) (w 0x1eb618a83428a3f 0x140a3d7c71509d1 0xabc15447b18e5e 0xfce1fc83f28f67)))) (q (q (q (w 0x1cfe0fc873f038d 0x10523dac0af0b85 0xaa2372c1c50dca 0x5c2225c2ad0896) (w 0x52c09f477f8efe 0x1ede298847c8297 0x52c0b8449b8936 0x3540b9414b82e6)) (q (w 0x87a0a5c14b01a6 0x1eee0c887b98422 0x17e23dec0e101c6 0x199a3dfc62f0266) (w 0x180a3e0c6870666 0x19a23e1c6070666 0x1a2a3e2c6890666 0x8fa3e3c66b0666))) (q (q (w 0x66c0ff47c9858e 0x3e40b247cb8872 0x117622e84a28f9b 0x128e195820b0855) (w 0x78c3d147cf8862 0x1e4618a87910f47 0xd9a3e8c0810191 0xe9421447d381f2)) (q (w 0xbae1fc82ea8fab 0x1f5e32e83310cb5 0xfc23ecc6db0829 0x1ddc1ef47db87ee) (w 0x18f419986348eef 0x1f5e38f87d68fbb 0x1f3621c84350f99 0x13ea288c7b70a21))))) (q (q (q (q (w 0x5440b744fb8a12 0x4840b74509829a 0xd9c3d787ca8f6f 0x1f7e29884f88f97) (w 0xccc2dd47e1891a 0x7bc10f47e38b86 0x1f9e22e81f88fcb 0x188223dc47b02c1)) (q (w 0x7023f4c61d0666 0xe941f147eb81f2 0x1a0419986608fdb 0x78c19985768fdf) (w 0x13023f8c7c50f56 0xb4c25484c18a52 0x19543a147f38462 0x16402e875c8e87))) (q (q (w 0x1fde1b984148feb 0x10b23fcc0ef0389 0x8406447fb874e 0xa641b347fd80b2) (w 0x116427c84eb0746 0x59423e847f08ae 0x10e421a83470266 0x8401283028533)) (q (w 0x11661d383dc88af 0xab2275c52109d5 0xb8411f44f984ae 0xa3438282ff0fff) (w 0x200e02e82a89003 0x102a402c2590605 0x201e20d8421036a 0xe5a404c3f90f1d)))) (q (q (q (w 0x4ae20d841f0256 0x442405c05d0559 0x15b400a480d8246 0x1e7c254456d8aea) (w 0x9c254c2310002 0x29403e80790056 0xd7440345758146 0x7c181479f8836)) (q (w 0x7641b9841c901f 0x1c5e38b80da9023 0x204e33183330d05 0x20562f383330bd5) (w 0x142a40bc26d04bd 0x6840e9481989ba 0x10ec37384129037 0xcf240ec3f90dcf))) (q (q (w 0x79c052481f8dd2 0xa4c1dc48218052 0xeec1d3839c8773 0x20961c483e89047) (w 0x209e17c872d0681 0xee2414c37307d1 0x20ae1f483e302a6 0x40c00a813901d9)) (q (w 0x1b7420a41038216 0xc0a36ec375062a 0x1edc0b9482d84ae 0x20be01a82a88f6f) (w 0xf6226dc81909b5 0xf6240cc377057e 0xc5419e4831856a 0x20d609081109067))))))) (q (q (q (q (q (q (w 0x207a41bc53f0875 0x14c429f48398656 0x109c297c43b0a5e 0x12b625682308a7f) (w 0x133241dc52d0851 0x11742a344cd89ba 0x7fe21d81ff107b 0x16be2d785e50e51)) (q (w 0x151c24ac4a70929 0xbfa394c43b0386 0x179a41fc2fd0046 0x7c1534841848e) (w 0x11042f548438552 0x98417e48458bf6 0x210c131483f907e 0x840884263854e))) (q (q (w 0x10ea421c1d103a6 0xdd41b0453b8a76 0xdb40918420908f 0x9412f43918722) (w 0xdc2424c36b06da 0x1bd41b8484b84b6 0xe2420d46f586d6 0x213e0928396909b)) (q (w 0x8c2428c3f70855 0x1b6c20742318956 0x214e18a856e8957 0x10ea3a3c7470681) (w 0xdcc1b0483d907a 0x215e10985e090ab 0x87a41ec83d03f5 0xdcc1f248598402)))) (q (q (q (w 0x217612b82fc90b7 0x177a42fc0ef06c5 0x904150486183e2 0x21960f8841e90c7) (w 0x43a0d1c0d70345 0x34c08a410f81a6 0x102e1ae840a822b 0x97a1a5c0d90695)) (q (w 0x35409d425f8452 0x4f606a813c8277 0x44a09fc0d5027d 0xd64380411381a6) (w 0x98611482608e03 0xe5a0a0c0d50281 0xd641cd439786b2 0xe661ac83988737))) (q (q (w 0x1fd23b3c0d70ecd 0x8a440b47f580a6 0x1b8622186e0902f 0x93a1c2c3510709) (w 0x88c13f424f8442 0x9f6111827c84ff 0x101a1c3c351070d 0x33c0cf440786aa)) (q (w 0x3f606580fc819f 0xb4a0cfc22505a9 0x33409b42d3844a 0xb560688348826f) (w 0x1be21a4c4450f45 0x8a438346f9888e 0x1d0e2ec87428e0f 0x40a3d1c7391001))))) (q (q (q (q (w 0x11143c8410381aa 0x200619888268f23 0x236ec4450db9 0x114c000445188a2) (w 0x1136226800088a7 0x36a000c44f0001 0x11bc06d444f88da 0x11be23880da88db)) (q (w 0x9a206dc47301b5 0x12c413444718966 0xb7e26282de84d3 0x10ea239c5470875) (w 0x14c416f443b8a86 0x9a6290826885bf 0x11a2232c4dd08c9 0x1374238446989ba))) (q (q (w 0x1186253846088e3 0x11aa233c4a708cd 0x14a4270446b894e 0x12be29484ae894f) (w 0x113223cc52908f1 0x14ac236444d8a56 0x11be28c846e88db 0x1142000c4ff0001)) (q (w 0x1344118445189a2 0x114e25284528463 0x52069c0d30029 0x36400a40df81be) (w 0x35606a801481b3 0x5206bc0d70029 0x172400a40dd81ba 0x12c62ea8014894b)))) (q (q (q (w 0x52259c5d10029 0x176400a44c58b1a 0x13762e6801489a3 0x3b200ac54d0029) (w 0x340764007800e 0x4600880ec801b 0xb52076c5b901d9 0x171a16ac34f044e)) (q (w 0xd5c1a544e18c82 0x13fe09287008697 0x3b206cc22b01b1 0x1c7c39140ed8c82) (w 0x129632284a48a33 0x12ca258c6510961 0x165c26244b38c9a 0x134632a84d0898b))) (q (q (w 0x5226ec64909b9 0x8543c040158aaa 0x14a612082a68a43 0x177a295c21310c1) (w 0x35a298c213012e 0xf9a2a1c00d000e 0xdf438b45478526 0x24c41a437b86f6)) (q (w 0x75a1bec1d303a2 0x14ec1ee454d901a 0xfa40a987968aab 0x1c3ae415387c6) (w 0x20aa2c6c00d0022 0xe9c2fa45978712 0x15561d385548b73 0xf24025824b0541)))))) (q (q (q (q (q (w 0x171e39784e88497 0x1782298c5310bc1 0x23c3ae452b8a56 0x7406945c98126) (w 0x13ce11884f28b9b 0x17461da83b30e2d 0xf622eac5af063d 0xe9c1ec453b8a76)) (q (w 0x190612083028bb3 0xdb22c6c5ef0b19 0xe12322c37301de 0xe9c2134385823e) (w 0x195612082fc8ca3 0x95612a838b06d5 0x103c21383730fd9 0xf9c13983e48e03))) (q (q (w 0x1c8e195858e8e3f 0x114a07ec0fd06cd 0xa8414d802f002e 0x1ac0cf84c3002f) (w 0x104a0cfc2f505f2 0xb4a1c2c40f070a 0x1be1f883ef00de 0xa8414d802f04fd)) (q (w 0xa24141839c805f 0x10ac385833c84ff 0xa261fc86508507 0x130e1b8826f06d9) (w 0x74a328c25d0601 0x54a3c0c07100ea 0x1c021c5c2350716 0x15ba380c72f0dae)))) (q (q (q (w 0x19423f6c81f0612 0x2541804651812a 0x1ba6374833e904f 0x153a41ac1f1043d) (w 0x1c4c391833f056e 0x17ec2f983c50a8a 0x219e385842c90c3 0x21a6195820b067e)) (q (w 0x43a430c8610bd5 0x21ae1b6836b004a 0x75c0ea81ab0345 0x436049810d10db) (w 0x324180804510c5 0xc6418b823e90c7 0xe3e1c7836a90df 0x21c61b5826d1091))) (q (q (w 0x1b22439c2e7100d 0x201a364c2e1051a 0x201a43ac2370726 0x4da43bc23704e6) (w 0xfba09bc44f08f2 0xdaa23cc5410a26 0xdcc1b2487986e6 0xe5c071840a90f7)) (q (w 0x21fe15783e690fb 0xe2a1c8c39110d5 0x1c4c1a0438b84e2 0xad42ec48818a16) (w 0x141c1c485f08bb3 0x207c441c5f30786 0x1072442c3050bd6 0x95c1b5488787ee))))) (q (q (q (q (w 0x222e182881e9113 0x22362f7882b0ba9 0x179444686c90ba9 0x21842f3825b0bde) (w 0xf0c28385f106d6 0x22142f9834b1116 0x98a12dc5eb0bca 0xd82131c2a704da)) (q (w 0x1c6412085f1068e 0x22242f845d5854e 0x17cc1a588830786 0xe2408848858bca) (w 0x7c41c8488b872a 0x21742f443918842 0xe42446c8610bce 0x22341a587ed1106))) (q (q (w 0xe4612d85eb0bca 0x8ec21381530b71 0x17bc20d880707ee 0x17541b985fb0be6) (w 0x16e62fb85f3110a 0x16e232ac65506c1 0x14b4275833f055e 0x2214371854109a6)) (q (w 0x16e643085e70bd2 0x1fb2441c2c3067d 0x17c42dc85f30786 0x96e12d85eb0722) (w 0x109a1c8c4db07b9 0xf461fc840f07a2 0x16e626a870109ad 0xf42380c0370551)))) (q (q (q (w 0x135c371872f0dae 0xf4619d84d309aa 0x10aa3f6c2c30a9d 0xfe42fd470b8e16) (w 0xcec26b86d7081e 0xdcc4298719055e 0x96c2fc85eb1112 0x179c2f2834b0bee)) (q (w 0xa242fd486190c2 0x17d428386e30a5a 0x16e419e48858be6 0x17dc44285fb07f2) (w 0x10ac105858e8b73 0x22162f085fb07f2 0x2212446c3f90855 0xabc19d84d50e5e))) (q (q (w 0x17ac430876f0b72 0x16e62fb825b0bf2 0x207a36dc6db0679 0x17e442985f10786) (w 0x96c2f585b90be6 0x109c3cc840e84b7 0xfe41e883d307aa 0xf4e389833c87a3)) (q (w 0x1f221eac507103d 0x22041ec45b9858a 0x1f2618383408edf 0x96a429c3891111) (w 0x96e2f585fb0e46 0x1bd2391c0711059 0x103a37ac36b04ea 0x12ac1a048618a36)))))))) (q (q (q (q (q (q (q (w 0xe3e129838e8957 0xb0c37c84db07bd 0x223e0ca81d0910b 0x96a448c38906d5) (w 0x7d4210425b908a 0x163c1618868908b 0x17cc2f083a70a9e 0xf7a449c25b0866)) (q (w 0x224c2fa48958fda 0xcac433833c9127 0x17ac44985fa90cf 0x225e171840a9127) (w 0xe4437c4899883a 0x23c0d143918586 0xa0a44dc1d103aa 0xfe42fb489d8656))) (q (q (w 0xb3c0de80ce913f 0x122416a83ef07e2 0x174422a844f09ca 0x6f628f842a819f) (w 0xb3e20284030ba1 0x82c1c18381019d 0x103c370820f041a 0x10ac14484270826)) (q (w 0x134c29e843307f2 0x135c36b84d50e5e 0x8360f38414819f 0xf7a144c4330706) (w 0x10dc21982bf0702 0x183c1e28602857f 0x1016048882c8807 0x1642244c20b0859)))) (q (q (q (w 0xe0c2e844e58656 0xeec22c451f8702 0x4400685b288b3 0xadc2a848a18c16) (w 0x228600388a09147 0x181a452c18d07cd 0x15415648a78682 0x22ae0c6816e9153)) (q (w 0x1ede3db811302e5 0x1c2a456c0530551 0x2bc18f470b87f2 0x22c609f816c915f) (w 0x5c2459c6d7081d 0xe9443f48b5831a 0x1cbc38984270686 0xaaa213c51d0a4a))) (q (q (w 0x1d1414f487f80ba 0x228630588a08e8b 0x1bb620a86ed06c9 0xcfa45bc1250225) (w 0xadc30344e589ca 0x228c38648b98aa2 0x184415c85509147 0xa6c14283d89177)) (q (w 0x140427784bf0562 0x116c22c42b189ce 0x1b2401a831e917b 0x1fea45fc2a7055a) (w 0x106a3a0c2c30e82 0x21f4095487390e6 0xcac3a0412b900e 0x3bc372487d8416))))) (q (q (q (q (w 0x1b961b5837106e6 0x230607081870ec5 0x230e1fc81e30f51 0x124420d84ed10a9) (w 0x10e43d481c307ee 0x82c2ce47a9886a 0x2316190842b10ab 0x582463c0ef02e5)) (q (w 0x4cc23d48c9890a 0x76c3d0447b88b2 0x66c0e381c1010e 0x3bc08487c30af6) (w 0xdcc0c0817f06da 0xa741ec845904f6 0x14d424a84b908b6 0xe9c3fd85390a5a))) (q (q (w 0x10d421c84310572 0x1142e0867d0c76 0x904034855b0e42 0x204c3e0832104c2) (w 0x1f1c310820b0696 0x9b4057831f0b3a 0x1f8c04882ff0606 0x56c28c805700a2)) (q (w 0x1a120c0c63d00ba 0x8fc1498181114a 0x2bc18f87a305c2 0xbfc136867f0c7a) (w 0x1443f180910606 0x15c0ad851900ba 0xfa438182c88303 0x9b429ac18d053b)))) (q (q (q (w 0x1f8c04882ff0606 0x146402e805700a2 0x2bc064451982b6 0x52a452c0910f47) (w 0x2c43f188cb88ae 0x23360c087d7114a 0x233e2ce820b0f8d 0x63434282b908b1)) (q (w 0x7e4096816f02ea 0x1244246845b0e2a 0x23460c084390862 0x7e415c88bd093d) (w 0x5d40c6812d0d0a 0x71c077817102e6 0x10c43e3881311a2 0x20432e81810872))) (q (q (w 0x156c3eb80970f86 0x25c3e187c10336 0x233406488cf0fae 0x35a45ec6210302) (w 0x42404c48cd80e6 0x2346135875502e2 0x1a22469c18d0ee5 0x66c1a3841b1186)) (q (w 0x15ec3038681116e 0x5c4468809704ae 0x1b2419782e711a6 0x1a1c345831f051a) (w 0x2c440588030d06 0x60431e867f0b86 0x23460408621117a 0x4fa469c0231015)))))) (q (q (q (q (q (w 0x52c3db811301c2 0x1a243d582ea91ab 0x1a2c1b4819b10e6 0x1b243aa814b0d0e) (w 0x202c401831f04d6 0x1c4047866d0c0e 0x234c468800b0122 0x22f40c0863d0cfe)) (q (w 0x9440540718c42 0x170c364c14b05d7 0x1c406480b1015e 0x2352038c8bd0302) (w 0x9820c0c7b70072 0xc0c17f88bd84da 0x196c00188ca91a3 0x1c419980570662))) (q (q (w 0xcac3d887fa9197 0x1f1c3d8c20b08b2 0x16642ab86650586 0x5c40ba8813031a) (w 0x235603883330862 0x63433287411025 0xccc2cc832b0862 0xe2428c48d780e2)) (q (w 0xb0c1fc86650f8a 0x1c4c29683430f9e 0x4b40fc84a10932 0x82c19588d702da) (w 0x9b413087c70b32 0x155c18182ff060a 0x10c40cd88d5018a 0xcc4199865b0872)))) (q (q (q (w 0x18743e088cb00e2 0x1f8a28cc0710666 0x16623f1c0b1015e 0x21f6199843110fa) (w 0x204c43e829d0cc9 0x9841b487c70c3a 0x5a4182826d0aae 0x244452830305fe)) (q (w 0xcc4199865b01a6 0x232c28c87dd00e2 0x1f143f88774853b 0x22dc1f147758862) (w 0xc7c149828d0b2e 0x122c28d877510de 0x10e43e0819b038e 0x3bc0dd87dd0cbe))) (q (q (w 0x196c18280810a32 0x32403883310666 0x232c3f1829d00a2 0x1f1418a87748b2f) (w 0xbf41b4883e8eeb 0x23563ee82c902a6 0x8ec4038389116d 0x146c3ba887511aa)) (q (w 0x1f040cd81c70916 0x6ec32f84390b2e 0x15dc040851901de 0x1f8c14e80510192) (w 0x1874198865b1196 0x1fea2cbc0710666 0x66c10581c70f3a 0x21f419b87c10b32))))) (q (q (q (q (w 0x10c42ab85970cca 0x20428c80ef0872 0x1f8c14e80510192 0x1c4199861d1196) (w 0x1c4199866b1026 0xc74170831e853b 0x7541b68419066f 0xbfc13682610212)) (q (w 0x25c06480570606 0xccc32d829d0f86 0x1f741a580710662 0x1f8c083814a8a33) (w 0xa743e180b10186 0x165e08481d4853b 0xc7a14ec29d0a31 0xf841658519851a))) (q (q (w 0x4240b8834b06da 0x202c401826b0eaa 0xcc404b80930c72 0xa7402e80c900e2) (w 0xa340c682ca8f3b 0x9ac02e8171063e 0x201e14e880b1006 0x59c07181230f71)) (q (w 0x95c3db81130272 0x201c04c880b00ba 0xa7402e80c90016 0x22ac33a47b78f3a) (w 0x1cbc0fc87fb025a 0x3bc0e3848d0e2a 0x52c339819b0416 0x166c33d832b08ea)))) (q (q (q (w 0x20421c84310cee 0x3243db879d0c0a 0x1c4198829d00ba 0x354069817280e3) (w 0x201e114880a8f3b 0x1edc03888a50f39 0x234c14e880700ba 0x1c614e805d0192)) (q (w 0x201c05786c90f39 0xa7402e80710162 0xa7612b880a80e3 0x1740b881230226) (w 0x1ede02982ac8d93 0xdac1b88125021d 0x15362a681d2821f 0x1ed243ec1330d05))) (q (q (w 0x21f431047b58162 0x1a0412e837090fb 0x1f0a455c0ef01f2 0x232e0ca819b03ae) (w 0x58424dc49b03f1 0x234e12b837082c3 0x43a46ac20b0cb1 0xd1c26e48d784ae)) (q (w 0x7ec24f84ed06ce 0x7ee21a843911aa 0x1f2a3d7c7af06cd 0x7ea3e5c133068e) (w 0x95c25280f90336 0x16cc25883030482 0x16bc26285b70d42 0x7ee05480b1015e))))))) (q (q (q (q (q (q (w 0x1f2e07c84350f95 0x38c09181a303a5 0x1b0246ac86d0222 0x1c40fd48d980e2) (w 0x7ee06088050182 0xc7a46dc76b0d39 0xa3416548dd8642 0xab415482510597)) (q (w 0x2386242815e91bf 0x1a32471c19b0381 0x23961ab83591112 0xd3e113834f0f41) (w 0xdba473c2af0685 0x237c18f48e984ae 0x1ebc0fc48df83f6 0x1efc10583470336))) (q (q (w 0x1ebe35f86b10d76 0x1a2c34383f91189 0x1234389872f0f5a 0x10c40f181c50926) (w 0x1aa2462c3210872 0x66c0fc48eb8f5e 0x1a8c353820b0266 0x1c541b285f10d56)) (q (w 0x714248848d09da 0x107c20d81d906e6 0x7643d448eb91d6 0xd1c0cd87a9883e) (w 0x16842d385a30b52 0x10d421c88c511d6 0x18ba462c2e700e2 0x7143d681d9083e)))) (q (q (q (w 0x13c427784950e26 0x18b4314834706ce 0xb9c46286210c4e 0x10d421c84310e0e) (w 0x1c1e15782410642 0x23aa11ec23d065d 0x16042b583471012 0x15fc2b985850b12)) (q (w 0x10d421c88df0e0e 0x1c404a84f90102 0xb9c17d82410642 0x944154828d047e) (w 0x7ec18f82ad0452 0x1b40cc87a0865f 0x7e40bb817b0092 0x11740af81650a42))) (q (q (w 0x15441b384f1090a 0x164409983470416 0x183c2fe86130c2e 0x17fc30485df0c1a) (w 0x10d421c832f0b62 0xb412086ff09f2 0x1c4154828d047a 0x12615681fb063e)) (q (w 0x1b40cc83af0f41 0x1f7c29081f9073e 0x10e427884e908ba 0x1b61058133086a) (w 0x21cc30a870b0f59 0x82c036836106e6 0x164407d80f3068e 0x183c2fe86130c2e))))) (q (q (q (q (w 0x18242ef860d0ae2 0x10d421886070bfe 0x1b6065832100e2 0x66c46187a90bf1) (w 0x17cc2fb85fb068e 0x1aa2065c0f90ade 0x123c3d681c30ea6 0x7e4250849d0e26)) (q (w 0x1684099819b0416 0x15fc35586a30d4e 0x10c406586810be2 0x189a065c0710872) (w 0x1b406585e101f2 0x8f411f82e70092 0x1bfc27c8081005a 0x8a4120832100e2))) (q (q (w 0xabc15682fb04a2 0x7ec18f82a9051a 0x129407c832e8093 0x1243ae85b309c2) (w 0x1bfc048809509f2 0x7ec064807103f6 0x197c199867e8093 0x9d4137830080db)) (q (w 0x97414c87ee8197 0x1f041a583031156 0x20543ee804d1026 0x197431087e300e2) (w 0x3ce02480c90ab6 0x58a07dc45710d9 0x3ec3e141fb809a 0x12406487e301e6)))) (q (q (q (w 0x32407d87e281e7 0x1f2c3f7423d8092 0x1f04181824104ba 0x2a403888151026) (w 0x8f430e87c30fc6 0x12407983330192 0xccc2bd40f3914a 0x55c01d423d8aee)) (q (w 0xfdc3a94157829e 0x82c199859884bb 0x9742154299919e 0x1264247852d0386) (w 0xc8414c81f9093a 0x97621c8431063e 0xb9e34283330cc9 0x1c440a813304b9))) (q (q (w 0x1f0c3e0819b0f8e 0x7e43ba885484bb 0x123424587150a36 0x66c21c87f10386) (w 0x43c17d825c865f 0x1f741a580c1012a 0x20544098133065e 0x1fa43e087c700e2)) (q (w 0x20404b87c3047a 0x7e2087c04901e6 0x13ec38a839f084a 0x71c3c68491091a) (w 0x43c3f780f9068e 0x1f043e3819b0266 0x25c3e187e91026 0x12440a80f30102)))))) (q (q (q (q (q (w 0x12603884350872 0xc0c17f801f1179 0x235400e886c81e7 0x8f624d8164821f) (w 0x3ce02480c501e5 0xdc20a0c0370281 0x104212ec01d003e 0x12743e286d707f2)) (q (w 0x7e41b983890fe2 0x21b4465836d0f86 0x1f0406284390862 0x562197c7e90532) (w 0x1f1400683f90faa 0x7c410e81eb0432 0x66c3e1810503a6 0x1c5439781f9032a))) (q (q (w 0xcbc077816508fa 0x97402f800b0066 0xd2c14c81330282 0x1f1c3f488130f82) (w 0x11421a84390862 0x205402480c50e72 0xce079806d00e2 0x1b62ad83330aad)) (q (w 0x3ce16182b90e39 0x1fa4409847b0f8d 0x2c036817d01e6 0x10d421c84310006) (w 0x1c440a8049008a 0x17a019c03305ce 0x1c402480c5101e 0x10e40b040338066)))) (q (q (q (w 0x2324278406d886a 0x131410581f881e7 0x4cc3e6847d0e2a 0x16dc25886590336) (w 0x1fd42d984a509ba 0x31402284390d42 0x124019805900a6 0xd0c16186b48283)) (q (w 0x1a6434385651056 0xd9c1b2834706e6 0x11fc24184eb0e26 0x10d421881330f9a) (w 0x3e41908049008a 0xfdc40887ae82c3 0x1f3c44681c106ca 0x11fc397848f09d6))) (q (q (w 0x10d421c843108fa 0x1e5214cc20b0336 0xa640b1817502fa 0x1acc11f82930b46) (w 0x1a4435786830ac2 0x1c421a843902c2 0x1240628739008a 0x18aa0b0c0f90642)) (q (w 0x58c0ba817d07ce 0xa4c1b384f1090a 0x154c316823f068e 0x3e40b086250c52) (w 0x1ce402284350872 0x1fca0b0c049018a 0x1e941a183f50582 0x175427784e90e26))))) (q (q (q (q (w 0x1d042fa882b06e6 0x163c3c7820b07fe 0x8fc1a3819b0502 0x17cc2fb85fb0a9e) (w 0x178c2f585ef0bc2 0x10d421881610bda 0x31439c82e900e2 0x58619080490066)) (q (w 0x1d0403682ef0d49 0x66c14985a10416 0x1aac353823f0266 0x17c4313855f0d46) (w 0x10c40b088e50d02 0x1a439c804500e2 0x30c18f82e10642 0xc0c15282510482))) (q (q (w 0x50417f83050066 0xd820a0c049018a 0xf9c1b9817501e6 0x82c3a086111056) (w 0x4cc1a382930b22 0x17f43098607047e 0x1544306860f0c2e 0x10e4218860b0bbe)) (q (w 0x1ce40228071086a 0x30c18f82e10642 0xc0c15282510482 0x31417f83050066) (w 0xc72079c1410092 0x94407981d503e2 0xc7c18182ff05c2 0x12401980c50186)))) (q (q (q (w 0x12401980c5105a 0x50609087b881e7 0x15340d080e10246 0x34c41681150222) (w 0xcc029805901e6 0x1c402480c50e72 0xcc03887268067 0x24c04785be8093)) (q (w 0xc005809881e7 0x5860be8558822b 0xb0c33987b10cf5 0x11d4218859b0ab2) (w 0xcc024833102c2 0x8fe07980c882c3 0x5842ce820b0d15 0x116c3d9845884a3))) (q (q (w 0x1b40fc8045093e 0xcc3eb84390862 0x4cc128816111b2 0x66c343406d8092) (w 0x584345868300da 0x1c92036c1610c0e 0x4f6038813d0086 0x57c0fc80ef111d)) (q (w 0x2332140c48508ba 0xa4e0ea81d10126 0x104c14cc7990851 0x7c4344830b07f2) (w 0xcc336843103b2 0x107434442e18af6 0x10a41b983f707f2 0xa04286853907b6))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c34583a705c2 0x944036887d0d06 0x12421a84390862 0xcc23a816111b2) (w 0x19d4198868480db 0xaaa0b0c06d0066 0x54e163815304de 0xcc345885508e9)) (q (w 0xb9e1c4836c84a3 0x3bc07c87ab0d02 0x58404581c70386 0x123c31e834b0cda) (w 0x11d412881f9093a 0xcc024887d0872 0x1084171831a85df 0x1f5c1c4838f083a))) (q (q (w 0x57a197c1610066 0xf941b6817501de 0x10a420783a506e6 0x127c38d83f90616) (w 0x1264296849d0dae 0x126e0f8832e871f 0x10d4218838f0d12 0x1a2c343866d02c2)) (q (w 0x9440fc863d0696 0x12443e843908ea 0x15ec17786070066 0xdcc0f8841c89c3) (w 0xfdc1fc83610d12 0xd1c1fa83f105e2 0xbbc30384e10d02 0x127c24e84ed0a26)))) (q (q (q (w 0x11d421a843903f2 0x1a0c024887d0cda 0x944019868b0d0e 0x3840a042ef8af6) (w 0x744049811101c6 0xe943b1414183a6 0x7bc10e82e103e2 0x19fc0b080710282)) (q (w 0x181c0ca82510d16 0x1a1c23a82ef0336 0xa41a742f18066 0x22405983ef014e) (w 0x1cbc2ba888d05e6 0x146c28e84670a7a 0x104c1d683af0a4e 0x19f431d81d905c2))) (q (q (w 0x6742ad86830b82 0xbbc0cd86070332 0x7f4056830b07f2 0xd2c2bd82f1071e) (w 0x19b4343868b0c7a 0x21f4218843502c2 0x11d412884390092 0xf92044c59d0066)) (q (w 0x13fc09e818f02ae 0x170c15482ad058a 0x7440628093011e 0xe3c3c1808903a6) (w 0x10d421c84310d12 0x21f433687d702c2 0xd2c34586830092 0x6542bd82510c7a))))) (q (q (q (q (w 0x11d4177819b0c0e 0x126c17880330d0e 0xbbc0cd860705e2 0x18f41a5868708ea) (w 0xb1c3aa40898066 0xc5421384128167 0x8740f8867907f2 0xc540de413d83b2)) (q (w 0x239c131415787f2 0xfc41fb841f060a 0x128424e87130a26 0x5041a3819503f2) (w 0x1c421c832f0ce2 0x19cc09986390696 0x4f423a820b0092 0x19ec2bc859b0656))) (q (q (w 0x1f5c04483310cee 0x1c6218803302c2 0x103c0cec2af1051 0x1c4c36b81750f5a) (w 0x14e429b85330502 0x19e41fc8315111a 0x10e4218813d00e2 0x4cc33b8161086a)) (q (w 0x82c2bc80490ce6 0x19ec2cd832b08ea 0x1c601980890662 0xf8c0ba86f70e99) (w 0x1fac33841bd87ce 0xd0c182884d0ea6 0x19e41d281bd055e 0x1f3c446842d07ee)))) (q (q (q (w 0x1c6c389848f0a5a 0x127c250849d0932 0x1c4302819b03f2 0x4cc2cd820b0656) (w 0xcc433986770cf6 0x1b40b084750112 0x10e421a80330092 0x8140fc40338862)) (q (w 0x1dea024c213032e 0xe9c214406d80b2 0x226136875480e3 0x1e820b0c10902e5) (w 0xfc20cbc03d007e 0x91c15041bd868e 0x94615a8556840b 0x1dba131c2b907bd))) (q (q (w 0xd02162c447056a 0xb1e22382b50e8a 0xcf2162c3bf0589 0x111c41842e18656) (w 0xbc63f3847285df 0xbce0c48185000d 0xcbe0c481850a85 0x189400680070b6d)) (q (w 0x16cc10985b68687 0xf8e10b8856871f 0x1c06a80d302d9 0x14521f7c0ed001a) (w 0xd42e644278e26 0xd0a01ac16f02da 0x441f744318022 0x11d63d3841087df)))))) (q (q (q (q (q (w 0xdd421982990821 0xa3c3cb4299874e 0x37a24cc3e507d2 0x104a06fc05100ae) (w 0x174088449b8db6 0x130c12f44e1803a 0x49c091816c89e3 0xd1c27383628a1b)) (q (w 0x149e02b80c88a2b 0x14e615b82c30cc9 0x153605880af0b6d 0x1a822dbc7731005) (w 0xd022e6c097015e 0x10e421986f904a2 0x16a418a856a84a3 0x173605885cc8bab))) (q (q (w 0x1d1a065c0cb0731 0x10e421b8433056e 0x1a6604b82fe8c73 0xc0c19bc26d066d) (w 0x173434c809703e2 0x8ec16483e68b9b 0x1c1e16186dc8db7 0x1734002809701f5)) (q (w 0x15c028838e81f7 0x1c2e07d877d0b9b 0xd0e1a182131141 0xdb238ec00b0295) (w 0xbfc46884190696 0x1c7402e8013000a 0x1892009c70b0122 0x1c2e00888a10426)))) (q (q (q (w 0xc0c18282410c71 0x244303871d85fe 0x1c96109870d008a 0x84c0ad816f0aa2) (w 0x1c9c2e6816e8e4f 0x84c45081850e4f 0x1d0607d81f303ea 0x22943a2c45701a9)) (q (w 0x22843a0813902d6 0x7cc0fa82130c02 0x322300c01301f6 0x153600280910a9a) (w 0xd0c0b781390e89 0x186c0fa81f30a9a 0x180407d821d0026 0x31438e861c8027))) (q (q (w 0x1884009804500ba 0x17f2009c6010aa6 0x4c1f1852b042a 0x11438e401381f6) (w 0xcac0ab452b82de 0x10cc30b86130416 0x185430385910426 0x3ec10985710026)) (q (w 0x14409f415783b2 0x44c001813e8a9b 0x15340b846018246 0xf8c3c286010e3b) (w 0xec41a746018bfa 0x1e401383a30742 0x28c41080a504ee 0x134c23384f70aea))))) (q (q (q (q (w 0x20415b834109be 0xe436480c90c3a 0x164c314813f005a 0x48c08581f7034a) (w 0x4b4300854d02e2 0x76421c84370866 0x16d431186190f0a 0xc5407d85fd07c6)) (q (w 0x55c2b980130c5e 0x1874048852a83ef 0x7dc0b7805d0b9a 0x55c07d85fd07c6) (w 0xa24167863083ef 0x116c36b82bf0692 0x1be41c884d909ae 0x7dc0ba818d0c56))) (q (q (w 0x186421c84370866 0x17f41f185b50c46 0x4c317831501f6 0x55c31081570ae6) (w 0x149a009c1570aa6 0xcac3c84095812a 0x25c35040fb856e 0x176c1bd86aa82af)) (q (w 0x7de1a883f907fa 0x1ad42b287070d4d 0x105420981f70b0a 0x7de0ec84390866) (w 0xafe2b483f90ac9 0xe8621c84330935 0x5c21d8c2470c71 0x840b843e38216)))) (q (q (q (w 0x9d4427449b8036 0x1082293c41d083e 0x102c1718237109e 0xf041ef452b8a4e) (w 0x15d611d82c88a9b 0x1432300c2b5067d 0x49c09180e10e3a 0x14361ba83da8247)) (q (w 0x14ee21f83a70a75 0x1c5a38ec133073d 0x1afa3a0c02b0052 0x1d163a7868b088a) (w 0x1bc61a386f10875 0x185c285871309c9 0x63430882c307be 0x13962a8860702ea))) (q (q (w 0x4c20f81b90421 0xbf23a3c2130c0a 0x534393474d804a 0xdcc272821f0e8e) (w 0xc2430280130842 0x10dc21983050c0e 0x84c10a85df0872 0x185418a860689cb)) (q (w 0x1396109857109ca 0xa4a393c1f10841 0xc1c3bc474781a6 0x161c18486888e9f) (w 0x117c33645878e9e 0x1d3e05880c888bf 0x9cc1cb83e102dd 0x2bc05880d284e7))))))) (q (q (q (q (q (q (w 0x19e23aec0c90ea7 0x196a22fc58708be 0x7423b7c5770612 0x1a842df4775835e) (w 0x4c0f886788d43 0x2c4350810703aa 0xc5418480c1015e 0x7c42c385788d43)) (q (w 0x15b408381d50026 0x15b606080af0162 0x4c0f885870cd9 0x3043da810703aa) (w 0x15b6272856d0d42 0x20fa350c7110851 0x1b6a137c2fd04de 0x1c9c295840b0726))) (q (q (w 0x171c1b1440b90ca 0x82c1a3842b0b8f 0x19c433d86770656 0x10cc336859b0ce6) (w 0xc242c046db886e 0x128c2c447118d06 0x10aa3bcc3090ad6 0x1674345820b11ba)) (q (w 0x1dee219872f0ef2 0x1df62c283090d0d 0x1de42bf85150a59 0x145621b84330612) (w 0x1dec1a384e906c5 0x1c443be85150d02 0x21941fb84370db6 0x139422f872706e6)))) (q (q (q (w 0x1a640778109060a 0x145618284e50ada 0x7540e8808f0ecd 0x1a6422f88650a2a) (w 0x117c0f8830509ca 0x145627283050d32 0x87c1f781550815 0x5a407f8109035e)) (q (w 0x3240ea81d300ba 0x5b2205c8650ed6 0xa94130456d806e 0xc2434c85e884c3) (w 0x139428a856f0bd6 0x5c2272c215060a 0x4940b845158ada 0x8d40a941298252))) (q (q (w 0x15b61ca849882a7 0x16ea2bfc2471001 0x1bf236dc0d3100e 0x8ec18d46fd878e) (w 0xd2e115834a8ef3 0x3ca1dcc35b0771 0x10fc22c40f3812e 0xbbe1df82ee88b3)) (q (w 0x22322a1c0110a85 0x10fc3fd477b887a 0xd0e38583428efb 0x21d2385c3bd1031) (w 0xcc44947838472 0xb1619982c48f1b 0xd3a11fc6ff047d 0x111c300434f81a2))))) (q (q (q (q (w 0x98e1df82628c03 0x1762086c0050219 0xc36445d9888e 0xb1e1df82c68d93) (w 0x15b2293c76b0a4d 0x10f440e456d81c2 0x17461a985d08f1f 0x147a1c8c4470721)) (q (w 0x110444e451f86a2 0xb3e1a982ce8f23 0xdea3cac00f117d 0xeec29d437b86a2) (w 0x1bc61e186f08a77 0x11ea255c4450955 0x10d41e8447b878e 0xa0610a828087a3))) (q (q (w 0x150a09ec4410279 0x111c385443581da 0x180619986008a87 0x1762385c3c70e39) (w 0xccc16345d9878a 0xcce07488c0858f 0x11ea38ec44110d1 0x10bc1e8447b887e)) (q (w 0xadc02682a087a3 0x10c23ccc331048e 0x10cc45344318c4a 0x1e8610984e50872) (w 0xf923d3c3a70c2d 0x134c3d047a98832 0x12c12482a08f5b 0x1f423d7c439086e)))) (q (q (q (w 0x18e440087b1808a 0xeb439a47c18866 0x185c309871d059a 0x1f0e30485ff0c1e) (w 0x324224808105ee 0x17fc21c8045008e 0x1ebc2c884c70b62 0x90c03487ad0972)) (q (w 0x154430380af0f82 0x11223e2c4e50426 0x17fc30787c304f6 0xffc30947c38b62) (w 0x1f416fc2df0c2e 0x181c2b884e5064a 0x84c3d084d50b22 0x1cd413b860e8f8f))) (q (q (w 0x18242d885ff0892 0x10dc21c829f0426 0x183a3e5c7ad0972 0x1f0c3e387cb04f6) (w 0x1f0412187c5053e 0x10e421b8069015e 0x1ebc2c8860709ca 0x1eb425c82130aa2)) (q (w 0x1f0e085814a84f7 0x32430680b1071e 0xbdc17a8081048e 0x1eb426384e50872) (w 0x8542ef827b0b9a 0x1f0c2ef47c58426 0xd923e3c213042a 0x113c0538119023e)))))) (q (q (q (q (q (w 0x2f401f80610406 0x1cd4192807d0176 0x11c224860f04ee 0x183412386390536) (w 0x2a4058838f0f8e 0x17fc2728439086e 0x15c427386090b62 0x11ac23385910c0e)) (q (w 0x15443d787a109be 0x9ec2e687ad0972 0xa6e10982150bbe 0x26408a87c70c19) (w 0xa6c3e080c9048e 0x1544174860709ca 0x8542ef827b0b9a 0xb4430941158426))) (q (q (w 0x45610987c5022a 0x18341bf834701f9 0x1f04058838f0f8e 0x12dc23b819f005e) (w 0x11c0428017089a 0x90c31c880104d2 0x454116822f0056 0x10cc3d7827b0b9a)) (q (w 0x177c2728439086e 0x12e42d885ff042a 0x15c43d684e7098e 0x135c10986070aa2) (w 0x14d4308402f8f42 0x914134837306ee 0xfba07ec265052e 0x128c30b41158372)))) (q (q (q (w 0x67e30a841d07ee 0xdcc29a86110702 0x1cbc2c886070866 0x994009829709aa) (w 0x177c3d0802f0c0a 0x183a116c213042a 0x14d430882c50f4e 0x177c2728265052e)) (q (w 0x84c303822d042a 0x184c3bd8614845f 0xe9c30882658712 0x185c38e832b0c1e) (w 0x183426a872f0b22 0x1e8426b802b01fa 0x10e410a85df09ca 0x8bc30385710aa2))) (q (q (w 0x1814009821f0402 0x173207ec213005e 0x154410a85df0e4a 0x98c308422f8426) (w 0x8b407e8175031a 0x154410a85df0866 0x84c3d084d908b6 0x23403e80a281fb)) (q (w 0x65c2318735023e 0x16c42ff80010892 0x601e80410c12 0x36c118832505bd) (w 0x284053806b023e 0xfc025800100f2 0x139403380650082 0x15c430485b10bfe))))) (q (q (q (q (w 0x13542c886070aa2 0xbc26f846708c2 0x63430883df01fa 0x116c219843702ea) (w 0xd0c0d287a109b2 0x8542ef8189030a 0x52438b40018426 0x2ec05c83250652)) (q (w 0x183a01ec0ab00f2 0xf4224403f8756 0x93c31c804700c2 0xa401f844f095e) (w 0x13941af8001004e 0x15c430485b10bfe 0x11ac2c886070aa2 0xf7407e802f09be))) (q (q (w 0x5d421b818d0c22 0x10cc3d084d908b6 0x6240c28343034a 0x610982150bbe) (w 0x43068375033d 0x63430883df06e6 0x177c21b843302ea 0x116c2c88607042a)) (q (w 0x1e8426a872f09b2 0x84c01786050026 0x1c741d3860e8003 0x164430384390c2e) (w 0x99408940278426 0xe941f2813f0006 0x84438e832b01c6 0x5c40b785090c2e)))) (q (q (q (w 0x8040138611045e 0x18140098001043e 0x8542ef8439005e 0x1cbc10985910c0e) (w 0xd8a000c7a109aa 0x3bc3068027868e 0xf940b883730712 0x183c1d38611031a)) (q (w 0x139c21b877b0c2a 0x1e8426a872f0f5a 0x8542ef80010e1a 0x1c741d2820b0656) (w 0x164430384390c2e 0x610986130426 0x22ea014c785043d 0x1ecc3018171031a))) (q (q (w 0x410982150bbe 0x410988b8805f 0x941b488b6807f 0x154416186068083) (w 0x1041f4804b8c22 0x180c00082af0556 0xbe0178213007e 0x177c017818d0095)) (q (w 0xbe0008213042a 0x401788a30c0d 0x1632000c213042a 0xf9c1ac815507de) (w 0xcac1e9402f87d2 0x17e420a85fb0a4a 0x10e421981d903e2 0xfe00084e5042a)))))))) (q (q (q (q (q (q (q (w 0x12e21c843310cd 0xfc10f82010bf6 0xdcc27285eb0b1e 0x8541f383a507d2) (w 0x144458403f855e 0x15a2030c76901fe 0x166203ec66b056e 0x12a046c54b056e)) (q (w 0x1f404680a78416 0x53c09f40b989ca 0x1bfc18d88648177 0x8d411d80390732) (w 0x3f60a78797027e 0xfbc0f5821f0372 0x5bc0948109029e 0x47e1ac800102e2))) (q (q (w 0x1a1a094c4e706c9 0x52621b8363068e 0x13a439788dd0859 0x3bc08486810292) (w 0x167410580010866 0x2ec0b641498d16 0x30c02886830292 0xfc40180b9023e)) (q (w 0xfa41f38373074a 0x1394053403f855e 0x5b428a80ba814f 0x7bc0f583ee8173) (w 0x52611a8796823f 0x202a0cfc08f1035 0x1262059c8030166 0x132c276836506e6)))) (q (q (q (w 0x3bc21c843705f2 0x8b60b7813902e2 0x126426983730251 0x10cc116866d0682) (w 0x5c40778439086e 0x19da094c16f0272 0xdcc2738363068e 0x19b41a0849909a6)) (q (w 0x10cc09482470ce6 0xfc2728439086e 0x5bc09c817101de 0x107c3bc82c88253) (w 0x8b63b183e70e3e 0xfbc0dc849901fa 0x72c10f81290d1a 0x5c408487690102))) (q (q (w 0x3f60b781390002 0x87c094c1ad03a5 0x8be08f83ef0397 0x437f80fd0191) (w 0x142441a876281fb 0x1da40b780e9029e 0x170a11ac1710212 0x20404784a50afe)) (q (w 0x41c07e80c9047e 0x139421981710212 0x12a207ec03f0002 0x1e441d683ff05a2) (w 0x17cc2fb80a70416 0x134c26382f70bf6 0x1f041a082430492 0xb42a785eb0b1e))))) (q (q (q (q (w 0x17a406480810b92 0x3f42d685ed0bc6 0x139410a84390866 0x3f600086ff007e) (w 0x166405383a50459 0x87c0dc866b0cba 0x8d4084811f07de 0x179c32f81710ed2)) (q (w 0x410a86ff01fa 0x8d401c813e814f 0x3f6053800102de 0x7640f884150bf1) (w 0x5341f2821f06e6 0x854219813b029e 0x17ea09dc00109ca 0x17e2116c3a50e3a))) (q (q (w 0x1ec0cb8865041a 0x2f405f83f700f2 0x8042fd832b0f22 0x8ec148831b02b2) (w 0xf9c38f83730592 0x16b4000822d07ca 0x11ac2b785e30bda 0x1ebc26b86d709be)) (q (w 0x13941a084d30972 0x179c2f584390866 0xfc10a854f0bd2 0x16340f581ca80f3) (w 0x1e411683e5024a 0x2a401f80010872 0x30410a858f0bd6 0x4ee01c813a817f)))) (q (q (q (w 0x5660f781eb0b19 0x405f807903aa 0x4ec060858f0152 0x13941a084d70dae) (w 0x17ac21c803f0866 0x115c2d74079842a 0x30403c801303aa 0x29c07e82150002)) (q (w 0xf9436b87f680f3 0x17e41a0822d09ae 0x10e421981d903e2 0x163c01f800109ca) (w 0x227c3c840a7842a 0x10e427282010bf6 0x17ea05fc2150bf2 0x103c10a85f9113e))) (q (q (w 0x13941a084d70dae 0x17ac21c803f0866 0x8b207ec2150bf2 0x44209dc439042a) (w 0x65e44d81a3000a 0xe540e5c141035a 0xf941b980fd0712 0x17ac053821f0276)) (q (w 0x854000803f0b1e 0x8bc04b80b2807f 0x41c08482350ed2 0x8d410880eb02e2) (w 0xd641ad83e48167 0x47c059821e81fb 0x1e401f823501fa 0x314094403f8002)))))) (q (q (q (q (q (w 0xfc00081eb043e 0x23443bc840a80f3 0x7c406180c50592 0xf9438f81090732) (w 0xbc0a6815502da 0x15c02e8001042a 0x3f403c83ef007e 0x2ce1a58370805f)) (q (w 0x1c7c199825f0212 0x8361cc85348277 0x8b633582470d55 0x8dc069807f00ed) (w 0x4240e4820d0466 0x4c0f8813b0172 0xbc10f80c3018a 0x3f4000807907de))) (q (q (w 0xfc028805700ba 0x3840f787b8805f 0xbe000802f01c6 0x29c03cc0c503a9) (w 0x2e60178001007e 0x87c10a80bf0b1d 0x1c2408840bf814e 0x2fc10880e102aa)) (q (w 0x87c00e80c50252 0xbc2f580a70172 0xbe01f8001042a 0x227201fc1490731) (w 0x149a053c4390866 0x1e40b840b98212 0x91c3e040b98172 0x4a604b88d0817f)))) (q (q (q (w 0x1da428481150171 0x7c420688db106a 0x401782150f1a 0x4ee10a878c822b) (w 0x2e420581b9112d 0x7c441a80c3018a 0x401781150276 0x45601c80348173)) (q (w 0x52621c84370ea1 0x7261b684c30735 0x7540f7820d8696 0x8be00080b9005e) (w 0x8bc00d808f01a9 0x1d640b8816d0a2a 0x91c336422f8002 0x156c39082b90542))) (q (q (w 0x85421c843704a2 0x1c4c009804509ca 0x105428d85250972 0x764272843306ea) (w 0xfec36b81f6846b 0xb1c36f84d704ee 0x198415c86810682 0x190c2af86a30d4e)) (q (w 0x139421c8433046a 0x7de0ec8045005e 0x12e426986f90d11 0x159c15c82470542) (w 0x7dc33486a90cf2 0x2e42728439086e 0x1a120fbc013008a 0x19d435282470c72))))) (q (q (q (q (w 0x4c0fb85630cca 0xbc272814300ba 0x7de0b88045045e 0x1a742ae87070cfd) (w 0x47c2be86950d1a 0x421c81d903ee 0x1e411780b9005e 0xd8203cc1710002)) (q (w 0x13ac37082f507d6 0xa8425d86d70992 0x1a1c33682b9048e 0x1b442ad87210d12) (w 0x139410a8439086e 0x2fc33a411f808a 0x427280c1012e 0x10cc2bf40bf856e))) (q (q (w 0x420fbc2b50183 0xdd435f422f833e 0x81433a42358d56 0x81621c84370cca) (w 0x8fe21b84330dd9 0x156c15c88030cb9 0x155a124c2af0487 0x93e15a82c31006)) (q (w 0x14e2124c2af0492 0x92434285631006 0x1cea124c02f055e 0x812128c08f015e) (w 0x2bc06488d1008a 0x1a94083808f04a2 0x12e400080790212 0xbc342834109a6)))) (q (q (q (w 0x92421c843309ca 0x1d4c05f80c8840b 0x42435281070cca 0x9462b186850002) (w 0xab436586ff0ea9 0x9440b7825f8072 0x814259800f00a2 0x1e40848107005e)) (q (w 0x23c3d142058002 0x201c0b7825f01a6 0x1e4084810700ba 0x23c46842518002) (w 0xbd416684ac84c7 0x13342388687002e 0x13bc158809d097e 0x91c11f83650292))) (q (q (w 0x1a042bd865d0cda 0x1b442e0863b0cfa 0x10e421b84330d12 0x1d6a00bc06909ca) (w 0x1f04330409d886e 0x139c04e855f015e 0x10e4219834109a6 0x82c1fc8790847f)) (q (w 0x9a6272843904cb 0x198a13bc6a70d56 0x91c1b18667068e 0x10dc11f827706ea) (w 0x13941a084d309ce 0x1f0211fc4390866 0x19a42b382470e86 0x5c005823f0d52))))))) (q (q (q (q (w 0x814128810704c6 0x1e407780010212 0x8fe12484e50172 0xd1c14f8279076d) (w 0x115433b804709fa 0x7940a382cf069e 0x92c1b183df07b2 0xdd404e86dd048a)) (q (w 0x19e42ac82890dc2 0x19bc2bc86710cb6 0x1b5c11f85bd0c6e 0x135c25c84e708b6) (w 0x5c1a084d309b2 0x10dc219806904c6 0x3bc05c84e50872 0x403c8109020e))) (q (q (w 0x5e12882050492 0x1144256828b0079 0x16fc33b802d07f6 0x1d4c37f403d86aa) (w 0x4240838128808f 0x914125803c80d3 0x60c0f480690cb6 0x11542368487092e)) (q (w 0x51c08d81a901b6 0x1b1c1ef83d9082a 0x116c36b809d0d8a 0xd5423584b909ce) (w 0x137c26984d909ae 0x10dc21983410956 0x84c27282150872 0xdd4000810701de)))) (q (q (q (w 0x41c094866c807b 0x14402341838212 0x41c2528671001e 0x7a600080790212) (w 0x7a401e81290cf1 0x42408380b90306 0x814124800100f2 0x1d7201ec01704a2)) (q (w 0x3c02880c10102 0x1aa426886690d12 0x4084810709ca 0x114404282f68307) (w 0x16ec06d83eb005a 0x46c0d485770cce 0x91c1268355028e 0xf6420a86c50d8e))) (q (w 0x274370836307be 0x10e421b843306ea 0x116c26984e7098e 0x9dc26b86d709b2) (w 0x139421c84330682 0x4084810701de 0x5b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12214329403),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,14429921343),(10,80273610948624),(11,6494042124698884988957),(19,108203104102101054196080678),(20,1116996073896149165),(22,2297214980856094783930500575583199406605164573),(23,132502962823227),(25,95),(26,7158129430352400441490),(30,6494042091163780341789),(31,9150652541780165492904),(32,128106460790951),(35,7932973750639339356294),(36,11585118260682304167978),(37,37782916796574629567627293),(48,824255500577505449),(52,968387181864673447),(54,127007553347719),(55,111838108835827811588161620),(56,114852675792886373922201660),(60,792729752825225275),(62,113258019954769),(68,1035947225669755014),(70,113256207884316),(74,118209245298823),(78,108203325476538536287526950),(83,37783211944479808920453149),(89,15503769766),(92,136901009334331),(93,15906201738),(95,4868152196621988501971759696142353),(96,255044967790932805512935759894),(101,9150634525731381903510),(103,3936251688831021646868733900778557884997058589),(105,873790146729820294),(106,873792345753075846),(107,873796743799586950),(108,124804368777350),(109,14905419600110310195234),(110,873793445264703622),(111,873797845257437327),(118,107214464712872),(121,100615448510550),(125,2535600817008393658009086796701713),(126,16175112368),(129,571997214079711165617330774162),(134,15503646855),(135,8486326528305781686415),(136,1035923583082487942),(137,1035927981128999046),(138,7158129430351393734795),(143,5030607098806493167216502879281211),(145,12416573609),(148,1035946125621125254),(149,75264487744119319828267208),(155,2028384577127457100133599765872650),(157,131953072791611),(158,40047334266768899632739969117163536409),(159,11544125578),(160,1035929081647349934),(164,257522661258232982507863982102),(165,96218408665226),(169,132505044328590),(171,968374534997622918),(172,833266548055834670),(176,1040432130981970062),(192,8486322025256245641350),(193,41210246479040236093967108297791627323),(203,69520023853918002529812648),(206,132502963167313),(207,101167352160403),(209,12081062034),(222,13651113095330943262770),(228,9150666051479267508390),(229,8486353555403318870184),(251,279805582297415733729370300438),(253,747749032103273901555815071761),(255,316945898985363894149721702426),(258,792729749201346619),(262,1117024664486740134),(278,1035941172315086919),(279,8412544060559849750675),(280,14942313105852063088706),(282,1117019159747502185),(286,2231218579102619369014243191209998),(289,936844937344581713),(292,792729747120971835),(295,936844937344589905),(296,932341891633504315),(298,1085494518957662409),(301,95663820357678),(302,127008760782983),(303,69520872404140442883547270),(304,8486443636193032790150),(306,309521584070576449057320296477),(308,37783396492990287110955037),(311,8597218685024632160450),(313,70428415436174596618125454),(318,1486230763086635018),(319,13355938164155175641165),(320,8782738975628045114824239985582122),(321,316950433269001833483577524284),(329,873799495061913738),(332,2535600817008984079946625629782072),(334,127008023109807),(351,8121131024),(357,131956228104392),(361,1522263958689046546),(362,194620672491619),(368,106390195055573523063570461),(371,1121528813870399654),(373,113811198894215),(375,13577312604388730871887),(376,316945898985363894700081561642),(377,1026919682966675591),(407,68915929865480813361356946),(411,136354006098074),(417,819754099772031039),(420,13872496542762679066649),(421,227),(445,2454431560583041301546289728946210),(446,8486331036855090684078),(450,7627077366491404415415201427030088),(451,13282196226605859799080),(453,132506655072457),(456,279807698323468965197577060369),(459,1080992019110232232),(460,1117020816129196200),(464,36574286124867380446748728),(472,255044967790932804962105827342),(476,15906611372),(488,2535600816706752643054070257090622),(490,594263811852939152037400739902),(497,1040428282691043463),(503,8412526042313250930856),(505,13651153631026661179442),(513,113261912383542),(514,127008023109779),(515,13724936103172250435636),(531,3039585),(536,98967590600762),(538,1026919683100868776),(541,1909596618132013118),(548,14351864145614343323654),(549,1035945575932084358),(551,14315123789751604543522),(552,14942159955973048975366),(553,15089733908562725388294),(554,15089887040847405711394),(555,14429773959),(556,13577366650333239574576),(557,3481969),(558,3547451),(559,16644751449),(560,3547409),(562,3514649),(563,3547417),(564,3514653),(567,14647165183078376472610),(569,1945625415150977086),(570,316949224343263289145656016946),(572,316947713149072761414828572734),(573,2535581007247054731934273276076046),(576,1364661063220183102),(578,3547439),(580,114852675792881974466011165),(581,3383607),(583,3449143),(586,3547447),(588,132506721845420),(589,96768768532615),(594,1035908187906162790),(595,3187043),(598,15052993570294320398402),(600,80273610948722),(601,1080944184179867760),(606,3481935),(607,3514703),(608,3187027),(609,127008761258150),(610,80273610948636),(611,3383639),(612,3449175),(614,3514711),(616,1116972981198831736),(621,3023201),(622,80273610948714),(624,1035941725024346255),(626,5973205051),(627,3383655),(629,3449191),(630,3481959),(632,69823804974949734867583110),(633,13318999627365622546498),(635,3383659),(636,127008023109774),(637,3481963),(639,136355079839911),(643,16107552879),(644,103915594293390),(646,911162559004888583535338512432),(647,747749033136291575730863915022),(648,3039535),(649,3449203),(650,96768768655499),(652,14027432090),(655,2535600816102142132265419658395682),(656,94905289007684416478355482),(659,9187577558973266985127),(660,13960339527),(661,75264487744119317680521383),(663,1715941834155081790),(664,968369587530227758),(668,1080977166776803345),(669,37783101309060161110409278),(670,3383667),(671,316950433269060387975448985662),(672,1891582219622531134),(673,13577312604388663763017),(674,1927611016641495102),(675,1085489020191482032),(678,111225898279992691584794671),(682,2596457948433448329080305776836656),(694,136905372336297),(698,117112015798472),(707,16643727447),(715,1040432681274695830),(729,819735405792378934),(731,131955691217071),(732,8892357580805304344770),(733,927821796849270862),(735,963850593868234838),(737,80273610948704),(739,14056914437307206746150),(744,2535581007851665260734022372622370),(746,136345952133148),(748,111225787599529900205940815),(750,98967590600828),(768,1585329197751697487),(800,14429634631),(802,127008760471591),(808,127008090284167),(810,108206830817283553666850914),(812,80273610948732),(844,14497276087),(848,13688060632172052971580),(864,95665095704625),(865,126457662546031),(867,1612349146718330915),(868,64987400589598832329089163),(869,13893181582),(870,131956831797359),(871,2941231),(872,1117019159009239136),(873,136354877718617),(874,136355548889177),(875,3449209),(876,3088753),(877,6457112607209724887118),(879,316949224343182218854134317112),(880,13872496542763753201752),(881,1860057022230937662),(882,38386042693122816755359914631568482326),(883,316949224343240765649289986104),(884,38689684948265196768067646),(885,38689684948265196499632190),(887,1080990361252012113),(888,316947410622438425180156444710),(889,1697927435645599806),(890,74962256293719262833090758),(891,747749032988717620942231429162),(892,12987016787982040104977),(893,131956831281259),(894,91277847263391892245962766),(895,118209782169742),(896,114363102224523),(897,132506722082992),(898,118211527385238),(900,1121528814205984944),(901,13355929156955920621615),(902,819733752497750062),(903,657604169671082030),(904,7114268759),(905,3514721),(906,3416379),(907,2028448957264014187371642338213922),(908,127008023118031),(909,3481903),(910,37782916796577929243353117),(911,132506990485680),(912,78621524475950),(913,1040449725315375251),(915,136904768684215),(916,316945898985363892500789870614),(917,792729753295634571),(918,2892119),(919,3416445),(920,98967925784622),(921,113811266068650),(922,14315123807345938333762),(923,96217603424395),(924,14430003350),(925,113811198787734),(926,132503769120943),(927,153522700935644899692954042390),(928,16617053857904990317674203731435069449),(930,2031745),(931,7158165463545855164550),(932,1121524408642306150),(933,97315101474862),(934,118761685573767),(935,10067493003),(937,106663836344454),(938,1035945575462789254),(939,1044962120432017583),(940,15503745190),(943,1035945575864721494),(944,63228831621216),(945,74962293209726508034556072),(946,16107036775),(947,16443138194),(948,100617059377294),(949,16711983288),(950,132505715417264),(951,963883576465236046),(952,11677851744),(953,16107872465),(954,1103483076057931942),(955,2596448044913134032524009166798896),(957,14020088512500852293692),(958,14020088508102268911676),(959,932341891634151559),(960,101167351947411),(961,136905372664009),(962,136351858475181),(963,132506721845357),(964,1085469226834428073),(965,3039601),(966,16107552814),(967,309521584070634995852476137528),(968,37783211944483109133058077),(969,15200693644016407478328),(970,1026940025945243787),(971,15906472108),(972,826977195503139602116999766033),(973,132506990739631),(974,7158124910807975280774),(975,136904768684244),(978,3416435),(980,9187564045974489211056),(981,136345884762167),(984,10334953487),(986,10402971744),(987,13893157003),(989,1085468677347049641),(990,16174743721),(991,1116988373153439787),(993,1040427730720604295),(996,106390195037559124554080336),(1000,10335928343),(1001,108202919603130169624551471),(1004,13023977843318680387640),(1005,1666466560019808306),(1007,3416427),(1008,2974007),(1010,103366375375017),(1014,783688464079659054),(1020,11437733460926311882774),(1022,113810661916807),(1023,8412710712439907877058),(1024,38689205292383034577305622),(1025,13960339631),(1026,118211392749703),(1027,13893132463),(1029,13893157039),(1030,1035929630799093894),(1035,977398780709625990),(1039,38689684948265196768133182),(1041,13356005721448725102666),(1042,1121528813870252208),(1043,118761685827719),(1044,132505111232617),(1046,127008023109782),(1047,114363102093451),(1049,106390195037559124554121241),(1050,136901815623856),(1051,1873567821113049150),(1052,316950433047640904598794256413),(1053,15200693646216236204092),(1054,316945898985363894700081561626),(1055,8486475169637231820994),(1056,7600842241334185615406),(1057,8486331036855090659496),(1058,136904768684201),(1059,108203325476542386793103430),(1060,70126220951341723301773506),(1061,1040455772629418119),(1062,1121530463808970968),(1064,14020628948305098539068),(1065,9187564043226314367183),(1068,12349472829),(1069,132506990280809),(1070,127008090284239),(1071,13208620918393929523298),(1072,15200693644017212915800),(1073,6774859662702074282938582587539535),(1074,136905573990583),(1077,8560329705972183711912),(1078,100616455241874),(1079,9187505488733838868674),(1080,70126220951343373106135234),(1083,1121521666038046921),(1084,127008761233513),(1085,13208918155969268596774),(1087,114363102445743),(1088,13614273640482575417424),(1089,106390195001530327535157265),(1090,2596428236965589709277856065257489),(1091,136904768422005),(1092,1044962122311327951),(1093,9187564044322335940742),(1095,101167352037427),(1096,1121528813870399686),(1098,7464357575967281715630185443098670),(1099,16443449524),(1100,1121523865128206516),(1101,101167352152230),(1106,14429610126),(1108,113812742463627),(1110,13960339595),(1111,1802387),(1112,792729753228722314),(1113,15532735037343984844888),(1114,132502896558222),(1115,1049465169229701254),(1123,96218677100583),(1126,873796744135131270),(1128,1035946125620854918),(1129,1040455773166624934),(1130,8486326528305781686406),(1131,69823804979453883109982342),(1133,15369437304),(1136,130870278536229392593797158),(1137,93695994050526330485137446),(1138,125908511481958),(1140,1044962121573064870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253949,get4 s2253949 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253949 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52404087b50191 0x1a0432e811f048e 0xba40c1802d0da2 0x42407784e5007a) (w 0x403c81070172 0x5c12882050492 0x91c034859a802f 0xd0426984e7013a)) (q (w 0x16a42d085990b3a 0x9241028251002e 0x2e427284390866 0x403c810901de) (w 0x5e10a802f0f1a 0xdaa017c3cf0275 0x1dec2fb403d8696 0x135420e872f0bf2))) (q (q (w 0xcac3c8833d07ee 0x139421c84330416 0x63c000815906e6 0x5c2f5802f0bea) (w 0xbc3a582150b1e 0x2252017c215002e 0x5c0ba84370866 0x1fb4440802f042a)) (q (w 0x139421c84330bea 0xe2420e402f842a 0x17dc13485f900d3 0x10e4105879107ee) (w 0x163c2f5802f09ca 0xbc1e7874b042a 0x87410a80170bd6 0x21042f4402f802e)))) (q (q (q (w 0x75414985310f2a 0xd8c1b080ef0482 0x21941b985f3068e 0x17dc13485f9083a) (w 0xcf41fb84d309ce 0x17ec105832b014e 0x139421c84370866 0x179401785f10bde)) (q (w 0x63c0ac858f0bd6 0x1e3410a80170002 0x41c069402f842a 0x24c3ce40798526) (w 0x93c0174085811e 0x6e420e409d855e 0x156c15c865c8173 0x47e0f581ce8237))) (q (q (w 0x2741578243005d 0x10740d781d2813b 0x51e45985048277 0x52635383750d75) (w 0xbcc00680110f39 0x5660c2818901da 0x10dc219814707bd 0x27400b817509ca)) (q (w 0x3400884a4828f 0x60e0c4818505e6 0x139421b84330eed 0x6a604e801702ea) (w 0x73e34681eb0305 0x13420f4c1eb0021 0x1a74003800d0022 0x6140f581f1040b))))) (q (q (q (q (w 0x13c41b84127824e 0x5c09380008427 0xc2254127805e 0x2143c0873a847f) (w 0x216403805d00f2 0xec18f82950085 0x1a8c1d383908077 0x10dc2af86810d56)) (q (w 0x5c0ba84e50872 0x2c40c2803a8087 0xee00b802f00a2 0xe5c18d85b70425) (w 0x1d9c432841d04ea 0xd2c01d816703a2 0x62437f800b0006 0x5c02880b1024e))) (q (q (w 0xee000802f079e 0x1aa4060844b0cd1 0x116c1ef83730eae 0x20041a0824109b2) (w 0x20401d86790d12 0x14405886ff0192 0x10e421b84330006 0x5c0ba800109ca)) (q (w 0x134201dc09d005e 0x1a7411780790012 0x1df419585c28183 0x1164281872f0416) (w 0x2740ba865909ba 0x8bc03c8009098a 0x49c01d80c10ed6 0x5c01781850312)))) (q (q (q (w 0x3cc39c403b8002 0x1d3a060c0090b7e 0x10d2079c02f00a2 0x4240eb836d06ae) (w 0x6a41b98375039e 0x61401d800103b2 0x49e00b802f0312 0x1e40b487810191)) (q (w 0x4076812703aa 0x5c0178189030a 0x131401685c2824f 0x1e408388070182) (w 0x49c0f5819f03aa 0xec04e800101e6 0x1edc333402d805e 0x91c1b186db07d6))) (q (q (w 0x3bc049808f086e 0xbdc2738001005e 0x140426382f90482 0x139421c802d0102) (w 0x1a02060c03b028e 0x424060855f0df2 0x142c3898001005e 0x1b42060c4e50872)) (q (w 0x3041ba855f0df2 0x139421c850b0e26 0xbc084803b081a 0x116435140c18002) (w 0xf7c206823506ea 0x5d421b84330182 0x5c084803b013a 0x19b2060c001005e)))))) (q (q (q (q (q (w 0xf7c28587130df2 0x3042ac867106ea 0x10e421b84330212 0xec04e817509ca) (w 0xbc000802d012e 0xfe433d40c1802e 0x97c33340f38cee 0x1a9c028824702e6)) (q (w 0x97c0b941278962 0xfe432c870f045a 0x10e407982f9024e 0x20401784e5042a) (w 0xb404b8093011e 0xec0a380c10002 0x5d41ef8501098e 0x10cc21b809d002e))) (q (q (w 0x62420683cf041a 0x30401d8017005e 0xb41ba8042805b 0x624060820d0076) (w 0x5c1e7803b081a 0x1dcc18d402d805e 0x84c43288030077 0x6bc1a584c30392)) (q (w 0x7ac01c81d10dfe 0xc028800d02e6 0x7ac17940438212 0x63434a84b300f2) (w 0x2740f48292813b 0x6140c486950086 0x40848759031a 0x10e016802f002e)))) (q (q (q (w 0x5640f580b10109 0xb40c6869500ba 0x2760008017005e 0x1bfc06480930895) (w 0x10c000805d013a 0x2fc342409d805e 0x10c35285630192 0xbc0c6809d0cca)) (q (w 0x144021c02d002e 0x68408f409d805e 0x12cc04780bf8022 0x274021805702d2) (w 0x1a540c481850002 0xb400b802f031a 0x31c05f84b28087 0x6240c2805702d2))) (q (q (w 0x12ca04ec18d0d2a 0xb40c68043015e 0x1e205fc017005e 0x7ac05f80050012) (w 0x1a54000809d02b2 0xb400b802f031a 0x602180b10086 0x260b884ff0555)) (q (w 0xe8200bc1910fc9 0x10a2016c3150656 0x10cc1d383470b8e 0x4406c402f886e) (w 0x10e1ab8007001a 0x3403cc01101a5 0xfe435a409d81da 0x1e2c1ed40bf8d72))))) (q (q (q (q (w 0x10cc1a3837507e2 0x16c3bf40c1886e 0x7d40c4821e818f 0x47e1ba841081e7) (w 0x220a093c0250555 0x11620a3c4390866 0x136c22c416988b6 0x73e21984748353)) (q (w 0x7a621c84331065 0xc0c39c826d0ffd 0x6c0ea420d85fe 0xdd40174215803a) (w 0xfc24c402f87f2 0x8be08481d0807f 0x90e21e852f0ef5 0x1082122c8990e4d))) (q (q (w 0x66c0e14249912e 0x93635083f08497 0x1372004c05d0011 0x1a44008800d000e) (w 0x4400380d4849f 0xf2c1e386a284a3 0x98e00085e084bf 0xe24435426984b6)) (q (w 0xfc4288815e84ef 0x9ee1b9888684f3 0xa2600082170bf9 0x3e438587e10381) (w 0xa2e0cd8217068e 0xe1c14282d909e5 0xfd41f88267023a 0x57c1b183670746)))) (q (q (q (w 0xf2c1a381330516 0x124427d84ed0e36 0x66c0e0848d0f4a 0x145208ec21701f2) (w 0x170a06ec0dd0226 0x57e0068011000e 0x238a133c4450dd5 0x4fc0b7428b8002)) (q (w 0x57a148c003003a 0x1c252415f8cfe 0xa56346800d0022 0x10ea14dc8e108e5) (w 0x20f214fc001087e 0x7c40e842b18002 0xb1e20080da858b 0xb361ae83590835))) (q (q (w 0xb3e1e683c70cc5 0xa82168c0010c39 0x155216fc2470792 0x1042174c43f0572) (w 0xc8c11842f38de6 0xc9c19184ac864b 0xc9619383248653 0x1152085c10b1095)) (q (w 0xe7a0eec1e103ba 0xeec2aa41e189f6 0xd3e02a816e8667 0x196a1aac42707e1) (w 0x53c24c435d9006 0x78414f437f8e12 0xd8a1c0c3bb074e 0xdcc3c3437b86f6))))))) (q (q (q (q (q (q (w 0xe3e1578802870f 0x166c19582b70dd1 0xe86077816c8737 0x5c409680ef0e7d) (w 0xa7a1d5c00102de 0xeec33943b788b6 0x1ba21e9c18d0cea 0xcc33682c30656)) (q (w 0x42cd83dd887e 0x187c0c686750ab2 0xda440543d387a6 0xfee1e2867287d7) (w 0x123c05e809b0515 0x128424e80a908d2 0x3bc04081f90192 0x5bc0b883ab025a))) (q (q (w 0x82c1fd865b00ba 0x19b42cd85790656 0x181433b819b0002 0xd7204dc3d30c3e) (w 0xcac37482af056e 0x19b42ac859b0882 0x26c30f80010066 0x2f619088508137)) (q (w 0x6ae0d681ab0e79 0x101a1aec12d0741 0xef416a42d985b2 0x1140b743ab8776) (w 0x81e103844e87a7 0xb2e36582cb0551 0x166a04dc09b0cf5 0x4cc17843fb8416)))) (q (q (q (w 0x19cc178c001078e 0x66c019866d0882 0x181430f83fb0cee 0x26e33d809b0bd2) (w 0xb541f882d907e9 0x113c22a84a70a2e 0xb4e03582d285b3 0x36c16a83fd07e1)) (q (w 0x5d40b143fb89c6 0x145424d88cc87fb 0x101e084859703a2 0x14aa205c3470701) (w 0x22c2213c527035e 0x6c40e8444b8a2a 0x3fc44d444d835a 0xe240c6884281ff))) (q (q (w 0x1d94351444f83e2 0xf1433344598df6 0xadc33444638d5e 0x11a619e833f060e) (w 0x11ae12386f10d61 0x1c221f1c05b07c5 0x159a0a8c15502a2 0x11a6234833d060e)) (q (w 0x11b61e283bb0cc9 0x11c62d4808d0f91 0xcac35f807d0f91 0x158a234c46908e2) (w 0x11c629c8557056a 0x11d616183c10dd1 0xcf416183070d6d 0x33c0a34477867e))))) (q (q (q (q (w 0x10fc34240cf8656 0x3b40068250890f 0x1aec23586a884a3 0x416082889a88d7) (w 0xdaa24bc3890841 0x226a115c22b0452 0x1efc3584125824a 0x12860cd82b0893b)) (q (w 0x3400380110965 0xf940aa84988023 0x12960aa83e48947 0x9a235c46b0cd1) (w 0xe6c33d44a781f2 0x47c317439b8ab2 0x1ae2254c6270c56 0x11ea255c4470882))) (q (q (w 0x19742ad811b009a 0x38c073819288f7 0x8f6099823c8327 0x42144c28904d1) (w 0xc5433440118d2a 0xc5431744af8aee 0x159c18a85488963 0xcf419f84af056e)) (q (w 0x162418a86be896f 0x12c625885728973 0x19aa25dc32b0b51 0x1692261c5990656) (w 0x19ea265c6b90656 0x1afa268c5890612 0x113444d44bb8976 0x10d646d843489b7)))) (q (q (q (w 0x2342272c3c70d65 0x13a60ea8303004a 0xdaa277c2b50dd5 0x87a20bc2fd082e) (w 0xc02252c18f094a 0x4ec12244f18dea 0xadc2b244f383e2 0xcdc17f44fd8cce)) (q (w 0x21b40eb80750606 0x75e1b483e880eb 0xcde35c878f0d69 0x13c612b88e509e1) (w 0x13fe31881330d65 0x1ac424e840b0d6d 0x18bc35f86bb0d52 0x12761af84f08817))) (q (q (w 0x21b4087812711a9 0x4160718104821f 0x87a093c4bb103d 0xcdc35b43fd87fa) (w 0x158c15f86e0866f 0x1e215fc5670dde 0x1e00680ed000e 0xc7203cc6e30f25)) (q (w 0x3b617f830304da 0x1262136c37500f1 0xc0e0708191071a 0xc7601182fb102d) (w 0x1abc35882650b45 0x9961e384e50c52 0x20d21c6c3890e4d 0x159a272c1930372)))))) (q (q (q (q (q (w 0x11d635b84bb08ea 0x13c63b5852b1135 0xdd4161817d0a99 0x65e0cb88428a07) (w 0x1ad435680bf0379 0x1c61fc8070837b 0x1a9435586a70d46 0x142e0be88848a0b)) (q (w 0x196a288c3a70a7d 0x1b8c26984690736 0xafc16184ca8737 0x1b8c28d881f0dd6) (w 0x166c1ee867a857f 0xafc18385590cea 0x25c27443dd881a 0x13a607087ba88d3))) (q (q (w 0x13cc17182fb0635 0xe2403488910716 0x1d1a1c5c34b071a 0xaa415380530452) (w 0xabc19088af054f 0x9941cd86eb103e 0xe6e1c5810d08be 0xff624281ad07f9)) (q (w 0x12dc00584df0346 0x13ce022815b00be 0x2c0d183fd08e5 0x11441682cf00be) (w 0x1ce407787530192 0xe6c04b81d303aa 0x28202fc10d02b6 0x11405b80c90102)))) (q (q (q (w 0xb043a9806500ce 0xdcc1c2836d0056 0x87c20784f502ea 0x118423386d708aa) (w 0x79c0f28201041e 0xb405384df09ae 0x12c419583f903d2 0x154c2c9862d0c5e)) (q (w 0x16d4311861b0c62 0xe2c02f80010ae6 0xf3c1af810d0696 0x1f4195808c8057) (w 0x43c04982a680bf 0x207c02f86ea80cb 0x187402683b080cf 0x42a986270c3e))) (q (q (w 0xf84032846900ce 0x97c432841d060a 0x6b410f81af033e 0x56c0a087bd032e) (w 0x12e419585d48143 0x134c03384b7014f 0x29c37540678dc6 0x19c03282af0dd2)) (q (w 0xfe41aa81e880cb 0x18b431783470656 0x18c431486270b26 0x28403280010ae6) (w 0x1ef40ca8197033e 0xac12f815b0282 0x160c18486748057 0x152c16185a480cb))))) (q (q (q (q (w 0xabc15584708143 0x65e3888672816f 0x79e2b983090c3d 0x7a62b583090b35) (w 0x5040c981ad043d 0x140c2a4420f89e2 0x1b4c36a845b062a 0xb0621d8475054f)) (q (w 0x91612284e50839 0x16d431784b1019d 0x91400086190c46 0x136422d854d06e6) (w 0xcac161817d028e 0x154c2c9862d0c56 0x51e0ad80010c62 0x5f62a5850b0b49))) (q (q (w 0xd560ad85071071 0xd542b4850b0d71 0x5f60ad850702fa 0xb0c2a483090ab1) (w 0x10ac29b8713067e 0x1940f4832b0416 0xda420b81e709a2 0x107c1fb84e51136)) (q (w 0x9141b9817d060a 0xac0a3834b02b6 0x1bac19580a082fb 0x9160ad850707aa) (w 0x1afc35c82c304cd 0x56c28382450ad2 0x95c2798046848b 0x75439c830101de)))) (q (q (q (w 0x117c195809703a6 0x91418284b90baa 0x51c283810d02fa 0x10ea023c15b0056) (w 0x83c15f840b054e 0xac0a38507008e 0x20a420a402b82b6 0x1bac28d84bb055e)) (q (w 0xb2023c6e3103e 0x18b4317859307f2 0xb600085730c62 0x87422f8265008d) (w 0xac0ec81f1005a 0x8ec106831e828f 0x43403a875301da 0x51c076c0970e72))) (q (q (w 0xac10e81f101fa 0x5f622f8244821b 0xd2c283849d00cd 0x4340be809702b6) (w 0xac0f881d9005a 0x1d422b880c80cf 0x19c0a3809702b6 0x912086c02b03e2)) (q (w 0x19c08686cd0582 0x7c40ec815b005a 0x14c064402b8056 0x43600081fc80cf) (w 0x1bf20a3c00103f1 0x1a340c1417d8002 0x7e619a82de8307 0x4ea0fec0010dc5)))))))) (q (q (q (q (q (q (q (w 0xf343cc413b83da 0x83e1ca844e841b 0x1d8a122c4430a19 0x8e443b426581fa) (w 0x4de06681368473 0xf420ffc00103fd 0x111436f4267886e 0xb061988476854f)) (q (w 0x14aa11ec3c70479 0x38406e42df8ed6 0xba61e282e881bb 0x11ea198c76b084d) (w 0x10e414443358002 0xd561de88468513 0x912125c0010495 0x9c411c4245877a))) (q (q (w 0x9c621f83328473 0xcce1a0805f0679 0x1a921c2c2370ae9 0x15820dec6b7037a) (w 0xf7c1ed82c3074e 0xec60a782508737 0xf4631583910aa5 0x32c07181ef0249)) (q (w 0x4961d386828197 0xcb4207851f0851 0x90c0f286d70e5e 0x82c3c78541106e) (w 0x79631083f90002 0x161c34583c10d0e 0x1a242bd85c10cda 0x1a14015859d0c76)))) (q (q (q (w 0x129424c432d8056 0x103c140837302ea 0x1e3c239851b03b2 0x1a0c3b881330dc6) (w 0xac34583f902b6 0x1674310820b0002 0x1a24015868b0d0e 0xcb4015866d0b0e)) (q (w 0xe7c0ae8362865b 0xe2c342415d868e 0xa040ca86c10282 0x82c099847305e2) (w 0x7c42ce86210002 0x56c3b8868b065a 0x1b8a0a0c02b0d06 0x140427384f702ba))) (q (q (w 0x5761e083a7048a 0xa0603c878f0469 0x7e2196c3a70489 0x3fc3c6438b8572) (w 0xf560f7814101c6 0xd1c077888f0499 0xbe01783f9074e 0x17e42f985fb0be2)) (q (w 0x9362fb85f504b6 0xff612286d90dc1 0x159c16082c30351 0x19e435f86b70d62) (w 0xfe41fe41a98d12 0x1a143418681074e 0x18aa160c68b0d0e 0xf443148631074e))))) (q (q (q (q (w 0xb0422c83dd0002 0xb0610f845f02ea 0xb0434484bb0351 0xf720d4c21f02ea) (w 0xb060ec8459005a 0x1e3c1e8c0010c41 0x1164160868b0d0e 0x49a160c45f03b2)) (q (w 0xb04344862f0002 0x49e22c81a908be 0x49c0d4c1090391 0x5043c683d50696) (w 0x1a941e48664824f 0xa040a441c98d86 0x33c2c9414980f2 0x18642da86210aa6))) (q (q (w 0x18c4316862b0c46 0x7942ce40cf8002 0x1a2c34386850af6 0x33c1ee863b0b82) (w 0x12a067c45f08b2 0x1ac42d482bf074e 0x33c34486bf0d6e 0x12e22c820108be)) (q (w 0x12c067c10909b5 0x49c10c81410f1a 0x4243ac84068097 0x40168620824f) (w 0x1a2c3c7868683cb 0x82c3104047808e 0x1c4c21483330b3a 0x104c28e85250e5e)))) (q (q (q (w 0x8b4378428187f2 0x1d7c14086b30d56 0x19e2023c04708c6 0x13840f2804708d6) (w 0x5b40b780ef08be 0x3f41f783a5029e 0x6340ec81eb04ca 0x12c00b82690e7a)) (q (w 0xa9410940478282 0xd2c12e83e706e2 0x5c407e83ef029e 0x4240c681eb02da) (w 0x5c02382690e7a 0x99200bc04b0282 0xf2432e403f807e 0x55401f40478d02))) (q (q (w 0x8643de821b04ca 0x9a4067804b002e 0x5e00b82190282 0xcda01fc055047d) (w 0xef4136404b8292 0x1a0437786ea819f 0x1a0c368815c8283 0x1a1434086890d16)) (q (w 0x7420a4c02b0d0e 0x654273815d90be 0xf6c06081e58a02 0xdd41fc8347074e) (w 0x17ec2f885f70be6 0x5242fa825b0bf2 0x1a12109c175043a 0x1c434142198d82)))))) (q (q (q (q (q (w 0x1c634386850d16 0x52601582190291 0xbca116c8590499 0x1a2434583f90da2) (w 0x4c11fc6870d0a 0x93c1968010849b 0x6140c481750306 0x84c0a4822c8307)) (q (w 0xedc0c1414988b2 0x116421887310022 0x460c2818902b6 0xe9c06081e50489) (w 0x189c1fc834706ea 0x18c4316862b0c52 0x502060c4590002 0xe6c09241418da6))) (q (q (w 0x14040a08375048a 0x9a092c4590dc6 0x1af435986ab046a 0x25c43680ef024a) (w 0x5c0ca81a1037a 0x20dc3d2801102ea 0x4622c854109d6 0x44092c09703a5)) (q (w 0x5c0ba80c10292 0x11bc25a827c8023 0xaf4097813506f2 0x140427d83db073a) (w 0x9c417481a50702 0x7f4000829f074e 0x1ac41028567068e 0x1afc35b86a90c5e)))) (q (q (q (w 0x4435d85d70d36 0x11640ba8189030a 0xbc31340118292 0x4316862b0c52) (w 0x7343208364805f 0x3060d6889b01de 0x15042758375024a 0x49622c8201005e)) (q (w 0x74416b80ef06f5 0xd1c0ca819908f2 0x90c21483ad075e 0x2fc35681bd0c56) (w 0x49435a85cf0c96 0x14b43d284eb0a0a 0xbc37188370a82 0x572017c20108b2))) (q (q (w 0x42a084eb0182 0x1aac11a8631068e 0x116435e86b90d66 0xde41bb8716817f) (w 0x4bc26d80ef06c6 0xe7c20083ff04fe 0x13b427d8429085a 0xa7c1d383470a5a)) (q (w 0x1aa431786b103fa 0x175c329869b0d6e 0x80405f802f0d76 0x4400b8459043e) (w 0x932017c21d0023 0x116400b82690056 0x4da05fc01103b2 0xe7c12281170062))))) (q (q (q (q (w 0x13dc22d8363073a 0x146c29181a709ce 0xa640a184a9039e 0xfe41ba83a7068e) (w 0x188c31486270862 0x4318862d0c56 0xc5411f403188b2 0x104402583f90b0a)) (q (w 0x30622c86e30a36 0xd5412080970601 0x30435e86b3068e 0x1504275801706ea) (w 0x56c018804b060a 0x11640f581ef017e 0x1b4c36a801103b2 0x2fc0ad80310096))) (q (q (w 0x7bc0f581d908b2 0x100438b40318022 0x1224214827f05ba 0xde41bb85a90416) (w 0xe9c34d86530bae 0x7f42968143068e 0xd8a025c29f09f6 0xe7c096804b0742)) (q (w 0xe9c1a384ed09f6 0x1ac42058205053e 0x1afc35b86a90c5e 0x7bc01780310d76) (w 0x4622c801103d6 0x4134802b0c41 0x9a40158684805f 0x12e07180fe8063)))) (q (q (q (w 0x1a2a05fc02b0d11 0x1c2060c5fb0056 0x1674310820b0a5e 0xbc1e0802b0d16) (w 0x7bc082402f84d2 0x3fe1a581a880e3 0xbe0088071005e 0x1c401780ff0061)) (q (w 0x12140be402f8022 0x188419a86828063 0x7bc0c4840680e3 0x3fe084875901fe) (w 0xbc05fc0bf0bf1 0xc7a008c01101fe 0x11cc22e85210152 0xc8434183cb0002))) (q (q (w 0x41e5820b0486 0x30434086870b3a 0x2fc134802b0c42 0xac33f801701da) (w 0x7bc274402f84d2 0xf1433040bf81c6 0x5bc01c80ba8183 0x1c14164873b00ba)) (q (w 0x25c06583e90e06 0x63405f8265031a 0x4600b8011005e 0x1d2025c1ef0095) (w 0xbc0088109012e 0x3bc0134011802e 0xbe047873a802f 0x1a8a03ac3f90505))))))) (q (q (q (q (q (q (w 0xf2433140bb8182 0x2ee05d80c18786 0x32033c0b100cd 0xbf2006c1590e56) (w 0x24417f40cb8452 0x29403d874081db 0x964413407b8146 0x3fe1c48870814b)) (q (w 0xe241b681210ad9 0x3bc145410584ee 0x11b41df86ac822f 0x7c00d83008243) (w 0x4de0f186e4824b 0xcc07c848102c9 0x52614685468283 0x48623681210cc5))) (q (q (w 0x56632e83c50d05 0x57632e84410cd5 0x59625584870d15 0x60e33483c50d61) (w 0x61633583c50d65 0xd020ccc03305e9 0xcc19e41a58066 0x6f601986f88353)) (q (w 0xcea0e7c033067d 0xcc17c41e58066 0x7be01982f683d7 0xa8a102c0330541) (w 0xcc40f42138066 0x8b6019878e8453 0x1b8a11ac0330e51 0xcc373423f8066)))) (q (q (q (w 0x9360198472848b 0x20da127c0330a81 0xcc2a242658066 0x9de019843a84db) (w 0x218a0ffc03303fd 0xcc38e427d8066 0x7f601981fc84ff 0xe4212dc03304b5)) (q (w 0xcc37542818066 0xa36019853a8507 0x1ba214cc033054d 0xcc29f42a18066) (w 0x9a601982688547 0xac2121c0330485 0xcc17442a78066 0xa7e019829e8563))) (q (q (w 0xbc215ec0330701 0xcc13842bf8066 0xa6e019829a84e3 0x1282160c033096d) (w 0xcc01542d78066 0x33e01980ce8057 0xb8216ec0330a21 0xcc03c42e18066)) (q (w 0xba6019883880f3 0x1d2008c0330021 0xcc27740758066 0x1a41c482488067) (w 0xbc622086bc8493 0x2264179c3951089 0xbd6071839503ea 0x96a17bc4cd03d5))))) (q (q (q (q (w 0x82c31342f9831a 0x74089432d8b42 0x51c211870a803b 0x5f423e87150fbe) (w 0xfba199c3470266 0x12b219ac1f503e6 0x107a19bc30f0626 0x1a219dc1ed0eea)) (q (w 0x4219ec1ed0eea 0x4316433f8e4e 0x45600581148683 0x35a1aac13303fd) (w 0x1cb40f540d780aa 0xd96219830905c2 0x10bc07c819b04f1 0xe2411542798866))) (q (q (w 0xe24115884886eb 0xde6120887e86ef 0x16002809310d9 0x24e424826b06d5) (w 0x2e2135c45b04ed 0x13ec13b40b98362 0x10fc11f883a8363 0x740b6437b874e)) (q (w 0xb0c0e7401d82de 0xe4615a81a48703 0x1bda170c7d905c1 0x42fe43958796) (w 0x110419582a08737 0xbde17b826c8743 0xca1d6c3c9048e 0xfe41514033877e)))) (q (q (q (w 0x6c60d883a28547 0x7fa1d7c4850499 0x78c2b341ff8336 0xe413943b78a92) (w 0xfa139c05d105e 0x7b404282730dfe 0xe5a01fc0e300ba 0x107407181ed84ea)) (q (w 0x4cc14d427389e2 0xf6e31686af07ab 0x1a021eec4f90ced 0xc2417443fd8ec2) (w 0x11c408d868487ff 0x102e17d8754880f 0x9b2207c18d01f9 0x7dc30f44178176))) (q (q (w 0xa0c000862b0c3a 0x1a0c026823c8847 0x812213c6210ab6 0xdd432642058572) (w 0xb8c3b6831a8573 0xd92218c069092e 0x108401643658116 0xd8417d81bf06e6)) (q (w 0x6041a3873b06ce 0x95c12c84e70c4e 0x73c04d84d30026 0x18842b9832b06ca) (w 0x9040dd84370866 0x18a440182af1016 0x18b402e85930c62 0x22c0f5402d8002)))))) (q (q (q (q (q (w 0xfa20dfc3090303 0xb416842598082 0xb600082170bc2 0xe6c219802b07a1) (w 0xe6a131c02d04c6 0x224156402d805a 0x4ec2cb803e8113 0xfc044833e85f7)) (q (w 0x7c4042800300ba 0x1b2c01d40898022 0x424380833b067a 0xbec04b808902c2) (w 0x7c43b58085001a 0xb421987690022 0x36168826300ba 0x7540e985970661))) (q (q (w 0x1662016c01103e2 0x196c2bb865d07fe 0x424361866b012e 0x216332802d001a) (w 0x107413a80b3072d 0xcbc19d81af063a 0x18d40f8876b0312 0x58600882c500e6)) (q (w 0x2140b084db043d 0x216016801103e2 0x222030c06107dd 0x7c408484f1012e) (w 0xec38040898022 0xab4011825701aa 0x6c06b402382e6 0x9cc13a87590046)))) (q (q (q (w 0x1cc19d81af083a 0x7c404482c51136 0x6e01680850022 0x1074011c3690559) (w 0xc6a016c01103e2 0xb8c15684f904a6 0xec011833e8077 0x7c41be803b805a)) (q (w 0x842042c1cd0022 0x87c01d884301c2 0x73400881f1010a 0x44272802c8077) (w 0x8401d80e30222 0x64c44d402d818a 0xb400881f1106a 0xb400881f109b6))) (q (q (w 0xf0407783d4805b 0x75436086830d0a 0x188400881f1005a 0x197412d802b0d0a) (w 0x3400d825b0056 0x102c155401b82ca 0x20d41f08005018a 0x21940348005889a)) (q (w 0x1cc3b3841d0726 0x6c0f882c503aa 0xb63a281f11136 0xe4c00280730345) (w 0x1d9c0348865083a 0x7c416281d500e6 0x1600d802d0022 0x4ec03483e1021d))))) (q (q (q (q (w 0x7c40e681a1035e 0x16e44568746805b 0x102404781f10ed6 0xdf401082b900d2) (w 0x7c41e7802d03a6 0x6e40348842805b 0x7c40168835035a 0x840a8809c805b)) (q (w 0x72a01dc1d31086 0x20d401d843502a2 0x1ce0f8876b081a 0x1dac039818f000d) (w 0x42016c02d03e2 0x1401680738e8a 0x1600d80bf0036 0x1432e815d0055))) (q (q (w 0x1dba002c00d04b6 0x3417483050d32 0x166433080c10cd6 0x6340f881270cba) (w 0x6c0ae8011000a 0xb60f880728023 0x49c39e803f0171 0xfe039818d005a)) (q (w 0xfc1f7814d0e65 0x634016873d01fa 0x38c0708060805b 0x440c680fd005a) (w 0xec2002c01b000a 0x3c08a401186b6 0xb610b83948037 0x81201fc4470701)))) (q (q (q (w 0x111c1c84061877e 0x226000823c810b 0x9ba047c0cb107d 0x7dc006409d8196) (w 0x3061e58140817f 0x129a049c22b0125 0x10fc16e40cb8786 0x35e22082e881ab)) (q (w 0xb8203ac43d00e9 0xb3409540e3888a 0x44609e809a821f 0x302067c443019d) (w 0x39c12440c1842e 0x4ae21e82a2822b 0x35209ec3bb06f5 0x111c01940d58776))) (q (q (w 0x3fe1ba80fe8067 0x13e20a0c3890931 0x1d2a0aec8d704ba 0x7420b0c17502fa) (w 0x103446d8435000e 0x18a20b9c07303e2 0x1b040fd416982d2 0x414f871b0ab6)) (q (w 0x141e680ef0c42 0x1e34015868b0d0a 0x1cc0f8829302ca 0x5943c6802b0c7a) (w 0x233410a814a8313 0x42411785970eb2 0x10720c9c07303e2 0x12c0d7833b03da))))))))) (q (q (q (q (q (q (q (q (w 0x6240c981f109e2 0x43a025c073058a 0x8cc1d38281060a 0x196425984dd002a) (w 0x5d40cf80d30b86 0xb7c0dc8409043e 0x149c00282970392 0x41c039819303e2)) (q (w 0x4a200ac1890096 0x540018005052e 0x189c0f384228097 0xe840f440d38392) (w 0x4083c28309a2 0x1e3439b808101a6 0x7240b2802b08e2 0x540588005052e))) (q (q (w 0x2f418f40d38096 0x2041d6830510ca 0x14b40fc80450192 0x413b823f097a) (w 0x46c2ce866d0416 0x1a1434586210d02 0x7240b2807301a6 0x540588005052e)) (q (w 0x1b04038404b8096 0x1e3401586850d16 0x594038c005052e 0xcec18e80b2817b) (w 0x75405e8127065e 0x236c0028297058a 0x3c03981f1081a 0x3e02580150016)))) (q (q (q (w 0x12c007810900e1 0x1342b4400f82ca 0x210c04b8430802b 0x1cc0f8800f03a6) (w 0x65404486b28097 0x8040ad87bd0096 0x7c400a8631106a 0x12e0028073001e)) (q (w 0xea038c1510281 0x8444580b90ada 0x3c20688db03a6 0x8603981f1106a) (w 0x109a01dc4410055 0x56c0028021032a 0x403988350402 0x3bc025803b0c42))) (q (q (w 0xe3418e803c8043 0xa5c0e9837d041e 0x3c03981f1000a 0x1a041fe8362807b) (w 0x4ec343806906e6 0x13ac01e81cd035e 0x4026816308fe 0x56c0f886210ab6)) (q (w 0x5d40778005079a 0x3c0c7819102e6 0x1d22025c0730042 0x4ec1788373004e) (w 0xf3c359803d039a 0x58c23f84eb02b6 0x6440b9803b002a 0x5d4039800f031e))))) (q (q (q (q (w 0xf34015843301de 0x86010804b000a 0x25c25f820d0cf5 0x58435585690906) (w 0x226c10f833d002a 0x75400283cf09b6 0xec359863103e2 0x560108073001e)) (q (w 0x1a040be8333075d 0x1a1c10f833d02ea 0xf340f884db1136 0x188400082c5032a) (w 0x3c345855b009a 0x1400a802100e6 0xf9a00ac0150d06 0xc6c11d83850f2e))) (q (q (w 0x74c1c98865012e 0x9440d580b90372 0x1414b816f0a12 0x1ef439e840d11b6) (w 0x7c400a8269031a 0xc7a010c00f00e6 0xf9c38f82c90292 0x74c0d5817302aa)) (q (w 0x1ef401080c50186 0x54134818d0e7a 0x3c0f88005052e 0x17c114400580e6) (w 0x78c122400f8506 0x861e38354802b 0xca2013c0050135 0xae0d481a50566)))) (q (q (q (w 0x15ac0f180050b21 0xf617c88248077 0x12e098804f0181 0x13e384828f1049) (w 0x17e31483470c4d 0xa0a039c1330059 0x13340f74089856e 0x2f622086b2812f)) (q (w 0x126400188b70a29 0x15b400e814d027e 0x1662064c73d031a 0xef41df85a110ba) (w 0x236046829881a7 0x134c0f283d70255 0x7742c84109847e 0x167c2c98209000a))) (q (q (w 0xeec2d1410f8b16 0x49e2d4822d0237 0x14f411f83ab00dd 0xfcc16981c28253) (w 0x115400281a70b22 0xb5409e8271028a 0x93c24a851300de 0x47c1c1811b049a)) (q (w 0x1304094851b0822 0xca4192873509c6 0x49c18383110672 0x167c19183270076) (w 0xfe422185950b16 0xfea01dc59d0b52 0x47c1c1851f034e 0xed41fc84430822)))))) (q (q (q (q (q (w 0xecc2568231021e 0x93c121812b0a26 0x110c2ca858b0b3e 0x8fc28d83f901aa) (w 0xc34188859b01a6 0x16a42218305060e 0x2182037c03b0b3a 0x1bc133823f0212)) (q (w 0xfe4221859d0076 0x10c173403b8b52 0x101406c4007800e 0x10e27c805900a6) (w 0x16603d82db0145 0x1af2037c1e30d75 0xd042d384fd0742 0x1a1c2fb83cd052e))) (q (q (w 0x35c15d833680f7 0x5dc22a85a70742 0x1a5c32785d302f6 0xbc413287150092) (w 0x1af41e383410d0e 0x1abc09980050c26 0x19da024c5f70c5a 0xdc44698241037e)) (q (w 0xf6c03980ef0d4e 0x9dc264871b0092 0xd0434382f1049e 0xd2c31680050c26) (w 0x1ec33386af078e 0x1262c285650bee 0x71203dc2af06f1 0xbc434340a383c6)))) (q (q (q (w 0x31e063811281a7 0x169c35e832b0d0d 0x1c2403781c481b3 0x9fc26f83a5092a) (w 0x34c35e8341039e 0x4260eb82aa80df 0xabc037808b07b9 0x3bc00286130212)) (q (w 0x1be024818d02e2 0x43445b80a90ff9 0x137c1d2845d07ca 0x42610581cf04fe) (w 0x42415782590555 0x161409680d900de 0x6340b781710d0e 0x34c35e862d000a))) (q (q (w 0x1ad4024805d0b4e 0x1a1c195803e80df 0xd0411f84d30aca 0xfc1dd86ae807f) (w 0x1bc35e85a701a6 0x10540c6885a807f 0x12602481e3062a 0x1aec384821d00d1)) (q (w 0x73c26b86d70092 0x10b41fb83a509fa 0x169c343832b0856 0xefc15a83a08093) (w 0x366185818080df 0x1430980490b09 0x199c343806f0d6a 0x1a9c39783410b4e))))) (q (q (q (q (w 0xe840e783c909aa 0x199c343832b09fa 0xd042d3820b007e 0xfe06986bd0c5a) (w 0xdfa024c14d0039 0x10415540d38712 0xdaa084c3e902e2 0x4364128389054a)) (q (w 0x63425180290931 0x82c1534029800a 0xd740a3410f887e 0x66c24a845d0516) (w 0x15ec22085888237 0x91c15b8800823f 0x4a622281a4824f 0x1a0a095c08b0135))) (q (q (w 0x110427f40bd817a 0x4c605e81330c42 0x4ee0af84410bb9 0x50634084410d55) (w 0x51632b84410c75 0x52634f84410cf9 0x5562b484410ab5 0x32a0afc7b1038d)) (q (w 0x185a0b0c02d0d9e 0x58e00286070882 0x18c20b9c34b0209 0x4ea0bbc6210882) (w 0x5463a2830302a2 0x13b406583730945 0xfc0cd8147093e 0x80405e81310436)))) (q (q (q (w 0x5420bdc17702c6 0x5ec0a083890172 0x140b940b98e8a 0xfdc13c817682a3) (w 0x2f401f8347083a 0x5d40ad81510282 0x2e43a281f3043e 0xfa0b9c13102c6)) (q (w 0x5040b9837302c2 0x7cc10f817502a2 0x1d1405e813102b6 0x5da098c0b902c6) (w 0x87c0a281d9023a 0x41409d8141031e 0x56c002834b05ea 0x58c0a480bd079e))) (q (q (w 0x4c405c8745081a 0x11042ce40b9807e 0x2e40b2411d8b56 0x7d40f9813a8173) (w 0x5860c681648263 0x5ce21980b904b6 0x13c41282390591 0x15b400e417b8e8a)) (q (w 0x5cc0b2873302f6 0x10cc05c825b000a 0x6e409d41738e8a 0x4c410f841f05e6) (w 0x96c0b2818d0e8a 0x1da09dc4330172 0x37e06f80c3018a 0x4ee0b9814d0275))))))) (q (q (q (q (q (q (w 0xfd4176828500b1 0x1b1c1b083a3073e 0x13b427d84650f4a 0x70c2488493091a) (w 0x514096842f0116 0x55408e811f0292 0xf941b9814303b2 0xd1c0b181770336)) (q (w 0x7cc00887090282 0x4c405e818d01e6 0x2e412d813b0e7a 0x1d140b281730866) (w 0x1244276865480b3 0xd1c1f28373085e 0x7cc00887090282 0x1cf405e818d01e6))) (q (q (w 0x10cc05c825b0276 0x1402c809b02e6 0x98205ec74502ca 0x3bc1808171003e) (w 0x2f412581c10102 0x140cd80590136 0x1c7c1f381d902c6 0x7cc00881770e12)) (q (w 0x1cf40c6817301e6 0x2e412d81650276 0x4601f87450866 0x5340a787a90e79) (w 0x1d1421980b904b6 0x322008c01102e6 0x4c410f800500e2 0x10cc05c825b0022)))) (q (q (q (w 0x96c0b081650e8a 0xf7a008c4330172 0x7e00883bf04d6 0x69202cc87b0841) (w 0x440d440b98022 0x3ce0088412817b 0xf6208ec0110829 0x44216411f8022)) (q (w 0x4ee00884288263 0x20020a0c011039d 0x4411441438022 0x5260088234828b) (w 0x9320aac011047d 0x4412741618022 0x596008826482c7 0x9da0b9c01104d9))) (q (q (w 0x440fe41778022 0x5f6008828282f7 0xafa0c0c0110541 0x4414d41898022) (w 0x64600882c0831f 0x1e20c9c01105ad 0x4424440798022 0x30600880c0833f)) (q (w 0x7fa09bc011026d 0x441d641a18022 0x69600881b08347 0x41a0d3c01105ed) (w 0x4420b41078022 0x3e008800e8353 0x52010c0110041 0x4401540158022))))) (q (q (q (q (w 0x12e008804a8057 0x49a044c0110111 0x1c439e40118022 0xc3e14071831a) (w 0x43c345412780ae 0x1a141de803f0336 0x254310859d0152 0x49c34080050c0e)) (q (w 0x31c02381a0821f 0xd401f8101025a 0x49c087818d116a 0x14303863d0c42) (w 0xd602b80950152 0x1fa023c0e10f11 0xbfc03b82e5036e 0x1fe0ab85b280ef))) (q (q (w 0x2c43e8824b007d 0x18a204ac8a50f3a 0x782063c61d078a 0x1262080c177068e) (w 0x140c68515116e 0xe418f410f8006 0xe60a7813f0772 0x49e173816701a5)) (q (w 0x53e21b83c704b5 0x55e30783bb0c21 0x412010c19b0041 0xd3a027c04f031a) (w 0x221c09d41398272 0x116c2ec83a706e6 0x59e26a872f09b2 0x154c2b983f901f5)))) (q (q (q (w 0x18c42c9861d0c42 0x1bc31540fb8c5e 0x6b631885930c3a 0x4a2049c34b0125) (w 0x209420341298e5a 0x6d400341af855e 0x62c0c38497109a 0xddc07f8782800f)) (q (w 0x61e0c6882481ff 0xb3c0c1803d0241 0x1cbc0b2403d886e 0x4020c5c3bb0efa) (w 0xeec34841b1874e 0xf2c14a41b58d2a 0xd5c075825b10d6 0x141ac80e901ca))) (q (q (w 0x6dc20781b4836f 0x39407580e90686 0x78c2be41b5800a 0x1430581d911b6) (w 0xfc419282c6836f 0x6c41a38543025e 0x17141a68691074e 0x14040cd85dd0c7e)) (q (w 0x144c01f862502f6 0x3d41a181b502c6 0xd64077836d052a 0x3ac07280e906ae) (w 0x1142097c0050c16 0x4d41fa80db00d6 0x6c41a384010412 0x17141a680d50316)))))) (q (q (q (q (q (w 0x14305819b0c7e 0x4bc34881630a26 0x3bc1b6829501ea 0xa2c00c835706b2) (w 0x125430581b70496 0xd0c01f81b502c2 0x3942ee8625000a 0x1a4200cc0eb01d2)) (q (w 0x96c435829500e6 0x1a5407e840f02ea 0x6d40b084850032 0xd641ab86250686) (w 0x3a407280050c16 0x40c00cc67f01d6 0x35600c886e80d7 0xfba06dc0190b71))) (q (q (w 0x6419a40e58032 0x1e00c800681d3 0xfa00cc11b007d 0x82c0c480eb8336) (w 0x3d634580050c0e 0x1a0c0c6825b0b3a 0x81a07ec6210002 0x2ac0c484490406)) (q (w 0x3dc010819b015a 0x3d412d40ab81e2 0x22c05140ad8002 0x167405686828147) (w 0x400c8160815b 0x6610580050c0e 0x56434080d30e65 0x1e1434580190786)))) (q (q (q (w 0x76405680050d06 0x1cdc364809881e3 0x4fc148800b0036 0x3d602e873302e2) (w 0x145401b87d10ff1 0x5ba07bc13f0036 0x58c24780f701be 0x6ac0d980f502b2)) (q (w 0x76409180f101ca 0x1430380010c7a 0x3f431080ad0b3a 0x65403b809a81bf) (w 0x40e281c10116 0x12641c4801c80ef 0x123c03b87ab0ada 0x31406185c302c6))) (q (q (w 0x3bc148815900a2 0x40b6873302de 0x15ec10f80050c0e 0x188407e80ad01be) (w 0x15b4069811280ef 0x3ac0a340c3800a 0x1eac0e2848d0e2a 0xdc3e880ef0186)) (q (w 0x4fc001801b0a2a 0x181c0008077025a 0x80431080ad000a 0x6e07e80df043e) (w 0x1c40ac87ab0031 0x53400e868b0e66 0x37c10f801b01c2 0x188407e80ad0b3a))))) (q (q (q (q (w 0xfa00cc0050c0e 0x5b400dc0ef0516 0x181c0b1848f006f 0x434183bb000a) (w 0x71405787d080ef 0x18f4077816b00d6 0x1430386210002 0x1a2c1a282bc80d7)) (q (w 0x114030824106e2 0x156c32e806b02e2 0x58c2478173097e 0x188400086850776) (w 0xa7404d4061825a 0x5c407781c50116 0x123c2bd806100ba 0xeec002860702c6))) (q (q (w 0x18631080010d0a 0x71424d88050255 0x1740b880ef0226 0xe2c468809a80d7) (w 0x5c40228057018a 0x1a04035865d0036 0x156c2bd807700c2 0x58c2478173097e)) (q (w 0x1a141dd80050c0e 0x188400086830032 0xda00dc0e101ce 0x58c247801b01ee) (w 0x1430386210002 0x1a0c00c86850776 0x229401a80948037 0x14303863d0c42)))) (q (q (q (w 0xe3c138403580ba 0x714077817102ea 0x123c01a809b0116 0x14303868b02c6) (w 0xa5c006805d0af6 0x6434186850776 0x40ba82b0806b 0x6434286210036)) (q (w 0xd432e855b0d06 0x231c0e3401b8d16 0x2a40a387d1025a 0x5840c9848f08ba) (w 0x66c34283bb02c6 0x1a0c31080190416 0x167434580050c0e 0xfc0ad8721001a))) (q (q (w 0x4f413d828c806b 0x41058685080e 0x76434186210032 0x181c3d5859d0d16) (w 0xd414b801b000a 0x53c09981a48037 0x4113822304d2 0x4a40cc40358c32)) (q (w 0xabc329863b060e 0x1ccc0b881090186 0x634112822100ba 0xdcc07140378376) (w 0xdc14e8636808b 0x84a01bc18d07c6 0x69425f812d07a6 0x18cc1e2805782e6)))))))) (q (q (q (q (q (q (w 0x401a818d006e 0x89c11182210c32 0x88c1108056806f 0x217202bc3c5044e) (w 0xdc323406181aa 0x1ae0008618806f 0x63430c800100ad 0xe943cd40578c8e)) (q (w 0x13ec1b0839d06e6 0x340b1817709d6 0x89c111822100ae 0xdc32186470786) (w 0x195a01ac647006a 0xeec0bb84fb1046 0x192c11382230c8e 0x17fa01ac06b006a))) (q (q (w 0x3fa01ac035000a 0x22c00886270696 0x3ec009811103ce 0x18c42c9832b007e) (w 0x17f42b986210aa6 0x40068297000a 0x1cf408a80488023 0xfc07d818d0022)) (q (w 0x3414b80050bfa 0x5c22540118002 0xe941f283730c52 0x80403481310c4e) (w 0x3a41a1873d0372 0x139c0c684370022 0xfc07d84d50e5e 0x164c195814109a6)))) (q (q (q (w 0x18842a982b70c62 0x3414b80050bfa 0xfc07d82f50002 0x3414b80010bfa) (w 0x460028289000a 0xad40b3832b0281 0x18ac00685930c42 0x80431880130022)) (q (w 0x188200bc0010c52 0x4ec29986d70692 0xe9c00b862f07f2 0x4431582010c52) (w 0x15cc31880050bfa 0x5a426c40178002 0x18842c9832b0c02 0x5c10f8175080e))) (q (q (w 0x44315800d052e 0x4e00086310026 0x18a41a588790bb1 0x1364313824108b6) (w 0x79c05c80bf0286 0x3414b8621080e 0x22c31880110c56 0x17f4009809b0ae6)) (q (w 0x601f80050002 0xe143cf400d82c2 0xc2405c4011904a 0xcac10580748027) (w 0x2ac0af850e802f 0x14308819b0b4a 0x5dc0b1871b091e 0x1a4c2e7825b0a0e))))) (q (q (q (q (w 0x18ac05786ad007e 0x2da01bc0350002 0x1a140df80130482 0x124c26687130cea) (w 0x52c2c180ef038e 0x1cec02e80810122 0x66c01b80af0016 0x126000803f0c56)) (q (w 0xdc024802f0c21 0xe8435c402f815e 0x16940178685080e 0xbe01781210002) (w 0x71201bc0010385 0x40e040498002 0x1a600081c680af 0x8b2035c0010289))) (q (q (w 0x40a440758002 0x246000815480ef 0x59204ac00102c5 0x40b940a98002) (w 0x2be01a8452815b 0x5f205bc0350ba1 0x414640bf8002 0x37e0008180818b)) (q (w 0x33a071c001031d 0x403c40cf8002 0x35e00080d680f3 0x4da019c0010065) (w 0xd419b40e58002 0x3a600081a281cf 0x69a075c0010741 0x408340f18002)))) (q (q (q (w 0x3de00081a881eb 0x52007c001001d 0xd401540158002 0xee000803a8057) (w 0x1ba044c0010111 0x400f406f8002 0x3ee00081ac803f 0x2aa07ec0010201)) (q (w 0x40514035806a 0x28e1e180fc8003 0x44a055c0050191 0xb2c18f40c981c2) (w 0x126202ac0b100aa 0x63428a81390082 0x106454800500aa 0xb2c12f80df0031))) (q (q (w 0x26418f84f90642 0xc15482af00ce 0x10413480050016 0x11e02387bc8083) (w 0x10605880530081 0x1dc05683ed012d 0x560f1808b002a 0x1e1c480070021)) (q (w 0x4633481e30aed 0x14e09f80c90295 0x146c00086450239 0x7ac26784c7092a) (w 0x22c1a580e50482 0x31c03c400183c6 0x124077836d06e6 0x61202ac34b0496)))))) (q (q (q (q (q (w 0x146c00680f307f2 0x95c02a848b092a 0x404d81e301ca 0x61202ac34b000a) (w 0x3cc1b983f91112 0x125428d800d023a 0x232033c34b0916 0xfe4063801b002e)) (q (w 0x45c3184017830a 0x1d403c837306da 0x1d4416801680eb 0xd2c02a808100ce) (w 0x14000809b03c6 0x76407780568003 0x16ac01d85a4802f 0x15607780688077))) (q (q (w 0x1a0c31080310019 0x1d34092814a8063 0x44c45a40578006 0x1ab40c68047000e) (w 0x14433185a300de 0x15c07684dd0082 0x65c18a86b10d66 0x1462c08005060a)) (q (w 0x2fc35680070175 0x1442b082b70066 0x61a003c0410cc6 0x1ab435183890126) (w 0x198c028803301d2 0x445b40678ce6 0x63401f85150052 0x1ab203ac003000a)))) (q (q (q (w 0x160430780750066 0x1ac4020866300a2 0x1e0038075800a 0x63402780dd021d) (w 0x3541a580330d5a 0xc02880050c92 0x1c02086630016 0x104033400380ea)) (q (w 0xc339808b00ea 0xe002860f0b02 0x1e078807b017d 0x124c15787130025) (w 0x76401c803707ce 0x63417a80ab003a 0x2e045800508b2 0x634093810d02dd))) (q (q (w 0x125402a80b28027 0x6f40a184df0482 0x4c35685610586 0x18a40cd80070016) (w 0x19cc045805100ce 0xd2c002860f0b02 0xb0c05f4007807e 0x63435684590ac2)) (q (w 0xde06b85a28017 0x137438c87230a31 0xdc22c810b00c2 0x192435680330cc6) (w 0x1c359834b0006 0xa9417e403380a2 0xf9c20c805700a6 0x2ac00e803907ca))))) (q (q (q (q (w 0x6341a5800510a6 0x13c164405385ea 0x1405d803d04aa 0x2242b0403d881a) (w 0x14c331803d009f 0xc028834b0066 0x67403c4003800e 0xa43564007817e)) (q (w 0x16040f186a3019e 0xc35880050c1e 0xabc004403380a2 0x47429287130172) (w 0x1c05d803306e6 0x1a8c00580cf0d5a 0x183c2c086b103c6 0x40288003000a))) (q (q (w 0xc3588051007e 0x6002860f0b02 0x4002804302b9 0x76412080588007) (w 0x13ac040804905fa 0xbfc0068095092a 0x2418280368013 0xc35180f904be)) (q (w 0x14307800104d2 0x14a40df40038d66 0x2b405f84cd055e 0x1433985810c1e) (w 0x97a001c003032e 0x9a4001850702a2 0x65c02740038002 0x9a400182cf0cc6)))) (q (q (q (w 0xac35940098002 0x21c041809f015e 0x12c0cd828b00d2 0x172c351803f01f2) (w 0x1604002860f0d1e 0x24426986290cc6 0xc167800d092a 0xb62005c00104d2)) (q (w 0xbbc00f80b702f2 0x77c0ed842106e6 0x2040cd824b03b2 0x1374058827d007e) (w 0xc3c18980ed0ca2 0x1ab404282b5060a 0x1254005835f02a2 0x134c28084bf0f4a))) (q (w 0x24405680a9001a 0x14307868f0b96 0xb3c331840d0b02 0x2400082690006) (w 0x38c52 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11744919649),(1,16710975585),(2,183),(3,72844274430691388099854392),(6,3539054),(7,113257080430680),(8,1117005962520502327),(9,9187564043226314301615),(10,36574249289923829093031961),(11,1396217600518053938),(12,1974368),(13,1433696),(14,8486322025807343861928),(15,508963937866866736),(16,4243233054552609906714),(17,1049465720663236750),(19,1753174),(20,136355616981167),(22,11142297321521979711530),(23,16107331696),(24,495448738790498318),(26,2332742053813671624023010051375133),(28,1941675),(29,136355548913692),(31,114),(32,1695883),(34,70424541223559463946354717),(35,16174678185),(36,1396146674501730326),(47,126451555524666),(50,1080981565830078553),(52,1396146124410372118),(53,60479649841240),(54,127007553347719),(55,563012082338488349),(56,1121528813870055599),(57,91277847448039477437923375),(62,113258019954769),(63,968354193495605302),(71,1035946675981107400),(72,3383406),(74,3440750),(77,14362787926),(78,1049465171511795918),(80,131947905556508),(81,517973337956999210),(82,118761685901447),(83,136345952165977),(86,3506286),(93,15436726383),(94,193520556802136),(95,60479649808464),(96,463901001343385614),(97,9187564012986053222534),(98,563012083009781840),(99,13825335354),(101,108203104088588605979025455),(105,1121528813869990059),(107,563010433071120413),(108,12618117929805699014681),(109,1085484072456282306),(111,60479649841232),(113,495422350444281894),(115,15052993577442018426905),(117,563010433071054877),(118,14497276051),(122,117655126941776),(123,28724478158),(125,131955220553786),(130,9187564043226314096814),(132,72845455409661261185933454),(142,1693419987324829752),(143,13577312605488510992464),(144,16107815023),(163,1414163272303001642),(167,11677851755),(169,132505044328590),(171,131953610055734),(189,27716862011),(193,136353267253359),(194,13825441903),(196,481918149437308975),(200,1585403422101479516),(207,14020088505352482938909),(208,4243246565351491977242),(215,1121523314634129489),(222,1585329197751664657),(244,117654254460956),(268,131953073061937),(293,11437499272096421175318),(303,15435948079),(308,1425454),(318,827009236169686802116526080079),(319,4612172460518827057181),(350,4612194984015730008106),(359,13825335343),(371,1121528813870399654),(373,113811198894215),(375,13577312604388730871887),(406,126452226637885),(421,227),(451,132502963200105),(460,1117020816129196200),(475,136343267500048),(501,1049465720663302311),(513,113261912383542),(515,16107814993),(554,15089887040847405711394),(558,3547451),(559,16644751449),(578,3547439),(586,3547447),(589,96768768532615),(599,1117005963795832910),(600,136345952133178),(601,1080944184179867760),(604,136347764138073),(605,136347495702621),(607,3514703),(609,113256207982670),(610,80273610948636),(611,3383639),(613,131948912320605),(629,3449191),(643,16107552879),(649,3449203),(660,13960339527),(733,927821796849270862),(808,127008090284167),(812,80273610948732),(873,136354877718617),(875,3449209),(893,131956831281259),(900,1121528814205984944),(902,819733752497750062),(905,3514721),(921,113811266068650),(952,11677851744),(961,136905372664009),(975,136904768684244),(993,1040427730720604295),(1001,108202919603130169624551471),(1005,1666466560019808306),(1027,13893132463),(1046,127008023109782),(1070,127008090284239),(1114,132502896558222),(1131,69823804979453883109982342),(1140,1044962121573064870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253949 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x9a412f882d059d 0x2406b86b28013 0xc35883150002 0x22c33980810b46) (w 0x262c080050c1e 0x2e2d1832b0d65 0xdbc339824101b1 0x474077837311d2)) (q (w 0x125426386d70092 0xb3c26f84d309ae 0x2c03580bd04be 0xc540f1800104d2) (w 0x160400186b10012 0x1a000c0050c1e 0xf0c307400382ea 0xd441a982ee800f))) (q (q (w 0x2e02d87c28013 0x47a003c0070c19 0x1402015c3a9050e 0x1e0a004c00902f6) (w 0xaf42ed40338632 0xde06680d10b96 0x41201ec01b0ee1 0x4e002834b0026)) (q (w 0x1aaa000c0010d05 0x18c0604043865a 0x1f4a024c13300e6 0x12e02f86270a52) (w 0x12cc2dd806f0989 0x27420d404f8cb2 0xc2028c3470fb6 0x9a410c855b009a)))) (q (q (q (w 0xc1442e86d28063 0x14e195819e809b 0xbc020800b0965 0x2e28386fb0776) (w 0x3aa029c3a700a5 0x18c42a985930586 0x14c26240558c56 0x10407680a50cb2)) (q (w 0x284195856880af 0xc1405f806b037a 0x14b4056871300ae 0xc1405240578122) (w 0x169435c84b301ae 0xbe0208057005e 0x14e16180530ad1 0x14c35c806501ad))) (q (q (w 0x15401780f50142 0x400580910a5a 0x4cc01a80e28017 0x6c01e82690432) (w 0x19f431085c10b3a 0x12e2005c0010016 0x1e7a017c03b00de 0x3141b9808f046e)) (q (w 0x14435540358b56 0x254289803501d6 0x132c01780f5060a 0xd606f84c3017e) (w 0x5fc07381db08a9 0x7c01585890ad2 0x4642108373018a 0x204125806903b2))))) (q (q (q (q (w 0x194402780b104fa 0xdc01780ed006a 0x130c265819b0012 0x2fc18280fb01ea) (w 0x12fc000840701be 0x14040068495015a 0x2600581210122 0x2400d80310cb9)) (q (w 0x2601f800b0242 0x2e00780a70321 0x9a400dc05d1169 0xae0c68732803f) (w 0x140c6805d0211 0xedc0018566805f 0x2fc0998049005a 0x9a2001c00d090a))) (q (q (w 0x3ac157804b005e 0x25427586310b26 0x11c0a98398805b 0xc60c6805d0052) (w 0x28c1f884250971 0x25428983470006 0x10c0cd81890266 0x66c01882690312)) (q (w 0xc5c1804003805a 0x36c24d802501ea 0xac01780c3055e 0x960c688070036) (w 0x32c0518175070d 0x624021813300e6 0x66c001802504d2 0x12140048001005a)))) (q (q (q (w 0xe04a84eb001a 0x18c42c984b101ad 0xe001803e804b 0xac01882eb0185) (w 0xc0a7818d0036 0x3aa001c0010012 0x154c2c9861d056e 0xcc047402d8c62)) (q (w 0x37a018c30503d2 0x51c10580b500fa 0x66c006845d0342 0x14023801c8067) (w 0x4b40998269031a 0x3c0198030803b 0xb4005801d007e 0xc05d80f70e26))) (q (q (w 0x117a001c0010012 0x5c038400f809a 0xd2c0cd810505ce 0x542b54017800a) (w 0x840c48027016a 0xd2c0cd826911ae 0xabc01f806d005e 0x9403580bf0976)) (q (w 0xd7c0008005001e 0x2400980090006 0x1c4c005400f8006 0x5c01f400b815a) (w 0x2c006802d092a 0x2e0018009001e 0x6c06983eb0051 0x2c0a7818d0056)))))) (q (q (q (w 0x3600180090002 0xa40c180110089 0x9fa007c185095e 0x3c38481af074a) (w 0x3406381850b32 0x2c1e2814f031a 0x6400480010006 0x63413440038012)) (q (w 0x2e01582688013 0x26c07680a500fd 0x10406b83050612 0x181c2b885910c2e) (w 0xf92006c0050006 0x2c00480390046 0x1c1e3870d003e 0xc14b800d02ae))) (q (w 0x185a000c001000a 0xadc201859101d6 0x181c2a880010c06 0x50006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  intro h59 h79 h80 h95 h96 h101 h105 h109 h119 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2253949 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1500,Z2972,Z4037⟩,⟨Z512,Z1905,Z3540,(R Z4135 u112 112)⟩,⟨Z949,(R (R Z2221 u111 111) u123 123),Z3826,Z949⟩,⟨Z1201,Z2664,(R (R Z3935 u76 76) u117 117),Z1201⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3122 u123 123) u128 128),(R (R Z4056 u93 93) u112 112)⟩,⟨(R Z587 u16 16),Z1983,Z3595,(R Z4152 u126 126)⟩,⟨(R u82 Z997 82),Z2329,Z3861,(R u82 Z997 82)⟩,⟨Z1264,(R Z2724 u61 61),(R Z3955 u78 78),Z1264⟩⟩,⟨⟨Z262,Z1746,(R u63 Z3267 63),Z4090⟩,⟨(R u80 (R u79 Z751 79) 80),Z2029,Z3697,(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z2460 u16 16),Z3883,(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1363 u59 59),(R u63 Z2815 63),(R Z3999 u112 112),(R Z1363 u59 59)⟩⟩,⟨⟨Z354,Z1795,Z3399,Z4108⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3765,(R u82 Z906 82)⟩,⟨Z1153,(R Z2615 u59 59),(R (R Z3913 u72 72) u117 117),Z1153⟩,⟨Z1403,Z2904,(R Z4018 u93 93),Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1509,Z3007,Z4042⟩,⟨Z521,(R u34 Z1922 34),Z3553,(R Z4139 u112 112)⟩,⟨Z961,Z2230,Z3830,Z961⟩,⟨(R u96 Z1213 96),Z2678,(R (R Z3939 u76 76) u126 126),(R u96 Z1213 96)⟩⟩,⟨⟨Z158,(R u98 (R u65 Z1689 65) 98),(R Z3199 u61 61),(R (R Z4060 u93 93) u117 117)⟩,⟨Z618,(R (R (R Z2008 u101 101) u111 111) u119 119),Z3632,Z4156⟩,⟨(R u82 Z1009 82),Z2344,Z3866,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),Z2756,(R Z3959 u78 78),(R u18 Z1303 18)⟩⟩,⟨⟨Z306,Z1764,Z3317,(R Z4094 u117 117)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2059 u72 72) u112 112),Z3719,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2511,(R (R Z3895 u72 72) u76 76),(R u18 Z1094 18)⟩,⟨Z1369,(R u63 Z2823 63),Z4006,Z1369⟩⟩,⟨⟨Z406,Z1824,Z3456,Z4112⟩,⟨(R u82 Z912 82),Z2170,Z3786,(R u82 Z912 82)⟩,⟨Z1161,Z2630,(R (R Z3917 u72 72) u126 126),Z1161⟩,⟨(R Z1415 u32 32),(R (R Z2910 u119 119) u128 128),Z4023,(R Z1415 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1551 u78 78) u93 93) u126 126),(R Z3093 u59 59),Z4046⟩,⟨(R u79 Z551 79),(R u98 Z1944 98),Z3577,(R Z4144 u117 117)⟩,⟨Z966,Z2240,Z3835,Z966⟩,⟨(R u96 Z1226 96),Z2682,(R Z3944 u78 78),(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u34 (R Z1729 u2 2) 34),(R u63 Z3235 63),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u109 (R u79 Z659 79) 109),Z2014,Z3654,(R Z4160 u117 117)⟩,⟨Z1037,(R u63 Z2388 63),Z3875,Z1037⟩,⟨(R u82 Z1325 82),Z2763,Z3983,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z340 79),Z1777,Z3325,(R Z4098 u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2080,Z3756,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2557 18) 34),(R Z3901 u72 72),(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2860,Z4010,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1836 98),Z3491,Z4118⟩,⟨Z922,Z2181,Z3792,Z922⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R Z3923 u76 76),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 Z1427 96),(R (R Z2934 u59 59) u61 61),Z4028,(R u96 Z1427 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 (R u80 Z1644 80) 96),Z3117,(R Z4051 u93 93)⟩,⟨(R Z562 u76 76),Z1969,Z3589,(R Z4148 u121 121)⟩,⟨(R u18 Z972 18),Z2257,Z3854,(R u18 Z972 18)⟩,⟨Z1242,Z2697,(R Z3949 u78 78),Z1242⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1737 98),(R u63 Z3246 63),Z4082⟩,⟨(R Z692 u16 16),Z2021,Z3680,(R Z4164 u126 126)⟩,⟨Z1052,Z2446,Z3879,Z1052⟩,⟨(R u82 Z1332 82),(R (R Z2804 u117 117) u126 126),Z3992,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z344 79),Z1790,Z3333,(R Z4102 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2125 34),Z3761,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1126,(R u98 (R u82 Z2583 82) 98),(R Z3907 u72 72),Z1126⟩,⟨Z1394,Z2880,Z4014,Z1394⟩⟩,⟨⟨Z460,Z1856,Z3517,Z4122⟩,⟨Z935,(R Z2195 u59 59),Z3803,Z935⟩,⟨Z1186,Z2654,(R Z3929 u76 76),Z1186⟩,⟨(R Z1469 u61 61),Z2966,Z4032,(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1506,Z2977,Z4038⟩,⟨Z515,(R u34 Z1910 34),Z3542,(R (R Z4136 u112 112) u117 117)⟩,⟨Z950,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3827,Z950⟩,⟨(R Z1203 u32 32),Z2665,(R Z3936 u76 76),(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1666 1) 34),Z3192,(R Z4057 u93 93)⟩,⟨(R Z588 u16 16),Z1984,Z3596,(R Z4153 u117 117)⟩,⟨(R u82 Z998 82),Z2341,Z3862,(R u82 Z998 82)⟩,⟨(R (R Z1286 u93 93) u121 121),(R Z2726 u61 61),(R (R Z3956 u78 78) u117 117),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1751,(R u63 Z3269 63),Z4091⟩,⟨(R u80 (R u79 Z752 79) 80),Z2031,Z3706,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1076,(R Z2461 u16 16),Z3884,Z1076⟩,⟨(R Z1364 u59 59),(R u63 Z2817 63),(R Z4000 u112 112),(R Z1364 u59 59)⟩⟩,⟨⟨Z363,Z1796,Z3427,(R Z4109 u117 117)⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3773,(R u82 Z907 82)⟩,⟨Z1154,(R Z2616 u59 59),(R Z3914 u72 72),Z1154⟩,⟨Z1404,(R (R Z2906 u119 119) u128 128),Z4020,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1510,(R (R Z3016 u121 121) u126 126),Z4043⟩,⟨Z522,(R u34 Z1924 34),Z3572,(R (R Z4140 u112 112) u126 126)⟩,⟨Z962,Z2233,Z3831,Z962⟩,⟨Z1215,Z2679,(R Z3941 u78 78),Z1215⟩⟩,⟨⟨Z159,(R u98 (R u65 Z1695 65) 98),(R Z3200 u61 61),(R Z4061 u93 93)⟩,⟨Z624,(R (R Z2009 u111 111) u119 119),Z3639,(R Z4157 u126 126)⟩,⟨(R u82 Z1011 82),Z2345,Z3868,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),Z2757,(R (R Z3960 u78 78) u126 126),(R u82 Z1316 82)⟩⟩,⟨⟨Z307,Z1765,Z3318,Z4095⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2063 u72 72) u112 112),Z3721,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R (R Z2539 u117 117) u121 121),(R (R Z3896 u72 72) u78 78),(R u82 Z1103 82)⟩,⟨Z1375,(R u63 Z2824 63),(R Z4007 u117 117),Z1375⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1826 98),Z3458,(R Z4113 u126 126)⟩,⟨(R u82 Z914 82),Z2171,Z3787,(R u82 Z914 82)⟩,⟨Z1167,(R (R Z2641 u119 119) u123 123),(R (R Z3918 u76 76) u78 78),Z1167⟩,⟨(R u96 Z1421 96),Z2920,(R Z4025 u112 112),(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z1566 63),(R Z3094 u59 59),(R Z4047 u121 121)⟩,⟨(R u79 Z555 79),(R u98 Z1948 98),Z3578,Z4145⟩,⟨Z967,Z2241,Z3837,Z967⟩,⟨(R Z1231 u72 72),Z2690,(R (R Z3945 u78 78) u93 93),(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1730 98),(R u63 Z3236 63),Z4079⟩,⟨Z678,Z2016,Z3658,(R (R Z4161 u117 117) u126 126)⟩,⟨Z1038,(R u63 Z2390 63),Z3876,Z1038⟩,⟨(R u82 Z1328 82),Z2767,Z3984,(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 Z341 79),Z1778,Z3327,Z4099⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2086 u45 45),Z3758,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2560 18) 34),(R (R Z3902 u72 72) u93 93),(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2862,(R Z4011 u121 121),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1837 98),Z3495,(R Z4119 u117 117)⟩,⟨Z924,Z2183,Z3799,Z924⟩,⟨(R (R Z1181 u95 95) u119 119),Z2647,(R (R Z3924 u76 76) u93 93),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u96 Z1433 96),(R (R Z2935 u59 59) u61 61),(R Z4029 u117 117),(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u80 Z1646 80) 96),(R (R Z3118 u123 123) u128 128),(R Z4052 u93 93)⟩,⟨Z568,Z1979,Z3591,Z4149⟩,⟨(R u18 Z981 18),(R (R Z2271 u76 76) u112 112),Z3858,(R u18 Z981 18)⟩,⟨Z1248,Z2699,(R Z3950 u78 78),Z1248⟩⟩,⟨⟨(R Z244 u101 101),(R u98 Z1739 98),(R u63 (R (R Z3247 u59 59) u61 61) 63),(R Z4085 u112 112)⟩,⟨(R Z693 u16 16),Z2026,Z3683,(R Z4165 u121 121)⟩,⟨(R Z1070 u93 93),Z2456,Z3880,(R Z1070 u93 93)⟩,⟨Z1341,(R u63 Z2808 63),Z3994,Z1341⟩⟩,⟨⟨Z345,Z1791,Z3335,Z4103⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2126 34),Z3762,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,(R u98 (R u82 Z2586 82) 98),(R (R Z3909 u72 72) u112 112),Z1129⟩,⟨Z1397,Z2881,(R Z4015 u126 126),Z1397⟩⟩,⟨⟨Z471,Z1868,Z3536,(R Z4123 u126 126)⟩,⟨Z936,Z2205,Z3806,Z936⟩,⟨Z1188,Z2655,(R (R Z3931 u76 76) u112 112),Z1188⟩,⟨(R Z1470 u61 61),Z2968,(R Z4033 u126 126),(R Z1470 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1507,Z2978,Z4039⟩,⟨Z516,(R u34 Z1911 34),Z3543,(R Z4137 u112 112)⟩,⟨Z952,Z2223,Z3828,Z952⟩,⟨(R u96 Z1210 96),Z2670,(R (R Z3937 u76 76) u121 121),(R u96 Z1210 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1668 1) 34),Z3195,(R Z4058 u93 93)⟩,⟨(R Z590 u16 16),Z1991,Z3613,Z4154⟩,⟨(R u82 Z1000 82),Z2342,Z3863,(R u82 Z1000 82)⟩,⟨Z1288,Z2753,(R Z3957 u78 78),Z1288⟩⟩,⟨⟨Z300,Z1752,(R u63 Z3270 63),Z4092⟩,⟨(R u80 (R u79 Z755 79) 80),Z2040,Z3708,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u18 Z1087 18),Z2488,Z3885,(R u18 Z1087 18)⟩,⟨(R Z1366 u59 59),(R u63 Z2820 63),Z4002,(R Z1366 u59 59)⟩⟩,⟨⟨(R Z378 u16 16),Z1799,Z3437,Z4110⟩,⟨(R u82 Z909 82),(R u98 Z2158 98),Z3774,(R u82 Z909 82)⟩,⟨Z1155,(R Z2619 u59 59),(R (R Z3915 u72 72) u121 121),Z1155⟩,⟨Z1410,(R (R Z2907 u119 119) u128 128),Z4021,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1519,Z3071,Z4044⟩,⟨(R Z538 u15 15),(R u98 Z1942 98),Z3574,Z4142⟩,⟨Z963,Z2235,Z3832,Z963⟩,⟨(R u96 Z1217 96),Z2680,(R Z3942 u78 78),(R u96 Z1217 96)⟩⟩,⟨⟨Z194,(R u34 Z1719 34),(R Z3201 u61 61),(R (R Z4062 u93 93) u121 121)⟩,⟨Z626,(R (R (R Z2010 u101 101) u111 111) u119 119),Z3641,(R Z4158 u117 117)⟩,⟨Z1023,Z2348,Z3873,Z1023⟩,⟨(R u82 Z1319 82),Z2761,Z3981,(R u82 Z1319 82)⟩⟩,⟨⟨Z310,Z1766,Z3319,Z4096⟩,⟨(R u18 (R u1 Z836 1) 18),Z2067,Z3722,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),Z2541,(R Z3899 u72 72),(R u82 Z1107 82)⟩,⟨Z1381,(R u63 Z2826 63),(R Z4008 u117 117),Z1381⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1827 98),Z3488,(R Z4115 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2172,Z3789,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R Z3921 u76 76),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1424,Z2922,Z4026,Z1424⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 Z1568 63),(R Z3096 u59 59),Z4048⟩,⟨(R u79 Z556 79),(R u98 Z1949 98),Z3579,Z4146⟩,⟨Z969,Z2242,Z3840,Z969⟩,⟨Z1235,Z2691,(R Z3947 u78 78),Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),(R u63 Z3244 63),Z4080⟩,⟨Z681,Z2019,Z3665,(R Z4162 u121 121)⟩,⟨Z1043,(R u63 Z2399 63),Z3877,Z1043⟩,⟨(R u82 Z1329 82),Z2768,(R Z3985 u93 93),(R u82 Z1329 82)⟩⟩,⟨⟨Z342,Z1780,Z3328,Z4100⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2089 u45 45),Z3759,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2561 18) 34),(R Z3905 u72 72),(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2865,(R Z4012 u121 121),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1839 98),Z3496,Z4120⟩,⟨Z926,(R Z2191 u59 59),Z3800,Z926⟩,⟨Z1182,Z2652,(R Z3927 u76 76),Z1182⟩,⟨(R u96 Z1438 96),(R (R Z2938 u59 59) u61 61),Z4030,(R u96 Z1438 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 (R u80 Z1649 80) 96),(R (R Z3119 u123 123) u128 128),(R Z4053 u93 93)⟩,⟨Z573,Z1981,Z3593,Z4150⟩,⟨(R u18 Z983 18),(R (R Z2275 u76 76) u112 112),Z3859,(R u18 Z983 18)⟩,⟨Z1254,(R Z2721 u61 61),(R (R Z3952 u78 78) u112 112),Z1254⟩⟩,⟨⟨Z249,(R u98 Z1742 98),(R u63 Z3265 63),(R Z4086 u112 112)⟩,⟨(R Z694 u16 16),Z2027,Z3684,(R (R Z4166 u121 121) u126 126)⟩,⟨(R (R Z1071 u93 93) u117 117),(R Z2458 u16 16),Z3881,(R (R Z1071 u93 93) u117 117)⟩,⟨Z1342,(R u63 Z2811 63),Z3995,Z1342⟩⟩,⟨⟨(R u79 Z346 79),Z1792,Z3339,(R Z4105 u112 112)⟩,⟨(R u82 Z902 82),(R u34 Z2134 34),Z3763,(R u82 Z902 82)⟩,⟨Z1140,(R u98 (R u82 Z2587 82) 98),(R Z3911 u72 72),Z1140⟩,⟨Z1398,Z2883,(R Z4016 u126 126),Z1398⟩⟩,⟨⟨Z472,(R Z1874 u45 45),Z3538,(R Z4133 u112 112)⟩,⟨Z938,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3817,Z938⟩,⟨Z1192,Z2656,(R Z3933 u76 76),Z1192⟩,⟨(R Z1471 u61 61),Z2969,(R Z4034 u93 93),(R Z1471 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1508,Z2991,(R Z4041 u112 112)⟩,⟨Z520,(R u34 Z1916 34),Z3546,(R (R Z4138 u112 112) u121 121)⟩,⟨Z960,Z2229,Z3829,Z960⟩,⟨Z1212,Z2673,(R Z3938 u76 76),Z1212⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1669 1) 34),(R Z3198 u61 61),(R Z4059 u93 93)⟩,⟨(R Z591 u16 16),(R (R (R Z2005 u101 101) u111 111) u119 119),Z3620,(R Z4155 u121 121)⟩,⟨(R u82 Z1007 82),Z2343,Z3864,(R u82 Z1007 82)⟩,⟨(R u18 Z1293 18),Z2755,(R (R Z3958 u78 78) u121 121),(R u18 Z1293 18)⟩⟩,⟨⟨Z304,Z1763,(R u63 Z3272 63),(R Z4093 u117 117)⟩,⟨(R u79 Z761 79),Z2043,Z3716,(R u79 Z761 79)⟩,⟨(R u18 Z1089 18),Z2499,Z3886,(R u18 Z1089 18)⟩,⟨(R Z1367 u59 59),(R u63 Z2821 63),Z4004,(R Z1367 u59 59)⟩⟩,⟨⟨(R Z379 u16 16),(R u34 Z1802 34),Z3439,(R Z4111 u121 121)⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3784,(R u82 Z910 82)⟩,⟨Z1156,(R Z2620 u59 59),(R Z3916 u72 72),Z1156⟩,⟨Z1414,(R (R Z2909 u119 119) u128 128),Z4022,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1520,(R Z3092 u59 59),(R Z4045 u117 117)⟩,⟨(R u79 Z550 79),(R u98 Z1943 98),Z3575,(R Z4143 u117 117)⟩,⟨Z964,Z2236,Z3833,Z964⟩,⟨(R u96 Z1223 96),Z2681,(R Z3943 u78 78),(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1720 34),(R u63 Z3234 63),(R Z4063 u93 93)⟩,⟨(R u109 (R u79 Z657 79) 109),Z2011,Z3642,(R (R Z4159 u117 117) u121 121)⟩,⟨Z1032,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3874,Z1032⟩,⟨(R u82 Z1323 82),Z2762,Z3982,(R u82 Z1323 82)⟩⟩,⟨⟨Z316,Z1770,Z3323,(R Z4097 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2074,Z3724,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2551 18) 34),(R Z3900 u72 72),(R u82 Z1109 82)⟩,⟨(R Z1388 u95 95),Z2859,Z4009,(R Z1388 u95 95)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1828 98),Z3489,Z4116⟩,⟨Z917,Z2177,Z3791,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R Z3922 u76 76),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 Z1425 96),(R (R Z2933 u59 59) u61 61),Z4027,(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u63 Z1571 63),Z3111,(R Z4049 u126 126)⟩,⟨(R u79 Z557 79),Z1958,Z3582,(R Z4147 u121 121)⟩,⟨(R u18 Z971 18),Z2252,Z3849,(R u18 Z971 18)⟩,⟨Z1236,Z2696,(R Z3948 u78 78),Z1236⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),(R u63 Z3245 63),Z4081⟩,⟨Z688,Z2020,Z3670,Z4163⟩,⟨Z1044,Z2436,Z3878,Z1044⟩,⟨(R u82 Z1331 82),Z2778,(R Z3986 u93 93),(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z343 79),Z1789,Z3331,(R Z4101 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2122 34),Z3760,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1121 82),(R u98 (R u82 Z2577 82) 98),(R Z3906 u72 72),(R u82 Z1121 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2871,Z4013,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z455 u105 105),Z1855,Z3500,(R Z4121 u121 121)⟩,⟨Z934,(R Z2193 u59 59),Z3801,Z934⟩,⟨Z1185,Z2653,(R Z3928 u76 76),Z1185⟩,⟨(R Z1444 u76 76),Z2965,(R Z4031 u121 121),(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z3120 u123 123) u128 128),(R Z4054 u93 93)⟩,⟨Z575,Z1982,Z3594,(R Z4151 u126 126)⟩,⟨(R u18 Z985 18),(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),Z3860,(R u18 Z985 18)⟩,⟨Z1256,(R Z2722 u61 61),(R Z3953 u78 78),Z1256⟩⟩,⟨⟨Z261,(R u98 (R Z1745 u66 66) 98),(R u63 Z3266 63),Z4088⟩,⟨(R Z695 u16 16),Z2028,Z3686,(R Z4167 u126 126)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z2459 u16 16),Z3882,(R (R Z1074 u93 93) u117 117)⟩,⟨Z1346,(R u63 Z2814 63),Z3996,Z1346⟩⟩,⟨⟨(R Z349 u72 72),Z1794,Z3341,Z4107⟩,⟨(R u82 Z903 82),Z2140,Z3764,(R u82 Z903 82)⟩,⟨Z1151,Z2594,(R Z3912 u72 72),Z1151⟩,⟨Z1402,Z2884,Z4017,Z1402⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z1877 u45 45),Z3539,(R Z4134 u112 112)⟩,⟨Z948,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3823,Z948⟩,⟨Z1198,Z2657,(R Z3934 u76 76),Z1198⟩,⟨(R Z1473 u61 61),Z2971,Z4036,(R Z1473 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
