import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128655343566906) (lf 155655) (lf 155655)) (lf 1035923583082487942) (lf 13758980237) (lf 68727329415221)) (node (lf 81605370723237347941498886) (lf 11879702699) (lf 133605361377491) (lf 3178785)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 6376087631) (lf 3359067)) (node (lf 10805813403) (lf 47834058006599) (lf 130307900334283) (lf 3441023))) (node (node (node (lf 10134610055) (lf 126457662455886) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 114912858267791) (lf 13872528070710125199416)) (node (lf 113811198828687) (lf 132503030849681) (lf 14430134423) (lf 3359023)) (node (lf 7896026202252887867526) (lf 101717107875993) (lf 194621209395299) (lf 3342691)) (node (lf 87421577519247) (lf 127008023044231) (lf 68727060930605) (lf 86871619387416))) (node (node (lf 2885902347) (lf 129205167055019) (lf 62128917192781) (lf 25636634718)) (node (lf 7674638247921714299016) (lf 11289920815357093109778) (lf 136353804779672) (lf 3309881)) (node (lf 32437539397643) (lf 103916399648939) (lf 127558852821158) (lf 3539307)) (node (lf 10625473221738958618640) (lf 15638012041) (lf 1974385) (lf 123155772080156))) (node (node (lf 95118293082253) (lf 12684992683) (lf 132505178579089) (lf 3449251)) (node (lf 12013756563) (lf 4094107701) (lf 14698520733) (lf 3162443)) (node (lf 120407060603019) (lf 139100905971869) (lf 132506789404841) (lf 3309941)) (node (lf 1368103) (lf 120410282221707) (lf 64329148424243) (lf 1425454)))) (node (node (node (node (lf 1204363) (lf 1687630) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 1941709) (lf 13724936101522781667380)) (node (lf 87420906365063) (lf 11879702671) (lf 133055538446547) (lf 3293473)) (node (lf 118207768879251) (lf 100617327796375) (lf 6375989279) (lf 3490139)) (node (lf 12684894365) (lf 47834057990151) (lf 129758144512170) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 123159932829786) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 114363102478478) (lf 16712114361)) (node (lf 7600842271574581174406) (lf 1080961229026328744) (lf 15101255881) (lf 3522863)) (node (lf 31338296188951) (lf 833265998702641304) (lf 16242262243) (lf 3457383)) (node (lf 720663361889681550) (lf 1646665) (lf 139104396091627) (lf 117657945423896))) (node (node (lf 10403045515) (lf 1053937981860438154) (lf 101553310987325458780586000) (lf 8658034801)) (node (lf 1204243) (lf 133602810945683) (lf 1558297154224275482) (lf 3522875)) (node (lf 32437673615371) (lf 33539064504349) (lf 66528037642343) (lf 3342701)) (node (lf 88521357598865) (lf 58829979623499) (lf 13577380161132188991568) (lf 102265185058846))) (node (node (lf 25839664226311) (lf 15906349229) (lf 8265082710607389065360) (lf 3383707)) (node (lf 86321931657363) (lf 12685058227) (lf 16980385949) (lf 3457359)) (node (lf 102815008776331) (lf 1532079) (lf 136905372803273) (lf 3424633)) (node (lf 30239724199943) (lf 129206509461643) (lf 1666395641519685682) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 1884262) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 44535523139599) (lf 139104664576181)) (node (lf 113810124972175) (lf 792729753094504590) (lf 7852433491) (lf 3260709)) (node (lf 118207768879239) (lf 31339772813337) (lf 12987084341976450596896) (lf 3408225)) (node (lf 18144022454287) (lf 118211393167559) (lf 129207784521898) (lf 102264245534736))) (node (node (node (lf 92919001325703) (lf 128658296356966) (lf 92919001325703) (lf 92919001325703)) (lf 58827831894059) (lf 53331750412365) (lf 1711438235534524524)) (node (lf 26939175854089) (lf 63225878454323) (lf 14430052505) (lf 3309875)) (node (lf 10268893321) (lf 33539064422427) (lf 1612345848116297798) (lf 3211625)) (node (lf 53328528793629) (lf 14027399367) (lf 139104127639725) (lf 131951596797976))) (node (node (lf 13624369291) (lf 3288703019) (lf 123709085573321) (lf 3187075)) (node (lf 3422773267) (lf 133603213598867) (lf 14698569883) (lf 3547567)) (node (lf 50031738707979) (lf 68723570860061) (lf 66527500754985) (lf 3482023)) (node (lf 123705863905425) (lf 58829979607051) (lf 132507057856721) (lf 119857371365406))) (node (node (lf 25840603750411) (lf 26941189349391) (lf 63228026200147) (lf 3244315)) (node (lf 30238650343447) (lf 16443187381) (lf 138553499271324) (lf 3162451)) (node (lf 6862900449933387776138) (lf 1433759) (lf 1117020816129196200) (lf 3219847)) (node (lf 10847144912192706764806) (lf 1053962173263995018) (lf 134156727894194) (lf 131953610063926)))) (node (node (node (node (lf 4765048839) (lf 2031736) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 12322848423588720623630) (lf 138555110105268)) (node (lf 113811198697611) (lf 62125695688721) (lf 1540282755446358038) (lf 3211559)) (node (lf 118208171532423) (lf 11511025036863824265240) (lf 1859683) (lf 3539297)) (node (lf 10551960966121102983190) (lf 118210990497927) (lf 62129722712109) (lf 123154966773776))) (node (node (lf 1138699) (lf 129204361732267) (lf 44535523123217) (lf 16980549869)) (node (lf 44533509529617) (lf 63225610002451) (lf 16711950489) (lf 3473719)) (node (lf 1269787) (lf 1414163272302936090) (lf 128108608643271) (lf 3391851)) (node (lf 18143888220177) (lf 1712329) (lf 132507057627309) (lf 102265050841116))) (node (node (lf 86321394720907) (lf 7315267629) (lf 123709085573265) (lf 3285391)) (node (lf 12013707411) (lf 1089973376486105234) (lf 15101288653) (lf 3260741)) (node (lf 120407194837147) (lf 139100906021045) (lf 13282196222757367775272) (lf 3424627)) (node (lf 1417385) (lf 120410416455883) (lf 132506722107568) (lf 131951999451166))) (node (node (lf 43432789794823) (lf 1360113478899417102) (lf 63227757748243) (lf 3440927)) (node (lf 47830836371475) (lf 31339772698647) (lf 6510338135) (lf 3424599)) (node (lf 8043618172539877081226) (lf 178126521466952) (lf 1630362445917470794) (lf 3506557)) (node (lf 127005875364007) (lf 7315529805) (lf 68727597867123) (lf 113262180548666))))) (node (node (node (node (node (lf 141838208024582) (lf 131953878499386) (lf 141838208024582) (lf 141838208024582)) (lf 1035927981128999046) (lf 1712333) (lf 68727597867093)) (node (lf 87420906365067) (lf 97318524510351) (lf 120410953375891) (lf 3211553)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 6376087583) (lf 3391835)) (node (lf 10537361557) (lf 56630151028807) (lf 130307900137643) (lf 3473791))) (node (node (node (lf 11208351879) (lf 128656685744206) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 113813078204559) (lf 1693423836756607032)) (node (lf 6420178585566483398790) (lf 132503030833297) (lf 14430036119) (lf 3408175)) (node (lf 7896026205551489900678) (lf 136901614297257) (lf 133606435250403) (lf 3359079)) (node (lf 10671579287) (lf 963883583378350214) (lf 13429734148749316948012) (lf 100065759117336))) (node (node (lf 5033385995) (lf 129204361715851) (lf 53331750395921) (lf 8658067577)) (node (lf 7674638256168252850316) (lf 133602945179827) (lf 136354475868312) (lf 3359035)) (node (lf 50031738724379) (lf 12550824107) (lf 127558852591782) (lf 3178861)) (node (lf 10625756950164750401552) (lf 1663051) (lf 62129722695729) (lf 126454307012636))) (node (node (lf 112710479126669) (lf 15906218155) (lf 132506252353737) (lf 3482023)) (node (lf 14161240211) (lf 7852204085) (lf 16980336797) (lf 3342667)) (node (lf 120409073885339) (lf 139100905906333) (lf 136904835915977) (lf 3342709)) (node (lf 30239724216359) (lf 129206375243915) (lf 63228563054643) (lf 102266795671606)))) (node (node (node (node (lf 9799024774) (lf 1753174) (lf 9799024774) (lf 9799024774)) (lf 3825541159) (lf 1679501) (lf 13724936103172250435636)) (node (lf 96216999387271) (lf 11745452199) (lf 119861130453138) (lf 3178789)) (node (lf 87421443301511) (lf 12282290327) (lf 1843297) (lf 3539291)) (node (lf 6936696433977169445004) (lf 56630151012359) (lf 1062978719843958954) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 114363102445710) (lf 136905574121656)) (node (lf 7600842271574514024582) (lf 1466419) (lf 16711950551) (lf 3244337)) (node (lf 10330428900450345598984) (lf 1531963) (lf 1892455) (lf 3506535)) (node (lf 1318945) (lf 5436416071) (lf 132507057873101) (lf 119856968712216))) (node (node (lf 11476787339) (lf 1053944578930204810) (lf 123709085573325) (lf 8658034785)) (node (lf 1812127763) (lf 102816619585683) (lf 1558297154224209946) (lf 3244349)) (node (lf 50029859659787) (lf 68723570860085) (lf 62129454243913) (lf 3285391)) (node (lf 123705863954577) (lf 58829979639883) (lf 13577380161132188991536) (lf 1294366))) (node (node (lf 25840603766799) (lf 15906218125) (lf 1728595) (lf 3211535)) (node (lf 99516339658901) (lf 12148170901) (lf 16980222109) (lf 3490127)) (node (lf 120407194820747) (lf 1532063) (lf 136905372803241) (lf 3449251)) (node (lf 56628540203047) (lf 129207314768011) (lf 1666395090623021106) (lf 123157516910646)))) (node (node (node (node (lf 4764852231) (lf 1917034) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 44535523106831) (lf 139104933028021)) (node (lf 113811198713999) (lf 1450033) (lf 1761367) (lf 3309861)) (node (lf 118209782161559) (lf 66524279136309) (lf 12987084341976450596896) (lf 3473761)) (node (lf 18144022421519) (lf 127007486189767) (lf 1941613) (lf 1179664))) (node (node (node (lf 92919001391241) (lf 131957099724906) (lf 92919001391241) (lf 92919001391241)) (lf 58827026554891) (lf 62127843434573) (lf 14020102025498824900668)) (node (lf 26940249612303) (lf 63225475784723) (lf 16711868569) (lf 3359031)) (node (lf 10268876937) (lf 32439015923739) (lf 1612345848116297766) (lf 3309929)) (node (lf 18144022437905) (lf 1646791) (lf 130307900154029) (lf 136349643374616))) (node (node (lf 13624500363) (lf 4094009387) (lf 132505178595529) (lf 3195139)) (node (lf 5570256915) (lf 837769598330101906) (lf 14698504347) (lf 3178821)) (node (lf 85232590957988797898440714) (lf 68723570810909) (lf 66528037642313) (lf 3506545)) (node (lf 1008894837821505688) (lf 12175256455500821782538) (lf 132506990739664) (lf 123155906297886))) (node (node (lf 43432789794827) (lf 26941189316623) (lf 63227623530515) (lf 3522845)) (node (lf 47830836387863) (lf 1499191) (lf 138553096503452) (lf 3342675)) (node (lf 8043618172539944263826) (lf 102266796621982) (lf 1117024664621220008) (lf 3375485)) (node (lf 127005338443943) (lf 1679437) (lf 134156727763122) (lf 136351656640566)))) (node (node (node (node (lf 9597689991) (lf 2064508) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 12322848423588720590862) (lf 2039929)) (node (lf 96217938911367) (lf 11216124826914660876304) (lf 1540282755446259734) (lf 3309863)) (node (lf 118209782210711) (lf 11511308765289616048152) (lf 63229100089443) (lf 3162467)) (node (lf 10551960966121102983182) (lf 127008023109831) (lf 68726792478797) (lf 126453501706256))) (node (node (lf 1812062219) (lf 102815948431499) (lf 62128917192783) (lf 16980484285)) (node (lf 97316511015049) (lf 63225878437907) (lf 16711753881) (lf 3522871)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 128108608413863) (lf 3441003)) (node (lf 53328528777241) (lf 15638077641) (lf 1080994218401956012) (lf 1277980))) (node (node (lf 95117487743115) (lf 7315365933) (lf 132505178595473) (lf 3293443)) (node (lf 10403111059) (lf 1482805) (lf 16980386011) (lf 3293509)) (node (lf 102814874558611) (lf 103916399599773) (lf 13282196226605859799080) (lf 3506547)) (node (lf 1482921) (lf 129206509478091) (lf 1085497268139327664) (lf 136350046027806))) (node (node (lf 43433863536647) (lf 1360113478899384334) (lf 63228026183699) (lf 3473695)) (node (lf 47832446984211) (lf 30239992635415) (lf 6510338127) (lf 3473751)) (node (lf 1286173) (lf 1679561) (lf 1630362445917470762) (lf 3359103)) (node (lf 127005338427527) (lf 14027432139) (lf 66528306159701) (lf 119859250413626))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 1035927981531652230) (lf 15906513101) (lf 68727597867061)) (node (lf 96216999387275) (lf 11879702695) (lf 133605092909203) (lf 3244321)) (node (lf 87421443301523) (lf 12416639155) (lf 6376054863) (lf 3440987)) (node (lf 10537361549) (lf 56630687899719) (lf 129207851638955) (lf 3506559))) (node (node (node (lf 13355835527) (lf 138552290541646) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 114363102478534) (lf 1693423836756508728)) (node (lf 7600842263877932630150) (lf 132503030800529) (lf 118211661586583) (lf 3440943)) (node (lf 7896026205551422750854) (lf 136901614297241) (lf 15705358563) (lf 3408231)) (node (lf 10671579279) (lf 1035941177416278150) (lf 13429788191944845393964) (lf 102264782405656))) (node (node (lf 10403029131) (lf 129205167022219) (lf 62128917192777) (lf 8658067569)) (node (lf 7674638256168252850312) (lf 102816485367955) (lf 1794139) (lf 3391803)) (node (lf 32437673615379) (lf 846779546229620890) (lf 127008761233574) (lf 3244397)) (node (lf 88521357631641) (lf 50033081294923) (lf 62129722499121) (lf 128653330300956))) (node (node (lf 112711552868493) (lf 12685025453) (lf 132505178546321) (lf 3514795)) (node (lf 14161436819) (lf 7852236853) (lf 16980385997) (lf 3359055)) (node (lf 102815008776339) (lf 851282596235411612) (lf 136904835915945) (lf 3252619)) (node (lf 56628003282983) (lf 129207314800843) (lf 1666395641519816786) (lf 1490998)))) (node (node (node (node (lf 1105927) (lf 1785946) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 1695823) (lf 139104933028083)) (node (lf 113809185431687) (lf 11745452175) (lf 133055269986450) (lf 3195173)) (node (lf 118208171548823) (lf 828762948696850582) (lf 1585337444088922192) (lf 3318163)) (node (lf 1302559) (lf 56630687883271) (lf 129758144315562) (lf 86871082516496))) (node (node (node (lf 7305658333200028598407) (lf 128657893703776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 113813011087502) (lf 2072701)) (node (lf 1187857) (lf 32439284441139) (lf 15101255833) (lf 3162419)) (node (lf 10268893333) (lf 33539064487979) (lf 57731273482279) (lf 3539303)) (node (lf 18144022470681) (lf 7047028807) (lf 132507057873069) (lf 123155503644696))) (node (node (lf 13624270987) (lf 1053944579064422538) (lf 132505178595533) (lf 8657969249)) (node (lf 3422740499) (lf 133603213631667) (lf 12765570287405265141786) (lf 3309885)) (node (lf 50031738740763) (lf 33539064438813) (lf 62129454243881) (lf 3375473)) (node (lf 88521223381137) (lf 50033081278475) (lf 13577380161132188794928) (lf 113260301500446))) (node (node (lf 43432789811215) (lf 8707709976289488486540) (lf 50033618231379) (lf 3244303)) (node (lf 98966248267922) (lf 16443154611) (lf 138553499271372) (lf 3539279)) (node (lf 120409073868947) (lf 1499311) (lf 132506789159081) (lf 3539321)) (node (lf 56628003266567) (lf 1053962173398221003) (lf 134706483716275) (lf 126456051843126)))) (node (node (node (node (lf 2617434119) (lf 1966192) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 43435743043599) (lf 136355885498548)) (node (lf 96217938911371) (lf 62125695688749) (lf 47834326425623) (lf 3326245)) (node (lf 118208171532435) (lf 66524279136297) (lf 1843409) (lf 3490145)) (node (lf 17044242358287) (lf 113812943986823) (lf 68727060930667) (lf 113259361976336))) (node (node (lf 110511187435657) (lf 58827831861259) (lf 53331750412361) (lf 1711438235534524476)) (node (lf 44532435656719) (lf 32439284424723) (lf 16711950537) (lf 3408183)) (node (lf 10805780617) (lf 1414163272303001642) (lf 1612345848116068390) (lf 3342697)) (node (lf 53328528793625) (lf 15638012103) (lf 139104396091597) (lf 138548666662936))) (node (node (lf 7453250302387237781643) (lf 7315234859) (lf 114912858284177) (lf 3227907)) (node (lf 5570453523) (lf 1089973376620331187) (lf 120410684874907) (lf 3195205)) (node (lf 87421711769747) (lf 11658900734476825231388) (lf 66528037642281) (lf 3539313)) (node (lf 368681) (lf 12175328513094859710474) (lf 132506990739632) (lf 126454441230366))) (node (node (lf 43433863536651) (lf 25841409253391) (lf 63228026216531) (lf 3359007)) (node (lf 47832447000599) (lf 31339772796967) (lf 138553499156636) (lf 3359063)) (node (lf 8043618172539944263818) (lf 630857) (lf 1925227) (lf 3391869)) (node (lf 100616656707719) (lf 5436448843) (lf 133605831098546) (lf 138550679928886)))) (node (node (node (node (lf 10134560903) (lf 119860592590926) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 12322848423038629232654) (lf 66528306077753)) (node (lf 113810124955783) (lf 132503030849709) (lf 12617996332616565440534) (lf 3309867)) (node (lf 118209782145159) (lf 101717107974297) (lf 194620672491619) (lf 3228003)) (node (lf 10551960966121102950414) (lf 118211393151111) (lf 68726792478765) (lf 136349106503696))) (node (node (lf 2885804043) (lf 129205167038635) (lf 53331750412305) (lf 139104597409980)) (node (lf 6493974569610265067656) (lf 11289668611578937106450) (lf 136354475983048) (lf 3211577)) (node (lf 50029859676187) (lf 12685107379) (lf 127008828350631) (lf 3457387)) (node (lf 53328528777233) (lf 1908937) (lf 1135037413930401964) (lf 113260167282716))) (node (node (lf 112709673787531) (lf 90673421238059478307651596) (lf 132506252353741) (lf 3326211)) (node (lf 12013723795) (lf 3825639475) (lf 15101288605) (lf 3342661)) (node (lf 120407060603027) (lf 139100906021037) (lf 136905372803303) (lf 3228021)) (node (lf 1482925) (lf 113813212455051) (lf 1990771) (lf 138549069316126))) (node (node (lf 43433863667727) (lf 1360112928808026126) (lf 12470404365078758055954) (lf 3490079)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 6510338079) (lf 3490135)) (node (lf 33537319477275) (lf 1671368) (lf 1630362445917274154) (lf 3383707)) (node (lf 127005875298439) (lf 1679563) (lf 66528306159669) (lf 123157785346106))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 14027432077) (lf 13724918087124272185396)) (node (lf 113809185431691) (lf 97318524477583) (lf 133605361344659) (lf 3277089)) (node (lf 100615582834835) (lf 12282388647) (lf 6376054815) (lf 3473755)) (node (lf 10805813389) (lf 56630687948871) (lf 129758144512202) (lf 3539327))) (node (node (node (lf 11208417415) (lf 119861129461846) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 936862535504150670) (lf 16712114409)) (node (lf 7600842271574581174410) (lf 797232803100295312) (lf 118211594469526) (lf 3457327)) (node (lf 1253401) (lf 136901614280857) (lf 16242229475) (lf 3424615)) (node (lf 10671546511) (lf 1035945575462789254) (lf 13429788193594314162220) (lf 1245208))) (node (node (lf 13624254603) (lf 837765199746654346) (lf 62128917192721) (lf 8658067553)) (node (lf 7674638256168252833928) (lf 133603213615283) (lf 1558297154224275530) (lf 3506491)) (node (lf 50029859659795) (lf 1548349) (lf 1908841) (lf 3309933)) (node (lf 88521357631633) (lf 58829174317131) (lf 62129454063665) (lf 100066161770526))) (node (node (lf 1171471) (lf 15906250925) (lf 132506252353681) (lf 3547567)) (node (lf 7748434236364146507923) (lf 12416622771) (lf 15101173917) (lf 3440975)) (node (lf 120407194820755) (lf 1532087) (lf 128108608430249) (lf 3375481)) (node (lf 56628540153895) (lf 120410416439435) (lf 1666395641519816754) (lf 117659958689846)))) (node (node (node (node (lf 1543626759) (lf 1835104) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 44535523139655) (lf 136905641320629)) (node (lf 96217938927759) (lf 11745419407) (lf 133055538421906) (lf 3227941)) (node (lf 100615582834823) (lf 1515577) (lf 1585337444088922144) (lf 3375457)) (node (lf 18144022454295) (lf 12027664488512367419398) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 131956428636256) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 1712209) (lf 68727329366077)) (node (lf 44531361898509) (lf 63225610018867) (lf 16711868617) (lf 3277107)) (node (lf 10805780631) (lf 33539064487963) (lf 57731273252903) (lf 3178857)) (node (lf 18144022470673) (lf 7047094345) (lf 139104127639757) (lf 126454038577176))) (node (node (lf 11476885643) (lf 1417261) (lf 114912858316945) (lf 3162371)) (node (lf 5570224147) (lf 133602945163411) (lf 14698569931) (lf 3350935)) (node (lf 50031738707987) (lf 68723570860077) (lf 66527500755017) (lf 3457393)) (node (lf 123705863938193) (lf 58829174300683) (lf 13577380161131920359472) (lf 117658348077086))) (node (node (lf 43433863553039) (lf 1433647) (lf 63227757764691) (lf 3375385)) (node (lf 1237015) (lf 12685090997) (lf 123159933714588) (lf 3244369)) (node (lf 120409073868939) (lf 1499295) (lf 1080992019110232232) (lf 3187075)) (node (lf 10847144907794660253702) (lf 981897982156300426) (lf 134156727894226) (lf 128655075131446)))) (node (node (node (node (lf 4764917767) (lf 1982578) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 12322848423588720623686) (lf 138554908754100)) (node (lf 113810124955787) (lf 62125695688745) (lf 1540282755446358086) (lf 3162407)) (node (lf 118209782145171) (lf 66524279136281) (lf 1843361) (lf 3514795)) (node (lf 86441664234464075638292494) (lf 127008023060679) (lf 62129722712141) (lf 119856431841296))) (node (node (lf 900812294652502150) (lf 10994736881380184383498) (lf 62127843434569) (lf 1711438235534458940)) (node (lf 44533509398543) (lf 63225878470707) (lf 15101141145) (lf 3424567)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 1612345298024710182) (lf 3359083)) (node (lf 53328528793617) (lf 13490512009) (lf 139104396091565) (lf 86871887822876))) (node (node (lf 42333143965709) (lf 4094042157) (lf 132506252353743) (lf 3260675)) (node (lf 10403094675) (lf 1089971177462849682) (lf 120410617757850) (lf 3227973)) (node (lf 87421711769739) (lf 103916399665309) (lf 13282160193960348811304) (lf 3391859)) (node (lf 160532187676712) (lf 12175328519691929477130) (lf 132506990543024) (lf 128653464518686))) (node (node (lf 25840603750407) (lf 1360113478899417126) (lf 50033618214931) (lf 3408159)) (node (lf 30238650327059) (lf 31339772796951) (lf 6510338139) (lf 3408215)) (node (lf 8043618171440365453450) (lf 696393) (lf 59930564976683) (lf 3416479)) (node (lf 127005875314855) (lf 7315497035) (lf 2007157) (lf 1523770)))) (node (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 114912858300559) (lf 1693423836756607080)) (node (lf 113811198697607) (lf 132503030849705) (lf 14430134471) (lf 3457325)) (node (lf 7896026205551489900690) (lf 136901614297269) (lf 194621209362531) (lf 3309923)) (node (lf 10551960965571011592206) (lf 127007486173319) (lf 68727060930637) (lf 85772107743256))) (node (node (lf 5033287691) (lf 129204227498123) (lf 62127843434513) (lf 1056863)) (node (lf 7674566190327676371080) (lf 11289920813158069854226) (lf 123159665246360) (lf 3277113)) (node (lf 32437539397651) (lf 12685107371) (lf 127558852821190) (lf 3506539)) (node (lf 53328528744465) (lf 1646729) (lf 1135039063399170220) (lf 119857237147676))) (node (node (lf 112710479093899) (lf 11879686315) (lf 123709085556881) (lf 3350935)) (node (lf 14161207443) (lf 4094074931) (lf 16980336845) (lf 3342663)) (node (lf 102814874558603) (lf 139100906021021) (lf 132506789404873) (lf 3277173)) (node (lf 12081004712) (lf 129207314784459) (lf 64329148555315) (lf 100067235512366))) (node (node (lf 81605370651179753903570950) (lf 97318524510375) (lf 12470512451469814947858) (lf 3522847)) (node (lf 47830836371463) (lf 1396146674501828630) (lf 6376087639) (lf 3539287)) (node (lf 10478020867438799962124) (lf 1630279) (lf 1630361895557480490) (lf 3408255)) (node (lf 819750800968704134) (lf 15906480331) (lf 68727329415253) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20d63c982990fc1 0x20de21d84fb082d 0x10a241cc3b906f9 0x14c241dc42d0762) (w 0x1ac13c483d86fe 0x21063be8722907f 0x1a9233ac77d0ce9 0x5340cc48438ed6)) (q (w 0x211e02580a2908b 0x24c424c44f0851 0x1da63b587689097 0xdf2426c5230a7d) (w 0x152430f484f8962 0x214e33a870e90a3 0x1e143204855833a 0x19f442cc66510af))) (q (q (w 0x190242ec19d10b7 0x1d9c42fc6690ef6 0x218e3be876690c3 0x1904387877d0ef5) (w 0x1b0a433c51310cb 0x1c3434946c38efa 0x21a61bc81d70db6 0x1ca2435c8610c45)) (q (w 0x21be29b886d8cc6 0x1aca438c86110a1 0x8642b9486390c6 0x21d61fd883890e7) (w 0x1df43a648778856 0x152432085cf0ef6 0x113c22a837c8ef7 0x21ee1ee837c90f3)))) (q (q (q (w 0x66c33fc6670cfd 0x21f63208787029a 0x1e1a43fc1eb04ed 0x19ea440c6410cce) (w 0x10aa441c6a70ea2 0x1154215488586fe 0x22260a6819a910f 0x9e2445c8770859)) (q (w 0xb44005488d8462 0x224622c842a911f 0x1a2c356c76f0d59 0x1862449c1d7057e) (w 0xd2c319489585e2 0x172a44bc6430c0a 0x66a44cc2970aaa 0xb9c16948839106))) (q (q (w 0x203c26d881a9137 0x16a42e9489d901a 0x22863b286d6913f 0x1fda451c60d0be5) (w 0x1c42452c81b06be 0x4da453c7750eee 0x1c5c38a48a98642 0x1ba63a886e89157)) (q (w 0x1ada375c7170dd5 0x214c28848ad8cc2 0x5740b0800a915f 0x1c063be87009163) (w 0x199436348b38e1e 0x22de3bb86c4916b 0x22d438448b98cee 0x22ee323881a916b))))) (q (q (q (q (w 0x109245ec45106f9 0x136445e48bf8736 0x1e063c086409183 0x12dc461c4e506f9) (w 0x220644086ba918b 0x1a9a463c3e71011 0x232e13d88c98cc6 0x233640784f91015)) (q (w 0x5ce0ba800902e5 0x20240bac44b06f9 0x1f2c283880a919f 0x59c0b5800a91a3) (w 0x2356431830091a7 0x1be246bc2ab066d 0x236633c86f98ed6 0x1df437a48db8936))) (q (q (w 0x19e645686788deb 0x1d562e786670ea9 0x190435387510f05 0x1aa246ec27b0d4f) (w 0x1bfc13d88df8cce 0x238e37c86e691c3 0x1dd2472c4df06f9 0x199433e48e78eee)) (q (w 0x1af43b8868c8ccb 0x236c0cb467d83ae 0xb0432c86ae832f 0x1b4c1bc46598d22) (w 0x75c32f869491d3 0x1a56252842c8cbf 0x23ae40480970015 0x17c2120c2410b19)))) (q (q (q (w 0x1df437248ed8c1a 0x23be3bb87028dcb 0x190c40c48f18dee 0x23d61c8842a91e7) (w 0x19ea47bc6491031 0x192c40c48f98dd2 0x21b437d48fb901e 0x210e42186b691fb)) (q (w 0x10ac212804d0145 0x24061fe837c91ff 0x14d2481c44b084a 0x146c3eb49058a92) (w 0x8e42d9858a920f 0x8642ec458b87b6 0x4ec3e14909842a 0x1e123e1c7ff0faa))) (q (q (w 0xef42ec47858e2e 0x198c3a7490b8772 0x1442c68528921b 0x984134858c921f) (w 0x1cde3be87369223 0xce23bec39f0855 0x135a489c3510462 0x1dac3ac491588d6)) (q (w 0x245e20285bc8eb3 0xa9a48cc5d90baa 0xe74016491b8436 0x247e3b38624923b) (w 0x248608c81150015 0xbf2491c42f0855 0xadc118827d1086 0x249e3b7864e924b)))))) (q (q (q (q (q (w 0x24a60eb80030d16 0x1d5a495c22b0466 0x8c413e47578eee 0x19443278002925b) (w 0x19461d883a68c9f 0x17a2497c0290855 0x2c413e49318bf2 0x198433786a50256)) (q (w 0xc0435986b70cd2 0x1892058c0f5062e 0x10a2095c30110c6 0x1a8a328c42d0ca2) (w 0x114c1be46618eee 0x199e33386c88cdf 0x161a359c5f90c69 0x7ac29b46b78a32))) (q (q (w 0x218e36187728d93 0x1642331c6630d71 0x10b2499c04f00a2 0x1342c8493587ca) (w 0x152448f49378096 0x111c14c85ce923f 0x24ee2a486249273 0x1cf249ec5a90b11)) (q (w 0x198c394493f8ea2 0x1ca615b83368cc7 0x1ce24a0c2310af9 0x251635a89438eee) (w 0xcd24a3c4530855 0x157c2e949498cce 0x198633087389297 0x1bc239cc57f04f2)))) (q (q (q (w 0x14c2378c6d30ede 0x1dbc370494d8a8e 0x253e1f284d68dc3 0x254646880a10fc1) (w 0xc0249dc63f1275 0x165431b495383c2 0x2841b7820492ab 0xdf422883930852)) (q (w 0x2344466802b09b2 0x141440483e512af 0x256640584ff101a 0x10940bac45102e9) (w 0x202446683e512b2 0x202c27f880d0a0a 0xdf4228842492b3 0x141440488cd09b2))) (q (q (w 0x256e40584ff101a 0x20324aec5d31029 0x141440484ff12ae 0x20624abc95b1016) (w 0x22f4215495f862e 0x255c1ec88cd0056 0x141440484ff101a 0xe4c21548bd9016)) (q (w 0x8141be845112c3 0x22f41ec836f06e2 0x20244ab88d1119a 0x202c27f880d0a0a) (w 0x146441a8738917b 0x2424118853f102a 0x8140ff87f70432 0x107c211836f06d6))))) (q (q (q (q (w 0x28404e809112a2 0x202446888bd00ce 0x2564409880b0a0a 0xdf220fc9570786) (w 0x120c25387398722 0x20341f383d90016 0x203245ec7cb0a06 0x1f2c005850307ce)) (q (w 0x22f208dc11b022e 0x46e20f811b06de 0x129c1d2c3b30749 0x14241b787ca917b) (w 0x46e08d880912af 0x20224acc4a906f9 0xac43a89570856 0x135a08dc11b0046))) (q (q (w 0x16542e649638902 0x1c9e3b5872692cb 0x233a3b5c39b0859 0xdf2467c80908a2) (w 0x10941c8896789b2 0x25ae024842892d3 0x25a640488cf12d1 0x13f4281880f101a)) (q (w 0x46c4ab836f0f96 0xd443dd411b883e 0x25b61b8820492af 0x25be013802b094d) (w 0x135a41cc4031071 0x20343e5896f11a6 0x203c27b84fd12e3 0x25d620f817512e7)))) (q (q (q (w 0x10a24b9c973083d 0x259c40649778142 0x1f2c1c8850312f3 0x46c1028977084a) (w 0x107c4ba88bf12e6 0x8c015842692e7 0x25ce4ba897312f7 0x2024284850112e1)) (q (w 0x10924b8c41f12e6 0x27447549738722 0x140c3e548eb9012 0x25a4102880d12ee) (w 0x202446788bf12f6 0x259a4b4c11b083e 0x25ee40689758952 0x25a620f89690a02))) (q (q (w 0x10a421684030e71 0x20243e5848311d6 0x13dc27d84fd101a 0x107c4b88969101e) (w 0x25c61ec837c92d3 0xdc43e58503101a 0x107c1cd8391040a 0x25f601589690236)) (q (w 0x6a24bfc3e106f9 0xac46989818a2e 0x25b41cb837c9307 0x20344c1892107c2) (w 0x13ec28087cb101e 0x107c4be88090a12 0xf8601589690236 0x25b601584230749))))))) (q (q (q (q (q (q (w 0xf844b683971201 0x20221f0c969083e 0x4543e5850912e2 0x25a420f8483094e) (w 0x14a429f496d87c2 0x864242837d07b6 0x28449081ff094e 0x140428188090f96)) (q (w 0xf8408d896d101a 0x107c4b4804d0016 0x25f6254880e92e3 0x203a4c1c41f09ee) (w 0x45425487cb09fa 0x260c4068483094e 0x2c1f0841f12e2 0x8124b8c969009a))) (q (q (w 0x81608d8971051e 0x203c4b8c8cf0855 0x203428084f71012 0x2c10283e112da) (w 0x260e1dc842a92db 0x20244bec4fb12f9 0xf8420f896d1306 0x25f420f496d840a)) (q (w 0x203427b880e92fb 0x202421583e708a2 0x8141f0896912fa 0x231c406445192da) (w 0x25c2463c4f709f6 0x8141f08971881a 0x25a44b688c7101e 0x14044bf880c840b)))) (q (q (q (w 0x11464b4896d08a2 0x81622882051011 0xf84215887512d1 0x24921f0c2050046) (w 0x1fdc3f0881300de 0xdc418b83df0f26 0xdf440c81cb06d6 0x12ac0d488170f4e)) (q (w 0x135424084ad0952 0x1f9420f81e112de 0x9c01189690236 0x203c28487cb040a) (w 0x2024280880d09f6 0x151c4ae411b87c2 0x19a43b386251276 0x175c10f8570840b))) (q (q (w 0x134c1f843e18ba6 0x203220fc3fd00a2 0xf6c1ef88090a02 0x13564ac880a88a3) (w 0x13ec2828669901e 0x13dc33449259012 0x24941f2880d09fe 0x129a20fc41f08a2)) (q (w 0x26044074451873a 0x107c28484fb0f96 0x2c1df891c8cd3 0xf641f3848306fa) (w 0x24961d9837c923b 0x46c48e893b894e 0x19a6334880907b2 0x2c4180884304ed))))) (q (q (q (q (w 0xdf2058c0f5062e 0x26044684843896a 0x107e20f8669119a 0x19a640783fd12b1) (w 0x203427f84f71016 0xdec481441f883e 0x202c4ac841f0846 0x2c2481c80d09fe)) (q (w 0x1f94408823103d6 0xdbc0dc85430fee 0x12d43d3881906d6 0x2443c983bd096e) (w 0x256440588d112a2 0x46c26e87bb06fa 0x204c1ec841f0846 0x23aa058c90307ca))) (q (q (w 0x13f440687cb0906 0x203c253811b89ee 0x103421180b1119a 0x13ec33440b1883e) (w 0x2c440485051016 0x107e11887f68163 0x1092334c58d1025 0x2c440489039072)) (q (w 0x14044bd880e923b 0x2c44ad891d09f6 0x25461b787e4923b 0x24924adc36b0fed) (w 0x2576406891d09b2 0x8c428c85891025 0x1c8c13e8537044e 0x206418b82050d42)))) (q (q (q (w 0x12b425584090f4e 0x1f9403381eb12b2 0xdac1b784290fee 0x1f8448e837f0c7e) (w 0x204428187cb12ee 0x202c2808809117e 0x20e4058895d09fe 0x10a408d84d6840b)) (q (w 0x1f2c1ce88d31072 0x13dc40680b109fa 0x247440784fb1012 0x1a52058c205119a) (w 0x1f2c49088c7012e 0x203c27d880909fa 0x231c0b584d70162 0x203c27e87cb1242))) (q (q (w 0x146c409411b8162 0x46a31fc811040b 0xb9c194411b92ea 0x25641ee84268d2b) (w 0x13dc40788090946 0x45428088eb1242 0x46c40685030f96 0xdc43f046a18162)) (q (w 0x203c46786a08e47 0x46c406850109ee 0x1a8649f857c8237 0x2c41d981a70855) (w 0xf641be88cf11a2 0x203446685051012 0x231e08d880b09fe 0x2c406f88eb0851)))))) (q (q (q (q (q (w 0x202446888cd119e 0x231c08d880b0a0a 0x6840148426923b 0x247426b402991a6) (w 0x233405888cf0052 0x2034282880911a2 0x231c08d880b09fe 0x2c646482788053)) (q (w 0x1aa208dc4570849 0x249c36941a18eaa 0x24a2354c3790006 0xdf2369c2ad056a) (w 0x111c289475588c6 0x1d4e38b8752918f 0x129a466c3e50849 0x1ac3c748d18766))) (q (q (w 0x19640eb478f8fbe 0x45c08e800a8cb3 0x24761fe84d68fbf 0x249e28380f30331) (w 0x21aa4aec7770ced 0x219428749698bf2 0x25be477877e92db 0x191c4bbc641098e)) (q (w 0xf34354497b89ee 0xec42a1497d878a 0x148c2f7497f8776 0x22e645c83389303) (w 0x15e24c1c4090b79 0xedc01b49858b2a 0x15742ec4987803e 0x1c0e4ae87029313)))) (q (q (q (w 0x25760a684cb108a 0x11241bc88a10ddd 0x11dc23686a88893 0x1e0e3c186408ddf) (w 0x12dc1be48a18ea2 0x1d5622e87549317 0x26361e5813d0995 0x17642e982671305)) (q (w 0x216642c87089307 0x131c39e87510e0d 0x66a383c3cb0afe 0x1cf6036843d115e) (w 0xda457c13b0331 0x263e06380c30036 0x25aa4c8c39b094d 0x1dfc320496b80a2))) (q (q (w 0x197436786e28eff 0x161a4c9c00307aa 0x265e1ed89958b5e 0x17223a9c7530e29) (w 0xbfa4ccc54b088a 0x216c0cc48819102 0x19e633c82fe9337 0x6624cec43b0b91)) (q (w 0x150246dc10111b6 0x8024cfc1f70ac2 0x1e1437e49a1842a 0x268e24d87858c82) (w 0x1dfa42dc85b1089 0x1dd63ba87778eee 0x1b741bc49a58c62 0x269e28c85908dbb))))) (q (q (q (q (w 0x17243a7c8a10e9d 0x1bf638b86fc9143 0x91a4d1c1011345 0x26ae16989a98012) (w 0x190419d86670f0d 0x1aee36886ba935b 0x26be07a83171101 0x10924d8c42f0849)) (q (w 0x14324d9c429004a 0x1de431b486590ca 0xcda38ac7150e2e 0x115c4d9477986a2) (w 0x26de35d8302936b 0x26e621289b3074d 0x18224ddc14d1359 0x4040cc49bd85c6))) (q (q (w 0x27062a48530937f 0x270e2b281f70a81 0x271630782c30be1 0x219236bc6d706f1) (w 0xac1d148658876 0x272629f89c78a82 0x15124e5c39f0a89 0x1b12439c53f10e6)) (q (w 0x1dde19c86c58eee 0x26e24e6c14d0675 0xdf40ba89cf87b6 0x274e0a684ca93a3) (w 0x17ba36dc6db06f1 0xbb430c49d58a32 0x156a4ebc5ef0bea 0x8362988537041a)))) (q (q (q (w 0x25f24ecc44d07c1 0x175a4edc47708da 0x1bc41bc49dd84be 0x1c2638b87088de3) (w 0xbfa38bc16f09ad 0x52c37749df8202 0x1b16362833693c3 0x16242c3805307dd)) (q (w 0x19044b784c893c7 0x27961c3841692df 0x174a4f3c387106d 0x192442849e98aba) (w 0x2116281884490a3 0x22624f5c4f70995 0x193446348998c92 0x1cf6284873c918f))) (q (q (w 0xa4f6c4f712d9 0x1974001465b8cb6 0x194e32980028cbb 0xa32ac6550005) (w 0x1a2c0eb40038cae 0x1a2e34681d68caf 0x75a346c68f03ad 0x1a4c0eb468f8d22)) (q (w 0x97634f825c83af 0xde2348c6d506f1 0x1e1c32043798db2 0x9763a8825c8c83) (w 0x1c6a339c6d10ce5 0x1dbc34b46938ede 0x194e3b886528d2f 0x1a42345c7710d15)))))))) (q (q (q (q (q (q (q (w 0x1d9438e46918ee2 0x1b463b2875c8d3f 0x1a3232ac7650ca9 0x1d9436b468d8eca) (w 0xe3a580028dab 0xde2347c74b0d1d 0x1c3434443798e96 0x196e386865a8d13)) (q (w 0x197236bc70d0db5 0x141c4df465d8d9e 0x1b66281895c8d9f 0x1cf236dc04f121d) (w 0x191c4f6470d836e 0x1c7628389a28e37 0x279239ec37f0849 0x15c42ec474b8796))) (q (q (w 0x1d462de826703b2 0x17c23aec1430ef1 0x175a3b2c48b01ca 0x16d41f0476f8812) (w 0x153c2a888688ee3 0x1d3e3a785cc8ef3 0x1ac23c3c3310af9 0x4ec19b490f8cb6)) (q (w 0x268e09e86ce92bb 0x107447cc8f90335 0x279602683f0937f 0x16f24f6c42b084a) (w 0x27be2e985d904ce 0x26324eac46b13a9 0x37c245498d90b2 0x27ce28c85f493e3)))) (q (q (q (w 0x9224fac65d0e41 0x11ac2f949f78096 0x1bba4fdc2ab13f3 0x23e420c49fd8702) (w 0x27ca47cc06d087e 0x249a4f9c2ab08d6 0x218c19c49ff827a 0x28062ae898290c7)) (q (w 0x2a3a7c5950e9d 0x11ec4be4a038742 0x28163ba863492fb 0x1262503c5930c61) (w 0x11d407984c911e2 0x1d742f084c891e3 0x98c2df4a098c6a 0x161c506c5911417))) (q (q (w 0x284607a8498941f 0x278a509c6d70e65 0x1b5c3a34a158b52 0x14722d1c25b0b46) (w 0x24fc37d474793ea 0xe1c28d84970af2 0x65a50bc4750796 0x24d20cbc38700da)) (q (w 0x167c4344a1986fe 0x16542e448698b42 0x287617781de9437 0x1322504c1431411) (w 0x1d643824a1f827a 0x288601284a68e0b 0x25da511c5470ba5 0xff42c349778796))))) (q (q (q (q (w 0x11fe378847e944b 0x1b7a378c2130aad 0x13ac1be4a278cba 0x1d2632f87489453) (w 0x28ae15282a303bd 0x14fa516c5950c61 0x14642f34a2f8abe 0xed41d885d29463)) (q (w 0x175c1dd85d49467 0x28de29189d6946b 0xe2424d800f0839 0x28ee29185869473) (w 0x26f630f89bd0c49 0x17c251ec3970a85 0x1bc43114a3f8c22 0x57400546f18c3e))) (q (q (w 0x290e38f851c9483 0x29162d583df0b0d 0x1cd2523c401017d 0x18e42e94a498cbe) (w 0x18d4453850e9497 0x28b62fc8a2c914f 0x1502526c0330449 0x14c2527c545076a)) (q (w 0xff44f14a519446 0x227a529c5231476 0x2a52ac3b9077a 0x39a088c1110212) (w 0x164c2ed4a5781d2 0x296e1c3849694b3 0x296252ec59f0b91 0x157c4f74a598a8e)))) (q (q (q (w 0xd740ef4a5f86f6 0x298e270837c94c3 0x161c2c884091415 0xd4438a85109417) (w 0x14fc01581fe8e2b 0xf7c1be4a658a82 0x16ac23085d294cf 0x11e407c849c94d3)) (q (w 0x29b62d5858694d7 0xdf2537c56906f9 0x158c29f4a71895e 0x14fc1d989c894e7) (w 0x29d625d837c9393 0xdf253bc5ab0ba5 0xc7c3154a798b5e 0x196c34d4a7b8c26))) (q (q (w 0x26561ef89948d37 0x29f63c087590bc9 0x77a53fc5470a69 0x97c15343238646) (w 0x2a0e1e185869503 0x1332542c5190b11 0x1d5444f4a878786 0x25f6238897c9513)) (q (w 0x296a459c8b30995 0x1d5453b4a5b88ea 0x1e163c28a5a94ef 0x176a545c4870be9) (w 0x100c1be4a8d8546 0x286e21d8a1a951f 0x2a4630782c70be5 0x2f2549c4df14e1)))))) (q (q (q (q (q (w 0x16dc31e4a9580c2 0x1d963b285ee952f 0x282239ec3c30e79 0x1cf42634a0986a2) (w 0x2a6637a8701092e 0xdf254dc21f0add 0xe6c29f4a9d8b56 0x10941d989b8953f)) (q (w 0x2a8e1ed837c9543 0x2a552c263048d 0x1b841ea4aa7810e 0xf9450543d591d2) (w 0x2aa63a985cc8dc3 0x2aae30082af0bcd 0x1644556c04b0851 0xe4c2124aaf87d2))) (q (q (w 0x29b61ed8a6c9563 0x79e2a881e70a65 0x2a62559c1010339 0xf0c2144a9988ea) (w 0x2ade01181fe956b 0x181e36b87610c0d 0x25ea55cc5470a85 0xfa42144abb88d6)) (q (w 0x21261ed8848957b 0x22fc55fc3ff0ba5 0x150a560c44d0aba 0x254e1bf830f12a6) (w 0x19ba561c3db0849 0x15a44f7466f889a 0x2b1e1be8453158b 0x273a564c45312e5)))) (q (q (q (w 0x29541be49cf86f6 0x2b3610d85d89597 0x16dc2eb82650c79 0x22fc4f2842a959f) (w 0xdec25e49e58736 0x2b4e080884495a3 0x27b256ac3bd0979 0xffc3a84ad78722)) (q (w 0x2afe55f89ee8ea3 0x10b23a8c75107c1 0x17dc2f94ad98786 0x2186430862495b7) (w 0x17aa15ec6af0579 0x1b5c3b046af8556 0x2b7e1bf892295bb 0x150a570c39f0859))) (q (q (w 0x21ca571c1fd073e 0x1d6a572c53f077a 0xe4c5394ae78dfa 0x2ba6186837294e7) (w 0xdf2575c21503fd 0x1d4c2e74aed880a 0x2bbe1ca842a8ea7 0x6a2578c4750931)) (q (w 0x11d424b4af382aa 0x2bde2a485ce95eb 0x247a57cc3e70015 0x22d419c491f90be) (w 0x2bee29289d6916b 0x27b257ec4d91085 0x2bfe1bd83b314aa 0x230a36cc0f10db1))))) (q (q (q (q (w 0x184431e4b01896a 0xdf420485d29607 0x1d8632d8760960b 0x231a583c2670c79) (w 0x21a2554c4471552 0x1322584c6050c06 0x148c4394b0b8286 0x2c3e06f800a961b)) (q (w 0xfc2588c5230b21 0x18da589c42d089e 0xe744454b1586a2 0x154c2aa8868962f) (w 0x21c22d84288aab 0x5140a4865c90d3 0x51c0a5865a9633 0x2c76273837c9637))) (q (q (w 0x2baa425c3db1095 0x1432143c023050e 0x210a459c14d1166 0x2b744de4a7794ee) (w 0x2bae273898a95bb 0x2fc061821d130d 0x88c1e0898e930f 0x864101498f818e)) (q (w 0x28ec2918a0c8407 0x2c7e1de837c941b 0x17c2590c5231392 0x2612591c2c70c1e) (w 0x9942eb49d593aa 0x4f4281819a964b 0x2ca61c9837c964f 0x2342134b2b89be)))) (q (q (q (w 0x21b45284b2d873a 0xe74046842a94a3 0x2cbe0f08544873b 0x9ea598c2890bad) (w 0x98c2de41a18342 0x2cce1fd84688b7b 0xb4a59ac0dd0015 0x2cde2fa85ef05da)) (q (w 0x17d259cc59d0c65 0xbb42fa4b3b8902 0x24a259ec4810bde 0xb4c2fa4b3f84a6) (w 0xdf259ec481167a 0x8640ff4b41923a 0x2d025a1c53f0a8a 0x120e2418b4191a2))) (q (q (w 0x161a5a2c4090b7d 0x15f2552c591154a 0xe6c2a24b478cc2 0x10a41d88a8e9693) (w 0xe6c5a14b4b885a 0x7b40f28928969b 0x2d4620484ee969f 0xadc2f44b538c7a)) (q (w 0x2d5e2c9858c96ab 0x151c2994b598786 0x2d763ab85e896b7 0xbf25afc8df04ed) (w 0x21dc3b54b61856e 0x127c44548778736 0x120e0b3848296c7 0xe9625380250749))))))) (q (q (q (q (q (q (w 0x2d9601180250a89 0x2b5e1bd83b915ad 0x1c5a5abc22716ad 0x240904717891a) (w 0xe544a34b67800a 0x27bc1da842a928f 0x15742a049ef88a6 0xab41a5833496d3)) (q (w 0x2db61c988c296d7 0xe9a54ec90b1539 0x1a640f84b6f876a 0xecc1d34b718ca6) (w 0x2dce2b485d2874f 0x16442678a710ec9 0x18342f785f10686 0x2c7e58f862a96eb))) (q (q (w 0x3945ba8b779136 0x2dd630685f10bde 0xba42c7834105a5 0x2dd42d7863d07fa) (w 0x18342f885ef01ca 0x86c2ec85be8683 0xef4315832903b2 0x164453a837d10ea)) (q (w 0x2ddc1a18b230b12 0x17c42f780e50682 0x16241ff85908b1f 0x175c2a2856e87ff) (w 0x91c24f82810516 0xf7c1f183fb0eca 0x77431584090b0e 0xd0c169889b03b6)))) (q (q (q (w 0x3942c7837b07fe 0x1e321a1c5f10bde 0x1e522b7c06f00fa 0x15be2b787cd00d6) (w 0x9f22c7c3870835 0x1f442e478d8d4e 0x21d638d880c8f2b 0x1e4a591c1010931)) (q (w 0x2dd640787cb036e 0x2dd25bbc5ad0b11 0x17225bcc1ab018e 0x10ec20c4b7b8c8a) (w 0x172421d880896fb 0x2676326899c96ff 0x1f2a4a4c9490c81 0x1a725c0c80900fa))) (q (q (w 0x13442474b838cb6 0x2e1e44a85f0970b 0x2e2604a809b0015 0x5960b281690015) (w 0x15125c5ca4f0745 0xe1c4054b8d8a46 0x148c2a04b8f9022 0x2e4e1bf85449723)) (q (w 0x8e42d8c5b10b11 0x15c61de8570972b 0x10625cbc7550bb1 0x16a42ea4b998dca) (w 0x197c390851e9737 0x2e7e24288bc973b 0x1fb25d0c60d0c79 0x1344b14ba38a36))))) (q (q (q (q (w 0x16ee20485ba974b 0x13ca4fcc5f713f1 0x16ec31e4ba786f6 0x2ea613181de8b77) (w 0x100c46188e509dd 0x8e45bb4bab9452 0x2ebe21d8510975b 0x24225d8c5490b95)) (q (w 0x15b42a0853f0762 0x2ece15281de8763 0x175252fc75514bd 0xd6431e4bb58aba) (w 0x86c2ed4bb78c26 0x2b362b58acc9773 0x132a5ddc5a90c79 0x11941be4bbd8796))) (q (q (w 0x19142ca88a0977f 0x2f06538848a9143 0x21325e1c2310af5 0x15025e2c3bd0766) (w 0x1c2454bc78aca 0xb0c1a14bc98746 0x157c1be4bcb8be2 0x1ab432b4bcd8b56)) (q (w 0x7e41b382468d5b 0x2f3e1f2842883f3 0x1e0a45dc8bb101d 0x15ba437c51b10de) (w 0x24625e8c45708ce 0xdec4f74a9d953a 0xdec1f8883a93df 0x2f562b5891897a7)))) (q (q (q (w 0x2f5e1fd84050b19 0x2e125ecc4a113e1 0x140c4e94b8581c6 0x2596322896493a7) (w 0x1aca5edc45316e5 0x19144aa46b38c86 0x2c8e2838b2292ab 0x1d2a578c4ff15e1)) (q (w 0x140c50f474b8a02 0x2f7627c850c943f 0x296a444c5031111 0x141c5354a5b8a02) (w 0x27fe0d689fe94d7 0x2aca57fc3b915fd 0x19345d74ab38a0e 0x23c627f88f0975f))) (q (q (w 0x1e1250dc64d1435 0x6345bc47858a02 0x2f560ec8bd496f3 0x25a2438c64910e1) (w 0x140438349698c86 0x28e62828a388e0f 0x23e2432c64d10c9 0x193455448f98a12)) (q (w 0x2dfe3268b7e9553 0x65a0fcc1f90619 0x1405441978a0a 0x1c09140a7814e) (w 0x19344cc40a9823e 0x48e3238bdc823f 0x2bd24ccc4f91421 0x13ec5be4a1189fe)))))) (q (q (q (q (q (w 0x2df627d8bae95eb 0x2192516c6491459 0x14044bb486589f6 0x1c56323871492ef) (w 0x2a6250bc505142d 0x1bc20d4a9989fe 0x13e627c8387087a 0x20632a866d0101)) (q (w 0x288230cc6190be1 0x1c0b8466d8042 0x148c4e34171800a 0x146c29949c7909a) (w 0x2ebe1f28b4a9443 0x80e015853b0405 0x148229dc3870a69 0xfec1f74bdd8e42))) (q (q (w 0x206c2ca857a97bf 0x2f8e0dd87ba97c3 0x2f9634586bd0631 0x16242c38053048d) (w 0x251e04e894697cf 0x16fa5f4c3850ddd 0x15125f5c58907fe 0xf2c3344b8b9716)) (q (w 0xfa432846698786 0xf2c2664bed800a 0x2fc61e5857e97df 0x2a5a1e0c3c1006d) (w 0x139c4ac4a978c2a 0x2fd62fc87f297e7 0x2b825fbc5490c41 0x185431e4ae1813e)))) (q (q (q (w 0x2fee30a85ba97f3 0x1aca2f4cae70bd1 0x18d23bac6430eea 0x1dcc4fcc4c913f2) (w 0x2b9e42b885f0e12 0x4aa5fec3870f99 0xbfa095c31701ea 0xc7c19142ff856e)) (q (w 0x1b6036887c8647 0x2f0a3dfc13b0f7d 0x223243ec2770cc2 0x9ea5a3c231168e) (w 0x146c0f585790cc2 0x2d1c40287e30ffe 0x20162ae8a648cc3 0x20a25ffc60d0c55))) (q (q (w 0x1efa600c81f0796 0x251417e47bf829a 0xadc28d81eb1786 0xfdc2488a12928b) (w 0x179c1d682110ab6 0x14cc29b857f0bd6 0x146c118894504ee 0x1ae449f886d1192)) (q (w 0xadc17e86b50eae 0x3c43d446b583d6 0x8c43f747a98202 0x192c43349458fc6) (w 0x1ff4325896c9427 0x6ec3c44c038052 0x5343db41bb837a 0x3cc3f347898286))))) (q (q (q (q (w 0x19023d1c7a90f46 0x1ede0f587a996be 0x2d023f3c45b0bb1 0xef44804b418902) (w 0x1f442a4b5f92c6 0x14244df485596fa 0x30163228782937f 0x301e1c3807d0839)) (q (w 0x2cfa604c1010601 0x302e13d8277007a 0x14ca2d8c23d0b61 0xad418146638cc6) (w 0x82c17181d6981b 0x22ec30988fa981f 0x62c03184ec9823 0x2d5623a8b549827))) (q (q (w 0x20c260ac8351029 0x9ec44687ef03d6 0x305e10d82a89063 0xaa260cc5951785) (w 0xaa606180bf043a 0x132a60dc2cd0be5 0x99c0614c1d916a 0x110452e4c1f84d6)) (q (w 0x30861278bea94bb 0x147a611c3eb0b21 0x7ec4e54c258e3e 0xc54189865e9397) (w 0x309e02c818a8cbf 0x10aa614c1eb0a65 0x2343be4c2b80ce 0x2ad60338ab4985b)))) (q (q (q (w 0x2e2a617c93f0af5 0xf9c2144c3196ca 0x5243274c33810e 0x30de2ae862a986b) (w 0x148c0f9c1f3178d 0x16546178c04978f 0x30ee1ed858c9873 0xf7c2c64c3d8b56)) (q (w 0xa242144c3f8b56 0x310624585f48513 0x310e31b85770995 0x27e647388ef13f1) (w 0xa42622c0fd0c9d 0x112c4c54c47844e 0x1b1c455850e9893 0x13f41a8813b066e))) (q (q (w 0x15845cd46c78c8e 0x182e248860a9737 0x1b1234bc6970cad 0xd3432b4c4b856e) (w 0x2fde3248bf6989b 0x156a627c37f14fd 0x31462998537075a 0x242c629c40906f9)) (q (w 0x78c17e4c558bae 0x6541814c57862a 0x51461a4c5984fa 0x7a40f18657186b) (w 0xcd45b58c59069e 0x199c35d88df135a 0xc544944c5b8c82 0x311607b8c4498bb))))))))) (q (q (q (q (q (q (q (q (w 0x210a4a4c2311291 0x1a4c28e4c5f89ce 0x182c2f54c618cae 0x148c1a0460b8bce) (w 0x25fe4bf894a98c7 0x75c28e85fd0bcd 0x1c432d4c658e3e 0x3941694c6780ee)) (q (w 0x172c1d7855898d3 0x156612b825b0b9a 0x1f3a635c5a90bad 0x115c2ec47cf8f46) (w 0x31be0a689f898db 0x31ba638c9371695 0x274a46bc14d11ae 0x99c2c64c6f8796))) (q (q (w 0x16e45374c7384be 0x2efa2dcc5d70bb2 0x16e62dc8a6f88c2 0x105a5dfc2310669) (w 0x1b741eb8383086a 0xbbc31e44178dc6 0x146c2f542ef85e2 0x2ffc1de8a9a85e3)) (q (w 0x2ffc1de8a289537 0x31de1618a3e98eb 0x11944a54c798a46 0x1d263a485a698f7) (w 0x31f62af84650bb1 0x150a63fc3c3084d 0x184c2dd4c818766 0x31ee63d8a289907)))) (q (q (q (w 0x146c3bf89430afd 0x321e39a8c50990b 0x15f24a0c3cb1281 0x2a742ea4ab5956a) (w 0x322643a881a953b 0x1f9a487c90f0581 0x19c40a94c8b8ac2 0x34448741538caa)) (q (w 0x40433c86ce8ce3 0x16ce2d9858c8cf3 0x2ed2487c3870d91 0x2172646c26904ca) (w 0x323e3e587e11702 0x12fe31583bd097d 0x116c2b582a50bb1 0x257e4af87a69923))) (q (q (w 0x124c3d180f50f41 0x325603e819c9927 0x18343b24c9781e6 0x30ee2d78c3a9933) (w 0x299246ec1eb11b9 0x10ec4334c9b842a 0x20240378792993b 0x10ec3a98b7c993f)) (q (w 0x328632787428ea7 0x193a651c67f164d 0x104426584c701a6 0x1b12652c07b00ea) (w 0x50c3de46c58556 0x4043f44ca7903a 0x19945934827904e 0x18d41fc85a2964f))))) (q (q (q (q (w 0xfd426545a38c62 0xbb617681de9953 0x322a655c0eb026d 0x56c0054c8b854a) (w 0x16405f4cad82be 0x32c621a850c995f 0x32ce265897d0991 0x17aa29dc1eb0a75)) (q (w 0x30a65ac2b708ea 0x1e7265bc29300ce 0x54432d479d8546 0x22943dd4cb9829e) (w 0x19f633e831a914b 0x26ea354c46f0d51 0xaac16687f70462 0x12645f4849a859b))) (q (q (w 0x26ec0c9896c9377 0x1e0437c807700e2 0x14340c88ca897d3 0x1c3c4778be912da) (w 0x1eea5f4c85f0efe 0x8c44e64ca98362 0x2bc40c784c8939b 0x97c0ef4cbb88ea)) (q (w 0x288210fc21f197b 0x4f447c4cbf83d6 0x8c441948f98796 0x6c445748339006) (w 0x33063b98954915f 0x323a661c1b50f4d 0x6fc3c54cc581de 0x3b20ddc1bb0f3e)))) (q (q (q (w 0x98c51d40ed81b2 0x1bc3cb478b9622 0xf945524797903a 0x20762d48be68f3f) (w 0x331e57888d91089 0x152664c93717d9 0xe6c5724ccb87fa 0x1c3c21e8b98999b)) (q (w 0x16ee58385ba9733 0x2c1e25383b30985 0x2f92667c29503ad 0x152449c4cd18426) (w 0xae01582009273 0x1a3c1bc85a1023d 0x180c30283190d7e 0x29743b3885110c2))) (q (q (w 0x47e42f874d0a92 0x9e21bcc5951349 0xf7c50546bf9106 0x334e16f88929107) (w 0x2d02403cc03100d 0x88c1e04c0382d6 0xf061378c148447 0x163a60ac2f31925)) (q (w 0x13dc585458f8a0a 0x13f627e88ae9927 0x2972457c505180d 0x19245d84a5d8c8a) (w 0x301e3258cb09763 0x2a5a49cc6491271 0x141464b4a9783ba 0x141e28388da8a0b)))))) (q (q (q (q (q (w 0x215246dc1af11f1 0x6c4363485589f6 0x7560ea85588d8f 0x1e522acc6471409) (w 0x191c4b645098a12 0x23e627f8cba8f2b 0x3292502c64b0a19 0x13fc4dd4c978a02)) (q (w 0x235e27b88d689ff 0x18d24ddc4fb180d 0x14045de4c078c8e 0x1d4e3268752977b) (w 0x16e23a7c6450e9d 0x13dc2ac45b98546 0x1566522888289ef 0x1b2441c5011965))) (q (q (w 0x191c46b406d8a02 0x105e27d84168a03 0x19b2166c5030599 0x50c3e244fb891e) (w 0x235e5fe87d48a07 0x2e725fec6e90b1d 0x165460c8899112e 0x2e761348bea912f)) (q (w 0xe3a15ec0030579 0xa0c2144ca58dbe 0x27ec58542838b1a 0x32c63618701066e) (w 0x25624aec35112b9 0x40f8445f88be 0x634588930d32 0x9f412b82df0412)))) (q (q (q (w 0x8c444689cd0672 0x19ec45b88c91127 0x231a659c14d0cee 0x10ec2c741b7836e) (w 0x335666187ca9977 0x1e4a10bc2170401 0x2e0413e4cd7837e 0x25b41b78cd499b3)) (q (w 0x33762fc84f699b7 0x14cc40982271509 0xa5c2c9859504ee 0x2324436889903ca) (w 0x1524602811f121a 0xbcc09388111036 0x21c5f6411f8fc2 0xdb408f8cda9133))) (q (q (w 0x32b43dd411f902a 0x5960b287cb0362 0x2af2542c39111c9 0xd45144abd810e) (w 0x28a266dc0bf195b 0x1640438cdb08aa 0x202421d850c99bf 0x1f2c0d887bb19be)) (q (w 0x24e43c9836f19aa 0x204442f870f0e9a 0x1e9a66fc1ab0fc2 0x138c3dd4ce199ae) (w 0x47c66f896c99c7 0x1841b1818a99bf 0x4dc18e832103be 0x6c43dd80e9195a))))) (q (q (q (q (w 0x33545ba87cb020e 0x2c4b681ab06de 0x32b666f811f0a16 0x337e07481cd026d) (w 0x1dee3bd842f19b5 0x1dec14b829517c9 0xbcc430887105c6 0x24e43c981270a92)) (q (w 0x20443f0885f0e9a 0x1f2c0d887bb0356 0x114024836f19aa 0x85c186404592da) (w 0xdbc66a817319be 0x1f2a0d8c0db01c2 0x59c0ae877b9952 0x24e40d8879297cb))) (q (q (w 0x217c430874d061e 0x25b4022800b17ca 0x1163f088110a92 0x6c64d082170181) (w 0x47c1b380451959 0x308a022c36d102a 0x7340c5411f8486 0xdbc613877a9343)) (q (w 0xb6417482eb0356 0x20345f7880897cb 0xd405f4bef9026 0x2a2e1678a8a9847) (w 0x2ab2022c0451031 0x11d41784aad80a6 0x205c437881285e3 0x123c45e4c279022)))) (q (q (q (w 0x204c16687ca9953 0x336e3b8837c995b 0x98454b4ad795ae 0x2762672c81d127a) (w 0xf0c4d849d98b56 0x339e1b687e09363 0x98649e82611039 0x2022674c9090401)) (q (w 0x19bc2124ceb971e 0x144024865099db 0x38407185f499df 0x205c47c880c99e3) (w 0x1dfc37c88ef0f96 0xdbc679c80b0f02 0x28ac5ba4cf592da 0x2f941864cf78a16))) (q (q (w 0x6c467b8367063a 0x16422d80870186 0x2dd40d5800b1952 0x3354089877b0a16) (w 0x337440d41b186de 0x304c1a38817101a 0x1dec2858b750356 0x33762588a2897cb)) (q (w 0x33d40d880e917ca 0x1141b78cd50ef6 0x116c4b541b192da 0x142c5ba800b1952) (w 0x1f9a5f2ccd50226 0xc74190857119ee 0x22f422d8ce9061a 0x44c5f280e101c6))))))) (q (q (q (q (q (q (w 0xdbc66a8b7519e6 0x25b4022850b0362 0x14946568c408363 0x153c4ed4571901a) (w 0x20242988497115e 0x15d444c852119d6 0x3fc32d871f0ae2 0x2fa40a6819f01f2)) (q (w 0x17743fb880d0f96 0x19fc3c087270df2 0xe43c186e90c82 0x20442858b751016) (w 0x11ac43488bc8a9f 0x15c64f584c90786 0x17d4434c46b0991 0x1dfc4778525195a))) (q (q (w 0x2af25f2c7cb029a 0x21a445e4abd88b6 0x1f2c0a68be5157a 0x1dfc47787f7101a) (w 0x114005854f0226 0xdbc2858b7519aa 0x2a1c212486992da 0x1f2c675814d08b6)) (q (w 0x125c1bf87f7101a 0x39c23584851016 0x21a4167810701d2 0x1e043bf86f911de) (w 0x33545ba877b06ce 0x114285836f0fc2 0x2032434c1b112da 0x153c08980450ae2)))) (q (q (q (w 0x2dd466a81390016 0x5943bf88ef0a16 0x2b6c311411392da 0x85c09b454f861e) (w 0x35c071854f061a 0x1d9c08980e101b6 0xdbc66a87e110be 0x25b40d581b110d2)) (q (w 0x44e2588a6281af 0x33ac22d83e70849 0xd2c3ba41b186fe 0x25a430f82130632) (w 0x85e42f87670bf2 0x85c18cc4e31035 0x29ac07f86530d7a 0xe440581b10936))) (q (q (w 0x1fdc40b87810df2 0x11417987cb0226 0xd9c3bd8cd5024e 0x35c1b78b750016) (w 0x298a10bc96d0a16 0x25a41878cdf006a 0x2dd440b84e31036 0x1dec66a81070a16)) (q (w 0x25b406b821706de 0x138c1f58afa842f 0x6c424b454f89ae 0x120440587810df2) (w 0x142c5ba854f08d6 0x41c52b41b18ef6 0x6c40058487059e 0x1dec66a8045042e))))) (q (q (q (q (w 0x22c44b680d706de 0x25b406b836f0ef6 0x35e28d8bf0808b 0x6f43c941b19012) (w 0xdb402241bd8f76 0x85e23c86a8808b 0x20622a7c45b1865 0xf644214571808a)) (q (w 0x1af654788cc8d53 0x24d4552839f0a4d 0x1142434c00507ca 0x13ea458c007091e) (w 0x13421544fb800e 0xb3c24285f494d7 0xf9c0048716950f 0x2af61ed89588e2f))) (q (q (w 0x1f3a56dc5ab12b1 0xda43f047cf982a 0x22fc1fe89e495f7 0x2f9604b81a893cb) (w 0x27225f4cca70671 0x8545ea4c158aba 0x2f56402855d0a82 0x217a49ac39f1269)) (q (w 0x257c3f24c338052 0xfb61fe83ec994f 0x32a6014814d0991 0x1eb460086d90fa5) (w 0x216236cc7eb105a 0x21665de87ad8052 0x1eec3d381ad0f95 0x2ef41988954835b)))) (q (q (q (w 0x24fc38487730afa 0x1914602885710be 0x2032602c0290b2a 0x223435188ef177a) (w 0x204c63787ca8d47 0x143c3878701101a 0xa44b64c6f8052 0x1f2c21d88b2995b)) (q (w 0x204c01483cb102a 0x1e1c5de48b3901a 0x1e1e39b87010796 0x1b1601486c515cd) (w 0x13ce529840909e5 0x13b2362c1430d89 0x27cc2634ae786f6 0xf2c1188bbf0afe))) (q (q (w 0xa439b87010d86 0x1bc5cc85108d87 0x1e32288c029087a 0x13b23c6c02903d6) (w 0x1dba4f9ca530812 0x10241f0476f8806 0x31cc3b74b998806 0x2ef44094ce987fa)) (q (w 0xa43bf88ef19e7 0x204c1e58c0499eb 0x33d44044c05902a 0x1b161a886c499eb) (w 0x5343e54cf78f76 0x33ee041800a99f3 0x1e1c21d870f0a19 0x2054409880f0b2a)))))) (q (q (q (q (q (w 0x20523c3c0291012 0x22dc2804cfd8c8a 0x6d407888548a03 0x12ac4798cf690ab) (w 0x204a67bcbf3101a 0x1f840338cff911a 0xdc40e2810d0352 0x237c09c814d0f96)) (q (w 0xa445d864119ea 0x2b9c26189f309e2 0x13b42018c550526 0x22cc40741c599ee) (w 0x20240e28c049167 0x7164068cf713e6 0x204c3618cc11029 0x22cc40687230f0e))) (q (q (w 0x27cc0e28a011012 0x33dc45d84ed0806 0x1e1e123858c838b 0x203c459c8651029) (w 0x1024201880907c2 0x71467b84ed15ce 0x17dc55d85ee980b 0xf2c36187730c6a)) (q (w 0x17d417580ec9577 0x4e423587931826 0x33d44bb81ab037e 0x1e9c45d880f0f2a) (w 0x2aec1a380291026 0xdc43f0880f1026 0x13c429288091176 0x33dc60284b3038a)))) (q (q (q (w 0x335463740ed901a 0x22ec0768809101e 0x3b660284b319ee 0xa4c11387b70fc9) (w 0x204462a858d06de 0xdc43f088b30052 0x3b445d8809101e 0x100c20483fd038a)) (q (w 0x25b2076ccf709da 0x3b440781bf99aa 0x33dc45d8c050966 0x16544a040ed8052) (w 0x1ec40da87d8838b 0xbae014896d10ca 0x206a3d8c3cb1309 0x2c2c3e240ed81da))) (q (q (w 0x1dfc477802912ee 0x23dc40a47b78052 0x329c44087e491ef 0x25b44144abb8052) (w 0x204a637c029180b 0x1dec4074cc192ee 0x2cdc06e85f48ef7 0x33de1508c7c99eb)) (q (w 0x203a680c5a91469 0x2d445294d0389d2 0x34161bd84ee96a3 0x203a683c64d1029) (w 0x19243ec4ce199c2 0x1e2419b4d098fb6 0x343625488c29a17 0x184430f879d03bd))))) (q (q (q (q (w 0x158429c85ef0bee 0x315466d85d30a8e 0x10f423584a71072 0x1d9c28688090f6e) (w 0x23ec42b885f1156 0x43440784ef0812 0x3b46868d050986 0x23ec4b6877b0052)) (q (w 0xa40768d0d101e 0x34145a88b988f3b 0x1edc3ce880c8f6f 0x1e760768d0d09de) (w 0x24ea66dc0ed1a06 0x15fc235851919ea 0x8c440483cb12ee 0x1dfc4a1832b1026))) (q (q (w 0xdc43f0836f0052 0x13ac42781bf11f6 0x336c01484e911f6 0x2b2c406879d01da) (w 0x6fe076879d09d6 0x203c3cec8b31011 0x3b468681bf19b7 0xdc43bd86d8837f)) (q (w 0x307411887e106da 0x20b43e08c010286 0x1b6601484b30956 0xba41b2826518a9) (w 0xcac4f4852511da 0x100c076860d16a6 0x6fc25584ef0812 0x199c3618be89803)))) (q (q (q (w 0x1b0e11887190e1e 0x20245f4c43b1029 0xa4683850d183b 0x1b0e361881299eb) (w 0x1e2468589fb0991 0x1c3c38087190cce 0x1b0c3f083710052 0xd1c36c8c0119ea)) (q (w 0x6fc255860d16a6 0x50c65846c381da 0x28a4361880c8db3 0x1b0e0df84af01da) (w 0x2c2a380c4ab101d 0x11ac3dd8143116a 0x77c11382e90be6 0x227c2b5858d1222))) (q (q (w 0x22d601483470c1a 0x1c3c3dd80290db1 0x183438088b519ea 0xff440686d9868e) (w 0x2d4c27784030812 0x12ac07686c30c1a 0x6fc2578a29037e 0x23cc40d40ed81da)) (q (w 0x1eec4c687ca837f 0x1b0e01488091026 0x3b43fb836b037e 0x250c2fb89d48e03) (w 0xf2c3bf837912ee 0x23ce5cc8958916b 0x247a4c6c0ed0fed 0x206440a8811194e)))))))) (q (q (q (q (q (q (q (w 0x12b41b38029037e 0x1c04279898d11e6 0x13ce4068ba709e2 0x1f32380c0291169) (w 0x1f5a3dec7bd143e 0x1ef41e587c5143e 0x1fda3dec029098e 0x4f435f48b586d2)) (q (w 0xa43dd87cb1702 0x23ce3c687e48d7f 0x13ca4eacb811022 0xdf2278c4f10956) (w 0x1442279c4e714be 0x1e443fe85118796 0x1e463fc88010fc2 0x130a4fdc37106d6))) (q (q (w 0x31ba50fcae71402 0x6ac07681c713f6 0x27ee27884f31176 0x13cc0d58369100d) (w 0x16f42eb480781da 0x201a2deca810ede 0x13cc27684031402 0xa4353476f89e2)) (q (w 0x223c1d0802c8d4f 0x16f40f0834500aa 0x260c149856104f6 0x1e4435387e118aa) (w 0x1f842b78c051176 0x4d4097876f014e 0x13b42018a1f039a 0x6240d583ed01da)))) (q (q (q (w 0x13cc45d81870302 0x4be01489fb09e2 0x1e4a0c3c3691319 0x62640488130a22) (w 0x73645d896d101d 0xfb601484f109e6 0x12cc2768403143d 0x16f6279880e8a23)) (q (w 0x301c353c3471825 0x11fc2538603025a 0x4e4069843106fe 0x2ef44dd8419083a) (w 0x239c38786e908d6 0x217c3c1897711de 0x204c5c083cb0efe 0x2dd466a881b1032))) (q (q (w 0x124c3f085bd06d6 0x1fdc40488bb0bba 0x61c1f680ed09e6 0x203401484f1025e) (w 0x4be27884f30a22 0x11ac0df8cc11011 0x4be097852513ae 0x139c58e87551589)) (q (w 0x10661b5898c87db 0x4bc1f680290399 0x12cc66a41cd89e2 0xfb40e6847f901e) (w 0x203420c84f1025e 0x204c3808814825f 0x4bc40481bf1036 0xdac175880e839b))))) (q (q (q (q (w 0x12cc25588bb1012 0x4bc07681cd0fee 0x33f440d412f901a 0xbae28c8aa4839b) (w 0x90620483fd0481 0x26321f6cbf309e1 0x22ec4ea44f186ce 0x10242c6836b044e)) (q (w 0x263412087e107fa 0x4bc1f689f309da 0xa43c0412f89e2 0xfb6686812e8483) (w 0x26341b588fb0d85 0x1dea279c80d07da 0x2f141be451186d6 0x4bc5a884e50b7b))) (q (q (w 0x169434f87448d87 0x2434299899d0a42 0x1c3c38982951082 0x20542a48b7d0ea6) (w 0x1f841f987b703d6 0x18b42ee836909de 0x20444048575025e 0x1f94288880f1032)) (q (w 0xfb427986c3131a 0x24ec1b48cc487db 0x204c4bb846b06d6 0x1e9a279c0291012) (w 0x20543e588550962 0x20242758acb06d6 0x4bc51484e9101e 0x13ac27983690fc2)))) (q (q (q (w 0x1f9440688fb131a 0x13ce09783ed09d2 0x13cc1b584b119a9 0x13a44c6880f1452) (w 0x25ba1f6c12f07da 0x86c54d44f38052 0x1e6446d87d28a23 0x20a43e0882d105e)) (q (w 0x6ec0c4880c8b4b 0x2ee45ff41899a0e 0x169234fc1df0ad6 0x88440480c70312) (w 0x1f842b28bff182e 0xd640ef418983a6 0xcf447645a586ba 0x1a7c2d281890a4a))) (q (q (w 0xd74201840b0832 0x2d4c277863b06b2 0xfb4255860d131a 0xfb42598187025e) (w 0x62625583ec830f 0x203c0dd87531029 0x174a0ddc8090782 0x263c0dd469f8ad6)) (q (w 0x328c3e541bb8a8e 0x33d438c880d0f76 0x884063856f101e 0x1a7c28881bb17fe) (w 0x12cc20c877b03a6 0xd74201840b03be 0x2d4c277863b06b2 0x26341b487e10312)))))) (q (q (q (q (q (w 0xfb40c386c30c1a 0x13ac5384187825e 0x13c409783ed030e 0x61e0148198825f) (w 0x125a0c4c0290339 0xa428941998052 0x6ee014850e833b 0x67a0cdc0290335)) (q (w 0xa4265419f8052 0x88601484c883a7 0x14321f6c029098d 0xa424d44198052) (w 0x126e014849c892f 0x133224cc0290931 0xa420d449d8052 0x1076014841c8837))) (q (q (w 0x231a263c02910b9 0xa44b444c98052 0x133601488808997 0x21aa278c029135d) (w 0xa4320450d8052 0x1446014877e8a1f 0x1e0a289c02910ad 0xa44d646418052)) (q (w 0x1c06014899a8d87 0x1c52389c0291411 0xa455447158052 0x1dbe01488668ea7) (w 0x21ba3bfc0291141 0xa453e47818052 0x1e4601488708f07 0x1dd23dbc0291349)))) (q (q (q (w 0xa450947758052 0x201e0148c388f83 0x2522417c0291885 0xa43a748418052) (w 0x215601489f88e9f 0x281242bc02918b5 0xa4642485d8052 0x1e56014879490bf)) (q (w 0x23723d4c0290f51 0xa464748678052 0x1dde014877690d7 0x247a437c0291895) (w 0xa41bc48718052 0x2186014886086f3 0x309a022c0290089 0xa45f748818052))) (q (q (w 0x229e01488a69143 0x216a463c0291939 0xa464a485b8052 0x6de01481b691b7) (w 0x185a014c0290ae1 0x15c65da8c370b6e 0x125a46ecb270a25 0x1f3c3e3490d8dfa)) (q (w 0x1aa455047a38f46 0x226a354c4ab08ae 0x238424b4305860a 0x77a3e7c0f503d6) (w 0x175a44dc7650c1e 0x2efa470c5ad18e6 0x204c3dd87f706a2 0x6b435f491f9036))))) (q (q (q (q (w 0x204c2c6836f044e 0xd9c3fb81430d46 0x1e9c40687cf0fca 0x1eec4088809070e) (w 0x6a454881768d47 0x14003801d0916 0x16e405f81df006e 0x1a8c0338c9f1702)) (q (w 0x2404550840b1016 0x15ac62a829313d2 0x12d458e84b90ba6 0x210c20488170a2e) (w 0x4f40798196803b 0x1e4c0dc83710f96 0x1eec00e87e10542 0x3154408880b101a))) (q (q (w 0x12e43d38aa11012 0x27a425a8901163a 0x145425588430812 0x65e46c849a803b) (w 0x278a00ecafd0039 0x10aa28bc45d0ba2 0x1f420d45d1810e 0x1afe09d819a8d47)) (q (w 0x1f3e33a870f0339 0x2cfa4a4c20b04ed 0x32c02080150416 0x6240cd827b04f2) (w 0xb86170867f11be 0x29324b4c5b71649 0x7de0fb85610642 0x99e4f482671311)))) (q (q (q (w 0x1c3a4b6c5ad1769 0x263620c896f9866 0x26324c7c5470a75 0x20e4063498d8c96) (w 0x26960c280be9337 0x67c4d6c67f0a1d 0x27ce4738510935f 0x1b0a4fcc67f0311)) (q (w 0xecc46649fb8462 0x19346564a058772 0x20fe14c883e9413 0x1e9a509caf11019) (w 0x238c20e4a1f8366 0x2936477849c91c7 0x29f62f587050939 0x13ca540c2a11029))) (q (q (w 0x65c0cf4a9188ea 0x19e615b86789537 0x22960a6813d1149 0x1f82554c4750939) (w 0x1c0c24e4ac5853e 0x2c2e2ae8a768e07 0xfb2593cca10b4d 0x1bdc4778b3f88ea)) (q (w 0x27444048b5194b6 0x29dc2ae8811096a 0x73400e84d9101a 0x6fc255880b1086) (w 0x15742938a831176 0x742ee8a770b56 0x22ec0e681bf1086 0x2bc407a89509507))))))) (q (q (q (q (q (q (w 0x12ac40584b90f4e 0x22ec0df81cd003a 0x202450089b8974f 0x23bc1f683c30796) (w 0x117425a8ba70dee 0x11d454188131086 0x73400e84ab1016 0x1eea37bc8bb037e)) (q (w 0x19fc4ff8a0198be 0x1f2c0798af10dfe 0x12ac405801d0dee 0x7340df84b90f4e) (w 0x6fc25a89791176 0xff41f7401d9176 0x73613d87e0837f 0x1f9237bcd07101d))) (q (q (w 0x204440988170d6a 0xdcc1fe82888d6b 0x25a415342898656 0x15ac144863d06da) (w 0x19bc2eb85d30c4e 0x12ac37b801d14e2 0xdc456782a68513 0x174c14486270ad6)) (q (w 0x29c433785b50bae 0xa2625586f7003a 0x745db8a610c79 0x22ec14487f69177) (w 0x16d42e986270ad6 0x12ac37b8a710cde 0x343447d4289803a 0x205a144c01d0512)))) (q (q (q (w 0x15ac45d49798eca 0x29865b689ec93ff 0x19bc1be89e9139d 0x19e43f24a8397b6) (w 0x25a450e4679902e 0x228c40b4969803a 0x2b3e1e18aa8943b 0x2dd43e587a30311)) (q (w 0x23dc25a86f696db 0x2ee626d801c974f 0x246e1b6891b0c55 0x2841b586610fc1) (w 0x15e43a0867f16da 0x205c53988110a36 0x19c2c982930a52 0x222c46688130786))) (q (q (w 0x246c25d82890766 0x16dc5dc88fb0c72 0x242c00e83b90ba6 0x1a52330c3bd174e) (w 0x19845ff85f3159a 0x242c26786391236 0xee41de85d30b6e 0x23ec25d801d174e)) (q (w 0x2e9c6768aff1772 0x1bda330c01d0766 0x7234ac8f71086 0x246e47d86611186) (w 0x26e44f485b506f9 0x7414486611236 0x236646c84988513 0x72144c66f0511))))) (q (q (q (q (w 0xa2437b88f71602 0x140a144c6611202 0x2032281c82b177e 0x252c1be466189be) (w 0x116c22c86f69057 0xb141a248f78512 0x27dc0058b470fee 0xf0c2698067011a)) (q (w 0x2bfc676888b0ba2 0x18ec1be88130766 0x742c985b50b52 0x32442dc81df0526) (w 0x315415087e111f6 0xb1637b828911ee 0x128c015809115d1 0xba455084250852))) (q (q (w 0xbbc5db863d1202 0x30441628bdb13d2 0x31542dc82a103be 0x7447d86f71922) (w 0x230a015c8f70512 0xac144c4db15fe 0xac2728695003a 0xb16404802b803a)) (q (w 0x296c2c98a510df5 0x128e28d8387142e 0xb6c30583331779 0x1d1414e86d103be) (w 0x8b411885a70fc2 0x1c244a1875717e2 0x18b4298872b0e4a 0x170447d861b003a)))) (q (q (q (w 0x134e28d82c50dee 0x11ee23d82bb14f9 0x8d611a822d164d 0x2fc439f87091779) (w 0xf2c316847b046a 0x23a423887068c77 0x5440a7864f046a 0x134c1c1838b0c76)) (q (w 0x1bdc2e0801d0c5a 0x2ef211ac51b058a 0x53c23d438b82a2 0x1b7423883ec88f7) (w 0xe0c1c5847b0cba 0x1c2429985310032 0x15e439d873f0e4e 0x174c2a3856b046a))) (q (q (w 0x29c41f985b50bae 0x7428d84a31016 0xb141e588fb0dee 0x183407687648033) (w 0x744068019102e 0x18aa00cc8fb0056 0x23940728305077a 0x39630688ed0bde)) (q (w 0x1f2c33c813b0f75 0x1f84150837116ea 0x29ec40586b509c6 0xc3c10d81df14e2) (w 0x176431585b70b6a 0x3942e0861b0ba6 0x149440888130032 0x7447d86f70656)))))) (q (q (q (q (q (w 0x23941de8b730c72 0x7440985250032 0x6640886f711f6 0x17cc00486d90915) (w 0xba414082470a4e 0xd942c68587101a 0xff44728ce90c7a 0x227c635862709d6)) (q (w 0x6452a8acb0b52 0x23ec015801d0656 0x189c45d40198dee 0x742d4889f0d3e) (w 0x27fa072c6f711f6 0x1bdc47d85d30c4e 0x8d664c881681db 0x23ec00e880d142e))) (q (q (w 0x236a182c80b058a 0x1bfc271867f035a 0x1f843e587a3092e 0xb141b3836906d6) (w 0xe1c182880b003a 0x16d453a8a711016 0x204c29280ed0b26 0x204400c87f701ca)) (q (w 0xb1437b88fb003a 0x1fdc118887c8033 0x92424584d1068a 0x1f840ff8005000e) (w 0xecc2a181e1050a 0x77c17385f306fa 0x2ffc10d832312d2 0x272428c85290c1a)))) (q (q (q (w 0x164c2da881314e2 0x27a4133889f0526 0x7400c855d1312 0x6637b88fb0056) (w 0x62072c3670fed 0x3b628a80199072 0x9263d380f50fc9 0xb1612d82550671)) (q (w 0xdf44ac83bd1391 0x20341e58b50860b 0x2564408880b09b6 0xac4048019003a) (w 0x14a418243239026 0x742728acb0646 0xc8e00c88170056 0x1f4118895b0f95))) (q (q (w 0x1d0446f827b04ee 0x78414285790fc2 0x150c2c985190526 0x3b441583051216) (w 0x20341e583b3077a 0x2954272881309b6 0x64404801d1186 0x292c3b2402b8056)) (q (w 0x29541de802b0a4a 0xc8c46184db1a1a 0xae00c801d01da 0x640158ba71185) (w 0x339c3f24019803a 0xae1b880a4803b 0x1c1411040ed8352 0xc8e2f78816860b))))) (q (q (q (q (w 0x204a1b2ccd5101d 0x1c0c44443838796 0x1ac0cd438b829a 0x1ffc43387e288f7) (w 0xff44d944a39062 0x134e23a822089a3 0x19c28ac019098d 0x18ee00c8c328ad7)) (q (w 0x278a33cc0190edd 0x90234ac58707f6 0x1d3235ac5e70eb2 0x1b662e786d19866) (w 0x12621c2c3850a61 0x1bf428946f781e6 0x1c1e00c86c28e07 0x23bc392c0190a21))) (q (q (w 0x1cee3ab87248e57 0x133239fc0190a25 0x1c0c24d44cd8032 0x20ae37e849a8ecb) (w 0x1e0a418c9f30c65 0x1bf439f47838032 0x67c24a841c90fb 0x2d74288488b8dd6)) (q (w 0x236e03e819e9177 0x12740cf84150935 0x23ee374864091ef 0x190248dc45b0bad) (w 0x43c45446a18d42 0x199439f40318062 0x17624adc1871153 0x118406345618ac2)))) (q (q (q (w 0x64656496980c6 0x27de49f864093e7 0x20c62ca86451061 0x2f3a4ffc01910cd) (w 0xf645944a178122 0x292e43c84290856 0x320a528c5e30939 0x2442154a5b83ba)) (q (w 0x1a861e586a094f7 0x143a53ec9ad0335 0xff42124acd8032 0x2d1e4e08810964f) (w 0xd4458a8b570671 0x1d2e47d874a96a3 0x10ce21b84330db9 0x144a21bc14303a5))) (q (q (w 0x9025abc387121a 0x17e43db4b5d8032 0x2dce377819896db 0x10a421583b31201) (w 0x14840f68536974f 0x2fbe0498ba69773 0x27dc2bf4c0188b2 0x125c41387d093ef)) (q (w 0x1c743e547d19422 0x301e3f28c058032 0x259a608c4b71201 0x3641864c17896e) (w 0x41c13d813703c2 0x2c2878c0711be 0x1f8400c82931016 0x1164561837f095a)))))))))) (q (q (q (q (q (q (w 0x21c04680671316 0x2ee60080910176 0x205c3ba82e10995 0x143c40d88190f96) (w 0x15dc5b640d98032 0x23e41f687db0fba 0x203440b880b08ea 0x23bc37e827901b2)) (q (w 0x143c288851311be 0x1f92170c0191026 0xd9c0cf8c078202 0x22343dd87f7027a) (w 0x6428788df0cfe 0x1f2c406880b1026 0xa4c05d87e1095a 0x2440338aeb182e))) (q (q (w 0x306c3f840bb9802 0x11ac5b985531066 0x125c2e980150466 0x151c13d82790332) (w 0x144c43088df0dfa 0x202c40c871d0a1e 0x64212837f101a 0x204c3f084b9095a)) (q (w 0x1f8425c84ad05c2 0x23bc37e88f885c3 0x203440b880b0aa7 0x28ec06c85110a26) (w 0x12b400c82e1139e 0x1f8420483f30972 0x2ec18788950f96 0xa4c46280670122)))) (q (q (q (w 0x116460b8c111802 0x1164214898b0972 0x330c40740bb9822 0xb864db850e81b3) (w 0x2102419c01913ed 0xadc36148418032 0x225632285128d87 0x2ab413185830495)) (q (w 0x643d4424b8522 0x2a0e2d58a82936f 0x10a421582030495 0xa8404987e71236) (w 0x2222101c45b06da 0x90c2c8424b935a 0xf94638488987d2 0x291e1fd8a46935b))) (q (q (w 0x20ea600c0f110b5 0xefc1be4c1187ca 0x56c0c54137826e 0x6060c089a4984f) (w 0x2aca4b0c87912c1 0x31520cbc101032e 0x146c35a49a59072 0x17a62f484988d6b)) (q (w 0x14225abc01916ad 0x6436845098032 0x284e509880a9873 0x203a486c90d0e7d) (w 0xf8c2c64a1b9436 0x534659819a9887 0x316e3aa82669897 0x30da637c43f0835))))) (q (q (q (q (w 0x172218fc31f0c1e 0x125a638c3ab075a 0x2bbc4e84c8381ea 0x146774c8582ea) (w 0x10b41fd842a991f 0x3256049842a87f7 0x129a64cc46b0331 0x32761cd8485022e)) (q (w 0x205a650c4590f25 0x6440988110d6a 0x328e0fd8a4e8d6b 0x23fa64cc3871931) (w 0x138c3bd45d18ba2 0x1f2c0d7879291ff 0x18342f74cb18f76 0x330609380d89967))) (q (q (w 0x6ea11ec23d16ed 0xa940fb4b778c8e 0x116325804483ef 0x2ea661c37b109d) (w 0x26542ac40bb83a2 0x191e32388a68ab3 0xa2453c37b1731 0x142e840298032)) (q (w 0xde632283788ba3 0x2aea322c4930fa1 0x24421447d18032 0x186c0224abb88b2) (w 0x19263248870808b 0x15c2438c0191101 0x190c5b6457183ba 0x193632688c68c87)))) (q (q (q (w 0x282228bc4570a2d 0x6443541b5836a 0x220600c89d490d7 0x224a166c0190599) (w 0x1b3c4054893829a 0x26242dc8916918f 0x15240954917976a 0x10245d049d583d6)) (q (w 0x129c0b38a029413 0x280e2408c031682 0x21da1cec8790739 0x10a25b6cb4d16ca) (w 0x2ce2576c83b15da 0x1aac14d4b39869e 0x2ff4320429b8d1a 0x218e43186368d57))) (q (q (w 0x1a542eb821f0ba5 0x1fa210fc3ff0b56 0x143234ac7ab01e2 0x1eb424e47ab862e) (w 0x121416885f48f5b 0x5e602481788fd3 0xc0c18082dd0ce1 0x2e6607885088ce3)) (q (w 0x337a3e7c7cf0335 0x18c4274bfd8212 0x1e4c03687f69807 0x1b600c880d1012) (w 0x644b74cc58f96 0x335608480e692df 0x135a677c3870331 0x5d4466448d891a)))))) (q (q (q (q (w 0x239c503858c99fb 0x2ddc0ec8711048e 0xd9410085f71036 0xc342f988a306da) (w 0x3274167836f022e 0x1c404801906ce 0x300208bc80f090a 0x1e9c00c87cb06ca)) (q (w 0x90439385368403 0x2a94388c1eb0a32 0x129c1bf83710fc2 0x2400c8201022a) (w 0x2ea42c842018fee 0xdfc29a48a38b0e 0x7ac03385c7084e 0x171e217878d10fe))) (q (q (w 0x1b0a503c4571559 0xdbc5ba4c9d8032 0x2c1641c8b049a07 0x12625f4cbe90831) (w 0x6f44074d0788d6 0x1a7e2d5869e837b 0x228c5e5c60f1795 0x19bc5358ac89a17)) (q (w 0x3ec4944a6b8722 0x662687c3150206 0x3a46134d1186fe 0x344e43e8af0984f) (w 0x2c1268ac8e70e49 0x2bdc40c4d178aba 0x2bde00c88151022 0x2a424bbc01912ed)))) (w 0x643204a918032 0x68dc86d1a33 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,129),(14,442414),(20,1117019163707097185),(21,7600774709883522072710),(24,6752269527285920596103),(34,1035928528602734689),(54,8043708259924848148511),(64,23575750664013640577925126),(83,927837191354318991),(84,963870386419859607),(88,1914056233065988110),(93,1013423727491358865),(107,109412029908202684592807978),(108,123155503128607),(114,1499194),(118,510079659085119510680716787846),(136,118207768879242),(137,120410952933529),(139,2776773570728325901616079501617559675839004750),(141,1085491219147604166),(143,1058470171944280203),(145,1585335794821423184),(149,38690090808156164995727385),(151,133605294268622),(155,7527100332376132337812),(169,27202970889757340920266758),(178,842258351462817825),(184,837756402579759239),(185,981886983952629915),(186,15101206735),(188,8043618172539877081231),(192,7674552685026553741448),(195,1288047087694594070),(196,1288047087694561294),(203,26297162157928485549760526),(204,188022327492678),(205,1288047087694594062),(206,1585337444088807456),(207,1288046537603203086),(208,316946806048744545341571121166),(214,86871888822305),(216,109415387251655096578826282),(218,62128916783129),(219,1585329197751197713),(221,193522637217824),(222,123155772473377),(223,119860593516682),(226,896306371543924372040243961903),(230,1360182748199043086),(233,190221619118106),(234,911232676960712175905661231149),(235,222104838832168),(243,13208413748962376736809),(249,1121523315976298665),(251,8892371075658583056529),(252,571983915489858026226276548746),(256,319902647650802193959239202409824280862775),(257,1085481322133446801),(258,128650578813027),(262,891425031574052344718489616454),(267,34759827421229969580310534),(271,72846451619429427644571828),(272,190221619183642),(273,128103306305670),(282,9335174021863693795442),(286,1085496717980688557),(288,3440768),(292,100065759387671),(293,4722776342873476685838),(302,128452353101016640017219596),(304,76473450479738993235148974),(307,1121528813870252205),(321,71335294263840300300902575),(323,100067437764751),(324,139104395993295),(333,4132304886632550826000),(340,594274089419844137426158207116),(350,17531416866987303042629638),(354,1414190210337841178),(358,73448995856122863337988127),(368,576490992228941846),(373,8670879544034477555811),(374,134702188298408),(375,139104060121269),(376,111829881547431942942285874),(383,11437499272096421175318),(386,203965514530842),(396,14698127484),(399,9187573055923462529205),(401,134155586912370),(416,9335174031210683580598),(417,9187577560622870315190),(434,123155906756641),(444,68727262290027),(449,128648968003659),(450,13208337187768711700553),(453,27506087995559712257204238),(462,118211392708743),(466,8486470663288824971407),(467,126458200121478),(472,1085494518957547689),(480,131951059410991),(490,32039633624114613744893962),(496,9150670557827942711496),(502,190221619183690),(509,113813212414094),(511,129207784546474),(523,67797402372312750923445173886997069834),(524,193522637217872),(525,1504246261309030414),(526,1504245711217672206),(527,102261762416683),(537,1837530776011939919),(539,1558295503815794717),(548,29017319088589939268976656),(552,968389382498336903),(559,123709488242833),(573,10551749296938616569873),(575,1121519466947264545),(577,986406526565662867),(582,8929210537655118545042),(587,188022327394326),(588,188022327492630),(589,1540278906820018198),(590,1558295504352788506),(593,6125867125761287662362824324538382),(607,9187577550176100221080),(611,576478346570022926),(612,1585329197751205905),(613,68727597850680),(614,30790016974870),(616,114363102503047),(617,1558308699096408090),(618,15101165654),(632,4722911466257004249113),(633,70374851756058),(635,563013731606028348),(636,100949106403997718168330257),(637,1089990971020664967),(638,10551974491763392094230),(639,846782120068754461097887612934),(640,1032515439619671655611281924127),(641,52176945458194211648724393209652174875),(642,86441406191725022686732313),(643,3210048751038095417370),(644,355810211233259542),(646,70376865300536),(647,3539072),(648,3408000),(649,3506304),(650,17594266599438),(651,72846451650959024357851345),(669,108202698242195238399959087),(679,1085487920612253835),(681,129672679256190443518697503),(682,37783396483989687744757812),(684,129207784661197),(688,1085494517749383337),(693,78617229123606),(695,927828394320977935),(696,75264561580636857687212205),(709,8670987641972487217325),(711,12322888959833724805134),(721,7707632599820903830494030009606216),(722,139100906021032),(728,1139539913509134509),(729,1058458625931321514),(732,136905372311697),(733,9335151511563211866289),(734,133606435250380),(739,487334531986583714675317283691045404925994),(744,7674777888649368551563),(756,4280162586892022726678),(771,36272091640008665385730100),(773,921139219441970303187357696050),(780,9298276039463032750258),(797,413),(799,128658296430691),(800,3473536),(801,68727597850732),(802,103371201177208933120139334),(803,563013731605774368),(804,66528037625912),(806,62128917176352),(807,213856219643910),(808,8486466158039661658246),(809,216055242899462),(810,218254266155014),(811,213308745809960),(812,34456525915544702910005266),(813,222652312666118),(814,224851335921670),(815,1842038771873669164),(816,16980222042),(817,1400676665629884454),(818,3514655),(819,3547451),(820,1062942976655351883),(822,118211594018951),(823,16174948559),(824,6287829244992428595538186706436102),(825,3547421),(826,3383583),(828,6510215200),(830,4427475311459307946008),(831,3547423),(836,3318049),(837,216057524879400),(838,218256548134952),(839,220455571390504),(840,216059672625224),(841,3187043),(842,8043600154838469697559),(843,162181455118376),(845,162179173138438),(847,9187564045424129581225),(848,4722852930459380867114),(849,12322785372643577421855),(851,5111721883150181631448553035538493),(852,9187564042676491477199),(853,4722830401465389539342),(854,168778524885032),(855,1666430276136091730),(857,1711436585998639164),(858,1089999768120098866),(859,129758144315491),(861,3547447),(862,1058466322848481478),(863,10551803340134145040398),(865,4722884429266077171738),(866,8965694149300729634845),(867,4612122900030191558685),(868,13208332681418425950255),(871,10551929453568162258970),(872,3022976),(873,17833685210871661313736710),(874,218258695880776),(875,222656742391880),(876,576522881690370096),(877,1090000867430719627),(878,224306009833544),(880,9298240006267967594703),(882,3383631),(884,3481935),(885,3514703),(887,27506272503542194532073478),(888,931039717589282765553613455432),(890,3383639),(891,1540278906819698713),(892,3449175),(894,3514711),(896,576478346570055702),(897,2809984),(898,3039579),(899,32438948806682),(900,3514715),(902,4722803375466290036753),(904,8375398326845986758703),(905,7708172398800220013494626989596701),(906,37782916796570231252451357),(907,8929210537655454359691),(909,68725987041312),(910,576508585757302815),(913,1302574),(914,416),(915,3449191),(916,11585073225236054728730),(917,347),(923,3383659),(924,118211393192135),(925,371),(926,114363101438023),(927,428),(931,3911169165215450349574),(932,37480832969660159670714408),(933,38689574294820702671994959),(935,563012083009585200),(936,623996742093032377856596467912),(937,4169450602747650113553),(938,16175079633),(939,3416435),(940,3449203),(942,11585118278274758623261),(944,205060126621702),(946,576508586562732054),(948,3449209),(949,1040449725315760270),(951,70375254392864),(952,76473708761179823231574216),(954,68727597850684),(955,576493741612023834),(956,36573880323514957748928556),(957,123155906789409),(958,1040445877024571527),(959,563012083009781840),(960,4722884455657577693222),(961,63779392733266),(962,4722884453457749270607),(963,71335294236807155785498762),(964,711654509138894875),(965,1094503917571096749),(966,4722830383870988599310),(967,6715398548333900587023),(968,66528239034471),(970,8389402656),(971,8043708236831480209423),(974,16107815009),(975,71032730817082911062605962),(977,963870386419859479),(980,576487143736950822),(981,576527280541982745),(982,576510785586020378),(984,109412398870107956041179215),(987,70377133736044),(990,104580717400720314808885330),(991,981870484633411611),(992,66526963695648),(993,8486340030308973068315),(999,38689205256323997699883022),(1000,1116992773346967574),(1007,118209782145162),(1011,1085495067438088337),(1012,1094498968694907027),(1026,75264524642109965081100456),(1027,563012083009732650),(1038,76473450479738993033724076),(1043,8043744286519219970071),(1045,1932092074401251350),(1047,7708172342585058639871938595741722),(1048,563013732679901244),(1049,58830449360938),(1050,95667176218673),(1051,12322934001327489499206),(1052,209),(1053,113813011112078),(1054,1612398074985767010),(1055,11142342353119804121105),(1056,481918149437308975),(1057,16711950540),(1058,10551947470165694996502),(1059,6420237140058287759494),(1060,1058459725644046478),(1061,1058459725644292241),(1062,1094503917638443206),(1063,14430077081),(1064,1693419988130340967),(1065,2892063),(1066,1032515441575166157706720935962),(1067,316950431165883833704062992415),(1068,576519582283063322),(1069,4722776342873476685846),(1070,193522167455824),(1071,4722884455657577725994),(1072,70376865202232),(1073,38690238400108310043115546),(1074,7584096335),(1075,4722830383871055749134),(1076,599234011486632664189098901639),(1077,927837191353401366),(1078,3481959),(1079,4722884429816101527578),(1080,1089999768119722022),(1081,9150666051479267770566),(1082,119855156830240),(1083,127008023109774),(1084,14027448465),(1085,113813078212747),(1086,343),(1087,11142297321521979711530),(1088,8486430115495793778730),(1089,104576326557673378441019398),(1090,114363101986887),(1091,932355637073027214),(1092,1058470171138973835),(1093,8701861847966236941350088009269262),(1094,11142315338119512449038),(1095,1094477525801844870),(1096,1013423728900579470),(1097,427444833521999235499864098696168592367630),(1098,28723617905),(1099,4237642543515028428393852329292736487647207468),(1100,8671005660219421368459),(1101,75264598406563865883410600),(1102,8322285658),(1103,1139543212648366288),(1104,12766200861180406939674),(1105,1058470170803470504),(1106,851248505401106459),(1107,136355616964813),(1108,287),(1109,3514721),(1110,3449143),(1111,100949106358957323512569887),(1112,8929206034605582499975),(1113,16106922063),(1114,1433658),(1115,3416379),(1116,1292566082363932698),(1117,576524531696025650),(1118,8486470663288824971398),(1119,1040449725382910154),(1120,123709756678351),(1121,16980385992),(1122,16980385945),(1123,10552501410720838311962),(1124,3481903),(1125,1914056233065955342),(1126,1058466322915647686),(1127,15101206606),(1128,118211594494102),(1129,120407194820742),(1130,1697887849535553558),(1131,8486430102296889712670),(1132,157785757728790),(1133,10551893420373029634070),(1134,4722776328030002585614),(1135,3547439),(1136,1085496716772851885),(1137,1544778107864006670),(1138,16980336840),(1139,3416445),(1140,213310893555784),(1141,87420973473870),(1142,1139547611231699122),(1143,3416411),(1144,4243161012350123982873),(1145,6715191360210583502862),(1146,968388282987126926),(1147,57496048109911269118111202800784588822),(1148,104584701487575831710801951),(1149,2744448),(1150,2941271),(1151,1139533865725181985),(1152,1663176),(1153,13893189830),(1154,13208413754460270542886),(1155,8633787858466026315806),(1156,132505111175335),(1157,16174882992),(1158,5839044630),(1159,108202661326189092844003375),(1160,129206173802669),(1161,94905289007684416478355482),(1162,120410080493651),(1163,76171514199766513923522705),(1164,9298244509318241452204),(1165,1085497266461343889),(1166,120410617782426),(1167,94909975052706117683920943),(1168,118208171532426),(1169,113812742193233),(1170,1671367),(1171,10551929440923711389721),(1172,1918659564040838266886),(1173,32340684347767820887670790),(1174,11142315338119445266446),(1175,936862532081139847),(1176,13651153631026661179442),(1177,129207784136843),(1178,8671010166567827783815),(1179,129207784038539),(1180,111225640025575111036100625),(1181,118211594518678),(1182,1139543212648317098),(1183,3481963),(1184,109411771653779054783848495),(1185,3416427),(1186,8633913996085943459883),(1187,1085481323139948679),(1188,11142090152090762821673),(1189,1085497268072218825),(1190,1612416766616289350),(1191,1058466323049865370),(1192,1302582),(1193,93700311349817185785012246),(1194,1711436585461702716),(1195,85770296074299),(1196,15101255884),(1197,17594266632214),(1198,11585118260681968443421),(1199,136349642858551),(1200,1040445326866129038),(1201,1094495120404332698),(1202,13577366650333239574576),(1203,15101288648),(1204,72845344589573134576918664),(1205,114363102093451),(1206,9187564045425672847533),(1207,353),(1208,123708951281806),(1209,968388282987135177),(1210,15101288663),(1211,58829979664463),(1212,1099002568523825266),(1213,563003285842837578),(1214,34759974995184208725999622),(1215,1085497268072161446),(1216,1099011915513651410),(1217,1135039612953886928),(1218,13356005721448725102666),(1219,62871485144761566481203340),(1220,1121528813870252208),(1221,15101165721),(1222,8120967248),(1223,108207457502166255464276015),(1224,1040449725517127830),(1225,32039412254177976394006534),(1226,1139539913509396685),(1227,1139539913509298381),(1228,12618009843415447429145),(1229,792721505079361672),(1230,13577312604388730871887),(1231,1085494518957400233),(1232,56825306493165181198278796),(1233,86441553801710807428620317),(1234,1974448),(1235,129206173646947),(1236,837765199746654355),(1237,56221766037669437796352171),(1238,1058470171944542347),(1239,576477796478664718),(1240,113812741693515),(1241,114363102478471),(1242,1085491219147604103),(1243,26391433527334),(1244,8486466158589753508040),(1245,1585333595798102089),(1246,931043344366755122988932989012),(1247,23879015370781403396653070),(1248,13208413754460270772294),(1249,1121523315976364201),(1250,1121529913046130869),(1251,73450914556265487358607560),(1252,1044962122311319758),(1253,1040455772629491847),(1254,94904624852840169098043423),(1255,8671005660219488985293),(1256,8671005666267205591240),(1257,1558295503815794719),(1258,316949224232528772159135670297),(1259,1135043461848514770),(1260,74962293205222906998137032),(1261,27506272503543844001349638),(1262,1085497266528428203),(1263,11437373169657520209951),(1264,225331384349017657608155389958),(1265,8707921672962785788108),(1266,8634116677871190278351),(1267,100949475365906288218857546),(1268,1121528814205984976),(1269,1558298803491651610),(1270,8634058125577939419334),(1271,9298244509316563935374),(1272,119861130453143),(1273,794656),(1274,195164521971718),(1275,576519582752784426),(1276,1950076232918024206),(1277,4722848400468722704410),(1278,225331384349031170608744972294),(1279,463901001410535438),(1280,16711950364),(1281,8966158071747717619862),(1282,129207314800841),(1283,1085491219147350155),(1284,1139547611231527100),(1285,1135039063265132746),(1286,76171292834334579537576138),(1287,9298240006267967471818),(1288,1540294300586926150),(1289,1540350933690376214),(1290,76473450479738995181469900),(1291,8670956117324985524369),(1292,1058466322848006215),(1293,111229440108902988961873999),(1294,1139547609016713330),(1295,83565098557457),(1296,13208386729564038815782),(1297,132506990542953),(1298,129758144512205),(1299,179771359182854),(1300,16980181149),(1301,132503232192657),(1302,14020088512500852465771),(1303,1085494518957547718),(1304,1666456664482406450),(1305,132506990485703),(1306,132506990485680),(1307,9298276039463637147858),(1308,12619077196526933065735),(1309,1094504467595583690),(1310,1044962121573015718),(1311,1139544311555596466),(1312,986374640459923590),(1313,222108463186019),(1314,1085496717980950733),(1315,7564079388915934544008),(1316,198465338834984),(1317,1040451924338548878),(1318,1878051077896093722),(1319,127008761258150),(1320,104576326593708772664172570),(1321,8966180598543021719758),(1322,139104396075209),(1323,63475173277808086433841299),(1324,1085481871217631337),(1325,9335174029561348718773),(1326,13577366650333038387277),(1327,9298244509318174744777),(1328,626468390562259066736376144076),(1329,14698479773),(1330,8560329705972183711912),(1331,129207314768072),(1332,1085496718383489169),(1333,1085485721589457035),(1334,1085496717980852429),(1335,16174948497),(1336,16711868620),(1337,1121523315976560841),(1338,16711778457),(1339,1121528814138884321),(1340,139104127639752),(1341,936862535235395729),(1342,576478346570055694),(1343,1612416766616059942),(1344,97318524297328),(1345,9187564045424532250829),(1346,1139531116678078663),(1347,1094498968694874259),(1348,1139543212648366305),(1349,1094498968963309715),(1350,8892393620597372199057),(1351,1712328),(1352,63228026216474),(1353,139104932815063),(1354,53199119357155448965939336),(1355,9335169527061702738093),(1356,15237947467413754437719),(1357,26297162157915291007500302),(1358,1135039612819210412),(1359,1044962122311327951),(1360,1035945575999725770),(1361,129206509461704),(1362,8670987639222433071242),(1363,932325396946477190),(1364,12765664862997775466522),(1365,13651153627726985224245),(1366,114363102224523),(1367,1058470171206344843),(1368,1040445877025063113),(1369,10551929453568162258958),(1370,109415461452963107158966287),(1371,819750800968704143),(1372,127006881923177),(1373,1013423729169129617),(1374,1058469621920293067),(1375,9298244509318241714379),(1376,9187564043225576104141),(1377,1058460275534569670),(1378,132503030800430),(1379,9298280541963685585100),(1380,1085485721589465289),(1381,139104396075212),(1382,432),(1383,12766061192959392145434),(1384,136354475983053),(1385,86441553801713007995387935),(1386,136355080044758),(1387,5132063720829772909830683879932111),(1388,113812742193227),(1389,1085497818096607447),(1390,7626502961104250170341420549374024),(1391,113808983597127),(1392,1040445326933483655),(1393,1044962121035997319),(1394,1117024664487215302),(1395,138553499271369),(1396,56221839815635784063762582),(1397,15100780697),(1398,130306021081230),(1399,936862535436583047),(1400,1540294300586926102),(1401,5903674262249538740366),(1402,12322934001327489499150),(1403,13577920662914648899632),(1404,986402131471908998),(1405,1531950),(1406,16711950555),(1407,1139543211507310793),(1408,16980582625),(1409,1139544312226742453),(1410,16175136968),(1411,9150593985088062685334),(1412,37783396502006285545832488),(1413,1121528814138876129),(1414,74962367014719950362837190),(1415,116008611299462),(1416,1094503917571096746),(1417,579421832554398342737652990090),(1418,14020102025498287628317),(1419,118211392684167),(1420,1842004685268148230),(1421,1824007878944710662),(1422,15101132957),(1423,136905573892280),(1424,8966176092743230144716),(1425,1540278906819895327),(1426,1085497266528559277),(1427,114363102503110),(1428,127007486214343),(1429,1139537714016280775),(1430,7933036814230610911367),(1431,127008761233447),(1432,1085497266528444559),(1433,8265082710607321956496),(1434,98416425255046),(1435,8966135548799832473746),(1436,114852675792886373519155245),(1437,1094498968963571890),(1438,73450582456316567458594962),(1439,1558308699096408138),(1440,1094495120403939478),(1441,8523413684433464967302),(1442,138554573168812),(1443,13208904651218371756102),(1444,1040455773166624934),(1445,13893189774),(1446,69823804979453883109982342),(1447,31131758528153741401669642),(1448,7708093146764150943407310551359514),(1449,9335151502766045102236),(1450,111829918476942290041921591),(1451,56630687948822),(1452,129204025663563),(1453,1612416766616289318),(1454,420),(1455,1094502817254269082),(1456,11437499272096421175334),(1457,118211661652110),(1458,127008760782983),(1459,963870386017198219),(1460,1121528813870399654),(1461,11585118260682304167978),(1462,8523413693780991590574),(1463,1049465171377447046),(1464,30829600828698431366184966),(1465,846778493143672122828983975942),(1466,123155906691105),(1467,193522435891232),(1468,67707520536664406315245599),(1469,13577366650333306880080),(1470,1585329197751590944),(1471,13577731441903123890273),(1472,113260301246479),(1473,164378196393990),(1474,16242073755),(1475,9298276039463032791218),(1476,96217938935951),(1477,8523413693231168536710),(1478,1094503917571063974),(1479,126458199138375),(1480,1094503917638443174),(1481,127008760971335),(1482,1139539913509036205),(1483,132506722246832),(1484,2914833287466285522969),(1485,9335137998015349260457),(1486,76171182140359338062487722),(1487,73450730012249808406995078),(1488,1139547611231781052),(1489,8486321992267675230262),(1490,8966104026349072146571),(1491,13960339598),(1492,130304208887976),(1493,16980254920),(1494,1085496717980590253),(1495,129207314800782),(1496,13577348635934797389872),(1497,1085466478122467473),(1498,1121528814205984944),(1499,1139547610761617589),(1500,886472062269703258505560317959),(1501,1139544862318485692),(1502,1558304301049831450),(1503,11585037196439035723823),(1504,1121516168144322706),(1505,13355929156955920621615),(1506,133606435250377),(1507,9187573052624927580329),(1508,8043744302469924585671),(1509,1121529913650462901),(1510,1085497818096672999),(1511,1058466322915647630),(1512,8892344068353730928655),(1513,8634058125027780444298),(1514,623997044324487282064853745838),(1515,129206643695786),(1516,14631461015),(1517,1121528814205788361),(1518,224308023345251),(1519,981899631557959818),(1520,13356577678601401155626),(1521,85768416796697),(1522,7637672709877644050571),(1523,8707921672960638042284),(1524,1585399018820477007),(1525,9298240006267967209642),(1526,8671005660219421343883),(1527,114363102257297),(1528,13355924648408021327914),(1529,15101255837),(1530,9150404784419448447030),(1531,13872496542763753201720),(1532,9335169527061367193780),(1533,626472622208523650349258932396),(1534,64986551913254707258335368),(1535,1139547611231748280),(1536,38688983800832165461352473),(1537,968360241816281229),(1538,86867257638967),(1539,100061396852759),(1540,11437373169657520111647),(1541,6125438744705404038538038238920710),(1542,11437247068317056942099),(1543,1819518574713471015),(1544,1058466322848489614),(1545,5111721883151214662629129322659985),(1546,9187564043226314358990),(1547,15101288601),(1548,109412398870107956040917039),(1549,1099011913835569335),(1550,131955220553809),(1551,8744693534779314937998),(1552,9298240006267967193133),(1553,62871558931738411075223692),(1554,222109000056931),(1555,56826413324833400894414988),(1556,13208337187768711438383),(1557,114363102445583),(1558,1040445877024596103),(1559,1914089222441812010),(1560,8523413693231168536719),(1561,3383424),(1562,1751932692720738310),(1563,1121530463808970936),(1564,369),(1565,1139539912234213546),(1566,1085496716705767594),(1567,1085496717511073962),(1568,8966135553199758000274),(1569,1062978718434410635),(1570,1751930493697449994),(1571,792729752825872427),(1572,123709085573273),(1573,18943669410329915171187442776304508942),(1574,14314948153214964662301),(1575,1612416773058781222),(1576,891425031574052344718489354278),(1577,1941704),(1578,16174940336),(1579,11437526291494759424041),(1580,6288294709540321106910483858055195),(1581,1121528813870391469),(1582,299598718729367594470465421318),(1583,16711950493),(1584,3911169165217732329512),(1585,9335174031210683621558),(1586,8195009592078595304595239553302568),(1587,1823983689688825871),(1588,950361788171845811),(1589,1139543212648169648),(1590,1085495068646301872),(1591,12322933991431280402446),(1592,13577380161132188737607),(1593,129206173704365),(1594,1139547611231355037),(1595,1139544311555612853),(1596,9335147005214604058805),(1597,9335137998565104918673),(1598,1085494517279621265),(1599,936862535235256395),(1600,127558852616358),(1601,1540278906014588953),(1602,71032878418060948202963079),(1603,1010267275345448851108805279782),(1604,138553095626784),(1605,1085494517682217105),(1606,1121528813870096557),(1607,1035945575932190859),(1608,1121528812259319953),(1609,12765583798204147130397),(1610,936862535235526801),(1611,117580801514293795863519247),(1612,1540347077950365775),(1613,70126220951324129169359015),(1614,517946396431958042),(1615,113259361722383),(1616,123709085573136),(1617,1040455772226838663),(1618,15052930516600733884422),(1619,136351656902713),(1620,1558295504352665631),(1621,55617266144289887205113992),(1622,8590729248),(1623,62870046285209169762017416),(1624,86871888756769),(1625,1139547611231699154),(1626,111829881506892948957519927),(1627,7674566190327541407759),(1628,1824007880823758854),(1629,100949475365906288218857486),(1630,98967926169768),(1631,108203104088588605979025455),(1632,123147517157401),(1633,14430052505),(1634,8043708259925788590112),(1635,34759975013187609233186838),(1636,8671005666816961405067),(1637,7563930766829495091339),(1638,9150666051479267893455),(1639,14905478146905801613352),(1640,3874072990348069928984),(1641,34456636605016344422055954),(1642,64987511238522682488291475),(1643,79171347030041),(1644,11142761248908380553254),(1645,16107962574),(1646,139102650605721),(1647,55616380669045303061651592),(1648,123155504037921),(1649,16980336668),(1650,626472622208528154501192302766),(1651,1499182),(1652,132506923409581),(1653,126458200178759),(1654,132505044336838),(1655,1540287703248683087),(1656,133605830647955),(1657,1558374120038195226),(1658,193530154303585),(1659,1085494517279613073),(1660,86867525984283),(1661,716152614832693382),(1662,1058469622188728518),(1663,11142887295272188502030),(1664,1139543212648112304),(1665,123157584412705),(1666,123159933690012),(1667,188030649032726),(1668,1117024659587473438),(1669,9187573052624592257192),(1670,16980386007),(1671,299607785746815195682787483658),(1672,188029843726418),(1673,63228026216470),(1674,381),(1675,136905372786888),(1676,424),(1677,359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x347632086e90839 0x1ee25bdc59516f5 0x1efc3fd813d0f12 0x1ee62db894a8f13) (w 0x1dda3dfc6651115 0x1924408488b8462 0xa7c5cd494b902a 0x202428287a6853f)) (q (w 0xdfc5868cea8a0b 0x190449f85789737 0x6440688130796 0x33ac2b3884c9a3f) (w 0x1efc526456786fe 0x1f41e587250e7e 0x34864b1812e949b 0x1e325cfc007173d))) (q (q (w 0x3032691c22f00ea 0x1cf40cc4c0d81f6 0x90447786f9093a 0xfe42bc473d8a22) (w 0x82c2994d2587ea 0x10144c44d278426 0x148c6784d29976a 0x87e522821e9a57)) (q (w 0x2f8e3d38be3101d 0x21fa5d1cba30fdd 0x137c5654d2d8462 0x34c6502837c9a5f) (w 0x3304699c0190375 0x33b24b7c96f0a16 0xe6c69ac84f07b6 0x12c425989d89a6f)))) (q (q (q (w 0x27664048d37109e 0x1f8256dcadb0b19 0x19c00c828d0f1a 0x115c45f88110852) (w 0x277269bcadb044e 0xa344ac82470b56 0x281c69b87e506ce 0xa3622b842915b6)) (q (w 0x17624eec01911f5 0x9041498727131e 0x106c40a842f10ce 0xe1c00c89dd18de) (w 0x121c0b3894e931f 0x2d020b3c80911d6 0x2e3c68e4a079242 0x159c68e4adb8032))) (q (q (w 0x2e2c5458ab706fa 0xf0c5038adb0a46 0x234c243891d09ae 0x224041808f0016) (w 0x159e20680670032 0x159c56d8b650055 0xf0c0b3840d00ce 0x89c1b388f28057)) (q (w 0x19c00c8591154a 0x15144088b890fc2 0x121c0058023004a 0x148c49b802b09ae) (w 0x135c37e8c988057 0x204456d83c30a26 0x19c40581a50056 0x281a015c1670032))))) (q (q (q (q (w 0x120433688d3174a 0x263c3c9402b8056 0x274015812e82cf 0x202c0b389508acf) (w 0x22447587e10ace 0x204400380670136 0x26e0118025171a 0x107421c89db0ec9)) (q (w 0x10e634e823682cf 0x9440a58b1b029a 0x159e3c68867135e 0x67c3f2814d01c9) (w 0x64287867f0ace 0x2345758cb081cb 0x70c362881a8ecb 0x1d9405380ad118a))) (q (q (w 0x3e411786550d0a 0x1fdc12580f30f4e 0x39408087e506ce 0x1f2c0338575001a) (w 0x20443f0880b0136 0x640118025171a 0x95c66940a7901e 0x9f413c833b03ca)) (q (w 0x10d45b941c38672 0x33ac56d858f078a 0x142c5ba808d1012 0x92c0e1822f014e) (w 0x1f941b387f7029a 0x1bf4072810101f2 0x144c46f86670dd6 0x177403387e10a1e)))) (q (q (q (w 0x1f2c00680190aea 0x2044405880d0136 0x29e0118025171a 0x40447d81670b1d) (w 0x2024675836d0fca 0x29c045809f0f26 0x3400c80671016 0x8c0128b8d1022)) (q (w 0x29e406809b0f96 0x1e4c0d9836900d9 0x26c3e5808b013e 0x1b605384ad0f4e) (w 0x203400c80f10acd 0x53427940e58f4e 0x3943f283670fee 0x15d4033806d0fc2))) (q (q (w 0x1f2c408800d0032 0x19b4235880d0136 0x945c680a7095a 0x53445a406d8046) (w 0x27c3c988090e1a 0x26c3e580190116 0x22e036880f101a 0x1f3a04fc12f014d)) (q (w 0x3960a6838b1362 0x111c5618acb1029 0x94411b4167885e 0x1a7446f827d04f6) (w 0x6740a58b1b0e32 0x7ac64481670f9e 0x3943fb83670fca 0x27c046879316ea)))))) (q (q (q (q (q (w 0x1b4407808b0fc2 0x2034053866d08d6 0x3400c857500ce 0x2e3404d87cb1022) (w 0x1dba036c023004a 0x33f440788cd085e 0x22a40cd408b8032 0x1b4012808a813f)) (q (w 0x396240866c814f 0x26c3e58067013d 0xf5c4718cee813f 0x10c435541678dc6) (w 0x1fdc58c814902ce 0x640cb87e506ce 0x1b9438781ba82cf 0x11ac26b83c3083a))) (q (q (w 0x19c04f813902ce 0x1f2c00680190aea 0x204440584c50136 0x1b40728ceb1012) (w 0x29c0118025171a 0x59e1e18ada813f 0x6ee072806709ae 0x640e1c70319dd)) (q (w 0xd9c26e81708677 0x6ec09c85070fca 0x1f2c408833b08d6 0x27c40780e51016) (w 0x29c40480e519d6 0x945c6809b00da 0x19fc35f409f8046 0x12dc0d640a78a1e)))) (q (q (q (w 0x6ee26e817192ce 0xc4151831d03bd 0x10bc60e8b79026e 0x135c2c781850306) (w 0x2b6c28983c30dd6 0x6ac408880b0032 0xc62708809101e 0xc43f28101092d)) (q (w 0x33ac43e8cef08d6 0x1dec1b2808d1012 0x202c04f81bb16ea 0x26c3e5806d01ca) (w 0x6c0128b8d1022 0x6e03380210046 0x2b6a018c0491481 0xf0c4a7880900ce))) (q (q (w 0x1b600d803109ae 0x26e00c81c31011 0x26c0438b751959 0x121c00584dd101e) (w 0x6c00c806d08d6 0x1b629584930056 0x1f941b380a70fed 0x32c4045837f032e)) (q (w 0x1f2c00c8067010e 0x11ac03687bb0056 0x163a045c04d09ae 0x19ec1eb86e907ea) (w 0x26e09d86bf137e 0x26c04fc1bb0ef5 0x3e407f865d0dc6 0x1f2c262813b1536))))) (q (q (q (q (w 0x27c0cb409b8f76 0x26c3fb83670fca 0x11ac045880919d6 0x19c01c804d09ae) (w 0x124c01587cb0aea 0x2022045c06d0a56 0x121c4a784d702ce 0x6c033808b0016)) (q (w 0x29a045c52b0926 0x27c3fb809b8032 0x5b43dd87cb00ce 0x1b404580490016) (w 0xb82036c02b0036 0x2e2c155810103c2 0x2a2c4a785f50fca 0x24dc00584871a56))) (q (q (w 0x124c03688110a46 0xac3e5801b0032 0x3746958b4080db 0x148c49b8b3b0016) (w 0x22e036880b0036 0x131c1b284dd0359 0x258c077804d0222 0x1f2c00c80671682)) (q (w 0x29e036880b0056 0x203c40d83510c8d 0x281404f84d911ca 0x17cc1d285f71a62) (w 0x5b407080db0fee 0x124018800b0f76 0x1204015801b014e 0xae045806d1016)))) (q (q (q (w 0xd94018cbf30359 0x6403384c700db 0x2c08a81110f96 0x67a045c0ef0036) (w 0x53403380a79152 0x36e3fb802b101a 0x17cc2618629022d 0x2052070c485059e)) (q (w 0x12ac14688190f22 0xb3c2f985f701c2 0x1e9c06d80f10fca 0x129c21183911022) (w 0x121404583a5081a 0x241206dc01b0016 0x26bc32082f910da 0x27643f288151296))) (q (q (w 0x12b440c880f0052 0x19c0a680db0966 0xdfc408880d0032 0x22c1d2840d094e) (w 0x1fdc00d800b090a 0x21b436440db8056 0x6401486410fca 0x3843f241119022)) (q (w 0x203c08884b30402 0x2c2428811101a 0xdbc65340e1881a 0x12b414688191296) (w 0x2a9428c80e10956 0x36c3e580a10fc2 0x108c1c8837f0056 0x121404583a5094e))))))) (q (q (q (q (q (q (w 0x1f82050c01b0016 0xda43f487e50e22 0x129c1bf80a106ce 0x6400584850116) (w 0x3312045c8110036 0x1c3440784ad143e 0x5343c988090032 0xda43e5880d0fee)) (q (w 0xac04c8095010a 0x1b445d840958116 0x206414688150782 0x164c40880190956) (w 0x1d4a050c0950fc2 0x2543f088150782 0x2b241be40db8f26 0x203c5ba80db187a))) (q (q (w 0x1342c685930142 0x25400d80a3108e 0x254043808a812b 0x204c1e58ada8117) (w 0x289450a4095901a 0x197c43040a18b52 0x21b429985210e42 0x152465f40db8c82)) (q (w 0x29d442184be81c3 0x2bac50f41118c1a 0x262c3d341178f26 0x19c5d7880c82cf) (w 0x404559884502db 0x6165d5889e8307 0x1f920c1c1830fed 0x42c0d441bb8e3a)))) (q (q (q (w 0xb3462041c38112 0xf644098525101a 0x1df44d9837d07b6 0x1f2c046887915de) (w 0x8061b687e106de 0xf6c409823110bd 0x26cc1be88110786 0x205c43c8aef0efa)) (q (w 0xdb43fb87e10402 0x2c00c808d06ce 0xa362a3883c8403 0x164c1e185d5085a) (w 0x2f0c42f82930782 0x64118851b111a 0x11d40a6849c8677 0xe9640683c30717))) (q (q (w 0xcec4098869154a 0x1e4c03587f71016 0x1c242958527102e 0x24fc43688c90a26) (w 0xcee3f080190c82 0x1fdc55283e50749 0x203c681876e874b 0x175c08d83c5885e)) (q (w 0xa4c1e085930786 0x146c4468bc310be 0x941d288130462 0x1c24464893f0676) (w 0x205c29385130c82 0xd9c3fb880b0032 0xdbc3e5879300d6 0x961b687e10a56))))) (q (q (q (q (w 0x644d989b50789 0x164c33785d68677 0xf0419d83c30afa 0x232449f888d0526) (w 0x6440982310c82 0x1f8403583670fee 0xdbc3e5879306da 0x92c6428d028677)) (q (w 0x1fdc00c83e5101a 0x1f2c3c9806b06ce 0x1f8419d801b06de 0x2d2c012852b06da) (w 0x6e012833b0036 0x66c40681390919 0x1e9a012c0190496 0x940d98d031892))) (q (q (w 0x1ac00c85130cca 0x26cc3e587930fc2 0x148c1b687f706de 0x20441cf81fd0a8a) (w 0xd9c00582010036 0x11d40a687ac804b 0x941e183e5101a 0x202c00c8523102e)) (q (w 0xdbc3e583670fee 0x20441cf81fd0a8a 0x9600582010036 0xf0c4d983bb151d) (w 0x94409823113ee 0xe7c57185450a32 0x1f8400d881103fa 0x641b3836d0fee)))) (q (q (q (w 0x259200dc2010016 0x1ea2012c8150782 0x2a9219dc2270526 0x1c00d43a587b6) (w 0x100c26843bb800a 0xf5e37e8498878b 0xd921ecc3fb06f9 0x12ac1dd43f586de)) (q (w 0x86010892e897f 0xeec4d984af1201 0x130c2268a708987 0x130e00380050036) (w 0xe743c984470edd 0x1400d8815101e 0x130c25f8019000e 0xfd425983ba873b))) (q (q (w 0x2cb21cec4bf073a 0x2344278879148e 0x32aa1ddc1ab005e 0x21e405f431d863a) (w 0xe5425e44bf80c2 0x12fc0ef81f5005a 0xeec1b7877b063a 0x6ac681808d005e)) (q (w 0x2052016c10f073a 0xe5640787930992 0x11421ddc9110f0d 0xb41fa411d823a) (w 0xfa4556858c805b 0x1dec25681ac87eb 0x6b425b877a88a3 0x24c43c48304897b)))))) (q (q (q (q (q (w 0x1cf2165c2ab0596 0x31c09980e708d6 0x102c406878902e6 0xb3c25e898b12ce) (w 0x202c0d5801906ce 0x2ec083845908a2 0xc160d6877b1962 0xb2c073836702e5)) (q (w 0x203406384750266 0x259c20584891032 0x6ac25e898b0972 0x41c22c84511016) (w 0x1dec462881b0176 0xc1440b8cb1035a 0x174556805481cf 0x176043896b07ba))) (q (q (w 0x2ec06180470851 0x11640738201010e 0x32c40d6877b0356 0x19c0cb40e788a2) (w 0x2e742c4417386fe 0x21fc6338c24832f 0x147a100c231111a 0x75c3498c670f1a)) (q (w 0x80414a82970cae 0x6a2100c2311832 0x2cda165c1570106 0x29c2182cb43094a) (w 0x2adc58b440b9a52 0x2402244cb49169a 0xe6c21289e5178a 0x91a25ec839025e)))) (q (q (q (w 0x16ac47085d70506 0xa0e2268c3d07b6 0xb2a25fc0f11089 0xe6c1ec42cb838e) (w 0x14e406e84a687b3 0x130e31385ef0be6 0x207a264c2c31881 0x1e7a268c82d10b2)) (q (w 0x24fc55a4567935a 0x2692263c641098e 0x33c24e45d58176 0x144c38481470e02) (w 0x17be1c384968a27 0x2e0a314c3170601 0x34045d54647819a 0x19ee00c87768cab))) (q (q (w 0x1aae23b80f911ed 0x2b0a32ac65518d5 0xdec3b8444b8896 0x1b9600c88608da3) (w 0x1eea380c14d033d 0x11cc2f547038286 0x1d1432786d50566 0x170c2d387490e86)) (q (w 0xfc00982590422 0x288413e87a9075a 0x1904436850f11be 0x27dc1fb85110eae) (w 0xd443ba42b38a36 0x169e2fc883088e7 0x130236ac51b0f61 0x1cac5de470d94aa))))) (q (q (q (q (w 0x291459047118286 0xa843f3473d8a46 0x1d165c688168e87 0x10741e58bb913b5) (w 0x10c44748693192e 0x22ac4368419086a 0x11d439f86410e12 0x205a3a4c38708da)) (q (w 0x18c4c347539412 0xdf41c88a7a8ecb 0xd0440b476f90f2 0x1dc611888568683) (w 0xadc15682b50401 0x19043b888df127e 0x2cec40b42018a1e 0x14062808816855b))) (q (q (w 0x1f6c68489d50fa9 0x143e3d087c70fb2 0x2982325c64b0339 0x1be427f477789b6) (w 0x3c43d344ff8d4a 0x1e1e22b8c548efb 0x4ec0d788b90d7d 0x115c21441af80d6)) (q (w 0x17d62fa88168f3f 0x1ea62eb8a351755 0x17d23d6c6d30669 0x207e23585190bc6) (w 0xcda2a0cc9b0a81 0x205a418c3490562 0x1f4380483d94a6 0x21162b18c808e03)))) (q (q (q (w 0x1dda42bcb9f102d 0x1b14406477789ca 0x6b4462881b013e 0x27e00c87bb0ef6) (w 0x23bc3898c171019 0x30cc2888773116e 0x6b4462881b102e 0x27c00c87bb0ef6)) (q (w 0x1dec25c81ac813f 0x27445cd81ba90b3 0x17dc4098c1b1302 0x6440a863512aa) (w 0x4c01f86ee8377 0x40438e89af18e2 0x17dc3178c1b0fca 0x187a377c01908d6))) (q (q (w 0xd4c37787b70aaa 0x1dcc47781d30376 0x11ac23687690e9a 0x13cc1208c330a22) (w 0x27c40a813d0fee 0xfcc60b880d0f76 0x2064462898b1036 0x12dc256880b0f96)) (q (w 0x6442c877b035a 0x28e44fe841c827b 0x2ef41e581910296 0x1be440488130f7a) (w 0x23bc32086e90482 0x229a0ddc0190a22 0x175c05d81bb14a6 0x12e44c583f30812)))))))) (q (q (q (q (q (q (q (w 0x2034256880b08ce 0x6b4658813d182e 0x29f209ec7cb0ef6 0x1fda0ddc01900fa) (w 0x6436c409f813e 0x642cf87b68483 0xfce0a386aa86a7 0xb82288cb471029)) (q (w 0x6436182b704ea 0x15562918bca85c3 0xb62240c481102d 0xb0c40b42d98bba) (w 0xb1e16388168587 0x205a164c2c9102d 0x184440b459f8c1e 0x17c62f888168c1f))) (q (q (w 0x205a2f9c5f3102d 0x177430a45238a46 0x18562ee86168c23 0x14a230bc88f102d) (w 0x17b440b45298bba 0xb5e2ee82d68bdb 0x672247c5dd091d 0x183440b419d8032)) (q (w 0x188e00c86228c1b 0x187a312c0190c49 0x64310461f8032 0x121e24388168c43) (w 0x1732242c485102d 0x642e445cd8032 0x18c600c86308b93 0x172a31bc0190c6d)))) (q (q (q (w 0x6431945cb8032 0x106600c84188c67 0xb5231ac0190c69 0xb4440b42d58bba) (w 0xb3e167881685a3 0x1b6a2e7c0190b9d 0x258c40b46418bba 0x149e2ee85268d57)) (q (w 0x13c2361c9d7102d 0x6438e44f18032 0x1b6e51b88168db3 0x1432377c84d102d) (w 0x64378450d8032 0x1c7600c89bc8de3 0x205a389c0190e25 0x643c247b79476))) (q (q (w 0x1ef658688168f0b 0x205a426cb3d102d 0x283440b43438686 0x218600c8adc90b3) (w 0x2e12433cb21102d 0x643c0488f8bba 0x229e5c388168f03 0x205a454c8ed102d)) (q (w 0x271c40b46198c32 0x22e62ee8a96916b 0x205a470cba1102d 0x6409548e3947e) (w 0x23ae2ee8bf88257 0x205a476c5dd17f5 0x2cdc40b48f397fe 0x23ee5af881691ef))))) (q (q (q (q (w 0x20ba488cb41102d 0x31d440b482f8032 0x252e63c8816926f 0x205a4b1cc77102d) (w 0x310440b4965938a 0x6442a88169303 0x261e631881690ab 0x205a0eac01903a9)) (q (w 0x6442f498f9622 0x26be5e3881690bf 0x205a2d1c0190b45 0x1e2c40b42cd859a) (w 0x21be00c886e8f17 0x21c24d8c0191629 0x2a1c40b48718bba 0x26d654588169367))) (q (q (w 0x216a4dec5dd19c9 0x177427d485b8032 0x22c62ee88b089f7 0x1c5a434c5dd10d1) (w 0x33c440b47178bba 0x4be0978816937f 0x13ca3c6c0190f19 0x6436244f38032)) (q (w 0x640d046c5902e 0x15c62ee85708343 0x205a251c0190945 0x32cc40b489b9136) (w 0x271e00c8c00938b 0x23724e8cb91102d 0x645a848dd8032 0x1a8600c86a093ab)))) (q (q (q (w 0x205a3a5c0190e95 0x177435a431f863e 0x275e00c8c708d6b 0x22ea4ecca03102d) (w 0x6459c48bb8032 0x12362ee848c93cb 0x2fa22eec0190f9d 0x642e347cf8032)) (q (w 0x27de69088168b8f 0x218a4fdc01913f5 0x643d548638032 0x92e00c824a8f57) (w 0x205a3f4c7e9102d 0x342c40b49fd9736 0x281e00c8d229407 0x205a25ec4bd102d))) (q (q (w 0x44440b4a09978a 0x132626488168223 0x205a445c0191115 0x16f440b4a0d9a56) (w 0xae01588168b7b 0x205a268c01909a1 0x6419d4305860a 0x130e26188168677)) (q (w 0x131a045c08b102d 0x39440b44c78032 0x144e00c851281cb 0xaca06dc01901b5) (w 0x1cf440b42b38032 0x1d2600c87488e7b 0x8023b8c0190ee1 0x2c0c40b40198032)))))) (q (q (q (q (q (w 0x4f609e88168403 0x7322aac555102d 0x273440941cd906a 0x205e40687cb0fee) (w 0x228241acc1d15ed 0x6c44064a1588d6 0x20bc19c41b19022 0x30ba19cc14306a2)) (q (w 0x18ca417cd190a36 0x237c5664a1f8bbe 0x289633c880e9443 0x28de18f852512c9) (w 0xac45df82e51175 0x248a51dcacd0cce 0x32fc3f1492380ce 0x1ad251fc8010ffe))) (q (q (w 0x1f92520c7e5056e 0x294e4088813197e 0x1432530c2b713f5 0x2a1e2f98a7d8bee) (w 0x1c2445589bb1105 0x1c3c0ce48838e7e 0x262e031898a9517 0x216254bc2ab0be5)) (q (w 0x6f44f94a9b8786 0x27cc4074ab58a16 0x2b6e15181bd156f 0x16dc51a84db09c6) (w 0x10bc4c64a3591ca 0x1f8403789fe95bb 0x2a32037c293053a 0x21044094a8d88ca)))) (q (q (q (w 0xd744754ae3856e 0x29f431e4aef83ba 0x1ea253ec8190b6e 0x175a57bc2a30b6e) (w 0x2c92581c5b70eaa 0x99458181bd14de 0x29f62db8a7d06c6 0x19bc1f083bd0ba5)) (q (w 0x16dc45c812f097a 0x26042c68524961b 0x12c026897f1172 0x55c16981a91452) (w 0x2c462db81dd06d6 0x7fc5888af70379 0x2c340ec800b06e2 0x2bde17981ab146a))) (q (q (w 0x204c388c7110f75 0x9b4030880d1623 0xdc432a8809049a 0x28d42db82a31236) (w 0x2c561b587f70012 0x6f407484eb026d 0x29f44af830f162a 0x10f44c641378356)) (q (w 0x206451489471012 0x251e4078793037a 0xbc54a836b02ed 0x251c15181c30112) (w 0x28d409b8af7000a 0x4de53e81ab12be 0x2f406180351755 0x16e151808300b6))))) (q (q (q (q (w 0x2d405c83f50945 0x263440488df085e 0x25fc4088b57159a 0x6f440c836b1452) (w 0x1f840ff805b0f26 0x42c082800b06e2 0x16dc0ec813701de 0x28d4586880b12be)) (q (w 0xbcc0d58a7d101e 0xf2c28f8832820b 0x89c5ab86931a26 0x9b440486571026) (w 0x40418a83130caa 0x203403082a31236 0x1dec5ba87cb1032 0x2c3440585b7049e))) (q (q (w 0x23140828a7d146a 0x2c92082ca7d12be 0x231440c880f15ba 0x41453e895f0b6e) (w 0x20443a48c92820b 0x203c09bc80d0f76 0x3464374812f1016 0x70e404872511de)) (q (w 0x21bc13088410a05 0x1fdc0e18527056e 0xdc43f08acd0cce 0x28d42db81bd1236) (w 0x9941b18c8d068e 0x2c043bd810506ba 0x202a0e1c10506c6 0x20244078137109e)))) (q (q (q (w 0x1fdc126826d00ca 0xdc402d87e106d6 0x3464374877b0356 0x2ed45f1872511de) (w 0x6f415186551236 0x16dc51a81050386 0x28a42b48a8c80b7 0x13ac53a40658b6e)) (q (w 0x19466b87a7026f 0x2c04407810500b6 0xa74402405b820a 0x28ba032c1d9176a) (w 0x11d445d41059466 0x93669688108387 0x2ada127c06b13fd 0x2042130c05b09d2))) (q (q (w 0x151c5ae87271852 0x9b668d853284cb 0x174a1b1cce91595 0x1f8452985471072) (w 0xbcc1b187f706d2 0xd8e5ae87270b6e 0x24f431e85f71481 0x32744378227068e)) (q (w 0x16dc179880d0286 0x1eec1b18527146a 0x28c4032414384c2 0x16dc31e88b90bee) (w 0x140e381880c86c7 0xadc1b183470e52 0x199c0a1826105e6 0x28d45ae8759159a))))))) (q (q (q (q (q (q (w 0x6142318d0486c7 0x1942ae89e90a52 0xd8c3fb41858b6e 0xbcc0a1818515de) (w 0x50e1308a350b6e 0x203c3d482a31569 0x6720c2c2610b6e 0x2c0c0c243639156)) (q (w 0xad4034899288c7 0x27fc037822f00ae 0x21fc0bf833703a6 0x140c4088793049a) (w 0x199c477880d0f76 0x2b3439288df0ce6 0xa4c130805b146a 0x118c14e87e10546))) (q (q (w 0x15c3dc88c280af 0x15e0c28755030a 0x1da402dca230c41 0xd7431e85f716ba) (w 0x16dc3aa80570fee 0x12dc4af4057830a 0x2c04461805700d3 0x6145808819030a)) (q (w 0x1da402d881880af 0x18f43aa85f716ba 0x16dc02b834711c2 0x238446180690286) (w 0x16dc02b83470286 0x100c56d85d680af 0x98451a805709de 0x110420c40578b6e)))) (q (q (q (w 0x202c0778d1280b7 0xbbc1008bfd19be 0x204a034c361006a 0x17ca037c80912ee) (w 0x1bc23584750592 0x203403485a90c72 0x28a4427880b09c6 0x1a6275836516ea)) (q (w 0x50e51484e315fd 0x184063406980d2 0x15b42ec417f8546 0x1a40bf81df054a) (w 0xd945148a6f006a 0x1a63bd81ab16ea 0x23440484b10129 0x31402c80670016))) (q (q (w 0x6ac63e8d0116f2 0xd43bd84e300d2 0x197204acb7506ca 0x52c23686dd1472) (w 0x10c437586fd028e 0xf2c39f8a4d00de 0x204c4058809131a 0xd9452a84b115fe)) (q (w 0x1f8453a88190752 0x203427580950542 0x1dec5ba836509c6 0x1ff416385f280df) (w 0x134447c814d0c1e 0x1cfc57f86fd0e12 0x202c48582a503be 0x1bc52a84b10916))))) (q (q (q (q (w 0xdf4537803502fe 0x6ac5ba8365101a 0x1dec27584e300d2 0xb8405340698f96) (w 0x25605a888c80df 0x9240c2cd131019 0x138c4a8880b05e6 0x204a100c4e906ca)) (q (w 0x11ac4bb85eb05d6 0x20340df892111a2 0xdc45ae87591012 0x9861df80be849b) (w 0xadc126808300b2 0x1dbc1b783b90fca 0xdf466b836b0fee 0x6ac1b287a7101e))) (q (q (w 0x80427584e309d2 0xdbc1248d128403 0x18b444e89591016 0x2f8c272850b035a) (w 0x93646282018402 0x195c0f1829704f5 0x1dea14ec193188a 0x150c408424d849a)) (q (w 0x151c0e68c6f0a5e 0x1cfc12088df0dd6 0x1f842e083c1159a 0x23fa0e6c793087e) (w 0x23640c442b589b6 0x26fc06e8910858f 0x2a5a06ec84d055a 0x4141be42e18bee)))) (q (q (q (w 0xbbe2918a450b52 0xe121aec37f14f5 0xa846944385875e 0x10fe1bf8c6e875f) (w 0xb52231c1511939 0xd8c3ad42d585d2 0x1346415873e86c7 0x2552272c9571035)) (q (w 0x1654417452f9a2a 0x15b612a82368ad3 0x2dd2127c299049d 0x21f424c4299954e) (w 0x29ac43d8cec8b6f 0x21c43c84268ba7 0x18e621785cc884f 0x6a339c06b0a29))) (q (q (w 0x10b2381c4a101be 0xf9c07384dd0532 0x10b2394c48b000a 0x1f2c39480ef0ad6) (w 0x2f641f384a101be 0x11ac26847038e06 0x1294077880b06fe 0x82381c7030e93)) (q (w 0x37c09280a91892 0x2dd451240a98e06 0x37c0928021085e 0x1fda054c0a90e06) (w 0x21e405444e589ca 0x1c0c06f81250042 0x4960ce87988153 0x2a2381c42f0cf1)))))) (q (q (q (q (q (w 0x308c1be40a98942 0x21c21383dd008e 0x259c245404790f2 0xf7606f8121096e) (w 0x12841ee809d125d 0x2a41b781750152 0x109e37a8a8a87bb 0x122a37ac36f0151)) (q (w 0xf74407475b899e 0x8421784268f33 0x128440581211332 0x37c23587a70fca) (w 0x2f62010c7990dea 0x37c010810b15f2 0x69c5a540218152 0x69c21640df8152))) (q (q (w 0x8605480210e92 0x1cfc37e8999101d 0x464085880b0f4e 0xf74054846b161e) (w 0x3382085c6f50fca 0x2d9c25283fb0ede 0x25c01086f507ba 0x27c2010c0a90216)) (q (w 0x860548021021a 0x42c01083e701bd 0x2a6247812e8043 0x2a202fc05f1995) (w 0x29b410f40df89c2 0x48621e841a8217 0x31320d3c4031305 0x4fc420864f0692)))) (q (q (q (w 0x7a453082b70282 0x3d4314421f83c6 0x44626f811087bb 0xaac24c846b1439) (w 0x3d439f84cd0dfa 0x103c0818496884f 0x10d427981d313b6 0x128639f87090dfa)) (q (w 0x29c2252c49f074d 0x29b42de46299582 0xe6c67646f58a46 0x277420e474987ca) (w 0x1ea629185668f33 0x23923dcc52316d9 0x112c4ac4805940a 0x1cf637a873c8897))) (q (q (w 0x252c49e8cbd18d5 0x7e2415c523133e 0x7e60ee82c3114e 0x25c2161c839117d) (w 0xcec2eb484d8736 0x1ef41ff845d179a 0x1bbc0f08a0906fa 0x1d140fd87e10a46)) (q (w 0x7ec313834283f7 0x1d140fe86ef0a46 0xcee1ff85bc83f7 0x148c5a187450516) (w 0x148c19d41fb83f6 0x15cc1bd88588687 0x228c4b28963179a 0x148c1a180530f6e))))) (q (q (q (q (w 0x7ec3a286ef0432 0x15ce2918ae488bb 0x148c18386270be1 0x20ac0fc86188f7b) (w 0x15cc28b830b060e 0x1bbc3a285230f7a 0x148c19d845d03f6 0x7ee2d785bc83f3)) (q (w 0x2a8a183c49f1791 0x1edc41e830b8726 0x22d20fdc1f903f6 0xc8c36d84ab0c4e) (w 0x7ec0fc8523060e 0x148c18589e306f6 0x26a2183c7b703f2 0xbb4532898106ce))) (q (q (w 0x2e5c4bc821504fe 0x293c1da839710b2 0x7ec0fc852306f6 0xd0c18382630b06) (w 0x66a0fcc30718a6 0x27ca0a5c0730296 0x2dda0fdc80f06ca 0xb342fa421590a6)) (q (w 0x15d431f883284ff 0x2284235827e859b 0x1f2c440814d0e56 0x15d429284c5081a) (w 0xdbc1e58231059a 0xbb653785d684ff 0x202a183c2111251 0x20542e2874b025e)))) (q (q (q (w 0x103464f84c505da 0xa4c35085930f1a 0x9fc3f281eb136e 0xf2c11882cd1022) (w 0x1e4c0d987ca84ff 0x1b6440541b38f4e 0x1862185c37f0736 0x26542de43238a46)) (q (w 0x1204054433b8a46 0xe845b28877094e 0x1eda1a1c523000e 0xe5e2de85af07fa) (w 0x27da1dac4850db5 0x14c3db8405155e 0xd0c1da800b009e 0x14e29185bd07fe))) (q (q (w 0x148c4e1896503bd 0x2d0c24f88f6876b 0x90c11f8245076a 0x16f41ff83430012) (w 0x8fe1cb80530a46 0xa2c0ff81d91355 0x130c2fa89d10592 0x2c24287e91366)) (q (w 0xffc1a18053047e 0x14e1cb85230b7a 0x8fe03d80750c9d 0x2bca121c8771015) (w 0x10bc63f4245838e 0xb940e1439783a6 0xdfc48242e585be 0xaac2fb85f0876b))))))))) (q (q (q (q (q (q (q (q (w 0x11761de8a3c880b 0x4bc277840300b9 0x9c1d087448987 0x2ae437240278686) (w 0x13be4ee86a28687 0x19e228bc8531a65 0x14522b9c90d0826 0x5cc46645c58202)) (q (w 0x28844464173975e 0x426084893a8c33 0x31e2178293018d 0x7260e480910351) (w 0xf72313c11500a5 0x262c06146a183d6 0x335205dc4590176 0xb8426646a3890a))) (q (q (w 0xda410142e18a1a 0xda60c687888407 0x122a073c18d01cd 0x19bc21440a98152) (w 0x1eec11881ae8e57 0x1e4c40987cb0fee 0x2cac1c98a6309ca 0x153c1b78367131e)) (q (w 0x1f84676866f155a 0x6be1f38b4b0132 0x1f2c3fb809b0f75 0x260a3a5c13d0137) (w 0x2dbc3a584e30056 0x33b45a58067035e 0xdbc1b380050cde 0x204a0d7c3e70d56)))) (q (q (q (w 0x14bc333877313aa 0x139409d8acd0c76 0x137426d889d0f76 0x1f2c1f384c50a16) (w 0x20541b387f706de 0xedc05f41af835e 0xa6443c8a6300b2 0x6ac5ba813d0e52)) (q (w 0x143e581af156e 0x135c355836f0012 0xf9c5a541af87ce 0x17461c985d0876f) (w 0x6bc02483e71075 0x12454784288e53 0x6be0d7872907ce 0x10a42178d031449))) (q (q (w 0x1ca62a783e70f3e 0x24b40f08b490919 0x2439480670092 0x2b3446f87e1035e) (w 0x14a440983e706da 0x174a394c7f7035e 0x1c5c39445d38736 0x1232394c1af0ba6)) (q (w 0xf9c0048493191e 0x45c658474b835e 0x18fc298411796ea 0x298c3e189830a8e) (w 0x1c9c3e581170336 0x108439f8b5d0cca 0x153c0d78067012e 0x1ca43a5880b1592))))) (q (q (q (q (w 0x1caa210c37f07ce 0x10bc512472987ce 0x108408d84250532 0x240028729012e) (w 0x1eea210c36707ce 0x203c40d87f70e2a 0x32c43cf842f0b26 0x584024896b0c82)) (q (w 0x149c2e98717091a 0x153c21089ad06de 0x10860d783e70012 0x1f5c25c85a70fb5) (w 0x20543bd81ad0fba 0x153e0738baf06de 0x153c04380971961 0x26a210c421035e))) (q (q (w 0x13942108067012e 0x153e09d867a8843 0x1092210c421076d 0x298c1c885d38772) (w 0xf9c004848d07ce 0xd9c2108161035e 0x239454285d28723 0x6bc1f38009091a)) (q (w 0x20ec47241af8722 0xe441f381af0092 0x1fdc43787e4835f 0x26604c83b68723) (w 0x25c00480050531 0x21c65884dd076e 0x1742210c3b7012e 0x174604c89671182)))) (q (q (q (w 0x46c3d182c70a1d 0x202c25284b7096a 0x301c28a411b88d6 0xf9c08d42c79016) (w 0x108403380990fc2 0x6bc00285d112ce 0xf9c26b83b7012e 0xf9c4b388c112e6)) (q (w 0x12941f389028237 0x135c1f380050586 0x2cac1d344a587ce 0xf9c48184a5000a) (w 0x143e21089f2896f 0x19c28785c50fd5 0x202c08d8421076e 0x1f72252c1af094a))) (q (q (w 0x12dc25287d30f2a 0x46c21083b7012e 0x10bc33a8a8a8237 0x16320b9c1731566) (w 0x12402783e715da 0x12439443b78236 0x1e3c0cd44a58236 0x323a25bc6650202)) (q (w 0x5bc1db852501ba 0xf4a287c1af0236 0x2f0c41986e30b2e 0x1fc44a287e30cba) (w 0x40407c8ba30fde 0x1f921e9c7251286 0x32943c04597835e 0x28fc0f5865d0a96)))))) (q (q (q (q (q (w 0x174653088030ffe 0xf4c2cb80f71026 0x1994393819b001e 0x143c39f8b5d12b6) (w 0x4e401c84c5081a 0xedc25280990fc2 0xf4e0d7811b02de 0x1b4c1c6800f092d)) (q (w 0x95c37e82971016 0x1cfc3c689b701ba 0x7ac53087071116 0x1f543e487d90462) (w 0x165e29287c70fae 0xc0a2e9cc8f0235 0x7ac2e886418572 0x29c3ff880100ee))) (q (q (w 0x1c9c56686bb00de 0x20c414e406f96ba 0x128c40087c5052a 0x3dc07e81930ba2) (w 0x1c9c2e9849300de 0x2b345ae88df0cce 0xf4c3f288150a1e 0x10341db84a50b2e)) (q (w 0x2643f081af0072 0x5ac0b781610272 0x5ac3e540398236 0x12dc4ad406f8236) (w 0x4e404c8a4b0e7e 0xf9c01c876b1016 0x10840d7811b0092 0x24cc0d4403980de)))) (q (q (q (w 0x16ac1fa82828093 0x89c33d406f889a 0x1cfc2f083d68133 0xc5c07a87ab099a) (w 0x58641c8ac28237 0x172a0b5c5730a29 0x18ec4db874d0a5a 0x5a40ab84e482df)) (q (w 0xcd4020833682d3 0xd3c1628636835f 0xa7620f88128507 0x23da162c4a11319) (w 0xe1c60243b78a46 0xf5e159882e87a7 0x1e621f3c19315e1 0x15c454e43f5870e))) (q (q (w 0xa942b0441f8aba 0x20340a687f68843 0x12860dd87e08927 0xadc5b081290605) (w 0x8a411789288253 0x8a411786d28947 0x2b3433383370cf6 0x12962918a64866f)) (q (w 0x179a25bcc45014d 0x12da287cc5718c2 0x78c0f48657186a 0x9e413d822f0452) (w 0x1ff225bcacd11be 0x4ba296c82d0c32 0x24c2052c0a501ca 0x6f2072c2210e0a))))) (q (q (q (q (w 0x213c33684ad01be 0x15860038089013a 0x482247c48f094d 0x4864078793193e) (w 0x1cfc375848f06fe 0x2c5c40480070ae3 0x6f40ac83710fc2 0x6ac08c85610352)) (q (w 0x1cfc37581208ae7 0x165e1bf81219012 0x129c23580531141 0x19a22e8c73f0e12) (w 0x2034450849d0b56 0x27fc3c683c1044e 0x12722e9c73f0e12 0x20442e98797082a))) (q (q (w 0x1cfc38481210ba2 0xdf42cb84a708d6 0x20240de81590ae6 0xdbc3f283710fc2) (w 0x2c5c66181a90272 0x4860d581190ac2 0x15ce39f87091141 0x204c2c685ab1069)) (q (w 0x89c40787f71a5a 0x237c31d874d10fe 0x165e3f087e5159a 0x2f606284070179) (w 0xa4c52385971021 0x12cc42781ab017a 0xbc1b5836f06e2 0x158458b84ad0242)))) (q (q (q (w 0x27640298572817b 0x129c23581a90272 0x158405e8b170742 0x129c44781190356) (w 0x15840d480bd0742 0x6a205ec1190356 0x2062090c1ab111e 0x12ac2a38ca70dca)) (q (w 0x2240118ce10a86 0xe8425380bd0242 0x15ca011c36f0232 0x4e40d28b1708d6) (w 0x14c1d084a70902 0x29c2090c1190046 0x27405244078ea6 0x4840d483710112))) (q (q (w 0x46400281ab0046 0x2244ba8ce08047 0x204a052c4fb017a 0x5da090c7f714c2) (w 0x1c0028bf312ea 0xdbc09087e48ac3 0x1f840d4813906d6 0x6ac08c80a506e2)) (q (w 0x123c1cc8b1c8243 0xe6608c800702b2 0x6e63c981b90f75 0x2f467087a70732) (w 0x6ac08c80a50352 0x2f7c3b283ee8733 0x15845f18159091e 0x2c5c0908aa50732))))))) (q (q (q (q (q (q (w 0x2940d4837106d6 0x1c00281ab0a4e 0x8e01180bd0232 0x15845f18159025d) (w 0x2241b581a9162e 0x8c05e81190356 0x25641e2812e814b 0x2f40528ce10046)) (q (w 0x2f40528ce112ea 0xd94089877a8047 0x2f618e81de814b 0x23400380df0cd9) (w 0x18c0d5802f017e 0x12b45ba877b109e 0x8e011806d0046 0x6cc06fc4ad16e9))) (q (q (w 0x18ec3b3861e8243 0x20e401143998a8e 0xf1615a881a8047 0x2940b88bf30149) (w 0x120e08a8482814b 0x29424180230015 0x298c1dc82608ac3 0x44c670808300b2)) (q (w 0x2944ba81ab0ac2 0x43467d81a88227 0x8c0898be3037a 0x2944ba81ab0906) (w 0x29601180a511a6 0x237c20d80c704f5 0x31e39f8acd0dd6 0x44e40683830839)))) (q (q (q (w 0xe0e4068a0d1621 0x17dc30882db0a1d 0xd1c272881916a6 0xadc530886f0452) (w 0x1aec3ac8383193a 0x22f42958acd16ba 0x1fdc05280231012 0xe0e07187e50272)) (q (w 0x12cc1c18879174d 0xdc43f081a506de 0x5dc5f1810d037a 0xdfc0894177814a) (w 0x121442b84a70c4e 0x16344688a788227 0xf0c2358813044e 0x324c5de8c9d09ca))) (q (q (w 0x1eec2818391086e 0x1cfc37587090226 0x19c407800b101a 0x7240d487e51012) (w 0x8c0d5817706de 0x4340de87f7014a 0x16bc427411397c6 0x21bc0b488130b1a)) (q (w 0x4e4530804f00a2 0x14643c8428809f 0x1fdc052804f0985 0xdbc3f283710fc2) (w 0x6f408980830352 0x13e0d58be3021a 0x2a089c2ab1081 0x24401182cb048a))))) (q (q (q (q (w 0x21e402e876e82d3 0xda0b4c1691242 0xde05f80c3043a 0x8042768ae70806) (w 0x24840418059025e 0x5de01181ab021a 0x69658389e90f9d 0x25dc2f586b71025)) (q (w 0x7ac40881a508d6 0x1c3c35d87590252 0xadc31d8acd16ba 0x1e9c0df812f0812) (w 0x23c3f0880d1012 0x8c0d587f7006e 0x5dc165836f0fca 0x18c1bd80a502d2))) (q (q (w 0x25dc400408f809e 0xeec57187f90ff6 0xd1c16a8cd508d6 0x2c0aa80e91342) (w 0x1f840df812f0812 0x1f94011808f06e2 0x5a40bb82cb06de 0x100c0278063014a)) (q (w 0x13b44278200811f 0x2940b4808f025e 0x2f92047c80f009e 0x584427412982ae) (w 0x2d341cd84850a52 0xbcc4ff88111322 0x55e3f08ce10046 0x55c14989a50781)))) (q (q (q (w 0x2c0aa81a900ce 0x1f84094836f0fca 0x43401181ab06e2 0x554076412999c2) (w 0x8c00580230356 0x1f82076cce1021a 0x3b400483710ae2 0x434094812f1012)) (q (w 0x294027808f19c2 0x1e9c27381b8809f 0x13c4ac804f095a 0x3b6239881a811f) (w 0x4a63fb87bb1032 0x4bc2558d0d17e6 0x2564200803682ab 0x2aec01181ab0952))) (q (q (w 0x117c25681550122 0x13e047804f014a 0x23e0278bf3013d 0x1f820aac20b0cf9) (w 0x4e464e41578126 0x8c022880e82c3 0xffa022c4ad1032 0x1e3429b82270a32)) (q (w 0x2124561806706fe 0x5a60f58b5d0e4e 0x204c6968cb71259 0x1143f281eb02d2) (w 0x6ac3f08acd11be 0xdf403188110fee 0x1dec41c81210962 0x4845f7804f095a)))))) (q (q (q (q (q (w 0x13c036804f1072 0x486027806c808b 0x179c11882b70039 0x250c409851b01ae) (w 0x20642fc87250eae 0xa841518be6803b 0x1e442a388150bb6 0x2dd429388390c3e)) (q (w 0x190c00e85930bf2 0x18ec3b3881b1032 0x203402288091022 0x13c04787f7014a) (w 0x15245bf880e803b 0x1dec66e801c81af 0x76090804f011e 0x11400e80a5025d))) (q (q (w 0x13c255847e803b 0xe642ed401d803a 0x23e432880e808b 0x23c40a82a10089) (w 0x206c2fc82c31012 0x12dc66840459032 0x1d9c3e58b810c3e 0x18ec149825b0696)) (q (w 0x30c26586430eea 0x17e402287e10156 0xb0c09784b31032 0x206c031840907fa) (w 0x2c74514837d0fee 0x13c05280230356 0x7400481271072 0x1cfc38481d28187)))) (q (q (q (w 0x5a62fc861e8243 0x13c06f84b10185 0x1f82061c04f08a2 0x10d42d140df8542) (w 0x1f2c40784ef0876 0x13cc1e588e708e2 0x4e43f081210e4a 0x129c0c5804506fe)) (q (w 0x2dd40d581310266 0xb0c404837d0812 0x28a440d85f91202 0x12cc40c877b0962) (w 0x540634045895a 0x203c24988db1106 0x129c332837f0f96 0x1f840c5812d0e7e))) (q (q (w 0x2fc033808502f2 0x202409780a9008a 0x20e40d589010586 0x29440684b1003a) (w 0x2c02c84b31032 0x2dd43bd80230186 0x206a00ac04f095a 0x239c3bd8a290d66)) (q (w 0xa64022c12f0e4a 0x12cc40c84b1014a 0x13c25680230186 0x190a042c015068e) (w 0xf6402240a98b26 0x206400a8347010a 0x29425684b10966 0x13c036801d009e))))) (q (q (q (q (w 0xee40268cae802b 0x424531800b006a 0x58c24086ab123a 0x1dec1b280230356) (w 0x1a8a00ec01516ea 0x2c30b815b01d2 0x1dec1b280150046 0x15414c812e808b)) (q (w 0x57c004801d0046 0x1dec0228059002a 0xd5c0c5404f96ea 0x20e405f405581d6) (w 0x12c0ef803300db 0x2dd402c80550476 0xd943bd804502be 0x11a042c1ab002a))) (q (q (w 0x13402f812f0e72 0x1140af8085009e 0xd9400a81ab003a 0xd1200ecb750ef6) (w 0x11e1b3804585ae 0x309c005815f0476 0x6ac0ee806106b6 0x1dec1b280150046)) (q (w 0x11a026c01d16ea 0x11e0d5801500aa 0x310a027c2a512d1 0x20542d388130152) (w 0x12cc4278819009e 0x77c019801d0356 0xd1c5ba8365009a 0x1dec00a835f1036)))) (q (q (q (w 0x154004801d008e 0x541b2877b02be 0x1d3c40d401d8356 0x74025806c808f) (w 0x57c02a81df0066 0x1dec1b280150356 0x266a00ec04d16ea 0x77c0198bfd0436)) (q (w 0x74005815b00aa 0xd9400a80230356 0x300c0268b750ef6 0x761b2877b16ea) (w 0x8e00e81270061 0x7401184ad0f4d 0x195a00ac01506d6 0x151c534401d847e))) (q (q (w 0x14642c6853307de 0x15c40e85a9048e 0x19e460e87e103d6 0x9fc39388131912) (w 0x1f94404880d16ba 0xdbc00a852b101e 0x2c5c1b887e106d6 0x71c08c81a902b2)) (q (w 0x2852011c00b0112 0x1c2424784a7004e 0x464408873f0742 0x6a409c81590046) (w 0x4640448b17038e 0x8e1b587f70016 0xbb42ec83bd18a5 0x9fc409403194de)))))))) (q (q (q (q (q (q (w 0x6fc5528809101a 0x1f8442b85270fee 0x45412280910906 0x12e32688088067) (w 0x24440a8015101e 0x14b2026c115048a 0xdf4204858d13e6 0xa1c151845d048e)) (q (w 0x6fc02680310526 0x120c3f0836f002a 0x454122809100ce 0xdac1b880230066) (w 0xc62dc8bb28047 0x71c41c8261006d 0x43402c8083000a 0x129a011c0230596))) (q (q (w 0x95c31b403396c6 0x2c2436b85cb03ae 0x263201bc60314ba 0xc4c30f8037088a) (w 0x239c3a68767062a 0xde392863b0dca 0x14616839f1625 0x11bc2ff85e8809b)) (q (w 0x1561558302809f 0x16600880130f01 0x17e02080431065 0x2522030c2b70605) (w 0x14644a6406d841e 0x216548880c8107 0xaac40f40898926 0x2960f5890f0606)))) (q (q (q (w 0x2042054c5230141 0xe12061c80916ae 0x31e4ed865d17ba 0x3ae68989f31051) (w 0x42640a8a811311 0x29a086c69b03dd 0x1a6432980730292 0xbfc181831503de)) (q (w 0x45656686bb056e 0x1d0a08cc6f91425 0x40403041218aba 0x1e4c21f81cc80c3) (w 0x78439f86eb102a 0x237c3f083c104f6 0x145c569412d959a 0x4ce2a480368263))) (q (q (w 0xdec1d14159902a 0x41c0ae8a5682b7 0x14820afc487059e 0x10440e9417793ea) (w 0xdb425041798cf2 0x18440ed82a68317 0x22e432a8bbb18f6 0x5e40cd41a58b52)) (q (w 0x124c407873f0cca 0x26320bcc72511de 0x29c40789eb0822 0x23bc0a687e50202) (w 0x5440588190e4a 0x26ec4ed41b986da 0x1c9447789eb09e6 0x54405873f1156))))) (q (q (q (q (w 0x1f8438080ff101e 0x53439f86650372 0x5440587f71032 0x1df20bcc80d02f2) (w 0x1f841b687e5118a 0x2a042338c548373 0x5340dd87e1198a 0x10342e0818d0fee)) (q (w 0x154c39f41bf82f2 0x6fc00a880b0e4a 0x1fdc0a68cf2837f 0x6fc0fc872511de) (w 0x1eea0bcc80d02f2 0x202a0dfc7a715d6 0x71e077810100a6 0x202a0e4c06710ed))) (q (q (w 0x92c03388771522 0x20220e6c7f7029a 0x7360e681ef82f2 0x1ac2100cd350f69) (w 0x87615f821b98ce 0x8ee41584531755 0x872122cb2713d9 0x92c42d82df019a)) (q (w 0x8ec40989fb1116 0x734179836d0fc2 0x8ee3fb814d03de 0x77c00582c911c5) (w 0xa7c5d688891396 0x16d459842618a46 0x141a14fc9ed0856 0x203a14fc29f06fe)))) (q (q (q (w 0xa7c21784570c96 0x206456986750e1e 0x12f440582610fca 0x1fdc0a6823b06e6) (w 0x8ee0e6818d03de 0xfa4264878b03bd 0x12f2130c5230012 0x3cc3d3429f839a)) (q (w 0x1c6c407885b0baa 0x312c035881b0f26 0x202c1b687e11026 0xbcc29587f7053e) (w 0x73411d81ef0dea 0x1d14147842a857f 0x19bc2918a6d1652 0x1f94098880e851f))) (q (q (w 0x1eec57584c08263 0x22dc47788e70672 0x206c4098ad30cee 0x8ec0988a5f0fca) (w 0xa3c3fb82bf1016 0xdcc0e681ef053e 0x24b2098c2bf031a 0x151421581e100ce)) (q (w 0x4c6098880c839b 0x33420f7c28900d1 0x199c311861f0506 0x1c2c3b387730562) (w 0x33042698a9901ca 0x17e400a880b08ea 0x2bac47887a681cb 0x20640f7881b01ca)))))) (q (q (q (q (q (w 0x5440584930fee 0x63408b845b101a 0x5e440480e705e6 0xdfc48640e58262) (w 0x224c03381930856 0x204c56688df0cce 0x1f8407287f70dea 0x202c29582f306da)) (q (w 0x45c22d880d002a 0x5e40988809031a 0xc2c61580a681cb 0x1f9408087f7029a) (w 0x2034404845b01ca 0x4c400a880b022e 0x195a072c18d02f2 0xe6c2254131988a))) (q (q (w 0x10a4567880a82f3 0x92c3848067109a 0x203a0f7c14d0e7e 0x27cc3d3880b095a) (w 0x19fc3f284bf0202 0x2024566885b0316 0x8ee3fb8493101a 0x92c0f7806b1941)) (q (w 0x202a0f7c7f719ce 0x216c0338101109a 0x2adc0f787e50496 0xa263fb880d0476) (w 0xa3e00a80891015 0x40412142898512 0xa7e125885b00ce 0x33ca15fc4930315)))) (q (q (q (w 0x1cfc42d8709038e 0xa2440482bf0fca 0xafe3fb8493101a 0x148c40981c91895) (w 0x339c179852b199a 0x204c60c881a8393 0x147c55b81f9118a 0x3e43d38c670e3e)) (q (w 0x92c42d894301e6 0x339c0e4880b0e4a 0x1fdc40682890a56 0x3e615f80e5102a) (w 0xafc07c829f0fc9 0xe9207cc80d0fee 0x6ca0e4c44f00ba 0x147c3d8429f95d6))) (q (q (w 0x197427487211036 0xf2c3df807900e6 0x203c0fc88131142 0x1c244a183f310ca) (w 0x1cfc392867f0dfa 0x4f42958809159a 0x124c4068289031a 0x5440580e5102a)) (q (w 0x7242de407381f2 0x7e45ba852306da 0x19c443887280f3 0x1f9408080a70616) (w 0x7e42918b7500f2 0x3942498289031a 0x1cc07c80151016 0x126423b821c80f3))))) (q (q (q (w 0x27ec445819305be 0x14ac1798ce71126 0x199c46f80151016 0x72639f86fd159a) (w 0x19c15fc8790855 0x1f9408080a70616 0x204c4068b750392 0xb2600a880b031a)) (q (w 0x231405a80b3008d 0x1e9a023c1b30f26 0x224405d837f1906 0x4040538067008e) (w 0x1bf416481c90fca 0x1cc03c88130e7e 0x203424987f7102a 0x6ac00a880b027a))) (q (q (w 0x634072828901f2 0x274449988fa808f 0x9c1568309166a 0x1af2039c52300a6) (w 0x203a03cc39b0962 0x78466c40e58c9a 0x203c60e8a2481f3 0x282c3ad86da8393)) (w 0x37439e42898a46 0x230455842ad8a46 0x2c992ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(10,1761313),(12,37783101309035419481268255),(13,963884131992879242),(14,23878203610465966420541455),(16,14161666199),(17,1008924524702572689),(18,111230030490288337657135151),(19,1058472920454586482),(20,1117019163707097185),(21,129207314276466),(22,1008920128266493985),(24,1121528810447446161),(25,968387732626915470),(27,4612231016111686819895),(28,14698537099),(34,465521978768795551508016021619),(35,1117019715812147231),(36,71032730551344142352498827),(37,113257281757216),(38,70730683825116388485349511),(39,4612203980218995982358),(40,113813010653326),(41,1058472920454709362),(42,1396214294466838550),(43,139104395567159),(44,517972787932028935),(45,193521630584909),(46,936862535705043083),(47,58830448975883),(48,93695994163116321102151711),(50,75264524664630714949877933),(52,1139543211909562401),(54,1360118426701742121),(55,1085496716705767610),(57,8671010166568364990578),(60,8671010166568365187225),(64,23575750664013640577925126),(65,1612416774937829446),(66,119854485659674),(68,981886981066383391),(69,71032878373021100350234738),(71,15033311311),(74,747748125482682656079890096145),(76,94012271190042),(77,837756402578751502),(79,102265185861665),(80,9335137998015014060238),(82,7261870192064704909931283600498710),(83,17044175241230),(84,76473450479741743960539250),(88,1914056233065988110),(93,68009715026031669142495374),(94,453138044387519280696312119432),(97,126457662332950),(99,32702370422052108271164855555639993704510256136198),(107,111229440473698957228081255),(108,123155503128607),(109,299615947804099218073278840870),(110,8338914727845095194738),(111,132503030603822),(112,886401642377635721902182293551),(114,123152886259744),(115,932345738648887327),(117,8265123192968403222550),(118,1134973634268848157),(124,11142761253863632003114),(130,1085497268072366281),(132,9187518994582233817200),(133,1085496717980836020),(134,30829305680793252013359110),(136,9335174018015134417010),(137,806203161198420015),(138,164715775311175016414308963896036180508678),(139,86871082541087),(140,1896135304252645398),(141,544998782669348889),(142,968389382498607239),(143,1058470171944280203),(144,9187564043225038971025),(145,1585335794821423184),(146,12987516713378261499920),(148,1135043458022735987),(149,4464580488031405129753),(150,1080959577744859150),(151,119861197521010),(152,16624648679265192862998538),(153,4612231016111619711031),(155,139104932307097),(158,86871888511009),(161,139104395845789),(165,10551947481160811274251),(169,27202970889757340920266758),(170,4427475311459307937816),(171,113809185431598),(172,8855000171861372575799),(173,963883583713894534),(175,8080498149338524049522),(176,698121168120897578),(178,842258351462817825),(179,15101165592),(180,1693422187489157224),(181,3579060206900091281430),(182,129206508535823),(183,34156139364758386114945066),(184,1013430323286081569),(185,39050514736421599407748059643114676238),(186,15101206735),(187,4206335084793312657414),(188,1058472921126330575),(191,72845455256526777952116872),(192,7674552685026553741448),(193,708172734500929640585205383199),(194,119854485659670),(195,1288047087694594070),(196,1288047087694561294),(197,824202164665835546),(203,9298240006267967348906),(204,188022327492678),(205,1288047087694594062),(206,193520556703776),(207,1288046537603203086),(208,34155991687194967395319822),(210,5132063720829809807805935500107891),(211,1135039612953886925),(214,86871888822305),(215,1414163272303001611),(216,109416273159295822887477290),(217,86871620321313),(218,62128916783129),(219,1585329197751197713),(220,1139534403870122007),(221,355810211233259546),(222,123155772473377),(223,15099723800),(225,522480784801194034),(226,896306371543924372040243961903),(227,8671010108833265868823),(228,131956429406240),(230,6125859696912937899834266526113839),(233,190221619118106),(234,111234457600773039487164461),(235,222104838832168),(243,13208413748962376736809),(247,4685793754029988467129959231782943),(249,1121523315976298665),(251,8892371075658583056529),(252,1058472921126355058),(253,15033680024),(256,623994626251401542333050617880),(257,132505044115601),(258,128650578813027),(262,891425031574052344718489616454),(266,157788307988512),(267,34759827421229969580310534),(269,1382630926206517263),(270,282266651374322593258251894799),(271,34760565182894980355907613),(272,190221619183642),(273,128103306305670),(282,9335174021863693795442),(285,981897980946939935),(286,1085496717980688557),(287,1751943688910684175),(288,62129386946608),(289,127007485706326),(290,1053962173532463302),(292,100065759387671),(293,409860003831472142),(294,1139497577613254689),(295,4169428061659701960721),(302,128452353101016640017219596),(304,4766938251050645703121184612245618),(306,1049465163591639087),(307,1121528813870252205),(310,57181517660198),(319,8485984209099603533871),(321,14020939695025690091546),(323,100067437764751),(324,623996742056143393858962735218),(326,1612416773058781282),(327,981886981065941023),(332,67707483562114764608946209),(333,4132304886632550826000),(334,128655343083563),(335,1013396788114227233),(340,594274089419844137426158207116),(342,72846451641947974194872434),(345,2515303550009019421672902249234470),(346,139102919049249),(350,17531416866987303042629638),(351,113812742217870),(353,127008023109834),(354,36573585121568232336449562),(355,963870377963151374),(356,1040455223679246538),(358,1035891143395065898),(359,100617327632498),(360,102816350888050),(364,837768498751094899),(368,7748177509188844838934),(370,517963990765641781),(373,8670879544034477555811),(375,9335137998015349612658),(376,111829881547431942942285874),(383,11437499272096421175318),(386,38386042735230309766337391595998986354),(387,31736221446968253834412038),(389,1040445326731173919),(396,14698127484),(398,55315034689386229911437448),(399,9187564043223428407410),(401,76171477279255116050219122),(411,18136064257743956060880902),(412,940939013525403961419945697309),(413,1139539913844940914),(416,9335174026812032729202),(417,1040440376714797112),(425,68727262289997),(430,936862532618035271),(433,203965917167648),(434,123155906756641),(436,981886983817388059),(444,68727262290027),(453,104576326557677776622018591),(456,837769593967050778),(458,1585399025263312928),(459,104579721240502737018953754),(462,136903090692231),(466,71032730763038616022532234),(467,126458200121478),(471,9187564043224904753297),(472,1085494518957547689),(474,13208765039629923311654),(475,71032915243979706371031154),(480,131951059410991),(482,120407127457825),(489,711625371812487223),(490,32039633624114613744893962),(491,307043890308155370335036063782),(492,1040449725315743886),(494,11437526309087280939033),(496,9150670557827942711496),(499,103367400738063144695619599),(502,190221619183690),(506,463918595677175822),(509,113813212414094),(511,129207784546474),(514,124252666609715),(515,1139547609352339570),(517,1121528813870309552),(523,67797402372312750923445173886997069834),(524,23623114832),(527,76171514199764861501964403),(528,1085494517749325969),(531,76473745082632192691462169),(537,1837530776011939919),(540,14905446625006609326090),(548,29017319088589939268976656),(561,4243160996958571937803),(569,563016481592795165),(573,10551749296938616569873),(576,120410953375858),(578,118211661160562),(579,120410684416114),(580,69823804979453883109982376),(582,8080637785666051260531),(585,119859249930267),(587,188022327394326),(588,188022327492630),(589,1540278906820018198),(590,1558295504352788506),(593,17833574512392270791196678),(594,71032952232041246404968562),(611,515045622238861879591110434838),(613,68727597850680),(614,30790016974870),(616,47834259308566),(618,15101165654),(626,138550948626493),(631,360331405596942367),(632,544983387359035417),(633,6107578394),(635,563013731606028348),(636,100949106403997718168330257),(637,981902925864427635),(638,10551974491763392094230),(639,750222797004494799655755923462),(640,1032479775902164654429017956383),(641,119857236893723),(642,86445796845599329597259807),(644,355810211233259542),(646,8121122872),(647,4126059831970073725397927969633190445918314540),(648,13208949747138566045766),(649,409868250168680467),(650,17594266599438),(657,129208120270962),(659,15436898419),(660,15705333875),(663,68727060914236),(669,108202698242195238399959087),(672,8560329705972183736494),(679,270248416054075421),(682,1121525515335147634),(684,129207784661197),(691,8670987648569691291822),(692,4612203994514123972650),(693,78617229123606),(694,10994750418568285085706),(695,927828394320977935),(709,8670987641972487217325),(711,12322888959833724805134),(719,136905640812658),(721,940872213068901052623679529032),(722,139100906021032),(728,1139539913509134509),(729,1058458625931321514),(731,5839142934),(732,136905372311697),(733,9335151511563211866289),(734,129208120082546),(738,391843406298734606),(739,59489078611643519304379446552884011050),(740,1657386792527921232),(741,1657386792527921200),(742,1657386792527724592),(743,1657386792259289136),(750,3579028655864109285390),(758,134705409581170),(759,1540287703248658454),(760,134155586650226),(761,134154512908402),(762,124258908258418),(771,36272091640008665385730100),(773,921139219441970303187357696050),(774,139104933027954),(775,139104664068210),(778,138554908246131),(779,842271545871089778),(783,206716307144808),(784,1693419988130267192),(785,206716307144760),(786,206716307046456),(787,8671010164365583343730),(788,1121528813870309583),(792,208915598835820),(793,1711436585663037500),(794,208915598835772),(795,208915598770236),(796,1657439569421631536),(797,413),(799,128658296430691),(800,11437499269896189689875),(802,103371201177208933120139334),(803,1346604327673872390),(804,66528037625912),(806,62128917176352),(807,213856219643910),(808,8486466158039661658246),(809,216055242899462),(810,139104396075184),(811,213308745809960),(812,34456525915544702910005266),(813,222652312666118),(814,224851335921670),(815,1842038771873669164),(816,16980222042),(817,1400676665629884454),(818,3514655),(819,3547451),(823,16174948559),(824,6287829244992428595538186706436102),(825,211686776753012753),(828,6510215200),(830,4427475311459307946008),(831,3547423),(836,3318049),(837,216057524879400),(838,218256548134952),(839,220455571390504),(840,216059672625224),(841,3187043),(842,8043600154838469697559),(843,162181455118376),(847,9187564045424129581225),(848,93696215596118192817561625),(851,5111721883150181631448553035538493),(852,9187564042676491477199),(854,168778524885032),(855,1666430276136091730),(857,1711436585998639164),(858,1053968764427460658),(861,3547447),(863,10551803340134145040398),(865,1135043460707532914),(866,563012631691485213),(867,4612122900030191558685),(868,13208332681418425950255),(871,10551929453568162258970),(872,9335169526511208890573),(873,17833685210871661313736710),(874,896306371617738378730550288463),(875,222656742391880),(876,47833453879327),(877,9298276035065322029170),(878,224306009833544),(880,9298240006267967594703),(882,8121024568),(884,3481935),(885,3514703),(887,1058473471284658290),(888,113652309244507547402813512),(890,1085496718316396658),(891,1540278906819698713),(892,3449175),(894,3514711),(896,86441553765684210439544854),(897,14026547232),(899,32438948806682),(900,3514715),(902,9335169526511544483992),(904,702620371849437243),(905,940939013525403965817992208413),(909,68725987041312),(910,113652751979878864227467348),(913,1302574),(914,416),(915,3449191),(923,3383659),(925,371),(926,8892389116448727548018),(927,428),(930,1058472919313989746),(931,3911169165215450349574),(932,8892389116448727556303),(936,623996742093032377856596467912),(938,16175079633),(939,3416435),(940,3449203),(942,11585118278274758623261),(944,205060126621702),(948,3449209),(952,37782879731931553494065183),(954,68727597850684),(955,9335106470618532020431),(956,36573880323514957748928556),(957,123155906789409),(958,83566574952471),(959,563012083009781840),(960,517972787932479526),(961,63779392733266),(962,517970588104056911),(963,132506252337328),(966,463901001343385614),(968,66528239034471),(974,16107815009),(975,1085491219147604110),(977,963870386419859479),(980,71032915284523648158122098),(982,6368825186185023938097789209231366),(987,1062978720179503218),(988,71032915266509249380204658),(991,1062178850905948235338357096462),(992,66526963695648),(1000,1116992773346967574),(1007,118209782145162),(1011,1085495067438088337),(1026,139103993290959),(1027,563012083009732650),(1035,94909310897861870236352559),(1038,76473450479738993033724076),(1043,8043744286519219970071),(1047,517973337956999210),(1049,58830449360938),(1051,12322934001327489499206),(1052,209),(1054,8707921675711564857458),(1055,11142342353119804121105),(1056,481918149437308975),(1057,16711950540),(1058,136904701452454),(1059,6420237140058287759494),(1060,1058459725644046478),(1061,1058459725644292241),(1063,14430077081),(1064,1693419988130340967),(1066,126037084298727963754987546),(1068,76171182131349938308202610),(1069,409860003831472150),(1070,193522167455824),(1071,517972787932512298),(1072,930968390707639553604031447112),(1073,4612172440176452517914),(1074,7584096335),(1075,8671010163818982113394),(1076,581898014790542441863391010931),(1077,927837191353401366),(1078,3481959),(1080,1053968764359983142),(1081,9150666051479267770566),(1082,119855156830240),(1083,127008023109774),(1084,14027448465),(1087,11142297321521979711530),(1088,8486430115495793778730),(1090,114363101986887),(1092,1058470171138973835),(1093,481918149437284378),(1094,11142315338119512449038),(1098,28723617905),(1099,4237642543515028428393852329292736487647207468),(1100,8671005660219421368459),(1101,75263971181234360897831026),(1102,8322285658),(1103,1139543212648366288),(1105,1058470170803470504),(1106,851248505401106459),(1108,1139547610090455154),(1109,3514721),(1110,3449143),(1111,100949106358957323512569887),(1112,8043748803866770071667),(1113,16106922063),(1114,71032952232058840738758770),(1115,3416379),(1119,1040449725382910154),(1121,16980385992),(1122,16980385945),(1123,10552501410720838311962),(1124,3481903),(1125,1914056233065955342),(1126,1058466322915647686),(1127,15101206606),(1129,120407194820742),(1130,1697887849535553558),(1131,8486430102296889712670),(1133,10551893420373029634070),(1134,409845160357371918),(1135,3547439),(1136,1139547610761625714),(1137,1139534962686836850),(1138,16980336840),(1140,213310893555784),(1141,9335169523759611019379),(1142,626472622134709627167352127603),(1143,3416411),(1145,1139547610493157490),(1146,968388282987126926),(1150,2941271),(1152,1663176),(1154,13208413754460270542886),(1155,8633787858466026315806),(1156,132505111175335),(1159,108202661326189092844003375),(1161,94905289007684416478355482),(1162,120410080493651),(1163,76171514199766513923522705),(1164,9298244509318241452204),(1166,120410617782426),(1167,94909975052706117683920943),(1169,113812741693455),(1170,1671367),(1171,10551929440923711389721),(1172,1918659564040838266886),(1173,32340684347767820887670790),(1174,11142315338119445266446),(1176,13651153631026661179442),(1178,8671010166567827783815),(1179,1139547607271710834),(1180,111225640025575111036100625),(1182,1139543212648317098),(1183,3481963),(1184,109411771653779054783848495),(1185,3416427),(1191,1058466323049865370),(1192,1302582),(1193,93700311349817185785012246),(1196,15101255884),(1197,17594266632214),(1198,11585118260681968443421),(1200,1040445326866129038),(1202,1121520564311597170),(1203,15101288648),(1206,9187564045425672847533),(1207,6509813785),(1210,15101288663),(1212,1099002568523825266),(1213,563003285842837578),(1214,34759974995184208725999622),(1216,8338910223695174844530),(1217,1135039612953886928),(1218,13356005721448725102666),(1219,9335174026812368273522),(1220,1121528813870252208),(1222,8120967248),(1224,1040449725517127830),(1225,32039412254177976394006534),(1227,1139539913509298381),(1228,12618009843415447429145),(1230,13577312604388730871887),(1231,1085494518957400233),(1233,86441553801710807428620317),(1234,1974448),(1235,129206173646947),(1239,9187537021625127215218),(1240,1711436585125765149),(1242,1017933924591100018),(1243,26391433527334),(1244,8486466158589753508040),(1246,626472622171607639805522198643),(1247,124255217016946),(1248,13208413754460270772294),(1249,1121523315976364201),(1250,1139547610090717298),(1251,3357573164031870754841),(1252,1044962122311319758),(1253,1040455772629491847),(1254,94904624852840169098043423),(1255,8671005660219488985293),(1257,1558295503815794719),(1259,1657386792527667271),(1263,11437373169657520209951),(1264,225331384349017657608155389958),(1266,14020088509751536082989),(1267,100949475365906288218857546),(1268,1121528814205984976),(1269,1558298803491651610),(1271,9298244509316563935374),(1273,794656),(1276,1950076232918024206),(1277,481917599077490714),(1278,614090803705659092327314899015),(1279,463901001410535438),(1280,16711950364),(1281,9187537018878160076914),(1282,129207314800841),(1283,3800385095994014294027),(1285,1135039063265132746),(1287,9298240006267967471818),(1288,1540294300586926150),(1289,1540350933690376214),(1291,8670956117324985524369),(1292,1058466322848006215),(1293,111229440108902988961873999),(1294,1139547609016713330),(1295,114852565067381536404766771),(1298,15033040928),(1299,179771359182854),(1300,16980181149),(1301,132503232192657),(1302,14020088512500852465771),(1305,132506990485703),(1307,9187564044872695849074),(1309,4243233067197262110767),(1313,222108463186019),(1314,1085496717980950733),(1316,198465338834984),(1317,1040451924338548878),(1320,104576326593708772664172570),(1321,108207494967663784778072111),(1322,139104396075209),(1324,1085481871217631337),(1325,9335174029561348718773),(1327,9298244509318174744777),(1328,4243233054552609906714),(1329,14698479773),(1330,8560329705972183711912),(1331,129207314768072),(1332,1085496718383489169),(1334,1085496717980852429),(1335,16174948497),(1336,16711868620),(1337,1121523315976560841),(1338,16711778457),(1339,1121528814138884321),(1341,936862535235395729),(1343,1612416766616059942),(1345,9187564045424532250829),(1347,945853786403782712),(1348,1139543212648366305),(1351,1712328),(1352,63228026216474),(1353,139104932815063),(1354,53199119357155448965939336),(1357,76171182131349938307481675),(1359,1044962122311327951),(1360,1035945575999725770),(1362,8670987639222433071242),(1364,12765664862997775466522),(1365,13651153627726985224245),(1369,10551929453568162258958),(1371,1835040),(1373,1013423729169129617),(1374,1058469621920293067),(1375,9298244509318241714379),(1377,1058460275534569670),(1378,132503030800430),(1379,9298280541963685585100),(1381,139104396075212),(1382,432),(1384,136354475983053),(1386,136355080044758),(1387,5132063720829772909830683879932111),(1388,113812742193227),(1391,113808983597127),(1392,1040445326933483655),(1396,56221839815635784063762582),(1397,15100780697),(1398,130306021081230),(1402,12322934001327489499150),(1405,1531950),(1406,16711950555),(1407,1139543211507310793),(1408,16980582625),(1410,16175136968),(1413,1121528814138876129),(1421,1824007878944710662),(1422,15101132957),(1423,136905573892280),(1425,1540278906819895327),(1428,127007486214343),(1431,127008761233447),(1433,8265082710607321956496),(1434,98416425255046),(1439,1558308699096408138),(1441,8523413684433464967302),(1442,138554573168812),(1444,1040455773166624934),(1445,13893189774),(1446,69823804979453883109982342),(1447,31131758528153741401669642),(1450,111829918476942290041921591),(1451,56630687948822),(1452,129204025663563),(1453,1612416766616289318),(1454,420),(1456,11437499272096421175334),(1458,127008760782983),(1460,1121528813870399654),(1461,11585118260682304167978),(1463,1049465171377447046),(1464,30829600828698431366184966),(1466,123155906691105),(1469,13577366650333239771216),(1470,1585329197751590944),(1472,113260301246479),(1473,164378196393990),(1477,8523413693231168536710),(1481,127008760971335),(1482,1139539913509036205),(1484,2914833287466285522969),(1489,8634112154473641828406),(1491,13960339598),(1492,130304208887976),(1495,129207314800782),(1496,13577348635934797389872),(1499,1139547610761617589),(1501,1139544862318485692),(1502,1558304301049831450),(1503,11585037196439035723823),(1504,1121516168144322706),(1505,13355929156955920621615),(1510,1085497818096672999),(1511,1058466322915647630),(1512,8892344068353730928655),(1513,8634058125027780444298),(1514,623997044324487282064853745838),(1515,129206643695786),(1517,1121528814205788361),(1520,13356577678601401155626),(1521,123155772538913),(1523,8707921672960638042284),(1525,9298240006267967209642),(1526,8671005660219421343883),(1528,13355924648408021327914),(1529,15101255837),(1530,9150404784419448447030),(1531,13872496542763753201720),(1538,86867257638967),(1539,100061396852759),(1540,11437373169657520111647),(1541,6125438744705404038538038238920710),(1542,11437373171306787553299),(1543,1819518574713471015),(1544,1058466322848489614),(1545,5111721883151214662629129322659985),(1546,9187564043226314358990),(1547,15101288601),(1550,131955220553809),(1551,8744693534779314937998),(1552,9298240006267967193133),(1558,1040445877024596103),(1560,8523413693231168536719),(1563,1121530463808970936),(1564,369),(1565,1139539912234213546),(1566,1085496716705767594),(1567,1085496717511073962),(1569,1062978718434410635),(1570,1751930493697449994),(1571,792729752825872427),(1575,1612416773058781222),(1576,891425031574052344718489354278),(1579,11437526291494759424041),(1580,6288294709540321106910483858055195),(1581,1121528813870391469),(1582,299598718729367594470465421318),(1583,16711950493),(1586,8195009592078595304595239553302568),(1587,1823983689688825871),(1588,950361788171845811),(1590,1085495068646301872),(1593,129206173704365),(1601,1540278906014588953),(1603,1010267275345448851108805279782),(1604,138553095626784),(1605,1085494517682217105),(1608,1121528812259319953),(1609,12765583798204147130397),(1610,936862535235526801),(1614,517946396431958042),(1615,113259361722383),(1617,1040455772226838663),(1619,136351656902713),(1620,1558295504352665631),(1626,111829881506892948957519927),(1628,1824007880823758854),(1629,100949475365906288218857486),(1631,108203104088588605979025455),(1634,8043708259925788590112),(1635,34759975013187609233186838),(1636,8671005666816961405067),(1638,9150666051479267893455),(1639,14905478146905801613352),(1644,11142761248908380553254),(1645,16107962574),(1647,55616380669045303061651592),(1648,123155504037921),(1649,16980336668),(1651,1499182),(1653,126458200178759),(1655,1540287703248683087),(1658,193530154303585),(1659,1085494517279613073),(1660,86867525984283),(1663,11142887295272188502030),(1667,188030649032726),(1670,16980386007),(1671,299607785746815195682787483658),(1672,188029843726418),(1675,136905372786888),(1676,424),(1677,359),(1679,1053962166820683855),(1682,1630361895557537869),(1683,1612345298024603689),(1686,91277847448039477437923375),(1687,139104396075227),(1688,129207314800844),(1689,23623114784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c44e84e50d65 0xb2e28584c509ba 0x11c55b863b0ee6 0x4ec0df42d59032) (w 0x1fdc284818b01e6 0x2adc039880b19ce 0x1ce16a8809008e 0x27f408f8ca30015)) (q (w 0x11ac24384d110d6 0x71c405833b0db6 0x1cc3f280dd055a 0x63402382d50a46) (w 0x47e1f282c880e7 0x1ce0238ab700e6 0x6fe1c984550849 0xab61f281c794c6))) (q (q (w 0x168c077846f0931 0x263418e87730dfa 0x7dc0ef863b0e7e 0x168a164c5f910ca) (w 0x17e431d898d0ee6 0x1f9408082b7009e 0x2054232817f0592 0x21941d480351036)) (q (w 0xd940d58a6309c6 0x202c407818d16ea 0x11c2ba8809002a 0x63440c809f0fee) (w 0x27c02382ad00e6 0x13e0c6807316ea 0x2f3437e8d110ddd 0x133c3db88590e7e)))) (q (q (q (w 0x138c27086db08d6 0x27c02380151016 0x13740278073031a 0x11c0c68073013e) (w 0x1ce080816a809f 0x2c8a0b5c43d0cf1 0x2a5405e42ad88d6 0x2e2c618810f003e)) (q (w 0x24b414981e10a8a 0x339c4cf8b81111a 0x237c40987f70a52 0x1dc41e240bd959a) (w 0x1b6423c8389022a 0x63415b81011646 0x54405873f0dfa 0x7c451d8696822b))) (q (q (w 0xf3c1c08389042e 0x13bc14b8295078e 0x30744468af5125a 0x339c05e8b81102a) (w 0x1dec5ba81150fca 0x6ac00a880b06ca 0x2b3437588df156e 0x204c40788090e7e)) (q (w 0x14ac0c687f71032 0x298a05ec04f008e 0x2b3446f81cd0726 0x1f8208ac52919ce) (w 0xadc40d82030ee2 0x116c08a87e509c6 0x63455b877b16ea 0x204c3fb8047017a))))) (q (q (q (q (w 0x5240cd41f1809e 0x66407f821700e2 0x11040e6837f092e 0x203c512842f088a) (w 0x736673873f0dfa 0x7343bd88790229 0x19fc46f8529031a 0x1c3c0db8793159a)) (q (w 0x203c40988150c76 0xc2c5978060822b 0x2b3435d81150fca 0x1fdc0f88ccd1016) (w 0x13c0238529017a 0x12043ef8990817b 0x222c3f041158072 0x14642f841b786da))) (q (q (w 0x27942ce85f70af6 0x57c00541cd845a 0x5141c48b7082bf 0x7c646d84970292) (w 0x27ec12b82df0001 0x8240f8818f1116 0x1bf446f827904fa 0x202c39f8acd0cca)) (q (w 0x20245c08ab7002a 0xbcc05e852b031a 0x204c3fb8ce70462 0x1dec6994001809e) (w 0x22ac1e184d702ba 0x26d428c873f1066 0xe408a801b090e 0x2f467382310002)))) (q (q (q (w 0x204c3fb818d008e 0x2392000c80f009e 0xc0a08ac37319ee 0x20cc0f0818f8666) (w 0x104c2a185190f7e 0x10642af86c3081e 0x22b431d870f14c6 0x2c8c235810116ba)) (q (w 0x1b641bf873f0dfa 0x202440987f7022a 0x202c3f28b750ef6 0x63400089f3002a) (w 0x203c023804f017a 0x45640788091166 0x20ca0f8c60f0be5 0xf0c5a182310a32))) (q (q (w 0x80c2128c2d0fc2 0x11a104c81308b6 0x85e0c68ab7056a 0x165401b861d0c61) (w 0x82440a82171036 0x1bf4591846b05c2 0x18ec39f830b0ee6 0x13c40987f7017a)) (q (w 0x203c0c68b75022a 0x5440581011032 0x600087e5156e 0x4f201bca5f12cd) (w 0x136c00040bd89ba 0xdc0234115808e 0x45608a804f0002 0x16543fb89b10f75)))))) (q (q (q (q (q (w 0x12b440542099036 0x136c26e8208842f 0x18ec3b98115102a 0x402780471026) (w 0x11e0498a4a8003 0x206c40a85f906f1 0x10a208ac8191026 0x311c3f042578e06)) (q (w 0x8b42ce857a84f3 0x24f414086548593 0xa060008527137a 0x124a16ac36d0721) (w 0x4ec67142d789b6 0x2022176c7f70926 0x19c3cf84db1a3e 0x20bc1e183310336))) (q (q (w 0x1cfc33288110af2 0x204c31f87251286 0x15dc3cf81b08613 0x227426289d30786) (w 0xc24176819b00ce 0x1cfc38486650fee 0x204c00087251286 0x27cc407881b0502)) (q (w 0xb5c0db83908363 0x204c4f9880f0362 0x6c640d87f70502 0x2334033824b1019) (w 0x10bc3e041b78856 0x14441bf81b70503 0x203c5ae87271032 0x24c2b343099012)))) (q (q (q (w 0x2032198c493175e 0x10a45e783c313a6 0x1e4c198819b00ce 0x1fdc2e4842f088e) (w 0x294438343318a92 0xf94113880d0926 0x1fdc2c385890786 0xcc21abc73f0e12)) (q (w 0x202418483570b26 0x1fdc293880f0c9a 0x1d344088819102a 0x1cfc38486650c76) (w 0x33aa184c0010362 0x1fdc1bf81b71a1a 0x10bc18480011036 0x66c13981b8836f))) (q (q (w 0xcc639f866512b6 0xcc21abc4dd0f75 0x17240db890505ae 0x206440a85491762) (w 0x1c9c31d874d1022 0xc2400081b116ba 0x25f41ea41b79036 0xea4238803f07ee)) (q (w 0x227446184f313a6 0x142c39f87091036 0xb5c4ad819b001e 0x1fdc2ba8309036e) (w 0x6de39f86651036 0x1ad414885f70b75 0x89c118832d0fc2 0xa461a388130fee))))) (q (q (q (q (w 0xb5e0338ad90599 0x8c414882d50fc1 0xdfc3fb804b05ae 0x152429981e10a22) (w 0x2d743938811102a 0x204c176819b00ce 0x1cfc332881b0c7e 0x20bc14982788523)) (q (w 0x202213ccbb11786 0x1cfc38482d5977a 0xc26406881305da 0x15dc1c583fb09a9) (w 0x1c24406830905ae 0x66c033827906fe 0x78439f866505da 0x2d7439385490a66))) (q (q (w 0x1d3439289430c7e 0x204c3fb88110c76 0x1444148880f09b6 0x2d7439381b70c7e) (w 0x206440d81b1102a 0xb2c24941b18002 0x6de31d87731032 0x202a13ccabd0851)) (q (w 0xa463d3892717e6 0x203438987bb15d6 0x1c2431d87730fee 0x1cfc3328acd0cce) (w 0x27cc40781b70596 0x18ec3b988190362 0x6de337842a8363 0xb2e43c88f506f9)))) (q (q (q (w 0xf8216bc66f15ad 0x2a184c5a914aa 0x26d401c8481023a 0xcc608085ee823b) (w 0x9e21adc17504f1 0x1e7a13cc17500ce 0xdc622b89ef0ea2 0x6e21c0c067175d)) (q (w 0x92c42d818d1702 0x13520dcc7f7101a 0x231442487a7124e 0xdb43f0806b0f26) (w 0x85c3be436d80ce 0xdb43f282178202 0x216c12584930372 0x1cfc33287f7101a))) (q (q (w 0x3cc57587a68373 0x1b143dd835b1016 0x206c11d880d0fee 0x92c0338ab70372) (w 0x20343fb81b110b6 0x204c24982d48373 0x8ee39f8709101a 0x10ac1f88005074d)) (q (w 0x115c3cf82d70da2 0x23143d342d586e2 0xb5e686880b01e6 0x1e4c0e780bb0521) (w 0x1dfc3dd8bb1016e 0xb5c40d83390b2a 0x8ec16a88150a92 0x1c2433389f3101e))))))) (q (q (q (q (q (q (w 0x19c3a687730cca 0x92c31d873f159a 0x124c0dc881310b6 0x204440c87f7101a) (w 0xac5d740b78002 0x6ec6738c068373 0x92e09d8356839f 0x73c40542918fee)) (q (w 0x2024148895b12ea 0x2f3a0e7cab7016e 0xb56015840d119e 0x2dc0d88ab7039e) (w 0x47608e80dc839f 0x6e3f289b50035 0x1fdc06e824b0315 0x305c3d3418b9012))) (q (q (w 0x62c4058b5701e6 0x203a079c8111012 0x1b3c00d418b8496 0xe408e880b0316) (w 0x19944f9880f01e6 0x2dc0e785250e7e 0x6e00081b10fee 0x2de0e98b590c6d)) (q (w 0x202c1fa819316ad 0x4761e580f3802a 0x12542158067033d 0x24c175418b86fe) (w 0x1094214837f1382 0x3fc063858e8127 0x4745ab83cd0326 0x2d74393873f0dd6)))) (q (q (q (w 0x31e00a880b08ee 0xf0c0638aa11011 0x45c23384f303a6 0x5439f8709031a) (w 0x74c06384f281ff 0x3ca08ec73f0e12 0x202c3c28cef018e 0x31e39f86fd002a)) (q (w 0xb6407802d0051 0x19c1bf83971319 0x1f9408080a70db2 0x1c240638809005a) (w 0x204440684930e7e 0x202c40c880f0002 0x892063c01b002a 0xa9419081f515aa))) (q (q (w 0xbc0bf831d03be 0x163c014842f183a 0x1bac07781930fca 0x6ac39f8b570db2) (w 0x6345ba83651022 0x33ac404880b101e 0x634000809f002a 0x7ac49640298036)) (q (w 0x10ac40987e100ce 0x3ce22d88cd192a 0xdfc07981590631 0x1fdc56686d911be) (w 0x6345ba8811013e 0x544058819101e 0xa401687e5018e 0x472014c0010036))))) (q (q (q (q (w 0x202c40684930f0a 0x6c00a88091022 0x6c04f84dd0002 0x6a016c029031a) (w 0xa7c04f40c7851e 0x3ce00d8029031a 0x62c28885190d85 0x24c1e1849d08d6)) (q (w 0x3cc27484591132 0xb40c6809f1016 0x1c9c39f87090cca 0x3fc40a801516ba) (w 0x20442498819018e 0x400d880d0052 0x165405c85ca8127 0x1e4c462881b16f6))) (q (q (w 0xf2422440f38366 0x13cc0e983a908da 0x1cfc384850b163a 0x2b4274881b16f6) (w 0x1524049881301e6 0x1d3406380ff102a 0x202c40684930c76 0x6c04f8819002a)) (q (w 0xa40008811031a 0xa426e802d081a 0x6e0c6801b013e 0x26244848285054d) (w 0x42c2de402984ce 0x24e2aa8523005b 0x31e2cf83270c55 0x29c2079c5ed15d1)))) (q (q (q (w 0xa8453785d70b56 0x228c1ef85bc81ff 0x47629189c312ca 0x24f440e825f0ca9) (w 0x15740d38a7082b3 0x5fe06e85231526 0xa8467b88b5122d 0x82c086418b8aba)) (q (w 0xadc17f81450606 0x14544918678821b 0xd0a0c9c30b028b 0x11ac4a741a783c2) (w 0x157c1d884a48363 0x73e56885bc8367 0x7d60108b350be9 0x53438c869513f1))) (q (q (w 0x34c20cec5dd033a 0x582105c7491506 0x11e4171894f0946 0x179c0f481e308d6) (w 0x22b43ac80610bd6 0x40415b8b5d099a 0x896271824c82c3 0x219a142ca0514c5)) (q (w 0x11ac543429f87be 0x6ce29181b28543 0xb5e2918a4506f9 0x182175c46b05c1) (w 0xa54369431983d6 0x124423e4321852e 0x1e32193c5eb0bce 0x4040c881eb031e)))))) (q (q (q (q (q (w 0xdf20c7c0151016 0x8740cd43399822 0x256c33280cd05be 0x87639f89fb1116) (w 0xb220b9c46b02e5 0x289c1c743438a3e 0xd6e08080fd01ee 0xdb615c82af1255)) (q (w 0x22b428a830300ee 0x1dc338438396ba 0x1ab21c2c03b03d6 0x27fc1608251052e) (w 0xe2e0c880d10f1a 0x104128865b0871 0x3f40ca878d13fe 0xe140c4439781ee))) (q (q (w 0x61e33f86bb030e 0x301c1c2c9751015 0x3745ab880a8733 0x1fc329866a873f) (w 0x1d1c65a407f801e 0x19c52543a18206 0x2b3446f82fb125a 0xace15986c88763)) (q (w 0x2a4465a8cb91485 0xd3c057825c8777 0x2332057c897111a 0x19bc47285a91466) (w 0x1c8432f84ca84bb 0x1dd42f3834f0a3a 0x1d6415b852b0bf2 0xacc5e143bd96ba)))) (q (q (q (w 0x4fc00e892c8567 0x298410f8349069a 0x2b3446f82b71082 0x40c05284d0803b) (w 0x243c5038c0d02ee 0x1aec2ba81eb070e 0x4fe5ae8727159a 0x26c21a4c4af07b1)) (q (w 0x31a44e2434d8b2a 0x152409543c59152 0xf1e68382e08257 0x1f820ffc26f03fd) (w 0x9bc05142398472 0xf3613788468147 0xa9a123c26f048d 0x9bc1b942a784de))) (q (q (w 0xa2e14587e086e7 0x1f82055c26f0155 0x9bc53243cf8b16 0xf8642587e087ab) (w 0x2d0a1f4c26f1549 0x9bc5a643f184de 0xaa613782a887e7 0x1f821fac26f17cd)) (q (w 0x9bc43543f7935e 0x100613789bc87fb 0x21a2207c26f0acd 0x9bc0ac441184de) (w 0x104e1378bd482b3 0x1f820f9c1f30fc1 0x2e543f0441b99ee 0x10de44487e0883b))))) (q (q (q (q (w 0x1222101c2030fc1 0x9bc182443984de 0xe9613783a4860b 0x1f8221fc26f0a81) (w 0xebc3f044499396 0x112e13787b8875f 0x4b2090c1210fc1 0x4243f0412d84de)) (q (w 0x114613784a48213 0x1ea2079c26f01e5 0x9bc0d2445384de 0x6ce13781b2834b) (w 0x1f82137cae10fc1 0x11c3f0418b8316 0x3fe07f87e0808f 0x9ea22cc0151015))) (q (q (w 0x2dba05ac0b9016a 0x2fb200fc0c5003e 0xd3c19a4097812e 0x1d64189850f0452) (w 0x2d7426586bb0cce 0x210222ec2b7159a 0x7320bec9fb02fa 0x252089c34f0226)) (q (w 0x44c44b40958172 0x146465a8522839b 0xfc40ad83ee88bf 0xdfc0d3415b87d2) (w 0xce64248338834f 0x1c8a1f7c01b0f95 0xed2232c527081e 0x1e4c3918a7b03d6)))) (q (q (q (w 0x164c2e4842f088e 0xc0a1dac5490b12 0x7ac49c878d00fe 0x32740a8814f0e46) (w 0x1aec39383b5044e 0x18ec5668b5d0e9a 0x203c40a880d056e 0xfbc00d87f71022)) (q (w 0xfbc232840d0a4e 0xfc687407f9032 0x9644f385ef1976 0x1bf44ce84590626) (w 0x904324874d0dd6 0x18ec39f85490c9a 0x203c40a8c1d1012 0x1fe40c807f1022))) (q (q (w 0x149c03f84010e45 0x1c8c1f7407f87de 0x8a414a82768483 0x152456680db11be) (w 0x206440a872303d6 0xfbc03f85751022 0xa0444f407f8fee 0x2d7439385330a8e)) (q (w 0x2064407881103d6 0x1fc12081590a32 0x151c337889e81b7 0x243a12cc81104da) (w 0x7ac12c88091a36 0x9040ac85191022 0x1fe06d845900fe 0x205206dc70314f5)))))))) (q (q (q (q (q (q (q (w 0x4cc40d42598096 0x19c3c64281902a 0xcce09c83330352 0x217434184430381) (w 0xd3c1a887790d16 0x3bc0818333066e 0xbf42a886030c0a 0x6ac372850d0602)) (q (w 0x1a8431d870f03d6 0xcde22c8acd0d76 0x18743c9835d0a69 0x263427b842f016a) (w 0x7ac3ba81b9101a 0x2d743938acd11be 0x2d44c643b59022 0xd4434586830382))) (q (q (w 0x2d656688df069e 0xbdc49482290669 0x20245ab8a070206 0xc5418980b5076a) (w 0x199c3508c0d066e 0x1c8c0f58acd0d76 0x6c3fb88111036 0x2adc22c807f07de)) (q (w 0xbf203fc819101e 0x1d9c5fb8b61080a 0x146456686bb0c76 0x1c9c2a481eb0a66) (w 0x231465340b596ba 0xbcc4088815016a 0x7ac5ad8a888453 0x8a40ac85191022)))) (q (q (q (w 0x1fc5ae87270fee 0x26405b43378482 0x18ec3b9880d0a06 0x139404cc73f0e12) (w 0xed62fc8790816f 0x2fcc57582491015 0x305c12483848803 0xc0420084e50132)) (q (w 0x1fdc56686bb05e6 0x305c05b43859036 0x7ac1c28ca715d6 0xbcc3fb88111036) (w 0x1fe19b824100fe 0x206205bc2290fed 0x29c4405407f80fe 0xcde25987a68453))) (q (q (w 0x265c53843859016 0x22c41c8ba6880b 0x60c40584050a4e 0x1fc566867f0f96) (w 0x22e40a880f0096 0x1fc0ab884914e9 0x110e5ab8808880b 0x2dd406c8101080a)) (q (w 0x1f2c408808b08b2 0x4be549812e8117 0x22a201c403139d 0x60c3e5408b8e46) (w 0x101617983728307 0x2cfc40644658116 0xfa41e1873f0e12 0x29c4405809708f3))))) (q (q (q (q (w 0x1fc293840f132e 0xdfc06d839488fb 0x1c3c408880f0d92 0x14645ae87270c76) (w 0xbcc232847d0682 0x202206dc07f0116 0x11963fb8811027e 0x8da06dc0db0391)) (q (w 0xf400782530c8e 0x21fc5b082fd0602 0x11e2007c1eb13fe 0x22c293840f1992) (w 0x11e606d8459002a 0x29d418784270f4d 0x994213c45911e6 0x11e41a084030a32))) (q (q (w 0x54045807f05e6 0x1241f4426581b6 0xf0c0338b8101de 0x7ac4f38cbb0606) (w 0x203c40a8809056e 0x2b3435d87f71022 0x126293873f0dd6 0x36c22c81ab0116)) (q (w 0x119422c434184ca 0x36c13283410807 0x1c8c0c1408b8116 0x124a06dcacd0cfe) (w 0x2b3433f86cf0496 0x1c8c3e5424b8fee 0x6b2125c24b04cb 0x12e40d6c84309ce)))) (q (q (q (w 0x1fa23cc7230683 0xcda045c08b1602 0x216c0b6447d81e2 0x60c405847d0a2a) (w 0x1f2c03f8acd0cfe 0x60e5be880882db 0x1c3c407881502da 0x1c8c23fc7f70c76)) (q (w 0x5b60b687f68907 0x22c244c40f1911 0x120c40782590a4e 0x203467c8a9084b3) (w 0xf0c505448388b2 0x1bac4078815106e 0x1b8440483870e7e 0x20443fb84590906))) (q (q (w 0x123e12c85270116 0xf0c1f444958e46 0x25c406847512f6 0x206c0248527081e) (w 0x540d5808b101e 0x123c24a825908b2 0x1f2c4ae8a008093 0x206c3fb82b70092)) (q (w 0x1fc56686670116 0x27e62f809e812f 0x92204bc723012d 0xc0c255880b0972) (w 0xadc40881eb04b3 0x1aec02482f30fee 0x12603f8097159a 0x25e40883190f95)))))) (q (q (q (q (q (w 0xc6640781b910e9 0x2ebc4a7806702e5 0xe64148895a82e7 0xa463e5847f05e6) (w 0xe66406821710b5 0x1f2c14887f708fe 0x1b2223fc7230523 0x1464408802b1432)) (q (w 0x1c9c024802b881e 0x11fe23f848f96ba 0x22c4078c890392 0x1276255880a892b) (w 0x11fc03f84a188ca 0x12414884950e46 0x26604c881a8523 0xa4462f847f89ca))) (q (q (w 0x1fc04584950fee 0x2dd40ab83388523 0x3432843398e46 0x11dc1e1803f0102) (w 0x124c65489d3014e 0x116400a87cb0202 0x1fdc206873f0e12 0x2dd40ab80ad101a)) (q (w 0x3639182910672 0x204440483d308b1 0x1c8c00682910103 0x233422a8a62801b) (w 0x103c28c853706fe 0x19f4196806c87a7 0x302414183030696 0x1f2c0c781010a02)))) (q (q (q (w 0x1dcc3928459101e 0x199c35d88df0c76 0xd9409381eb159a 0x4fc40483d3101a) (w 0x1fdc40d8b7503d6 0x22c30d813d1022 0x1c9c14884590092 0x4fe006807f16ba)) (q (w 0x124232848f0019 0x63e006829108b2 0x11641798a750491 0x17cc01083328507) (w 0x19f2199c2ab10aa 0x40c0bb82e31a4e 0xc0c0d782fd01ea 0x18dc2fb85a10666))) (q (q (w 0x18ec3b9872509ee 0x30345ae87270cce 0x3d656686bb03d6 0x27ac1e185c70831) (w 0x1c3c181832d065e 0x2b3435d88df0c76 0x2d74393873f0e12 0x2124141417783d6)) (q (w 0x15342e741af8122 0x1e4c1e084471816 0xd2c0bb8103035e 0x20340f58c0d01ea) (w 0x204440788151036 0x11640d5861b0aea 0x1aec46f863b0e9a 0x12404587f7159a))))) (q (q (q (q (w 0x4fc006807f0522 0x1240068465031e 0x4f2006c29108b2 0xac04c40f598be) (w 0x1c8c5ae87270fee 0xa4407a8c5f09ca 0x22c03f8049001a 0x119439180f48057)) (q (w 0xa4422c80490117 0x36015807f001a 0x5b439181590911 0xae293800d101e) (w 0x118a024c9971595 0x2b2c40d4099845e 0xac18c800d00de 0x3d62c084288057))) (q (q (w 0x1f2c0808cc71019 0x5b63918b74827f 0x116c1ae41778406 0x29d43d38ce11906) (w 0xdcc22c873f0dfa 0xbcc015817700de 0x210a015c07f001a 0x1fc006802b00de)) (q (w 0x202403987ca8057 0x301422c406f901e 0x5ac07f879280e7 0x203c404806f1016) (w 0x1fc00687230056 0x5ae2dc81de81ff 0xac391808101fd 0xddc3ae84168103)))) (q (q (q (w 0x1a1c2ad81c106ea 0x40c32e80030e6a 0x2d841818c0d0426 0x13e429d818d1906) (w 0x33ac15b81eb140e 0x203c40480971036 0x199c35d87f71022 0x1cfc37e86eb159a)) (q (w 0x116400a8b5d0e4e 0x15d42938159156e 0x20400685c10c36 0x2472001c07f0056) (w 0xdfc2538a710346 0x37424085190d92 0xbcc1b98b5d0e4e 0x1eec0118792812f))) (q (q (w 0x203433c86c5087a 0x202c097881b012e 0x204440784651012 0xc1b9802b0fee) (w 0x100c179808100fe 0xe01580810006 0xa011c07f0956 0x8e011880b0496)) (q (w 0x9242008c1708fd 0x7ac18184ab1016 0x56400182f31022 0x2b3435d8527001a) (w 0x8c3fb82b700fe 0x20657587a0801b 0x1fc00684a10045 0x2a42006c0030056))))))) (q (q (q (q (q (q (w 0x8e62f880d0a06 0x1e143fd409795fa 0xac04b87ff0ff2 0xc0068afd08b2) (w 0x3422c808b00fe 0xe03f802b0006 0x36001804f04c9 0x2ada015c4df109d)) (q (w 0x1374406407f97e6 0x23141de881a8117 0x1fc40584f10f4e 0x206455b82b70aea) (w 0x4a203fc0030fee 0x25e03f8ab71a1a 0x13c43d388c501d9 0x1fc3dd80971016))) (q (q (w 0x2adc3fb82b71032 0x3ec04c83a080ff 0x116400a880d1426 0x1e742178a16812f) (w 0x26640781bd131a 0x3b640d85f908b9 0x15d404b809909c6 0x2d743ac873f0dfa)) (q (w 0x26446280ec8133 0x206415b84f10f4e 0x1f2c29585750fee 0x1164001804f001a) (w 0x140c1c8407f80fe 0x2eec51488e5068e 0x14642f385f714aa 0x2d743ac87f702b2)))) (q (q (q (w 0x14ac2ba82f301da 0x343fb82b70006 0x104203fc81900fe 0x7a41814099813a) (w 0x189c182409d8206 0x9e291802700a6 0x3b629189970b79 0x5640e4800300fe)) (q (w 0x1fc001800d0a46 0x3ee19d81f8801b 0x3603f8003001a 0x203c64484530391) (w 0x13c03f87cb0e46 0xb5a07fc00d0006 0x4a64078c890366 0xf540ed82d30645))) (q (q (w 0xb5c36d855f090e 0x13c3e587230a46 0x1f2c0948722825f 0xc03f80ff009e) (w 0xa2207fc00d05e6 0x7e409786db090e 0x1c8c01380ff0253 0xc02787cb001a)) (q (w 0x73a006c07f05e6 0x1fc001800d002a 0x1fc00180fb004f 0x13c0948026809f) (w 0xbcc03f800d002a 0x16bc31e400d8006 0x9e309836114ea 0x14fa027c5651391))))) (q (q (q (q (w 0x3ee2b2807f924a 0x1c8c07fca7506c9 0xf542b188e48253 0x3ee2ac80fb0252) (w 0xd943bd802703bd 0x9e39181f3083a 0x14ac2ba80970fed 0x1d6439f86fd0006)) (q (w 0xbcc07d802716ba 0x9e55b8003001a 0x3453a84e317c5 0x203204bcab709be) (w 0x3ee00187f708be 0x2d743ac809708b2 0x32013cab7004e 0x2022013c0271602))) (q (q (w 0x1b8440a880f106e 0x1cfc375837f004e 0x161c14583c30a8a 0x9c5f585bf07ea) (w 0x29c460a40978006 0xc00680970416 0x4e448a40978ab2 0x1d6415b8c9d0bd6)) (q (w 0x89c3fb812996ba 0x4a2097c3e50b1a 0x4a628c82270b0a 0xe41f282470b19) (w 0x1c8c07f806e82b3 0x202c2df8519025e 0x34013809714e2 0x4be432880881ff)))) (q (q (q (w 0x16fc07f815919b5 0xa442240ff804e 0x157458288390836 0x27a41dc8d168053) (w 0xc00680ff02b3 0x604003848c82ef 0xa9c14384f503fe 0x269442283bf1212)) (q (w 0x5dc2c08b051072 0x3fc2ae8a710052 0xc013800d05e6 0x4a43fb4029812e) (w 0xa41ef80970b1a 0x120a014c0290812 0x36e06d80978e46 0x11d44cc8a750f49))) (q (q (w 0x1bf406d87fd0ff6 0x29c440580290e7e 0x25a06dc1c9001a 0x36e06d87f70052) (w 0x3fe0138c89101d 0x12cc033842f0339 0xbcc1a488bf101e 0x3fa094c00d0006)) (q (w 0x6060b681778052 0x1f2a06dc0db07c2 0x25c3fb40898112 0xa406d81c9012f) (w 0x2741dd880c81b7 0x2b345ae86bb0eb2 0x63e3fb82b708b2 0xc295857501fe)))))) (q (q (q (q (q (w 0x36e01480db01ff 0x36c00181210301 0x1c0c0844181801a 0x34001880f198a) (w 0x60406d85c10052 0xebc53a41098e46 0x4243918b7506ca 0x426006800301b6)) (q (w 0x27a20c0c875101d 0x116c048843f01ea 0x29d41b28ce10fce 0x3d600a855d1506) (w 0x3d460a873b01f5 0x4240bb801508b2 0xc179802901b6 0x5743dd4029801a))) (q (q (w 0x99415b81730d8e 0x9c3fb880f1036 0xc1f2826f0016 0x16cc538880b0072) (w 0xa411c800d07ca 0xf6c09487ca81b7 0x36c0068a710e46 0x1c8c09f40f58fee)) (q (w 0x36c3fb80f51016 0x3d61f282c281b7 0x17ac04c88d30361 0x2d740b087590f96) (w 0x26615b840f0a32 0x3fc3fb80f51016 0x3ea06dc00301b6 0x3d6405880f06c6)))) (q (q (q (w 0x3d207dc0db0391 0x185461b83290966 0xa8c12f8469187e 0x25b421783b900ca) (w 0x36c07d82670b5a 0x9c001800d05e6 0x9e01481d903ba 0xce2032c2850ef5)) (q (w 0x9c22c87f70132 0x23e04788088133 0x31ca06dc09919b5 0x25b41dc82a31666) (w 0x3404c80db04ce 0x9a014c0290006 0x15d40c78029012e 0xa401380030a56))) (q (q (w 0x202c01187f6804f 0x340138afd0956 0x226c1e7837c8047 0x112421b81f500a6) (w 0x148c53986e107ee 0x148c3708c88804f 0xc0068987101e 0xa60e4802305e6)) (q (w 0x1b84027829f1405 0x261c01481f90956 0xbcc001800d0a46 0xe941be40298046) (w 0x16fc1fa40538012 0x26624583b6812f 0x1b84539802700a6 0x336c013c523130e))))) (q (q (q (q (w 0xbcc0068029002a 0x2f206dc0230006 0xa406d81f90e46 0x282a05ec0030046) (w 0x76404b40db87d6 0xf7c1be856308a2 0x148c4c380db07d2 0x1c004815a812f)) (q (w 0x2f404b85230132 0x340148015004e 0x9e01182f30006 0x148c01385550059) (w 0xe001800d0046 0x1aec030815513bd 0x1f2c15b8459159a 0x250c2fc82c90c02))) (q (q (w 0x1d6428d85e70e4a 0x206a006c2b716ba 0x32d4406800d044a 0x1fdc1b2851b024e) (w 0x2adc22c88131022 0x1c8c0018b5d0eb2 0xd5a011c4db001b 0x199c40d826512ba)) (q (w 0x1fdc15b800d159a 0xbc424e40238046 0x1f2c40688130036 0xc5ae87591022) (w 0xadc011800d0e46 0x170c5e1400d8fee 0x204c31f8a531a5a 0x1fdc1798811102a)))) (q (q (q (w 0x2d743938acd11be 0x3400187251286 0x202c12487d08047 0x992013cccd118a) (w 0xe52000c0230002 0x432014c3d902ae 0x2acc36781490022 0x202c13280610202)) (q (w 0x14ac53980290023 0x1aec33f863b0e1e 0x1c3c4078183159a 0x4425588150c76) (w 0x8c29585290002 0x2b3435d867f0fee 0x2e4c03940018006 0x14a43e5806103c2))) (q (q (w 0xc56686bb08b2 0x43fb80230023 0x338c40d40018e46 0x64530813b102e) (w 0x205440987cb056e 0x456686670fee 0x13a43dd402d8006 0x9c62b8809003a)) (q (w 0x1aec29482f31032 0x7615b8813159a 0x2adc26d84e90a05 0xc000881314c2) (w 0x111c01240278fee 0x95a030c8150f26 0x203c03081830122 0xb431d874d0e1e))))))))) (q (q (q (q (q (q (q (q (w 0x206c2ca857d0786 0x250c1188815004e 0xc3fb88130e4a 0x317c40c40738002) (w 0x206c48f8073145a 0x18ec3b988151026 0xc0008acd0cce 0x9e01387f7056e)) (q (w 0x193c2fd83ab11d1 0x2d54508898d00b6 0x138c4068151029e 0x1cfc37e863b0e1e) (w 0xd52039cb5d0eb2 0xb94366873303aa 0x138c40640979972 0x25e3dd862d012e))) (q (q (w 0x186c039801d101d 0x5f404e87bb012e 0x204c15b8a611082 0x8c29587f7102a) (w 0x2b3435d863b0e9a 0x9c22c80030002 0x8e0488b4a803b 0x1ce64186890381)) (q (w 0x25e22c8c1d0245 0x1d3438780610046 0x203a011c3c30c76 0x2064011809998be) (w 0x165448f857d145a 0xb440d82b70462 0x1dcc3fb88151026 0x250c56686670c76)))) (q (q (q (w 0x9c00180010e4a 0xba452d4001803a 0xc17988a9078a 0x158c213401d8002) (w 0x1262011ca2909d6 0x27ec30482f70922 0x24a432f803b0ec6 0xc541898295071a)) (q (w 0x34b43c68905181a 0x20640f580b510a2 0x18ec3b3862d1022 0x1bf456686bb11be) (w 0x8c45ae87270e7e 0x1fdc12084590002 0x20540018ab71026 0xb64b08a28804f))) (q (q (w 0x24401640bd82ae 0x25604a898c805b 0x2b3446f802d0f26 0x1f2c097880f1026) (w 0xec4406402d901e 0x1c2437e8c930932 0x170c30f40db8e7e 0x14642fb89b71786)) (q (w 0x2a1c2fa85f305ea 0x1c944a1863b0ece 0xc8207ac2ab0462 0x202449689b700ea) (w 0x126406d810305f6 0x1eec0be80f508d6 0x1164407802d037a 0x1cfc37e8acd11be))))) (q (q (q (q (w 0x90440c88130462 0x4013801b0fee 0x9e40a8003156e 0x258409d8029118d) (w 0x12c05e81570f76 0x2b34387867f072a 0x14943fb880f0c76 0x9940138003003a)) (q (w 0x8c3bd4029902a 0x149400087230052 0xa60018027003a 0x2442bf83c31695) (w 0x146440983950462 0x1cfc39288ab1286 0x7417987f706e6 0x7240018029004e))) (q (q (w 0x2441e08cfe805b 0x841b981a900ce 0x4e446f81ab05e6 0x2efc1558a1d1116) (w 0x2f0c2c988e1068e 0x7428c87251286 0xb456686671026 0x9c3fb80030052)) (q (w 0x171a00eccdb0002 0x1dfc06b857d0786 0x206c40c85490b2a 0x2b3446f874d1022) (w 0x1c944a18b5d0e4e 0x18ec4098231102a 0x9043fb8003003a 0x206c0e688188043)))) (q (q (q (w 0x205440980210a56 0x1c943a687731286 0x1fdc00082410c76 0x21d2010c003003a) (w 0x4040c9402781ba 0x2dd40ab82be8053 0x63436c837f19d6 0x99455b801508b2)) (q (w 0xf0c185842c805b 0x11c406849313d6 0xb439f870902ae 0x2adc0c68b75101e) (w 0x18ec387880f19ea 0xe34039402d84ca 0xa5c14a892903ae 0x1e340b78c0d007e))) (q (q (w 0x2b3435d845903d6 0x181a023c73f0dfa 0x275c1bc805b0922 0x1a240e089991906) (w 0x2b4023851f0e3e 0x1841a68b6b0afa 0x1dcc33386fd1286 0x64403870f0e9a)) (q (w 0x18ec566873f0e4a 0xb41188ab708b2 0x204c40d880f0b2a 0x743fb8001102a) (w 0x76010861b0006 0x8600e8b010481 0x2052016c1a71905 0x18ec3b988130412)))))) (q (q (q (q (q (w 0x12e412040478006 0x271c045405b803a 0x743fb87cb008e 0x8402d87230f4e) (w 0x206a023c4050043 0x205440987cb0032 0x16e0ba87768033 0x2272030c01d0006)) (q (w 0x18440484e90e22 0x1fdc4098819016e 0xc31680210a16 0x2ec40574061803a) (w 0x8c41e08793004a 0x2d40e640258b2a 0x7144068c17194e 0x960128abb1012))) (q (q (w 0x206c2ca857d0786 0x11c00e80011032 0x237c3b9874d1a32 0x20543928943159a) (w 0x18431d88130462 0x843fb82f30006 0x84580801c8043 0x317c2728636808f)) (q (w 0x165431d8773003a 0x205440980471036 0x11e4010c0030042 0x11e39183ef003a) (w 0x9242668d0701e9 0xbcc40c88c5194e 0x204c40a801d0fee 0x8422c873f0dfa)))) (q (q (q (w 0x2c040008003008e 0x9440c4021803a 0x1dcc3a68d1905e6 0xf0c56688df0c76) (w 0x8c440a85950afa 0x14ba012c7251286 0x9462f881b09ca 0x204c010881b0032)) (q (w 0x743fb8001102a 0x1b72000c003008e 0x263432e83ab0792 0x54450883ed0bf6) (w 0x203423a8b55029e 0x5f404e87bb09c6 0x1bf440c89f308b2 0x2b3435d873f0e12))) (q (q (w 0xadc5308b5d0eb2 0xc40982410fee 0x116c00f8a7a8033 0x8fc404801d8fce) (w 0x2cc3c981c10d02 0x1e34606829300ce 0x1f2c40881eb1a5a 0x116400a81ab0462)) (q (w 0x14640828a28803f 0x20344a08bf10b26 0x7c0a1880909c6 0x1aec46f823102f6) (w 0x7e3928943159a 0x2d5c67782f70541 0xa4c033801d1012 0x20644088d2d0f1a))))) (q (q (q (q (w 0x8615588130462 0x36c0ef846b03e1 0x9615580571916 0x66417d84151259) (w 0x146423588330932 0x77c30788e30be6 0x944048a6f0842 0x1eec0be82ab0042)) (q (w 0x5422c801f037a 0x15c0938ab70356 0x1fdc118801b0f96 0x2b3446f873f0dfa) (w 0xc00088130482 0x266200fc80f0032 0xbcc22c824905d6 0x7c65387a713e6))) (q (q (w 0x2064179880f0032 0x1eea00cc73f0dfa 0xbfc5b08401043e 0x7e56686bb05e6) (w 0x34344058249078d 0x644628ca7003e 0x2064120873f0dfa 0xc17987f71026)) (q (w 0x76048801c8033 0xaca00fca490ab5 0x204431f823103d6 0x1c944a187271026) (w 0xecc582402196ba 0x157400185290a7e 0xcd2012c0010032 0x1a3c116882f04b6)))) (q (q (q (w 0xb8c3058d270ebe 0x204c35a88110c7e 0x1d643938acd0cce 0x2c0400c404796ba) (w 0x843914061956e 0x277c3e5862d0006 0x2b3435d87f7056e 0xadc023806108b2)) (q (w 0x6430d862d0fee 0x44411a40478006 0x11c45483c505ce 0x6400182f30a4a) (w 0x94023c061002a 0x109c1bd8b04804b 0x184023855d004a 0x2f0a00cc0010032))) (q (q (w 0x18fc01088410c5e 0x1c944a188130d6a 0x3400187f7056e 0xdfc53f8abe801b) (w 0x8633781b70852 0x13f43dd84e1158d 0x1bc38d8101101a 0x1f2c00d80271016)) (q (w 0x4179880f1036 0x2b3433f800d0a4a 0x963fb80030032 0x43fb86a90731) (w 0x85c1cf40278036 0x1f2c01388090476 0xc29282f31022 0x1c8c012c025001a))))))) (q (q (q (q (q (q (w 0x14ec03d8306804f 0x30340108809140e 0xbcc06e81131016 0x1aec31d87730a4a) (w 0x1c944a18b5d0e4e 0x2dac0f588df1a5a 0x19c40d8acd0cce 0x1fdc40982310f1a)) (q (w 0x9c00180191022 0x312023c00d0002 0x72c4068967077e 0x202464f827f08ce) (w 0x140c445406180ce 0x317c023807389ca 0x19c55b806106e2 0x8c4696878d0526))) (q (q (w 0x237c00088131022 0x1fdc0018019159a 0x110a012c025004e 0x2dd43e582030202) (w 0x94391881108b2 0x8444040278002 0x7ac5ae872705e6 0x11e408878d00ce)) (q (w 0x1ec10881131251 0x744048a070a76 0x30340598793008e 0x7ac5b5878d0526) (w 0x206c01382311a5a 0x3400087f71022 0x1aec46f863b0ee6 0x2d743938acd0cce)))) (q (q (q (w 0x6ac00c87251286 0xc4098459002a 0x317c00d401d804a 0x34391813d0f96) (w 0x202013c01d004a 0x6c3ed87d50d42 0x7422c8acd0d76 0x34012813d004e)) (q (w 0x94006813d18be 0xdc4030400d803a 0x34b43c6829300ce 0x1fdc40988110462) (w 0x6456688df0002 0x34013801d0006 0x317c57e8072801b 0xc00c87f71026))) (q (q (w 0x3600e8027001a 0x139444589670a05 0x3452f87f7163a 0x7600080030032) (w 0xc40989f3101e 0x2e44c640258482 0xec3448cff0382 0x2744f2892903ae)) (q (w 0x11cc08d80d318ae 0x298415b85f91262 0x237c31d87730036 0x2dac5ae87590d76) (w 0x199c12088130462 0x206c3fb8003159a 0x116440c880f0032 0x8444db4027804a))))) (q (q (q (q (w 0xee18a81e30dca 0x1a1434983430d19 0xeac24b40478d02 0x180c0eb86d70206) (w 0x18d42ce859b0f5a 0x244c4d88141131a 0x1bf431d877306a2 0x2b343338b6b0e7e)) (q (w 0xf72030c2310076 0x2b3435d8317005a 0x702016c73f0dfa 0x11c030802d012a) (w 0x14ac40780270076 0x1c944a188df001a 0x206400d802508b2 0x904409823116d6))) (q (q (w 0x1fdc0018acd0cce 0x204c00e80191036 0x202200dc2410006 0x10f44f48abf15da) (w 0xa1c33c8793085e 0x2d84187841f01be 0xbcc2948b6903c2 0x7656686bb0aba)) (q (w 0x1c8c0bf80df1989 0x7417986290816 0x3400d87f7101e 0x7600180010032) (w 0x1c8c3e5802900dd 0x203c006801d1016 0x343918010803b 0x62a008c01d0fee)))) (q (q (q (w 0x54008816d0242 0x3400c8001003a 0x78412c40118036 0xbcc29482b716d2) (w 0x30dc4a98496803b 0x12e4405859f0492 0x246456284ab03be 0xbcc008801d18b6)) (q (w 0x1aec006801b0aba 0x1fdc39f86fd159a 0x4600180190002 0x10bc3aa8419101d) (w 0x14645e1859313d2 0x1c3c4a180110826 0x1fdc409863b0e4a 0xc00c800105e6))) (q (q (w 0x1f94000c01b001a 0x2e9a006cce70007 0xdbc1f7401188ae 0x44a840198006) (w 0x761b9800c8037 0x239460881bf0145 0x210a012c03907ca 0x149c00c8ab7132e)) (q (w 0x23bc3898a00804f 0x2b3439287730cce 0x6440d880d0c76 0x149c20780270fee) (w 0x2ada013cab7001a 0x2ada014c0191602 0x280201dc02705aa 0x20343fb80190d8a)))))) (q (q (q (q (q (w 0xa40138ab71036 0x7bc40640278076 0x47c014c01d0f96 0x47c0fc8027156e) (w 0xdf2013cab7004e 0xd41d388791586 0x2264005810719be 0x2dd43bd8015073a)) (q (w 0x116201ac365064a 0x9c032803b8112 0x14c130800a808f 0x11c29189c314e6) (w 0xe74006803500ca 0x9c00a8019003a 0x11e00c8027013e 0x66c3c9806700a1))) (q (q (w 0xf0c46f82ed107e 0x20cc3328acd1036 0xa7431f873f0ad2 0x11c40887cb1026) (w 0x2a028c815001a 0xe74029c039136a 0x872030c5250032 0x43fb88130926)) (q (w 0x75a030c061001a 0x24b413b8c67052e 0x18400e4065969e 0x121c50e4061808e) (w 0xe7401c800b059e 0x10ac02e8b2880df 0x2394014405d90f2 0x2adc00c8051096a)))) (q (q (q (w 0x13942a787ba8053 0x343fb829d18be 0x11c01480518032 0x12ac4bc4029956e) (w 0x5d43bb860d0a4a 0x2adc014805100de 0x1f2c00c801d008e 0x1a340f2827c8053)) (q (w 0xd5403286cb00e2 0x27ec44582bb0562 0x18b456688df05da 0x34118882f0b32) (w 0x74073817b1022 0x205402387f71026 0x29cc51440518052 0x74073801900a2))) (q (q (w 0x14601480470a52 0x204c11885691029 0x206c00680470fee 0x298c01d802880e7) (w 0x144039881114e6 0x7407380190a52 0x8d201dc029008e 0x11dc032405180de)) (q (w 0x203c4f583d109e6 0x222c16f834f102a 0x14c406814d139a 0x23bc46f80511036) (w 0x20443928acd116e 0x116400a839d0a4a 0x24da028c8130462 0xe40af4053864a))))) (q (q (q (q (w 0x14f4122403986ca 0xc346098879137e 0x2c167810701d2 0xc945ba81ab008e) (w 0xa401c836500a6 0x19600e8019073a 0x2dd4032808700b9 0x165443140658052)) (q (w 0x1941a388150462 0x206c01c880d029a 0x204c01d805100a6 0xe7400683650fee) (w 0xa407380470032 0x740738c5f003a 0xa63e580290032 0x97426f852900fd))) (q (q (w 0x2a0c56540398aba 0xe457f8b048077 0x2afc21440398aba 0x66c033879e808f) (w 0xa7416684930786 0x1cfc332800d1026 0x640148ab715fa 0xe44c14027804e)) (q (w 0x64013855d1616 0x1840148ab708ae 0x157425a8b04804f 0xa455b8019004e) (w 0x2f6c4dc40278f96 0x20bc42f85930786 0xe451b816a8073 0x204401a88130462)))) (q (q (q (w 0x2dd4648845b002a 0x157425d8b04806b 0xd943fb80350073 0x64014800d003a) (w 0x64013809f004e 0x203c025801d8036 0x4b44044027902a 0xa600e800d0ade)) (q (w 0x9e1f78c5f004d 0x1f2c5c086bf0f75 0x1994013801d0fee 0xc1b7800d0e7e) (w 0x203c60e84ee8007 0x3400e88090f96 0x11644048811070e 0x641a0801d0006))) (q (q (w 0xf0c24640278006 0x236c57a880d0272 0x1f2c4078b810e02 0x1fdc00e8809002a) (w 0xc3428c86ae806b 0x16bc5a2404b9716 0x33641138c430b66 0x203423a804b03c2)) (q (w 0x541be83e314c6 0x3464464800d064a 0x7422c8b5d0eb2 0x9c00087e50976) (w 0xc3bd83650032 0x144077803480a3 0x3464374800d0016 0xc40a873f0cca)))))))) (q (q (q (q (q (w 0xd6531880c8017 0x5400e804b08ea 0x41c22c83250ef6 0x12e1b280010fca) (w 0x2f5c15489010b65 0x12c0f08cd9044e 0x24055837d00c6 0x343bd81ab0016)) (q (w 0x2d743ac8d191192 0x6401384bb003a 0x2600183650052 0xbc186831d05b1) (w 0x6ac00381fd021e 0x1512005c0010fca 0x204c294823101f2 0x12ec00583a30012))) (q (q (w 0x9c00a8d191192 0x743fb877b0052 0xc3f28365064a 0x2600680190002) (w 0xffc4e18ba91079 0x7408e85230aaa 0x286a005c0010fca 0x33640f085430a8e)) (q (w 0x1d0439b88df0e9a 0x8c440d801d1012 0xd2025c7f71026 0x541d1804b038a) (w 0x1fdc3bd801d1012 0x14600188131036 0x6ac5b28a8f017d 0xd94017877b00c6)))) (q (q (q (w 0x18ac29c804a805f 0x1fdc28c80f31786 0x43f28365064a 0x206c40a88130b2a) (w 0x7f4087802f0006 0x12ec1be800b00a2 0x1dec006800900a6 0x9c00087e506ca)) (q (w 0xa40018019102a 0x6c00180190682 0x745c0809a8007 0x260068ab715d6) (w 0x2e55b84ab07dd 0x1cfc332801d0a09 0x24006800b1016 0x296429840098f96))) (q (q (w 0x33fc28d8bc30526 0x2e3fb80031026 0xc1f78a4514e9 0x163c217800b051e) (w 0x149c1b28811070e 0x1c944a1873f0dd6 0x2b3446f8d1910da 0x24404807d08b2)) (q (w 0x212005c01d001a 0x2c62f8afd06d2 0x1f2c004845907de 0x2401c83648017) (w 0x29dc1f780030016 0x5400e8c150a52 0x2c1f7855d0012 0x45c3e5400b8006))))) (q (q (w 0x280c0418a68801b 0xd200cc4610d3e 0xf0c00c88130796 0x1ba44368ce7115e) (w 0x116440883871a32 0x29d41bd801d1012 0x1f9409e8c5f06ca 0x34001800b0002)) (w 0xcc3ef0012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1966266),(4,12483543072),(5,12483543155),(6,10604380193),(7,51513710409124042249651836107134205999),(8,132506252337294),(10,1761313),(12,126456320737311),(13,1523871),(15,36271907132028932963270696),(16,886441239347352598115571785766),(17,76473745609591835893096481),(18,626468692793686942745235603503),(21,139102919516313),(22,1040398040214986777),(24,1121528810447446161),(25,968387732626915470),(27,9298244509318174744795),(29,9335174030111171854543),(34,465521978768795551508016021619),(35,76171219020335036124225678),(36,1139543212648317135),(38,70730683825116388485349511),(39,9187519004480456212649),(42,1396214294466838550),(43,139104395567159),(44,517972787932028935),(45,1139539364089176271),(46,1040445323108008075),(47,58830448975883),(52,1139543211909562401),(54,1360118426701742121),(60,8671010166568365187225),(71,15034073201),(73,1121528814138876018),(75,12987588805060180320289),(76,16711393376),(80,9335137998015014060238),(82,7261870192064704909931283600498710),(83,17044175241230),(84,76473450479741743960539250),(88,1914056233065988110),(93,68009715026031669142495374),(97,126457662332950),(99,1121523862712033394),(108,123155503128607),(112,886401642377635721902182293551),(114,123152886259744),(117,8265123192968403222550),(118,1139539913844842610),(133,1085496717980836020),(138,1135043461647253619),(139,86871082541087),(140,1896135304252645398),(141,544998782669348889),(146,12987516713378261499920),(149,36574175471421784959795225),(152,16624648679265192862998538),(153,4612231016111619711031),(155,139104932307097),(158,86871888511009),(162,7637843812570435411990),(165,10551947481160811274251),(169,27202970889757340920266758),(172,136905372827879),(178,842258351462817825),(179,15101165592),(180,1693422187489157224),(184,1013430323286081569),(188,1058472921126330575),(192,123159933067296),(194,119854485659670),(195,8782565639842110285384908540207126),(196,1288047087694561294),(201,69823103471670753166090262),(203,9298240006267967348906),(205,1288047087694594062),(207,1288046537603203086),(208,34155991687194967395319822),(210,5132063720829809807805934358913071),(214,1121520012877824033),(218,62128916783129),(220,129207314800754),(221,355810211233259546),(225,522480784801194034),(227,8523382164185217736849),(231,9150643533480996814962),(233,190221619118106),(235,222104838832168),(243,13208413748962376736809),(251,8892371075658583056529),(252,1058472921126355058),(253,15033680024),(256,623994626251401542333050617880),(258,128650578813027),(262,891425031574052344718489616454),(266,157788307988512),(269,1382630926206517263),(272,190221619183642),(273,128103306305670),(276,16711778390),(282,9335174021863693795442),(286,1085496717980688557),(289,127007485706326),(294,1139497577613254689),(295,4169428061659701960721),(310,57181517660198),(316,1058469621920292879),(320,9298239943587549421623),(326,1612416773058781282),(332,67707483562114764608946209),(333,4132304886632550826000),(342,1540347076876361759),(346,139102919049249),(350,17531416866987303042629638),(354,36573585121568232336449562),(355,963870377963151374),(357,968387733029527694),(360,102816350888050),(368,7748177509188844838934),(375,9335137998015349612658),(388,9335169526511544615120),(389,1040445326731173919),(399,9187564043223428407410),(403,916177787546131378791088799762),(408,12618036865013010325535),(411,16711868440),(416,136904298446881),(420,1121523315238363278),(425,68727262289997),(429,23576710133417695275835402),(434,123155906756641),(438,284758549830683712087677796358),(444,68727262290027),(448,129207314800655),(449,19109822793423367188100046196108943382),(450,16710811672),(453,155187536750620208121331455836306624733211),(459,262474420308425731350280232983),(474,563016481593237607),(480,131951059410991),(486,6309498121124226056239),(491,307043890308155370335036063782),(499,103367400738063144695619599),(503,16644522142),(504,8523413684433464639535),(505,69823804979453883109654575),(509,113813212414094),(510,927828387811295254),(511,129207784546474),(515,1139547609352339570),(521,623997044324487282064853745711),(537,1837530776011939919),(540,69823804979453883109933103),(549,71032915266509249379713071),(552,71032952232041246001872943),(556,704545),(573,10551749296938616569873),(574,1121514508406480919),(578,118211661160562),(582,8080637785666051260531),(588,188022327492630),(589,1540278906820018198),(611,515045622238861879591110434838),(613,68727597850680),(614,30790016974870),(616,47834259308566),(631,360331405596942367),(635,563013731606028348),(637,981902925864427635),(639,750222797004494799655755923462),(644,355810211233259542),(649,409868250168680467),(650,17594266599438),(657,129208120270962),(659,15436898419),(660,15705333875),(663,68727060914236),(692,4612203994514123972650),(693,78617229123606),(694,10994750418568285085706),(695,927828394320977935),(722,139100906021032),(728,1139539913509134509),(731,5839142934),(732,136905372311697),(738,391843406298734606),(740,1657386792527921232),(741,1657386792527921200),(742,1657386792527724592),(743,1657386792259289136),(760,134155586650226),(761,134154512908402),(762,124258908258418),(779,842271545871089778),(784,1693419988130267192),(785,206716307144760),(786,206716307046456),(788,1121528813870309583),(793,1711436585663037500),(796,1657439569421631536),(797,413),(799,128658296430691),(800,11437499269896189689875),(802,103371201177208933120139334),(810,139104396075184),(811,213308745809960),(812,34456525915544702910005266),(813,222652312666118),(814,224851335921670),(815,1842038771873669164),(816,16980222042),(817,1400676665629884454),(818,3514655),(823,16174948559),(825,211686776753012753),(831,3547423),(840,216059672625224),(848,93696215596118192817561625),(851,5111721883150181631448553035538493),(858,1053968764427460658),(861,3547447),(865,1135043460707532914),(868,13208332681418425950255),(871,10551929453568162258970),(874,896306371617738378730550288463),(876,47833453879327),(878,224306009833544),(880,9298240006267967594703),(884,3481935),(885,3514703),(888,113652309244507547402813512),(890,1085496718316396658),(891,1540278906819698713),(892,3449175),(894,3514711),(900,3514715),(902,9335169526511544483992),(910,113652751979878864227467348),(914,416),(915,3449191),(926,8892389116448727548018),(927,428),(930,1058472919313989746),(932,8892389116448727556303),(939,3416435),(940,3449203),(944,205060126621702),(948,3449209),(954,68727597850684),(957,123155906789409),(958,83566574952471),(960,517972787932479526),(961,63779392733266),(963,132506252337328),(966,463901001343385614),(974,16107815009),(977,963870386419859479),(1011,1085495067438088337),(1026,139103993290959),(1043,8043744286519219970071),(1047,517973337956999210),(1049,58830449360938),(1052,209),(1060,1058459725644046478),(1063,14430077081),(1064,1693419988130340967),(1072,930968390707639553604031447112),(1078,3481959),(1080,1053968764359983142),(1081,9150666051479267770566),(1083,127008023109774),(1087,11142297321521979711530),(1088,8486430115495793778730),(1090,114363101986887),(1098,28723617905),(1106,851248505401106459),(1109,3514721),(1110,3449143),(1111,100949106358957323512569887),(1112,8043748803866770071667),(1122,16980385945),(1124,3481903),(1125,1914056233065955342),(1130,1697887849535553558),(1131,8486430102296889712670),(1133,10551893420373029634070),(1134,409845160357371918),(1135,3547439),(1136,1139547610761625714),(1141,9335169523759611019379),(1142,626472622134709627167352127603),(1143,3416411),(1150,2941271),(1154,13208413754460270542886),(1155,8633787858466026315806),(1159,108202661326189092844003375),(1163,76171514199766513923522705),(1172,1918659564040838266886),(1173,32340684347767820887670790),(1178,8671010166567827783815),(1182,1139543212648317098),(1183,3481963),(1185,3416427),(1196,15101255884),(1197,17594266632214),(1207,6509813785),(1216,8338910223695174844530),(1218,13356005721448725102666),(1219,9335174026812368273522),(1222,8120967248),(1224,1040449725517127830),(1225,32039412254177976394006534),(1227,1139539913509298381),(1233,86441553801710807428620317),(1234,1974448),(1235,129206173646947),(1243,26391433527334),(1255,8671005660219488985293),(1264,225331384349017657608155389958),(1279,463901001410535438),(1281,9187537018878160076914),(1287,9298240006267967471818),(1289,1540350933690376214),(1294,1139547609016713330),(1295,114852565067381536404766771),(1301,132503232192657),(1317,1040451924338548878),(1321,108207494967663784778072111),(1325,9335174029561348718773),(1329,14698479773),(1331,129207314768072),(1332,1085496718383489169),(1334,1085496717980852429),(1336,16711868620),(1338,16711778457),(1357,76171182131349938307481675),(1359,1044962122311327951),(1364,12765664862997775466522),(1365,13651153627726985224245),(1369,10551929453568162258958),(1371,1835040),(1377,1058460275534569670),(1382,432),(1391,113808983597127),(1397,15100780697),(1402,12322934001327489499150),(1405,1531950),(1406,16711950555),(1408,16980582625),(1421,1824007878944710662),(1423,136905573892280),(1425,1540278906819895327),(1444,1040455773166624934),(1445,13893189774),(1454,420),(1458,127008760782983),(1466,123155906691105),(1472,113260301246479),(1473,164378196393990),(1484,2914833287466285522969),(1489,8634112154473641828406),(1491,13960339598),(1492,130304208887976),(1495,129207314800782),(1496,13577348635934797389872),(1499,1139547610761617589),(1504,1121516168144322706),(1512,8892344068353730928655),(1513,8634058125027780444298),(1520,13356577678601401155626),(1530,9150404784419448447030),(1540,11437373169657520111647),(1543,1819518574713471015),(1546,9187564043226314358990),(1547,15101288601),(1551,8744693534779314937998),(1552,9298240006267967193133),(1558,1040445877024596103),(1564,369),(1565,1139539912234213546),(1566,1085496716705767594),(1570,1751930493697449994),(1575,1612416773058781222),(1576,891425031574052344718489354278),(1580,6288294709540321106910483858055195),(1582,299598718729367594470465421318),(1583,16711950493),(1586,8195009592078595304595239553302568),(1587,1823983689688825871),(1590,1085495068646301872),(1603,1010267275345448851108805279782),(1608,1121528812259319953),(1619,136351656902713),(1629,100949475365906288218857486),(1631,108203104088588605979025455),(1638,9150666051479267893455),(1639,14905478146905801613352),(1653,126458200178759),(1670,16980386007),(1676,424),(1682,1630361895557537869),(1683,1612345298024603689),(1687,139104396075227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc7c2dc81f703bd 0x7400c87ca803b 0x2c09e8c5f06ca 0xfbc00487e5001a) (w 0x600d80030002 0x2ec440c40038656 0xd640004009902a 0x3630b80008017)) (q (w 0x200cc1630001 0xd7c000401b868a 0x9e0018236803b 0x2014c0030581) (w 0x2bec000402f86ce 0xe61b58000806b 0x2025c33d0001 0xb440004051867e))) (q (q (w 0x1865db800080a7 0x2031c00302a5 0x1694000406582ca 0x1ce2d8800080df) (w 0x203ac0030cb1 0xc15e407b847a 0x206001856c80ff 0xe5a000c0450001)) (q (w 0xc0c340458006 0xe001838a8107 0x3340678ba30bd5 0x2fd42f2408581ee) (w 0x209a043cba30fea 0x1cfc4ad87091552 0x1cbc10640899016 0x2042045cc4506b6)))) (q (q (q (w 0x2463f288090662 0x146c023828d0855 0x26e3318302812b 0x1cfc37e86451015) (w 0x1f944d1880c813b 0x28e5f08812813f 0x1f9444083810f19 0x462055c0351022)) (q (w 0x160c47540af8202 0x2414033837f085a 0x1f9444081eb0f1a 0x21b411388111032) (w 0x205401a80511a32 0x23ac13188ec8167 0x206a059c0b300a2 0x20544088819076a))) (q (q (w 0x2de05d87ba816b 0x66a059c0b30169 0x2b7c2e44045808a 0x15240f580670a6a) (w 0x204440c87e50f1a 0x3464436863b0e9a 0x22042c48593102a 0x11602285148173)) (q (w 0x9c42c485930011 0x15d440887e5008a 0x1d3439f86650f96 0x149c05c80098c76) (w 0x204a059c0b3006a 0x204440c87e501c2 0x2cc40a8d1910da 0x177c42840b3806a))))) (q (q (q (q (w 0x7ac2a4830304da 0x1f2c40888190202 0x2d74456863b0ece 0x1f9422c80b9806a) (w 0x2ce05980bb902a 0xc6a05ec1970035 0x1b04157880f12de 0x2c6c181820718be)) (q (w 0x40460481df0f76 0x202c03989a30d9e 0x2ebc4248a71101a 0x1140338b8100ee) (w 0x2cc30d85270aea 0x2d74456873f0cca 0x1f9440881eb0f96 0x12cc4054073806a))) (q (q (w 0x3c40808384817f 0x21c42a683d70706 0x1e4c039881314a6 0x20443f2824f03d6) (w 0x21b431680b30f96 0x1ce40a80351a32 0x316418883370111 0xa540eb82af05fa)) (q (w 0x346446489b7052e 0x2260f58b5d115a 0x2241138c21004d 0xf0c2898c670d3a) (w 0x1b84424880d141e 0x1e4c0338b8100e2 0x149c408824f008a 0x22639f86650aea)))) (q (q (q (w 0xc9a062c7cb0fca 0x197436a82af0de6 0x3f4080835b1256 0x15341198383010a) (w 0x7ac2b487810a96 0x206c4098a530c7e 0x33668c886d1022 0x1c943ab89430fca)) (q (w 0x1cc40a80c50f96 0x1e32039c0b3006a 0xaac00d822707ce 0x1bf422c81010606) (w 0x7ac5ae88ad0e7e 0x74271880d1022 0x763e583410ef6 0x319c66740c58fca))) (q (q (w 0x23243c689b700da 0x2f2036c1eb1a32 0xae4157806d044e 0x7ac60483030556) (w 0x2d7445685271022 0xd43f284590202 0xdb2036c8150f96 0x1e042a68303071a)) (q (w 0x204c52981eb0ad2 0x2f608088111036 0x21b43f28459006a 0x1f2c5ae88ad1a32) (w 0x205401a80c500da 0x23aa039c0b300e6 0x149c49e85a900a2 0x17f435a40b380e6)))))) (q (q (q (q (q (w 0x21407e892b055e 0x15443c083d70706 0x1f944098a5303d6 0x21b43e588111032) (w 0x3165ae87591a32 0x2ce01a862d0166 0x24f405082270155 0x311439740498092)) (q (w 0x81c1c1823318a2 0x15c36481df07ae 0x1f94409863f03d6 0x18b42e087cb1022) (w 0x1eba02bcd1910da 0x12402b40a1817e 0x149c01a80b30c36 0x1994022404980e6))) (q (q (w 0x31b40c040458e7e 0xcc1bf85350a8e 0x7ac68c886d01de 0x213c653403380ce) (w 0xcc152879280af 0x29b45d780570602 0x15d4022806b00ce 0xd45ae88ad03d6)) (q (w 0xcc057880a8067 0x1ec0ef8b81175e 0x206c5ae852700e6 0x15d402280670092) (w 0x1f943e58811006a 0xabc18982fc8067 0x196c0f381d680af 0x3f4119822b0a36)))) (q (q (q (w 0x14543c68045010a 0x15c3ac8d1910da 0x2ae5ae88ad03d6 0x844119865d190d) (w 0x27fc3c6808501fa 0x14cc5ae87590a2a 0x21668c886d03d6 0x1882059c2f90995)) (q (w 0x9f449583150422 0x15e059805704f6 0x1e4c438845b1109 0x19c0358b81017f) (w 0x204440c81eb0156 0xfc49440ab806a 0x20bc41980590b3a 0x2ac3e5403f8f1a))) (q (q (w 0x1fc16f877480b3 0x1e02055c0d500ff 0x17c05581ed002e 0x1cfc33285150336) (w 0x5e5ae87590bce 0x5c03b807100fd 0x2fd43f785e701aa 0x21c3fa8ba30fe6)) (q (w 0x1d6402c87ed0f8e 0x1cc01a803316ba 0x40411440178092 0x22b40f583030067) (w 0x302202fc03516ba 0x31441d6838f0426 0x1fe0f586c90a66 0x10bc5e8845b0249))))) (q (q (q (q (w 0x2ae2688228810f 0x19c01a80870855 0x2ac1bf8b81010f 0x1ccc36f807f0bc6) (w 0x186c2e08c670cba 0x1cfc455807100ee 0x15d4022807d00d6 0x21b4019805f0572)) (q (w 0xd45ae88ad1a32 0x2acc07880a08067 0x28639f86650a2a 0x1ac4108c910f35) (w 0x77c05080ab80fa 0x42c03d80350066 0x1f2c2938073002e 0x11428d80848067))) (q (q (w 0x3464436802080f7 0xd403381eb0043 0xfe495803e810b 0xc0c06882dd1a4e) (w 0xeb4045895b0602 0x209428d8cbf0f02 0x1f403880851046 0x17040f5807b00ee)) (q (w 0x22b468c886d0c36 0x284042c03516ba 0x1c09a82228117 0x9ac60f80010182) (w 0x11c2eb82691752 0x1e6c0ef845b0546 0x1f403580ab1042 0xd4042808b00ce)))) (q (q (q (w 0x844115801e8003 0x1f52003c9ff0f1a 0x29c200fc0670042 0x15e42c985db08c2) (w 0x235c51584151016 0x1c00f856f0f9a 0x1b242a383ad1556 0x1f7448381eb197e)) (q (w 0x1d6400087d50fae 0x34645ae886d127e 0x1242e080350066 0x603980170c36) (w 0x1f92003c45b0129 0x94414d40018002 0x5e4ff878d041e 0x2ebc215837f0139))) (q (q (w 0x19c03e880908b6 0x170408b80ad002e 0xc0c1578301002a 0x11640808b5d115a) (w 0x7e3f2803503d6 0x8640880730002 0x170408b80ad002d 0x1ac05f88088067)) (q (w 0xabc019806700fa 0x4040f583010606 0x2d7445684590fca 0x1cc0108811006a) (w 0xb2a000c7cb0002 0xf041388881132e 0x22010c067006a 0x149c01089b7044e))))))) (q (q (q (q (q (q (w 0xd42ba804503d6 0x202c05c88148013 0x2c7a004c8110012 0x29c44058c09061e) (w 0xd45ae88ad03d6 0x1842d788110c26 0x2052004c0010012 0x860f189b7052e)) (q (w 0x2405a80891029 0x263f287cb006a 0x312024c3ad06b5 0x186316800b14b6) (w 0x2d743ac893f0199 0x1f2c03088151a32 0x401a80090fca 0x1860f589b68013))) (q (q (w 0x9a039c0b11a31 0x206a013c0411706 0x1b7c39a807f143e 0xae400d865d068e) (w 0xffc2c9805f0556 0x149c03082270b12 0x3464436863b0ee6 0x1f403b8b5d115a)) (q (w 0xd42ba804500e2 0x313c04340418c36 0xd45c087930fce 0x1704020829300bf) (w 0x1cfc45581eb0012 0x1140358d1910da 0x10601a85751022 0x94c007851318b9)))) (q (q (q (w 0x17e45d78633101a 0x18ec3b988191702 0x2d744568d191192 0x114038807700ce) (w 0xd403085751036 0x16242c885930786 0x3e01a8061044e 0x1cfc45581eb00bd)) (q (w 0xa4c0358d1910da 0xb6c0048041001e 0x204402285270002 0x1902007c0350aea) (w 0x3c3e5404181ee 0x89c1498060801f 0x2044007893d0caa 0x1f940048527006a))) (q (q (w 0x8cc0f18130801f 0x1cc13d85150456 0x1fa02fcd191192 0x197436f8735040a) (w 0x1704020807700fa 0x1f2c01e861b03d6 0x204c0038792807b 0x1ec03580671702)) (q (w 0x1f2c68c886d0b82 0x3c00480590c36 0x312003c0351022 0x21b403089ff007a) (w 0x18b45ae88ad1a32 0x16614989a4807b 0x244088007007a 0x1e3f28035001e))))) (q (q (q (q (w 0x1f4404845b174d 0x45c40889ff00ce 0x1c3f287cb006a 0x1c00f88108013) (w 0x4c01f400f8f96 0x21c4409881b0066 0x3024020820f0c7e 0x22b422c881103d6)) (q (w 0x3c3e5803516ba 0x1f9400082db0012 0x13a41264009800e 0x26003800900d2) (w 0x3e004806d000d 0x7400480bb000d 0x1c00787e5006a 0x346443680bc801f))) (q (q (w 0x1f9422c8b5d115a 0x1f2c01a800f000e 0x2ea009c009102a 0x3c009800b14b6) (w 0x600080070012 0x1e4c3d38849109d 0x19c4ad80f108f6 0x1994367880b0336)) (q (w 0x2e0401a81390e7e 0x199400081390336 0x1f943e580350e7e 0x32fc0248780800f) (w 0x7ac68c886d1026 0x6ec0cd80711022 0x2b3433f813912b6 0x1c00087cb006a)))) (q (q (q (w 0x21dc40440078fca 0x1f403386cf1016 0x3332004cacd0cfe 0x81c037400b8692) (w 0xaac11383830036 0x3e56686bb0606 0x3c0108ccf04ed 0xc0c1808c6705ba)) (q (w 0x2b3446f86bb0082 0x1d3431c84c6801f 0x198453a40138c76 0x303c3d388190386) (w 0xabc26683110626 0x1dc0388c671252 0x7601a81e3032a 0x166400e80d30931))) (q (q (w 0x3c13982750026 0x4e401a873f0dfa 0x2c4058815032a 0x1c00480670a52) (w 0x1f4404400f806a 0x4c00788128027 0xc2c215400f806a 0x1ac033879308b6)) (q (w 0x1b3c121401d806a 0x4a00fcacd0cfe 0x1c01a800f003a 0x2c5b283f2801f) (w 0x2314072400b806a 0x145407887a7102a 0x17f4311401d9012 0x1d9c02f84b31032)))))) (q (q (q (q (q (w 0x1e9c080880b0c76 0x72010c51501e2 0x1454080880b0016 0xbe4010401d8a52) (w 0x2b3446f851504f6 0x204c00e803500b2 0x1f943e58007001e 0x7649a8024801f)) (q (w 0x6ec3dd88a50349 0x34bc406880911ba 0x1f2c003862d006a 0x56401a8b81001e) (w 0x86003800f0b52 0xa5463282af0cad 0x11c42194025852e 0x20417d85cd0bd6))) (q (q (w 0x1474012807304f6 0x311432e871f0d3a 0xac406814b1636 0x3dc07e87590f4e) (w 0x2e643a688df0cfe 0x2b3428a8b5d0376 0x15d429580350c76 0x8440a88090f96)) (q (w 0x86003800f1032 0x84012c5c51015 0xd43e580130f96 0xd45cc83368043) (w 0x1f2c015c809004a 0x8601a8b810042 0x1454033801d0309 0xf3200ec101006a)))) (q (q (q (w 0x13ec61d8ac3089e 0x7ec43b884f00f2 0xe6c0078179006a 0x3a01ec021000e) (w 0x202c0108007003a 0xd2007c7cb007a 0x3c3f2401d8a12 0x9423e8514801f)) (q (w 0x9f412880268043 0x2cc46f802784f6 0xff456680cb01fa 0x206440d88090376) (w 0x3c0158575006a 0xf65348a748057 0xd4009802b0f95 0x2e04010402b8f96))) (q (q (w 0xac0078115006a 0x204c2fc80568043 0x18ec3b386bb1032 0x3f407b8acd11be) (w 0x145401a84131036 0x1c01080130a52 0x1f2c0158035001e 0x17ac17d80268027)) (q (w 0x2c4c8851908d6 0x40407e819b1016 0x237c3ac80ef01ee 0x2b345ae85150cca) (w 0x862ba80350e7e 0x84294800b0049 0x1c43b80128017 0x614405402180ce))))) (q (q (q (q (w 0x240ca8baf0042 0x4c0058067006a 0x84c2e54025800e 0x9d413883830602) (w 0x204c1e185950afa 0x2b3435d80671696 0x1c944a1863b0e9a 0x240ca8815006a)) (q (w 0x206c01a800b004a 0x26003800f0026 0x1eca005c0eb1015 0x2b0c3c1884f0bf2) (w 0x11ac1f9866f0a32 0x18a44c888b10402 0x40440587490736 0xd428a80ef01e2))) (q (q (w 0x1c00780130012 0x126c23a880c804b 0x2ebc010837f1016 0x1bf44558195010e) (w 0x4c004873f003e 0x940358067000e 0x86421c401f806a 0x2ada010cb49153e)) (q (w 0x4040054025806e 0x19c01280111016 0x40400780090a2a 0x7c29480211016) (w 0x1f2c01a80070026 0x5a440d40078fca 0xbc00340099032 0x12340648062800f)))) (q (q (q (w 0x13bc1e180430712 0x203c0bd843b15ea 0x131422c80150ef6 0x1bac57e800b8272) (w 0x40401a80a70e7e 0x2e040c2800708b2 0x116408080351012 0x3e3f28815000e)) (q (w 0x2e0440a800b11b5 0x1cfc37586651012 0x1c22c87e50202 0x46c0b3400b806a) (w 0x136400384591032 0x2e00787e50016 0x5400580af16b9 0x2e00384590fca))) (q (q (w 0x284a007c2b5000d 0x1bf43f28101002a 0x1c009c4590e7e 0x36401e8528803f) (w 0x542ae8afd182a 0x2632010c007022e 0x155c39886910862 0x241d6831508de)) (q (w 0x203c36c84cb1646 0x206408d87a7182e 0x18ec37e87670042 0x2024007881b0e7e) (w 0x1704295800708b2 0x1c3f2800b0026 0x4045c080a68013 0xd400384590fca)))))))) (q (q (q (q (q (q (q (w 0xbc00480010272 0x2e531877a8013 0x30b4017852907e1 0xf94005839308aa) (w 0x2dd40048035038e 0x2004c0070ef6 0x1dec00c8009005e 0x1c0b88001800e)) (q (w 0x132000c00109ba 0x400f4007811a 0x2d945e94001805e 0x161f88873000a) (w 0x601c80010f95 0x2600082ef0151 0x2e00084e90279 0x1144501856314cd))) (q (q (w 0x20c566400f809e 0x7200fc0f10027 0x20243f287cb01e2 0x72010c3650f4e) (w 0x763f288090efa 0xb8437e846b0ded 0x206400087a70e7e 0x1f943d18c5f194e)) (q (w 0x7400a8459027a 0xbc3e580210002 0x1c9c052401d8072 0x2f02010c4d10d76) (w 0x121441c849f1586 0x101a012c001100a 0x40128a1d0096 0x15243b68624804b)))) (q (q (q (w 0x204440c80f10106 0xd422587cb0fca 0x329c3d38001005e 0x740178815004a) (w 0x20540da880e804b 0x3b2013c7cb0f4e 0x7ac095402b8002 0x1f9440a88111032)) (q (w 0x9c58080378f4e 0xbc01a80251016 0x30f2012c01d0056 0x16a453888e100a2) (w 0x19bc18440278002 0x1c32013c02b004e 0x7401280270076 0x203c0788144804b))) (q (q (w 0xbc3e587a70fca 0x3434013c01d0736 0x1f9400f88108077 0xbc01a87cb0f4e) (w 0xee01d801f8002 0x1f2c3f28193101d 0xbc01d87a3005e 0x9400e805b003a)) (q (w 0x2c1b24025803e 0x8540c4400b804a 0x1f94407881b01e2 0xd2403387cb0f4e) (w 0x2c00e802f0956 0xee29186e0804b 0x1eea01ecafd156d 0x205404f81b50132))))) (q (q (q (q (w 0x19fc01787cb0f4e 0x94405803d159a 0x19c5e88046804b 0x1e9c4b78515101e) (w 0x18a42ae87a30f96 0xbc01a80250dea 0x7c0058001003a 0x25642b583fa8017)) (q (w 0x1f94078839b004e 0x743e587a7005e 0x94016880a804b 0xbc3f2800b1032) (w 0x1f92005c01f0f4e 0x20643d3802f005a 0x2c22c8365035a 0xa4c03388ca803f))) (q (q (w 0x1a843c380110d72 0x7c408803703d6 0x1f9422c80350f4e 0x6b440c801d005e) (w 0x2e01c800b06ca 0x4600080130069 0x3a009c4b30015 0x261c009873d0076)) (q (w 0x4291802f006a 0x20440808010801f 0x2e0402240118fca 0x7600080928027) (w 0x4e3f280131021 0x4c02282791015 0xd43f288110022 0x305c00540118aea)))) (q (q (q (w 0x4200fcab70027 0x2adc000801f03f2 0x2a008c02f0f96 0x243ce401f826e) (w 0x4f2004c80f0056 0xad4008402589c6 0xae46a8624804f 0x1d433f8147033d)) (q (w 0x1484299809b0e5a 0xc4c18a865f0e42 0x21842488b22805b 0x1a943b486f910a2) (w 0x68413d84450882 0xac000802d052a 0x40401a81eb0a92 0x14cc47e8b22805b))) (q (q (w 0x1c84633852108ee 0xc54000865f03ae 0xd40f5802b0626 0x13fc43f402b8202) (w 0x2ec42e7825507f2 0x1c401582951872 0x4042a4802d00ee 0x2044013880d006a)) (q (w 0x11642ba880f0012 0x205400f88190c5a 0x44000813d00d2 0x1d12004c7cb0fca) (w 0x7e00081e10616 0x83c16e829500e9 0x7c604830304f6 0x40400080a7028e)))))) (q (q (q (q (q (w 0x34644648b5d115a 0x2a6c0e9401f806a 0x7c03381911092 0x203439288ef011e) (w 0x2dd40008815001e 0x4400484590fca 0x40e7400f803a 0x3e008800f002a)) (q (w 0x10c421a838913c1 0xb144c686d90b6e 0x7622c81011012 0x32ec37680210dcd) (w 0xd44048b8119d6 0x20444078459002a 0x8600081b8803f 0x264c2f985f706a5))) (q (q (w 0x1dc038846b08ee 0xc0cf822103a6 0x302418182ab05ba 0x2d743328709115a) (w 0x1034010880d112a 0x2440d8575003e 0x20440f584590202 0xd400887e5001e)) (q (w 0x11344e740038002 0xc40a8a750186 0x116408080150016 0xe00780110fca) (w 0x1f9440780090501 0x89c1e189a68013 0x21b413e88af121e 0x1bfc37d88df0dd2)))) (q (q (q (w 0x116440480911702 0xd400887e503d6 0xc4c0338016803f 0x22b41bf8c090856) (w 0x7c22d8b5d0db2 0xc40c80090b82 0xd4007881103d6 0x11643f28b75015a)) (q (w 0x2a001c7cb0022 0xbc001800995d6 0xe0008011027a 0x15740638031122d) (w 0x8d2007c00b0002 0x427180230a4a 0x25c4074011802a 0xfc200bc63b0e1e))) (q (q (w 0x108c04689850a32 0x5c0e38a4b0786 0x2dd4409800f102a 0x4439289431036) (w 0x2adc3f28001027a 0x17d200fc003006a 0x7ac18182ab055a 0x40400f85251022)) (q (w 0x45ae86f9115a 0x11643f28003006a 0x89c051401f956e 0x6e2f8801b0a32) (w 0x14c006829900b9 0xd1c2fb80650036 0x5c2978379000e 0x2dd4409800f102a))))) (q (q (q (q (w 0x206c00f87251286 0x409e87e50022 0x1e4078ab70006 0x38c07486a709ed) (w 0x17c42fa89810bee 0x20440f583030556 0x7c40680070a4a 0x4440d8b5d115a)) (q (w 0x540d5800b101e 0xc01a8b75027a 0x1f9422c81010002 0x2ada003c7cb156e) (w 0x1bc2006c001004a 0x197c39a86dd0c06 0x20cc4c28d250456 0x14ac17086c30a32))) (q (q (w 0x18ec3b38001006a 0x17d40f58054801f 0x3c008c5251022 0x298c1e1898d0752) (w 0x203c591846b09ae 0x40400388191026 0x1be445687251286 0x1f94001803516ba)) (q (w 0x409e801908b2 0x3655b800d1036 0x20cc38e83d10ec1 0x7a42a1892b0a8e) (w 0x18ec3b3803503c2 0x8ac4db40158002 0x541818075052a 0x205404780050a32)))) (q (q (q (w 0x1b641bf88ad1026 0x34406846d08ee 0x11ac1708313062a 0x45ae86f91646) (w 0x11640808003006a 0x2adc00388190fca 0x4455b862d00d2 0x22b40808b2308d6)) (q (w 0xc01a8b5d0df2 0x455b84590fca 0x10941e1800e800b 0x250c0808813003a) (w 0x26341d5842f0e4a 0x1440d800d101a 0x2c8c23586d906fe 0x1be40038819101e))) (q (q (w 0x1f9422c800316ba 0x86c0194003956e 0xc0c40a83130052 0x20440f581331812) (w 0x203c59184770006 0x40400388190002 0xd45ae86f9115a 0x3440684590fca)) (q (w 0x1f2c55b80051036 0x12b40054003805e 0x1e4c0808672800b 0xa003c80b0fca) (w 0x14001400d8026 0x19c05b8b80800b 0x1c16389a303a2 0x1cfc33280051016))))))) (q (w 0x2c01a87e5101a 0x163e5800d0006 0x400280090279 0x1c802f0006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h108 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z966 u81 81),(R u98 Z1938 98),Z2972⟩,⟨Z323,(R u95 Z1157 95),Z2102,Z3469⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),(R u63 Z2396 63),Z3733⟩,⟨(R u110 Z701 110),Z1751,Z2732,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4108,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),Z1991,(R Z3093 u59 59)⟩,⟨Z346,Z1218,(R u108 Z2200 108),Z3536⟩,⟨Z562,Z1428,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3774⟩,⟨Z761,Z1792,Z2768,Z3919⟩⟩,⟨⟨(R u1 Z211 1),Z1064,Z2025,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z402,(R Z1260 u17 17),(R u108 (R Z2273 u106 106) 108),Z3586⟩,⟨Z626,Z1478,(R (R Z2642 u119 119) u123 123),Z3809⟩,⟨(R Z798 u32 32),(R u98 Z1841 98),Z2859,Z3952⟩⟩,⟨⟨Z287,(R u82 Z1107 82),Z2053,Z3333⟩,⟨(R u65 Z449 65),(R u18 Z1299 18),(R u110 Z2364 110),Z3661⟩,⟨Z653,Z1545,Z2680,Z3848⟩,⟨Z917,Z1887,Z2922,(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4067 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),(R u110 (R u98 Z1948 98) 110),(R Z2990 u50 50)⟩,⟨Z331,(R u95 Z1163 95),(R (R Z2111 u97 97) u106 106),Z3473⟩,⟨Z542,Z1381,(R u63 Z2402 63),Z3739⟩,⟨(R u110 Z713 110),Z1764,(R (R Z2748 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R (R Z2008 u111 111) u119 119),(R u108 Z3113 108)⟩,⟨Z351,(R Z1230 u96 96),(R u108 Z2254 108),Z3543⟩,⟨Z571,(R Z1441 u96 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3789⟩,⟨(R Z772 u111 111),Z1799,Z2781,Z3929⟩⟩,⟨⟨(R u65 Z231 65),(R Z1072 u81 81),Z2033,(R u63 Z3269 63)⟩,⟨Z406,Z1271,(R (R Z2299 u46 46) u61 61),Z3596⟩,⟨Z632,Z1506,Z2652,Z3817⟩,⟨Z808,Z1860,(R Z2880 u55 55),Z3965⟩⟩,⟨⟨Z306,(R u82 Z1120 82),Z2059,Z3341⟩,⟨Z486,(R u82 Z1319 82),(R u110 Z2371 110),Z3684⟩,⟨Z658,(R u127 (R u95 Z1594 95) 127),Z2690,Z3860⟩,⟨Z934,Z1894,(R (R Z2935 u59 59) u61 61),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4073 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),Z1962,Z2998⟩,⟨Z335,(R Z1178 u119 119),(R u34 Z2125 34),Z3493⟩,⟨Z547,Z1397,(R Z2459 u46 46),Z3759⟩,⟨Z726,Z1777,(R (R Z2752 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,Z1038,Z2013,(R (R Z3198 u46 46) u61 61)⟩,⟨Z359,Z1242,(R u108 Z2258 108),Z3560⟩,⟨(R u108 Z600 108),Z1455,(R (R Z2615 u55 55) u59 59),Z3794⟩,⟨Z781,(R u98 Z1826 98),Z2788,Z3936⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1077 18),Z2042,Z3318⟩,⟨(R u1 Z423 1),Z1280,(R u110 Z2309 110),Z3620⟩,⟨Z638,Z1510,Z2656,Z3830⟩,⟨Z821,Z1872,Z2897,Z3971⟩⟩,⟨⟨Z314,Z1132,Z2070,Z3445⟩,⟨Z518,(R u82 Z1329 82),(R u110 (R Z2378 u106 106) 110),Z3697⟩,⟨Z665,(R u127 (R u95 Z1599 95) 127),(R Z2697 u114 114),Z3868⟩,⟨(R Z941 u17 17),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4077 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),(R Z1982 u55 55),(R (R Z3017 u106 106) u114 114)⟩,⟨Z342,Z1192,(R (R Z2193 u44 44) u59 59),Z3500⟩,⟨Z556,(R Z1415 u32 32),Z2488,Z3764⟩,⟨(R Z747 u31 31),Z1781,Z2757,Z3909⟩⟩,⟨⟨Z194,Z1053,Z2018,(R u110 Z3220 110)⟩,⟨Z373,Z1251,(R u108 Z2268 108),Z3577⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2623,Z3803⟩,⟨Z788,(R u108 (R u98 Z1836 98) 108),Z2795,Z3945⟩⟩,⟨⟨Z275,(R u18 Z1089 18),Z2046,Z3324⟩,⟨(R u65 Z440 65),(R Z1286 u81 81),(R u110 Z2357 110),Z3637⟩,⟨Z648,Z1533,(R Z2671 u50 50),Z3837⟩,⟨(R u82 Z906 82),Z1880,(R (R Z2910 u119 119) u128 128),Z3977⟩⟩,⟨⟨Z318,(R (R Z1153 u31 31) u55 55),Z2080,Z3463⟩,⟨Z525,Z1349,(R u63 Z2388 63),Z3719⟩,⟨Z670,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2721 u55 55) u61 61),Z3878⟩,⟨Z961,(R u34 Z1917 34),Z2966,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z967 u81 81),(R u110 (R u98 Z1942 98) 110),Z2977⟩,⟨Z328,Z1158,Z2103,Z3470⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),(R u63 Z2398 63),Z3735⟩,⟨(R u110 Z704 110),Z1752,Z2736,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),Z1997,(R (R Z3094 u44 44) u59 59)⟩,⟨Z347,Z1224,(R u108 Z2205 108),Z3538⟩,⟨Z563,Z1429,Z2525,Z3784⟩,⟨(R u95 Z762 95),(R Z1794 u97 97),(R Z2776 u50 50),Z3923⟩⟩,⟨⟨(R u1 Z212 1),Z1065,Z2026,(R u63 Z3265 63)⟩,⟨Z403,Z1265,(R u108 (R Z2275 u106 106) 108),Z3589⟩,⟨Z628,(R u95 Z1484 95),(R (R Z2645 u119 119) u123 123),Z3810⟩,⟨(R Z803 u32 32),Z1852,Z2872,Z3955⟩⟩,⟨⟨Z288,(R u82 Z1109 82),Z2054,Z3335⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),(R u110 Z2365 110),Z3670⟩,⟨Z654,Z1546,Z2681,Z3849⟩,⟨Z922,Z1888,Z2932,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4068 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z972 18),(R u110 (R u98 Z1949 98) 110),(R Z2991 u50 50)⟩,⟨Z332,(R u95 Z1166 95),(R (R Z2112 u97 97) u106 106),Z3488⟩,⟨Z543,(R u95 Z1384 95),Z2435,Z3741⟩,⟨Z718,Z1765,(R Z2749 u119 119),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R (R Z2009 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨Z352,Z1235,(R u108 Z2255 108),Z3547⟩,⟨(R Z590 u44 44),Z1447,Z2594,Z3791⟩,⟨Z777,(R u34 Z1800 34),Z2782,Z3930⟩⟩,⟨⟨(R u65 Z232 65),(R Z1074 u81 81),Z2039,(R u63 Z3270 63)⟩,⟨(R u1 Z417 1),Z1273,(R (R Z2300 u46 46) u61 61),Z3601⟩,⟨Z633,Z1507,Z2653,Z3823⟩,⟨Z812,Z1866,(R Z2881 u55 55),(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨Z308,(R u82 Z1121 82),Z2064,Z3384⟩,⟨Z497,(R u82 Z1322 82),(R u110 Z2375 110),Z3686⟩,⟨Z659,(R u127 (R u95 Z1595 95) 127),Z2691,Z3861⟩,⟨Z935,Z1898,(R (R Z2938 u59 59) u61 61),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4074 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),Z1965,Z3004⟩,⟨Z336,Z1182,Z2170,Z3495⟩,⟨Z548,Z1398,(R Z2460 u44 44),Z3761⟩,⟨Z729,Z1778,Z2753,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z184,Z4158,Z184,Z184⟩,Z1039,Z2014,(R Z3199 u61 61)⟩,⟨Z361,Z1245,(R u108 Z2259 108),Z3572⟩,⟨(R u108 Z606 108),Z1464,(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨Z782,(R u108 (R u98 Z1827 98) 108),Z2789,Z3938⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1081 18),Z2043,Z3319⟩,⟨(R u1 Z424 1),(R Z1282 u81 81),(R u110 Z2311 110),Z3632⟩,⟨Z643,Z1519,Z2664,Z3831⟩,⟨(R Z826 u96 96),(R Z1874 u33 33),(R (R Z2906 u119 119) u128 128),Z3972⟩⟩,⟨⟨Z315,Z1135,Z2074,Z3458⟩,⟨Z519,Z1341,(R u110 (R Z2380 u106 106) 110),Z3706⟩,⟨Z667,(R (R u95 Z1600 95) u96 96),(R Z2699 u114 114),Z3873⟩,⟨Z950,Z1905,(R (R Z2961 u123 123) u125 125),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4078 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),(R Z1983 u55 55),Z3071⟩,⟨Z343,(R Z1208 u32 32),(R (R Z2195 u44 44) u59 59),Z3505⟩,⟨Z557,(R Z1420 u32 32),Z2499,Z3765⟩,⟨(R Z748 u31 31),Z1789,Z2761,Z3912⟩⟩,⟨⟨(R u1 Z205 1),Z1057,Z2019,(R u110 Z3223 110)⟩,⟨Z385,Z1254,(R u108 Z2269 108),Z3579⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),Z2630,Z3805⟩,⟨Z790,(R u98 Z1837 98),(R Z2802 u114 114),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨Z276,(R u18 Z1094 18),Z2047,Z3325⟩,⟨(R u65 Z443 65),Z1288,(R u110 Z2358 110),Z3639⟩,⟨Z650,Z1534,(R Z2673 u50 50),Z3840⟩,⟨(R u82 Z907 82),Z1881,(R Z2911 u128 128),Z3979⟩⟩,⟨⟨Z319,(R (R Z1154 u31 31) u55 55),Z2083,Z3464⟩,⟨Z528,Z1355,(R u63 Z2390 63),Z3721⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨Z962,(R u98 Z1932 98),Z2968,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z969 u81 81),(R u98 Z1943 98),Z2978⟩,⟨Z329,(R u95 Z1160 95),Z2106,Z3471⟩,⟨Z539,(R u95 Z1368 95),(R u63 Z2399 63),Z3737⟩,⟨(R u110 Z706 110),Z1754,Z2745,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R (R Z2005 u111 111) u119 119),(R (R Z3096 u44 44) u59 59)⟩,⟨Z349,Z1227,Z2211,Z3539⟩,⟨Z564,Z1430,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3786⟩,⟨(R u95 Z764 95),(R Z1795 u97 97),(R Z2778 u50 50),Z3924⟩⟩,⟨⟨(R u65 Z225 65),Z1069,Z2028,(R u63 Z3266 63)⟩,⟨Z404,Z1267,Z2276,Z3591⟩,⟨Z630,(R Z1498 u125 125),(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨Z804,Z1854,Z2875,Z3956⟩⟩,⟨⟨Z289,(R u82 Z1113 82),Z2056,Z3337⟩,⟨(R u65 Z452 65),(R u18 Z1306 18),(R u110 Z2369 110),Z3680⟩,⟨Z656,(R Z1547 u96 96),Z2682,Z3854⟩,⟨Z924,Z1892,(R (R Z2933 u59 59) u61 61),(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4069 u32 32) u96 96),Z88,Z88⟩,(R u18 Z974 18),Z1958,Z2992⟩,⟨Z333,(R u95 Z1169 95),(R (R Z2114 u97 97) u106 106),Z3489⟩,⟨Z545,(R Z1391 u123 123),(R (R Z2456 u44 44) u46 46),Z3756⟩,⟨Z724,Z1766,(R (R Z2750 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,Z1032,(R (R Z2010 u111 111) u119 119),Z3177⟩,⟨Z353,Z1236,(R u108 Z2256 108),Z3553⟩,⟨(R u108 Z595 108),Z1452,Z2598,Z3792⟩,⟨Z778,(R u34 Z1802 34),Z2783,Z3931⟩⟩,⟨⟨(R u65 Z233 65),(R Z1075 u81 81),Z2040,(R u63 Z3272 63)⟩,⟨(R u1 Z420 1),Z1274,(R Z2302 u61 61),Z3603⟩,⟨Z634,Z1508,Z2654,Z3826⟩,⟨Z814,Z1867,(R Z2883 u55 55),Z3969⟩⟩,⟨⟨Z309,Z1126,Z2065,Z3385⟩,⟨(R (R Z509 u66 66) u106 106),(R u82 Z1323 82),(R u110 (R Z2376 u106 106) 110),Z3688⟩,⟨Z663,(R u127 (R u95 Z1597 95) 127),Z2692,Z3864⟩,⟨Z936,(R Z1899 u97 97),Z2947,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4075 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z997 82),Z1971,(R (R Z3015 u106 106) u114 114)⟩,⟨Z340,Z1186,Z2185,Z3496⟩,⟨Z551,Z1403,(R u110 (R u108 Z2472 108) 110),Z3762⟩,⟨Z735,Z1779,Z2755,Z3906⟩⟩,⟨⟨Z185,Z1043,Z2016,(R (R Z3200 u46 46) u61 61)⟩,⟨Z362,Z1247,(R u108 Z2266 108),Z3574⟩,⟨(R u108 Z609 108),(R (R Z1469 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨Z784,(R u98 Z1828 98),Z2793,Z3939⟩⟩,⟨⟨Z244,(R u18 Z1083 18),Z2044,Z3321⟩,⟨(R u1 Z426 1),(R Z1283 u81 81),Z2320,Z3633⟩,⟨Z645,(R Z1526 u32 32),Z2665,Z3832⟩,⟨(R u18 Z890 18),(R Z1875 u33 33),(R (R Z2907 u119 119) u128 128),Z3975⟩⟩,⟨⟨Z316,Z1141,Z2076,Z3460⟩,⟨Z522,Z1343,(R u110 (R Z2381 u106 106) 110),Z3716⟩,⟨Z668,(R u34 Z1719 34),Z2700,Z3874⟩,⟨Z951,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),(R Z1984 u55 55),Z3086⟩,⟨Z344,Z1212,(R Z2196 u59 59),Z3524⟩,⟨Z558,Z1423,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3769⟩,⟨(R Z749 u31 31),Z1790,Z2762,Z3916⟩⟩,⟨⟨(R u1 Z206 1),Z1058,Z2020,(R (R Z3225 u125 125) u128 128)⟩,⟨Z400,(R Z1256 u17 17),(R u108 (R Z2270 u106 106) 108),Z3582⟩,⟨Z622,(R u95 Z1474 95),Z2636,Z3806⟩,⟨Z792,(R u108 (R u98 Z1839 98) 108),(R Z2804 u114 114),Z3949⟩⟩,⟨⟨Z277,Z1100,Z2051,Z3327⟩,⟨(R u65 Z446 65),(R u18 Z1290 18),(R u110 Z2359 110),Z3641⟩,⟨Z651,Z1535,Z2678,Z3845⟩,⟨(R u82 Z910 82),Z1882,Z2912,Z3980⟩⟩,⟨⟨Z320,(R (R Z1155 u31 31) u55 55),(R Z2086 u33 33),Z3465⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),(R u63 Z2392 63),Z3722⟩,⟨Z674,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨Z963,(R u110 (R u98 Z1936 98) 110),Z2969,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u98 Z1944 98),(R Z2989 u50 50)⟩,⟨Z330,Z1161,Z2109,Z3472⟩,⟨Z541,(R u95 Z1378 95),(R u63 Z2401 63),Z3738⟩,⟨(R u110 Z712 110),Z1763,(R (R Z2747 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R Z2006 u111 111),(R u108 Z3111 108)⟩,⟨Z350,(R Z1229 u96 96),(R (R Z2222 u111 111) u123 123),Z3540⟩,⟨Z565,Z1436,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3787⟩,⟨(R u95 Z767 95),(R Z1796 u97 97),(R Z2779 u50 50),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1070 u81 81),Z2031,(R u63 Z3267 63)⟩,⟨Z405,Z1268,(R (R Z2297 u46 46) u61 61),Z3595⟩,⟨Z631,Z1500,Z2647,Z3816⟩,⟨Z805,Z1855,Z2878,Z3964⟩⟩,⟨⟨Z300,(R u82 Z1115 82),Z2057,Z3339⟩,⟨Z455,(R u82 Z1316 82),(R u110 Z2370 110),Z3683⟩,⟨Z657,(R u127 (R u95 Z1592 95) 127),Z2683,Z3858⟩,⟨Z926,Z1893,(R (R Z2934 u59 59) u61 61),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4070 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),Z1959,Z2995⟩,⟨Z334,(R u95 Z1172 95),(R (R Z2115 u97 97) u106 106),Z3491⟩,⟨Z546,Z1394,(R (R Z2458 u44 44) u46 46),Z3758⟩,⟨Z725,(R Z1768 u33 33),(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨Z172,Z4137,Z172,Z172⟩,Z1037,Z2011,Z3195⟩,⟨Z357,Z1239,(R u108 Z2257 108),Z3559⟩,⟨(R u108 Z598 108),Z1453,Z2604,Z3793⟩,⟨Z779,(R u34 Z1811 34),Z2787,Z3934⟩⟩,⟨⟨(R u65 Z237 65),Z1076,Z2041,Z3317⟩,⟨(R u1 Z421 1),Z1277,(R u110 Z2307 110),Z3613⟩,⟨Z637,Z1509,Z2655,Z3829⟩,⟨Z818,Z1868,(R Z2884 u55 55),Z3970⟩⟩,⟨⟨Z310,Z1129,Z2067,Z3432⟩,⟨Z512,(R u82 Z1325 82),(R u110 (R Z2377 u106 106) 110),Z3691⟩,⟨Z664,(R u127 (R u95 Z1598 95) 127),(R Z2696 u114 114),Z3866⟩,⟨(R Z940 u17 17),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4076 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),(R Z1979 u55 55),(R (R Z3016 u106 106) u114 114)⟩,⟨Z341,Z1189,(R (R Z2191 u44 44) u59 59),Z3498⟩,⟨Z554,Z1404,(R u110 (R u108 Z2474 108) 110),Z3763⟩,⟨Z746,Z1780,Z2756,Z3908⟩⟩,⟨⟨(R Z191 u66 66),(R Z1048 u17 17),Z2017,(R (R Z3201 u46 46) u61 61)⟩,⟨Z363,Z1248,(R u108 Z2267 108),Z3575⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨Z786,(R u98 Z1829 98),Z2794,Z3940⟩⟩,⟨⟨Z262,(R u18 Z1087 18),Z2045,Z3323⟩,⟨(R u65 Z437 65),(R Z1285 u81 81),(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z646,Z1532,(R Z2670 u50 50),Z3835⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1877 u33 33),(R (R Z2909 u119 119) u128 128),Z3976⟩⟩,⟨⟨Z317,(R (R Z1151 u31 31) u55 55),Z2077,Z3462⟩,⟨Z524,Z1344,(R u63 Z2385 63),Z3718⟩,⟨Z669,(R u34 Z1720 34),Z2710,Z3875⟩,⟨Z952,(R u34 Z1911 34),Z2965,(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),Z1988,(R (R Z3092 u44 44) u59 59)⟩,⟨Z345,Z1215,(R u108 Z2198 108),Z3531⟩,⟨Z561,Z1424,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3773⟩,⟨(R Z750 u31 31),Z1791,Z2767,Z3918⟩⟩,⟨⟨(R u1 Z207 1),Z1059,Z2021,(R u63 Z3235 63)⟩,⟨Z401,(R Z1259 u17 17),(R u108 (R Z2271 u106 106) 108),Z3585⟩,⟨Z624,(R u95 Z1475 95),(R (R Z2641 u119 119) u123 123),Z3808⟩,⟨Z795,(R u108 (R u98 Z1840 98) 108),(R Z2805 u114 114),Z3951⟩⟩,⟨⟨Z282,(R u82 Z1103 82),Z2052,Z3328⟩,⟨(R u65 Z447 65),(R u18 Z1293 18),(R u110 Z2363 110),Z3651⟩,⟨Z652,Z1536,Z2679,Z3847⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,Z2921,Z4017⟩⟩,⟨⟨Z322,Z1156,(R Z2088 u33 33),Z3467⟩,⟨Z530,(R (R Z1364 u31 31) u59 59),(R u63 Z2394 63),Z3724⟩,⟨(R Z695 u46 46),Z1746,(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R Z964 u81 81),(R u98 Z1937 98),Z2971,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
