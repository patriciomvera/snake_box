import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2521449 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12215091228) (lf 90119) (lf 90119)) (lf 53330676293657) (lf 1876181) (lf 9150666052578913616040)) (node (node (lf 9887797121271134789642) (lf 11677769774) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1384615) (lf 15906513101) (lf 13724936101521842143284)) (node (node (lf 82814444134824463330082835) (lf 128657491050586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 7852466261) (lf 3178789)) (node (lf 102815008792731) (lf 1116998272919437480) (lf 68725987057741) (lf 3457387))) (node (node (node (lf 4765048839) (lf 12215107614) (lf 4765048839) (lf 4765048839)) (lf 123705863938193) (lf 7047028807) (lf 68727060930667)) (node (node (lf 43433863553039) (lf 15704965226) (lf 43433863553039) (lf 43433863553039)) (lf 90068884478223274941366282) (lf 936862535504150670) (lf 1925307)) (node (node (lf 99516339658901) (lf 2031717) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 14161600663) (lf 3391803)) (node (lf 1286173) (lf 1548349) (lf 139103322218653) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 1490979) (lf 40133852274697) (lf 40133852274697)) (lf 434211) (lf 15638012041) (lf 139104127393965)) (node (node (lf 96217938911371) (lf 12885450816) (lf 96217938911371) (lf 96217938911371)) (lf 7315365933) (lf 123709085573325) (lf 3195139)) (node (lf 10671546515) (lf 102816485367955) (lf 15101272217) (lf 3162439)) (node (lf 17044242358287) (lf 106115557073053) (lf 1013430876934635680) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 1884323) (lf 2885804043) (lf 2885804043)) (lf 100617059377319) (lf 129206509461643) (lf 132506990739632)) (node (node (lf 114908697059465) (lf 16107044931) (lf 114908697059465) (lf 114908697059465)) (lf 1360113478899417102) (lf 8855446076609906966728) (lf 3522833)) (node (lf 14563877013) (lf 12282405017) (lf 1558295504352788506) (lf 3539291)) (node (lf 35736342749213) (lf 12953559201) (lf 1044962122311188646) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 1468213065706651654) (lf 1630362445917470762)) (node (node (lf 112710479093899) (lf 131953073193006) (lf 112710479093899) (lf 112710479093899)) (lf 11879653513) (lf 15906480269) (lf 1135043461982748852)) (node (node (lf 14161191059) (lf 15033213024) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 16443416787) (lf 3162407)) (node (lf 102814874558603) (lf 32439015923739) (lf 123709890977997) (lf 3309933))) (node (node (node (lf 13355786375) (lf 113260301500446) (lf 13355786375) (lf 13355786375)) (lf 7084274890716363292816) (lf 5973286921) (lf 68727060930605)) (node (node (lf 43432789794823) (lf 105565599039546) (lf 43432789794823) (lf 43432789794823)) (lf 129204361732267) (lf 1712209) (lf 68726792364093)) (node (node (lf 1237015) (lf 15705358442) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 118761350283414) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 68723570860085) (lf 9298154428528259072156) (lf 3473789))) (node (node (node (lf 110511187370119) (lf 12885426211) (lf 110511187370119) (lf 110511187370119)) (lf 1384611) (lf 58829979639883) (lf 9298226494919463764140)) (node (node (lf 113810124955783) (lf 12885729344) (lf 113810124955783) (lf 113810124955783)) (lf 11611234445) (lf 132505178595529) (lf 3350935)) (node (lf 12282224791) (lf 837769598262853778) (lf 136904298930389) (lf 3162443)) (node (lf 1288046537603203086) (lf 139100905906333) (lf 860261) (lf 15369109520))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (lf 127005875364007) (lf 1053962173398212746) (lf 958563)) (node (node (lf 114910844559497) (lf 123159127523406) (lf 114910844559497) (lf 114910844559497)) (lf 97318524510351) (lf 8855446076609906933904) (lf 3424537)) (node (lf 1269787) (lf 16711688375) (lf 14698569931) (lf 3408225)) (node (lf 53328528793625) (lf 614467) (lf 62129453998121) (lf 119856968712216)))) (node (node (node (node (lf 1335443) (lf 15369207836) (lf 1335443) (lf 1335443)) (lf 123705863954585) (lf 13490512007) (lf 130307900334251)) (node (node (lf 112711552868493) (lf 12886392896) (lf 112711552868493) (lf 112711552868493)) (lf 15637749897) (lf 1504246261309063182) (lf 16712114409)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 97318524526737) (lf 14564368533) (lf 3309867)) (node (lf 120407194820755) (lf 1414162721943142426) (lf 121510733455517) (lf 3482023))) (node (node (node (lf 11208417415) (lf 15369224222) (lf 11208417415) (lf 11208417415)) (lf 319523) (lf 14564270279) (lf 139104396091627)) (node (node (lf 96216999387275) (lf 123157785346106) (lf 96216999387275) (lf 96216999387275)) (lf 129205167055019) (lf 62127843434569) (lf 1711436585126035516)) (node (node (lf 87421443301523) (lf 131957099724906) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320616) (lf 53332287332377) (lf 3506497)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 1585320401323098144) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 13825761358) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482921) (lf 99740291179273090748661770) (lf 1657386792527921200)) (node (node (lf 7600770206283894702214) (lf 131954281152576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906250925) (lf 132505178595473) (lf 3383707)) (node (lf 48929945346057) (lf 1482901) (lf 136904298930329) (lf 3457359)) (node (lf 720663361889681550) (lf 9298023808193998979228) (lf 1908965) (lf 16644177936))) (node (node (node (lf 10403045515) (lf 16912769148) (lf 10403045515) (lf 10403045515)) (lf 8486285992611741450374) (lf 5436448781) (lf 811091)) (node (node (lf 7674638247921714299016) (lf 128656685744206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 792729753094504590) (lf 6107586579) (lf 3490077)) (node (lf 32437673615379) (lf 12953493657) (lf 53332555817045) (lf 3514795)) (node (lf 18143888220177) (lf 630851) (lf 132506789404841) (lf 128653061865496)))) (node (node (node (node (lf 1543626759) (lf 16644276252) (lf 1543626759) (lf 1543626759)) (lf 88521223381137) (lf 15503777927) (lf 15772442827)) (node (node (lf 1171471) (lf 15033876576) (lf 1171471) (lf 1171471)) (lf 32438747488267) (lf 114912858300559) (lf 2072811)) (node (node (lf 1220629) (lf 1884389) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 9003002018649834406036) (lf 3457327)) (node (lf 120409073868947) (lf 12550824107) (lf 139103322218709) (lf 3228021))) (node (node (node (lf 1122313) (lf 16644292638) (lf 1122313) (lf 1122313)) (lf 1400995) (lf 15638077641) (lf 130307900154029)) (node (node (lf 113809185431687) (lf 128655343566906) (lf 113809185431687) (lf 113809185431687)) (lf 8633913990596238000266) (lf 62128917192781) (lf 16980484285)) (node (node (lf 10671562903) (lf 138554572243056) (lf 10671562903) (lf 10671562903)) (lf 1466419) (lf 16711885013) (lf 3195205)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 123709823844560) (lf 95667175669776))) (node (node (node (lf 1812045835) (lf 15033720928) (lf 1812045835) (lf 1812045835)) (lf 1876149) (lf 113813212455051) (lf 132507057856689)) (node (node (lf 82209907429036952849072140) (lf 14630469699) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8707709976289488486540) (lf 132506252353737) (lf 3244301)) (node (lf 10268893333) (lf 12282388631) (lf 50033349713947) (lf 3359067)) (node (lf 87421510402190) (lf 175926223011872) (lf 128108608643239) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 11677491246) (lf 13624369291) (lf 13624369291)) (lf 7046766631) (lf 14832738507) (lf 1666395640378834994)) (node (node (lf 1204243) (lf 123159932829786) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 14698569875) (lf 3440927)) (node (lf 50031738740763) (lf 16711688361) (lf 51133398229021) (lf 3309929)) (node (lf 53328528777233) (lf 1745097) (lf 136905372803241) (lf 86871887822876))))) (node (node (node (node (node (lf 548871) (lf 102265050841116) (lf 548871) (lf 548871)) (lf 53330676293649) (lf 125358554317000) (lf 1925227)) (node (node (lf 86321394720907) (lf 15369355310) (lf 86321394720907) (lf 86321394720907)) (lf 11342766217) (lf 14027432077) (lf 139104933028053)) (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 7852433429) (lf 3227941)) (node (lf 120407194837147) (lf 1116992775226982552) (lf 68725987057693) (lf 3506539))) (node (node (node (lf 9597689991) (lf 102265185058846) (lf 9597689991) (lf 9597689991)) (lf 123708011454621) (lf 4899528713) (lf 62129722712141)) (node (node (lf 25840603750411) (lf 16107618416) (lf 25840603750411) (lf 25840603750411)) (lf 90068884532266470469812234) (lf 114363102478478) (lf 1794235)) (node (node (lf 117108525703317) (lf 2031845) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 14497235142) (lf 3506491)) (node (lf 33537051025421) (lf 35738222026805) (lf 139103053717661) (lf 3375485))) (node (node (node (lf 9740205152083657170950) (lf 1491107) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 368681) (lf 8560262142083443769480) (lf 9298240007368016167116)) (node (node (lf 113810124955787) (lf 113262583201856) (lf 113810124955787) (lf 113810124955787)) (lf 7315234829) (lf 132505178595533) (lf 3227907)) (node (lf 12282159251) (lf 102816619585683) (lf 16711885001) (lf 3211591)) (node (lf 1288047087694594070) (lf 139101174472877) (lf 1859683) (lf 113259361976336))) (node (node (node (lf 5033287691) (lf 15704342563) (lf 5033287691) (lf 5033287691)) (lf 127005338443943) (lf 981897982156300426) (lf 132506990543024)) (node (node (lf 97317584773263) (lf 2031683) (lf 97317584773263) (lf 97317584773263)) (lf 1360113478899384334) (lf 8265082710607389065360) (lf 3424531)) (node (lf 10805780617) (lf 16711606453) (lf 121510733439179) (lf 3244381)) (node (lf 53328528793629) (lf 12953460897) (lf 127558852591782) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 119857237147676) (lf 1335431) (lf 1335431)) (lf 123705863954589) (lf 13893181639) (lf 1630362445917274154)) (node (node (lf 112711552835723) (lf 16644423726) (lf 112711552835723) (lf 112711552835723)) (lf 15637815465) (lf 8707854109071898132620) (lf 1117027413064843444)) (node (node (lf 10403111059) (lf 15369764960) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 14295916693) (lf 3309863)) (node (lf 120407060603019) (lf 1414163272303001642) (lf 139103322218715) (lf 3375473))) (node (node (node (lf 10134610055) (lf 119857371365406) (lf 10134610055) (lf 10134610055)) (lf 8265006124671624773784) (lf 7047028745) (lf 110016382146554406048989228)) (node (node (lf 43433863536647) (lf 12482797626) (lf 43433863536647) (lf 43433863536647)) (lf 102815948431499) (lf 53331750412365) (lf 1711436585663037532)) (node (node (lf 17044108140563) (lf 16108011632) (lf 17044108140563) (lf 17044108140563)) (lf 132503030800529) (lf 14497136790) (lf 3375425)) (node (lf 86322065875085) (lf 68723570860061) (lf 1843297) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 12886237248) (lf 92919001391241) (lf 92919001391241)) (lf 1417379) (lf 50033081278475) (lf 9298240007367613317292)) (node (node (lf 113811198697607) (lf 15369502784) (lf 113811198697607) (lf 113811198697607)) (lf 15906218155) (lf 114912858284177) (lf 3482023)) (node (lf 12282159239) (lf 1482805) (lf 123709622493337) (lf 3342667)) (node (lf 88521357615247) (lf 7084401006900703232156) (lf 893029) (lf 15436218384))) (node (node (node (lf 10403029131) (lf 2031651) (lf 10403029131) (lf 10403029131)) (lf 127005338427527) (lf 1679437) (lf 958547)) (node (node (lf 114910844690577) (lf 13825253454) (lf 114910844690577) (lf 114910844690577)) (lf 97318524477583) (lf 8855446076609772716176) (lf 3522841)) (node (lf 32437673631771) (lf 12282306713) (lf 14698569883) (lf 3440993)) (node (lf 35736342749201) (lf 680003) (lf 1621353596925313064) (lf 123155503644696)))) (node (node (node (node (lf 89070240874630) (lf 15436316700) (lf 89070240874630) (lf 89070240874630)) (lf 106113677910161) (lf 15503843527) (lf 15906726091)) (node (node (lf 112711552966797) (lf 1491011) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 1504246261309030414) (lf 16712114393)) (node (node (lf 14161240211) (lf 16644833376) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 16443482325) (lf 3326251)) (node (lf 102815008776331) (lf 12685107379) (lf 139103053766861) (lf 3506545))) (node (node (node (lf 13355901063) (lf 15436333086) (lf 13355901063) (lf 13355901063)) (lf 352291) (lf 15638012103) (lf 132507057873101)) (node (node (lf 113809185431691) (lf 12483076154) (lf 113809185431691) (lf 113809185431691)) (lf 129204361715851) (lf 62128917192783) (lf 16980549869)) (node (node (lf 10268893331) (lf 16644915306) (lf 10268893331) (lf 10268893331)) (lf 8855301943827497320592) (lf 53332287234073) (lf 3522881)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 1585320401323032608) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 14630469667) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 99740291233316286277107722) (lf 1657386792527724592)) (node (node (lf 7600842263877932630150) (lf 16644571200) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12684992653) (lf 132506252353741) (lf 3178761)) (node (lf 10330573015638421454868) (lf 2007221) (lf 9150593986187708924056) (lf 3490127)) (node (lf 87971601793174) (lf 1581121) (lf 1941733) (lf 138548129792016))) (node (node (node (lf 11476787339) (lf 12215238702) (lf 11476787339) (lf 11476787339)) (lf 8486322021408760414342) (lf 7315628109) (lf 811059)) (node (node (lf 7674638256168252850316) (lf 131955220676686) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96768768688270) (lf 14698586323) (lf 3522845)) (node (lf 50029859659795) (lf 16711688373) (lf 53332555817037) (lf 3539297)) (node (lf 35736342732825) (lf 696387) (lf 136904835915977) (lf 131951596797976)))) (node (node (node (node (lf 4764852231) (lf 138548935098396) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 1035941177416278150) (lf 15772442795)) (node (node (lf 43431850270727) (lf 1491045) (lf 43431850270727) (lf 43431850270727)) (lf 58827831894059) (lf 114912858267791) (lf 2072795)) (node (node (lf 29138736029715) (lf 15705350250) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783057) (lf 14564352199) (lf 3506479)) (node (lf 8043492070650799079562) (lf 12550824091) (lf 123709890928797) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 138549069316126) (lf 13745036271623) (lf 13745036271623)) (lf 1466531) (lf 14027399305) (lf 139104396091597)) (node (node (lf 96217938927759) (lf 131953878499386) (lf 96217938927759) (lf 96217938927759)) (lf 4094009387) (lf 53331750395921) (lf 1139544861982818492)) (node (node (lf 10268893319) (lf 16913465468) (lf 10268893319) (lf 10268893319)) (lf 3959840787) (lf 14564368537) (lf 3227973)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 123709823844512) (lf 12214992912))) (node (node (node (lf 2885787659) (lf 1335397) (lf 2885787659) (lf 2885787659)) (lf 1026919682631073954) (lf 120410282221707) (lf 132507057660081)) (node (node (lf 82209907429036952849072136) (lf 15033172035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433647) (lf 123709085524113) (lf 3375377)) (node (lf 10805780631) (lf 12282290327) (lf 1558296054712647754) (lf 3391835)) (node (lf 1318945) (lf 1441187618913386528) (lf 128108608413863) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 113261375242286) (lf 13624500363) (lf 13624500363)) (lf 7046832169) (lf 15906480331) (lf 2007157)) (node (node (lf 1543675923) (lf 14630559834) (lf 1543675923) (lf 1543675923)) (lf 35737416622125) (lf 119860996235410) (lf 3473695)) (node (lf 85232590957988797898440714) (lf 16711688345) (lf 68725718605853) (lf 3342697)) (node (lf 53330676293661) (lf 1876169) (lf 9150666052579048063144) (lf 10469269532))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105563585773596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357631641) (lf 1630279) (lf 59930564976683)) (node (node (lf 95117487743115) (lf 15436464174) (lf 95117487743115) (lf 95117487743115)) (lf 15637749927) (lf 15906611405) (lf 139104933028021)) (node (node (lf 10403094675) (lf 16644784218) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 14564368595) (lf 3309861)) (node (lf 102814874558611) (lf 1116998272785121432) (lf 105181121517887267174711324) (lf 3539307))) (node (node (node (lf 10134560903) (lf 105563719991326) (lf 10134560903) (lf 10134560903)) (lf 123705863905425) (lf 5973352521) (lf 62129722712109)) (node (node (lf 43432789794827) (lf 2031798) (lf 43432789794827) (lf 43432789794827)) (lf 102816082665643) (lf 114363102445710) (lf 138554170359994)) (node (node (lf 954862087250813074) (lf 16912449637) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030833297) (lf 118761350283414) (lf 3522875)) (node (lf 51129237069837) (lf 35738222026781) (lf 139103053652125) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 12482723875) (lf 84122371432583) (lf 84122371432583)) (lf 434217) (lf 1663051) (lf 9298240007368016167084)) (node (node (lf 113811198697611) (lf 119859653066816) (lf 113811198697611) (lf 113811198697611)) (lf 11879686315) (lf 114912858316945) (lf 3293443)) (node (lf 100615985488007) (lf 819754100241744018) (lf 14564270233) (lf 3342663)) (node (lf 1288047087694594062) (lf 139101174472861) (lf 126459139874978) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 15704809578) (lf 2885902347) (lf 2885902347)) (lf 127005875314855) (lf 1053955576194228362) (lf 132506722107568)) (node (node (lf 114909770817679) (lf 16912449603) (lf 114909770817679) (lf 114909770817679)) (lf 1360112928808026126) (lf 8855378520966094717072) (lf 3211543)) (node (lf 14563942553) (lf 12953510057) (lf 14832853203) (lf 3318163)) (node (lf 18144022437905) (lf 106115489988768) (lf 127008761233574) (lf 10201096216)))) (node (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (lf 88521357598865) (lf 127007486189767) (lf 1630361895557480490)) (node (node (lf 95118293082253) (lf 138550143057966) (lf 95118293082253) (lf 95118293082253)) (lf 1384585) (lf 1695823) (lf 1135041811574325428)) (node (node (lf 12013723795) (lf 15436873824) (lf 12013723795) (lf 12013723795)) (lf 62126769446929) (lf 14832836821) (lf 3326247)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 123709890977949) (lf 3408241))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (lf 8265006124671624741008) (lf 99135754527527676485877768) (lf 110016824868412175078228012)) (node (node (lf 43433863667727) (lf 113262180548666) (lf 43433863667727) (lf 43433863667727)) (lf 129204227498123) (lf 62127843434573) (lf 1711436585663037500)) (node (node (lf 17044108140551) (lf 2031846) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607889) (lf 14094483606) (lf 3408193)) (node (lf 121506572230805) (lf 68723839311925) (lf 53332555800657) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 1335363) (lf 110511187435657) (lf 110511187435657)) (lf 1482915) (lf 58829174300683) (lf 1974385)) (node (node (lf 113811198828687) (lf 15436611648) (lf 113811198828687) (lf 113811198828687)) (lf 12685025453) (lf 132506252353743) (lf 3514795)) (node (lf 6715326495144419672198) (lf 1482931) (lf 136904298930377) (lf 3359055)) (node (lf 88521357582479) (lf 9298023808194401697964) (lf 958565) (lf 128652524994576))) (node (node (node (lf 11476770955) (lf 2031779) (lf 11476770955) (lf 11476770955)) (lf 127005875298439) (lf 6241755211) (lf 958515)) (node (node (lf 6493974569610265067656) (lf 15369617486) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96218744414351) (lf 1728595) (lf 3293467)) (node (lf 50029859676187) (lf 16711606441) (lf 990912328639266970) (lf 3473761)) (node (lf 53328528793617) (lf 811075) (lf 136905372803303) (lf 15369175064)))) (node (node (node (node (lf 1105927) (lf 128653330300956) (lf 1105927) (lf 1105927)) (lf 123705863954577) (lf 13893165191) (lf 15906726059)) (node (node (lf 918820095555379338) (lf 13825917006) (lf 918820095555379338) (lf 918820095555379338)) (lf 32438747504683) (lf 1504245711217672206) (lf 16712016089)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 106114751783081) (lf 14832803989) (lf 3359023)) (node (lf 120407194820747) (lf 12685107371) (lf 121510733389981) (lf 3539313))) (node (node (node (lf 13356032135) (lf 128653464518686) (lf 13356032135) (lf 13356032135)) (lf 811043) (lf 13490512009) (lf 132507057873069)) (node (node (lf 87420906365063) (lf 15369453626) (lf 87420906365063) (lf 87420906365063)) (lf 8633913991695816810658) (lf 53331750412305) (lf 16980549853)) (node (node (lf 87421443301511) (lf 138554169589866) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497287824) (lf 1549287205720621080) (lf 3547567)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 1585320401054597152) (lf 86871082516496))) (node (node (node (lf 1138699) (lf 14631067738) (lf 1138699) (lf 1138699)) (lf 1482925) (lf 120410416455883) (lf 1657386792259289136)) (node (node (lf 7600842271574514024582) (lf 138551351017536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906349229) (lf 123709085556881) (lf 3178765)) (node (lf 10330573015638421454856) (lf 12685058197) (lf 1794139) (lf 3539279)) (node (lf 87971601793166) (lf 35738221944865) (lf 2007269) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 102266258800686) (lf 13624270987) (lf 13624270987)) (lf 8486322024707295297670) (lf 7315496973) (lf 679987)) (node (node (lf 7674638256168252850312) (lf 16644685902) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 96768768655502) (lf 14295916691) (lf 3359007)) (node (lf 32437673615371) (lf 16711590041) (lf 68725987057755) (lf 3178857)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 136904835915945) (lf 16644243480)))) (node (node (node (node (lf 2617434119) (lf 10940039198) (lf 2617434119) (lf 2617434119)) (lf 123705863938201) (lf 1646665) (lf 1062978719843958954)) (node (node (lf 25840603766799) (lf 1876150) (lf 25840603766799) (lf 25840603766799)) (lf 58827026554891) (lf 113813078204559) (lf 2072763)) (node (node (lf 86321931657363) (lf 16107044965) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 14564352151) (lf 3522863)) (node (lf 8043618171440365453450) (lf 12550758555) (lf 139103322218701) (lf 3449251))) (node (node (node (lf 40133852209159) (lf 11677319203) (lf 40133852209159) (lf 40133852209159)) (lf 1859747) (lf 15638143177) (lf 139104396091565)) (node (node (lf 113810124972175) (lf 16644522042) (lf 113810124972175) (lf 113810124972175)) (lf 7315234859) (lf 62128917192777) (lf 3162371)) (node (lf 12282175639) (lf 102816619602099) (lf 15101272265) (lf 3293509)) (node (lf 1302559) (lf 103916399599773) (lf 123709823778976) (lf 102264245534736))) (node (node (node (lf 5033271307) (lf 1876131) (lf 5033271307) (lf 5033271307)) (lf 1368103) (lf 129207314800843) (lf 132506789224625)) (node (node (lf 114908697059469) (lf 1884227) (lf 114908697059469) (lf 114908697059469)) (lf 26941189349391) (lf 132505178546321) (lf 3457297)) (node (lf 14563877015) (lf 100617260679318) (lf 1558296054712647706) (lf 3473755)) (node (lf 18144022470681) (lf 175926222913568) (lf 127558852821190) (lf 95667712540696))) (node (node (node (lf 7453250302387237781643) (lf 119858445107246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046766601) (lf 13758980237) (lf 8389566549)) (node (node (lf 1812127763) (lf 15369715802) (lf 1812127763) (lf 1812127763)) (lf 62125695688749) (lf 1744981) (lf 3490079)) (node (lf 87421711769747) (lf 16711491737) (lf 68725987057749) (lf 3359083)) (node (lf 35736342700049) (lf 1745101) (lf 8855486620552901755048) (lf 10940022812))))) (node (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 43435608825863) (lf 1630362445917470794)) (node (node (lf 95118293049483) (lf 128654538260526) (lf 95118293049483) (lf 95118293049483)) (lf 1450153) (lf 14832738445) (lf 136905641074869)) (node (node (lf 12013707411) (lf 138553095848026) (lf 12013707411) (lf 12013707411)) (lf 62125695688721) (lf 14832804051) (lf 3326245)) (node (lf 120407060603027) (lf 1531963) (lf 123709890978005) (lf 3244397))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 7047159881) (lf 68727060930637)) (node (node (lf 25840603750407) (lf 16912924796) (lf 25840603750407) (lf 25840603750407)) (lf 96218878664843) (lf 113813011087502) (lf 2072701)) (node (node (lf 954862087519248530) (lf 16913309820) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751733905) (lf 14497235094) (lf 3326269)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 9298167940976811344076) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 12483584058) (lf 110510650499207) (lf 110510650499207)) (lf 10773348927599370633250) (lf 50033081294923) (lf 8855504637150434525356)) (node (node (lf 96217938911367) (lf 123158187999296) (lf 96217938911367) (lf 96217938911367)) (lf 12684992683) (lf 123709085573321) (lf 3326211)) (node (lf 10671546503) (lf 837768498751226002) (lf 16711884953) (lf 3424585)) (node (lf 1288047087694561294) (lf 139100905971869) (lf 128658163130530) (lf 123154966773776))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 100617059360903) (lf 1053962173263995018) (lf 1085497268139327664)) (node (node (lf 114910844559501) (lf 119860592590926) (lf 114910844559501) (lf 114910844559501)) (lf 97318524510375) (lf 8855446076609906966672) (lf 3293463)) (node (lf 7969714099905612644488) (lf 12953510041) (lf 121510733439131) (lf 3375457)) (node (lf 35736342749209) (lf 581699) (lf 1908841) (lf 113259898847256)))) (node (node (node (node (lf 1335435) (lf 10469810204) (lf 1335435) (lf 1335435)) (lf 106113677910169) (lf 15503794375) (lf 15906726115)) (node (node (lf 112710479126669) (lf 12483739706) (lf 112710479126669) (lf 112710479126669)) (lf 1908905) (lf 1504246261309063238) (lf 136905641238745)) (node (node (lf 14161207443) (lf 128657893703776) (lf 14161207443) (lf 14161207443)) (lf 106114751783085) (lf 16443449557) (lf 3244331)) (node (lf 102815008776339) (lf 1414163272302936090) (lf 139103053766869) (lf 3457393))) (node (node (node (lf 13355835527) (lf 10604027934) (lf 13355835527) (lf 13355835527)) (lf 8265006124671490523280) (lf 14027399367) (lf 110016824881924623227781164)) (node (node (lf 87420906365067) (lf 119859250413626) (lf 87420906365067) (lf 87420906365067)) (lf 102816082649227) (lf 53331750412361) (lf 1711436585662906428)) (node (node (lf 1252013892092182534) (lf 16913318012) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 7084346957107568115856) (lf 1777753) (lf 3473729)) (node (lf 121506572181645) (lf 68723839311917) (lf 1585320401323098192) (lf 3383707))) (node (node (node (lf 756688309946753158) (lf 13825064995) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417385) (lf 99739700883462732043010058) (lf 1657386792527921232)) (node (node (lf 6420178585566483398790) (lf 128655746220096) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879686285) (lf 123709085573265) (lf 3547567)) (node (lf 1253401) (lf 1548469) (lf 123709622395033) (lf 3408207)) (node (lf 87421577519247) (lf 9298010295745849426076) (lf 1876195) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 16912449571) (lf 13624254603) (lf 13624254603)) (lf 6715398561535624495238) (lf 7315497035) (lf 7852417075)) (node (node (lf 7674566190327676371080) (lf 15436726350) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688294) (lf 6107603027) (lf 3391773)) (node (lf 50031738724379) (lf 16711606425) (lf 1810525) (lf 3490145)) (node (lf 53330676293663) (lf 598083) (lf 132506789404873) (lf 15436283928)))) (node (node (node (node (lf 2617319431) (lf 131951865233436) (lf 2617319431) (lf 2617319431)) (lf 123708011454623) (lf 127007486173319) (lf 130307900137643)) (node (node (lf 918828891648401546) (lf 14631223386) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827026571307) (lf 114912858300615) (lf 136905574121688)) (node (node (lf 7748434236364146507923) (lf 1884261) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 16443416725) (lf 3408175)) (node (lf 120409073901723) (lf 102816351084699) (lf 139103053766813) (lf 3391859))) (node (node (node (lf 7305658333200028598407) (lf 131951999451166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368227) (lf 14564335817) (lf 139104127639725)) (node (node (lf 96216999387271) (lf 15436562490) (lf 96216999387271) (lf 96216999387271)) (lf 8633859947400709554314) (lf 62127843434513) (lf 16980484317)) (node (node (lf 100615985504407) (lf 16644964464) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827363070096) (lf 15101272277) (lf 3178821)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 123709890961569) (lf 10939924496))) (node (node (node (lf 1006739467) (lf 15033172003) (lf 1006739467) (lf 1006739467)) (lf 1876141) (lf 129206509478091) (lf 132507057856721)) (node (node (lf 1187857) (lf 13825065027) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 132505178579089) (lf 3195149)) (node (lf 84122774184073) (lf 12282388647) (lf 51133398212635) (lf 3211609)) (node (lf 87971601760398) (lf 175926223011888) (lf 128108608643271) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 105564793733166) (lf 11476885643) (lf 11476885643)) (lf 2751782921) (lf 14027432139) (lf 6644457523)) (node (node (lf 7674638256168252833928) (lf 138552290541646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96218677297294) (lf 120410819158163) (lf 3408159)) (node (lf 50029859659787) (lf 12953395353) (lf 53332555816989) (lf 3211625)) (node (lf 35736342732817) (lf 1679561) (lf 136905372803273) (lf 138548666662936)))) (node (node (node (node (lf 4764917767) (lf 95668115193886) (lf 4764917767) (lf 4764917767)) (lf 106113677893777) (lf 5973286983) (lf 1941613)) (node (node (lf 43432789811215) (lf 1884342) (lf 43432789811215) (lf 43432789811215)) (lf 90067113590792198824411146) (lf 114363102478534) (lf 1925339)) (node (node (lf 99516339626131) (lf 16108003440) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849681) (lf 14564253847) (lf 3359035)) (node (lf 8043618172539877081226) (lf 846779546229620890) (lf 123709890863261) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 11678277678) (lf 22541666230281) (lf 22541666230281)) (lf 368675) (lf 14564270217) (lf 132507057627309)) (node (node (lf 113811198713999) (lf 138550948364346) (lf 113811198713999) (lf 113811198713999)) (lf 4094042157) (lf 62128917192721) (lf 3187075)) (node (lf 100615985488019) (lf 100617462112403) (lf 16711950553) (lf 3342661)) (node (lf 18144022454287) (lf 106115557138589) (lf 123709555343520) (lf 105562780467216))) (node (node (node (lf 1812062219) (lf 1884195) (lf 1812062219) (lf 1812062219)) (lf 1324080283297005574) (lf 120410416439435) (lf 132506990739664)) (node (node (lf 88520417992841) (lf 15704342595) (lf 88520417992841) (lf 88520417992841)) (lf 1360113478899417126) (lf 132506252353681) (lf 3490065)) (node (lf 119307280490633) (lf 12953510069) (lf 1558296054712582170) (lf 3490139)) (node (lf 18144022470673) (lf 12953559217) (lf 127558852821158) (lf 12215058456))) (node (node (node (lf 9887797121270329483274) (lf 123156980039726) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879653543) (lf 14832771277) (lf 8389566517)) (node (node (lf 5570224147) (lf 15436824666) (lf 5570224147) (lf 5570224147)) (lf 35737416622121) (lf 6241853525) (lf 3522847)) (node (lf 87421711769739) (lf 864791196094234776) (lf 53332555767837) (lf 3391851)) (node (lf 53328528744465) (lf 1876173) (lf 9150634525732254580904) (lf 95667980976156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24f6183830d10ed 0x24f43dc83050f7d 0x24fe259848e927b 0x128a4a0c4370805) (w 0x1bd24a1c4a7085e 0x251e39589458f5e 0xf6a4a4c7af0e55 0x5e40e1494b928e)) (q (w 0x2fc26284a2929b 0x25463678732929f 0x1b34398495387ba 0x22c24aac6fd07ba) (w 0x10dc2a9495782f2 0x256e2a2840292b3 0x16d24aec7af0e29 0x5e445b495f83de))) (q (q (w 0x25143b3496191fe 0x1c7a4b2c1c712c7 0x12fc3e5471f8f5e 0x252438a49679256) (w 0x25a614286008e2b 0x25024b5c02b0949 0x25be252896d88ee 0x100a4b8c7af0f15)) (q (w 0x100a4b9c4c50996 0x1b3c37f497588b2 0x1cec3cd878692ef 0x1b7a316c3f50c5a) (w 0x25e63c986df8ee2 0x1e2a4bdc2b105ed 0xc141ee497d92ba 0x240c2bb881692ff)))) (q (q (q (w 0x1c643c886fa9303 0x26161d288169307 0x261e25f81ff0b69 0x7124c4c13b0a55) (w 0x25bc253498b82f2 0x263614d82e092df 0x1f1a4c7c81f1046 0x23fa4c8c1ef03d6)) (q (w 0x8540eb49938826 0x265e0a481d8932b 0x266621985db0bfd 0x266e33284810cc1) (w 0x14aa013c02700a5 0x100a4cec42f086e 0x267e217841b0986 0x1caa4d0c9830389))) (q (q (w 0x85c0eb49a38e3e 0x269e318865e934b 0x26a6365871905c5 0x25b24d5c1c70df6) (w 0x9a42ef496d8a0a 0x224446685ed135b 0x26be46988d110ee 0x26c61ed8947038d)) (q (w 0x16ca4d9c54f0b7d 0x1e9c3b449b592ca 0x26e62d989b78f4a 0x74a4ddc4cd0b7d) (w 0x4e40eb49bd8272 0x27064de881e937f 0x270e43980cd1129 0x271609c854502cd))))) (q (q (q (q (w 0x1cc44e3c7710edd 0xf6c4e5c5b31393 0x1d463c88750939b 0x1d4a4e7c4d90b7d) (w 0x274e38d89d18ee2 0x1cb24eac9630b65 0x16ca4ebc7a50f4e 0xf6a4ecc6cd0ede)) (q (w 0x276e3b786cd0e62 0x27760c3818b0025 0x1d9c4efc7af0eb1 0x278e366872293c3) (w 0x1bdc390c7a70e41 0x278e4f1875e93cb 0x277642389dd115d 0x62442ac8550025))) (q (q (w 0x6364ee818d030a 0x4a4eec9df0f45 0x212c00949e790e2 0x216642c80129097) (w 0x1cfa423c8470025 0x27a638383f50d92 0x127a4f5c4c70805 0x16244f549ed8826)) (q (w 0x16742cc840293d7 0x256e29d895a93df 0x239a4f8c4931051 0x1c624f9c87d019a) (w 0x26a439749f58d96 0x23a4066887e9353 0x27e6260840293ef 0x2176201885d0025)))) (q (q (q (w 0x1e5237ac9710de9 0x1ccc4fdc6550d9e 0x210e42180128e67 0xbca4fec6cf0e39) (w 0xc3c1f249ff854e 0x9a41ae4a018786 0x28162c984029407 0x1bf23d2c7a70f49)) (q (w 0x151c45246fd8d9a 0x752504c527140f 0x28360c98a0b8186 0xfd2507c0cd05e5) (w 0x21c412d4a118e6e 0x1b243834871924e 0x3040ea46c9848e 0x284e09881d28e0f))) (q (q (w 0x25743b34a15831e 0x13e42934a1785c6 0x286e061884a9433 0x287611b823b06b9) (w 0x65c0c9818f10a9 0x288631d865e943f 0x64c511c0c103b1 0x286e50d88c2944b)) (q (w 0x289e368874d0925 0x289c3b34a298e56 0x28ae06681d8944f 0xf6a516c3690fe9) (w 0x6440e94a2f9352 0x1d32519c13f1463 0x28de3b38a358f5e 0x24e251cc7a70eb5)))))) (q (q (q (q (q (w 0x129251dc92f0bda 0x1d4437d4a3d8826 0xf92520c493147f 0x29161e18a438646) (w 0x1bec3a981c713e1 0x1c6438d86cb0d9a 0x127c03a80ce8d9b 0x11e42014719894a)) (q (w 0x13043a9c5bd093e 0x291e13485e293e3 0x206a524c26905ed 0x204a525c3a7074a) (w 0x2232526c8b7074a 0x71a527c7ff0762 0x20fc0094a5192aa 0x287650e801294a7))) (q (q (w 0x41428a81ad024d 0x2146428801294ab 0x266a52bc2af05e5 0xf240dc4a598626) (w 0x18fc32f4a5b8b4a 0x149a52ec403133e 0x14ee29d8a5f89ea 0x17fa138c23704e1)) (q (w 0x298633186610872 0x22dc419816b1025 0x10dc21e866494c7 0x10dc23b84ea94cb) (w 0x1e3a533c4a5094e 0x15ec47c4a698d96 0x192a535c80d122a 0x13aa536c5d30902)))) (q (q (q (w 0x1df2537c3f907fa 0xa6c1c7477d8f5e 0x9541c14a718756 0xc0c1ee4a73849e) (w 0x29de4d483dc94eb 0x119a53cc97d0ca1 0x8140e94a7b88ee 0xe0253fc13914fb)) (q (w 0xcba540c24f04aa 0x275c1ec4a83850e 0x2a1e1478442950b 0x4a1e7c34f079d) (w 0x1922544c1470282 0x268c1c64a8b8ba6 0x1e7c35e4a8d87b2 0x91c0028701151f))) (q (q (w 0x1e5a14bc297053a 0xa6c17247978f4e 0xb8438a83da9523 0x1afc35e80049527) (w 0x1afe3d2878c8d7b 0x21623c6c0330949 0xb1415c4a958322 0x268e4d1838e952f)) (q (w 0x2a6645e829b1115 0x1c9254dc4c90805 0x173c2e246cf8d9e 0x1c7c3d145c5847a) (w 0x2a7606481d68e4b 0x138a54fc45d094d 0x2a8633086630872 0x1cba3a6c9710e99))))) (q (q (q (q (w 0x2812365c78f0d96 0x29e4170458f8b1e 0x25c6287868a8f1f 0xbca3c0c7910f01) (w 0xa6c3054a0584fe 0x1dfe3d3877e94f3 0xe2a32dc65b0c8d 0x25f41704aa38d9e)) (q (w 0x1cdc3cf874892fb 0x74a227c3f5089e 0x161c4f54749842e 0x2a9626685b893d7) (w 0x2a9e06480cd14a5 0x2aa644483030f9d 0x2aa2555c2db060a 0x18843584aa9927a))) (q (q (w 0x102c29b8402955b 0x106a557c52d0a4e 0x14b42938ab18862 0x14f4205852a9567) (w 0x16e424b852a956b 0x2abc20185050a0e 0x18843294ab7956a 0x2aee20984a69573)) (q (w 0x16e255ec5890805 0x201255fc5370b0e 0xd42964ac18756 0x14342014ac38062) (w 0x11fc4ce8527158b 0x2b26205849e958f 0x286e46180c91435 0x14aa565c255066d)))) (q (q (q (w 0xa2c2ff496d92da 0x100a566c65f0cc6 0x14f4201450f8a1e 0x10542964acf8a6e) (w 0x2b4e10585bc95a3 0x100a56ac1130339 0xce41ae4ad78a9a 0x2b6e127838495b3)) (q (w 0x100a56ec29b1151 0xd4c3464adf8a0e 0x161c55e4ae18d2e 0xcd4127833295c7) (w 0x179c33d86968667 0x2b9628384fa866b 0x2b9e34b828f0bf9 0x27e2574c2b305ed))) (q (q (w 0x33425349f9898e 0x2bb6266849e95d7 0x9c238ec9fb0e39 0x2bbe1ae89fb8502) (w 0x2bc609f81d30222 0xf923edc7db0025 0x1e8c3584af3869e 0x2a3c39b46d18da2)) (q (w 0x16ea39bc3f5000a 0x4a547c5270a0e 0xa1c1c142498492 0x13642014af587ca) (w 0x1a5c2ea8ae095ef 0x2bee05781d495f3 0x2bf62df847f0b75 0x2bfe0ea810b1349))))))) (q (q (q (q (q (q (w 0x16ea4f4c9e9048d 0x752580c5bd086e 0x16c2581c0af042a 0x12fc2da49db93b6) (w 0x2c1e3b88792960b 0x127a4c4c95b1311 0xa3c34b445d88ba 0x14b421885269613)) (q (w 0x11fc24380f09617 0x27a616189e8890f 0x1bda586c9630b61 0x13542de4b0f8f4e) (w 0x112c39b4b11844e 0x14fc2934b13888e 0x2c5e1d883d8962b 0x16e42dd822109c9))) (q (q (w 0x192258cc3fd07f2 0x1b443ac4649890a 0x148428f85188da3 0x2c6e19486608a33) (w 0x12cc2488a370b5d 0x2c7e3108606963b 0x10d6014843500a5 0x17b43324b21851a)) (q (w 0x2c3e587875a9647 0x2c960bc855f129a 0x2c9e2a7854b0805 0x2bda56bc54915ad) (w 0x5b42af4af789a6 0xb443244b298892 0x96a595c6650cbe 0x9ac1318013054e)))) (q (q (q (w 0x2cbe31f8402965b 0x13ea598ca650cc2 0x258c2da4b338d3e 0x12d459ac1c512c7) (w 0x5ac0e14b37813e 0x1ec40ef87d49673 0x3cc01180529677 0x104c2964b3d81ee)) (q (w 0x2d062ba855e967f 0x1c62502ca0505ed 0x128a5a1c4a5005a 0x16c25a2c07900e2) (w 0x2d262ae8b4793c2 0x114436387290e95 0x8340eb4451800a 0x1dbe583876e9697))) (q (q (w 0x123a583c18303a9 0x70a5a6c5b5146e 0x12cc327496392c6 0x9942f885de969f) (w 0x2d4e0f487dc96a3 0x1ac239fc73f07e9 0x2640e34b5593ae 0x2d6632b869696af)) (q (w 0x2d6e3b98951162d 0x2d7629180330a4d 0x127a5afc4a9093d 0xe325b0c4a3005e) (w 0x1dbc2d74b638756 0x1d343274b658c9e 0x148a5b3c4b3127e 0x194a5b4cb5d0836))))) (q (q (q (q (w 0x14fc5734b6b8966 0x2dbe29f85b896db 0x16e25b8c9e10b65 0x177a5b9c4850902) (w 0x177a5bac5f50502 0x2de62fa8b7784ca 0x1aaa39dc73b07e9 0x17925bdc64f0d7e)) (q (w 0x25a42f24b7d882e 0x17b434b49698bba 0x2e06284869696ff 0x207a5c1c36910ed) (w 0x2a240998b5396a6 0xe425c2c83f0026 0x293c43b4b8782f2 0x16fc2cf8b89842e))) (q (q (w 0x82c5c44b8b8b72 0x2e265c5847f0b76 0x157a5c5c2850bf9 0x4f42a94b8d82f2) (w 0xfd25c7c5230a5a 0x85c57e473d8e7a 0x2e4e29f8b689723 0x75c0be80b50025)) (q (w 0x1ffc3dc817f1512 0x7ec10189c1103e 0x20fe41f81db03de 0x1cd409486ff038d) (w 0x124451b85b28dff 0x289c2da4a89813e 0x1d7e3b8875e972b 0x16c24a4c9490eb1)))) (q (q (q (w 0x104c2914b5b96b6 0x2e6639286ae972f 0x1ee25cdc5ed0cbd 0x27c5cec877044e) (w 0x1bdc35781c5149e 0x1d6c3d787a70f46 0x1ffc0b6855d0eb2 0x7123acc1db111a)) (q (w 0x1014249475b813e 0x27c52081c48f5f 0x9e14180269483 0x9ba141c23b068d) (w 0x8dc13a426f846e 0xd1e2ea868a84eb 0x171a345c5d50d19 0x8ec1a245c7847a))) (q (q (w 0xad611c82b4868b 0xada15cc2390571 0x8dc13942b78472 0xd2611d834884e7) (w 0x1a22346c5d11331 0x174c32346898baa 0x17ee2e885fa8c8f 0x18022fec5d10bf9)) (q (w 0x174c32546018ba2 0x190e2e986428c97 0x17fa322c5d30c89 0xf4c55445ff8ba2) (w 0x2a9e0618aa69333 0x2a5a4b8c5d512e1 0x8cc1504a978472 0x10261f384088543)))))) (q (q (q (q (q (w 0xa8a229c3e908a5 0x17242f542a38466 0x17362e686808bd7 0x18aa317c5cb0c5d) (w 0x8cc14f462b8b96 0x8c6118825e853f 0x296a12fc1330a75 0x174c32d453b8126)) (q (w 0x1a060608ae88cb7 0x2cb252dc59b1631 0xfa42284aa98472 0xa5e119829688a3) (w 0x27c2574c3e91625 0x95c52e49f187ee 0x1b16362800494bb 0x12363c6c70009))) (q (q (w 0x1b0c00246c18d82 0x4063718100800b 0x91a361c701048d 0x1c1412346e38e06) (w 0xfd639c83f4848f 0x1bba216c7470859 0x1e7437446ef8f4e 0x4063ce81008dd3)) (q (w 0x1b72216c79d0859 0x1dc437846dd8f22 0x1b8639a86e08de3 0x1bca375c7350dd5) (w 0x1e7c3a046f38e6a 0x1c0e3cf87088e03 0x1b0236bc7a10dad 0x1e841fa46c18f42)))) (q (q (q (w 0x1c163cd879887eb 0x1b8a002c79b0009 0x1e6c39d46e38f36 0x1b9e3b286e68e13) (w 0x1b12376c7650dd9 0x1d9439e46c58eca 0x1c36394870c8e6b 0x1c9a389c7290e25)) (q (w 0x1ca436347278e52 0x8de11b80128d8f 0x4a126c24d0025 0x8e4009423d847a) (w 0x8ee11d80128473 0x4a125c24b0025 0x216c0094729909a 0x1cee40e80128e73))) (q (q (w 0x4a39ec8610025 0x1ff4009474190d2 0x1d9643680128e8f 0x4a3b8c8650025) (w 0x2c12d40138f6e 0x3e007825a8017 0x171a008c01104b5 0xa14346425b8b9e)) (q (w 0x196e240865a8b8f 0x27c2346c1ed166d 0x28e43a7479187fe 0x93c2ff86648f33) (w 0x2d8a3cdca8b05a2 0xd641a4479d82de 0x1e7e016835c8693 0x1e86007800b0475))))) (q (q (q (q (w 0x198a3d3c3a507b1 0x43c57747b7890a 0x1b2c32947fd8012 0x213658781c4903b) (w 0x125442dca3f0389 0x1ffc04f816d10c3 0x76c11382230f72 0x21a603a846690cb)) (q (w 0x2a2a436c4a5093e 0x27c632f866505a2 0x12a4267893d0ca5 0x2c661d786c89627) (w 0xf6a596c3c107c9 0x2c4c59bc3a70d96 0x2d8e2678877127a 0x194a5cfc57b1651))) (q (q (w 0x1ea425b8ba194d2 0x85435887b9127a 0x2bf43538b911712 0x27c1d88b9c9713) (w 0x25dc3d181c50d62 0x5b4594876113be 0x76c3108b89103e 0x167c3ff856f15fa)) (q (w 0x15ec3688b289713 0x1b4635387ff149e 0x492527cb5507b5 0x6cc0db810306aa) (w 0x8842de4b9d83a6 0xf6a5d1c59f09aa 0x1b4443b481d903a 0x2c52946d1903e)))) (q (q (q (w 0x12425d2c00f0022 0x240ce485b90b6 0x27c25b885a974f 0x2caa5d5c1e51753) (w 0xbe45274bad8bda 0x17b432f86650c3e 0x50c0a58a52949f 0x2ec620c852c975f)) (q (w 0x123a574c4f115d1 0x27742ae4bb3880a 0xdcc1bc8ba4976b 0x2dfc4424bb79106) (w 0x5bc5da86ae9773 0x52440f4bb58756 0x2ef63a884949777 0x1abc3ce866f0ab9))) (q (q (w 0x2f064a383d8977f 0x21dc0f98bc38386 0xdbc1b4881f0fba 0xeac0b788730292) (w 0x123a5e2c12910ea 0x1b425e3c64f0e9a 0x1ee4368c215044e 0x2f1c25484b70b7e)) (q (w 0x1a8444386210892 0x2b9c5cb887b178a 0x179c3ff88831112 0x148c20285270d2e) (w 0x166444685071772 0x222c2c3887d0b36 0x220c201850d0a26 0x2f26094852a978b)))))))) (q (q (q (q (q (q (q (w 0x1de25e5c02d046d 0x1cd43c44bcd8e6a 0x1d45294bcf8c56 0x2f4e05a81d697a3) (w 0x1d6a5eac211137d 0x1ee43ff881f02d6 0x76c1138223042e 0x2ed62bd8bb497af)) (q (w 0x2f660ca819114a5 0x2f6e19183b707c9 0x1e725eec6210c9d 0x15ec33a866b1732) (w 0x1d84367879c97bf 0x2f7c3ac855d0cda 0x296c31086d08eb3 0x16e443d888909ca))) (q (q (w 0x220c2018549178a 0x13b429346d19116 0x1a843ac887497c3 0x21dc2bd816d0762) (w 0x89c3ff8887103e 0x139452d86d1042a 0x15242dd85b910f6 0x222c5e288830806)) (q (w 0x18d433046d18d4e 0x1d6a3accbb707c6 0x1ffc105881f02f2 0x25143d286af0af6) (w 0xe9c1ec872b0e5a 0x17b433d875910ee 0x21d444281db16fe 0x1ee42dd887b0d42)))) (q (q (q (w 0x2f142dc86d109be 0x222c44184030a92 0x2ede1ad85268eb3 0x17b42848be38bbe) (w 0x96c439888516fe 0x100c2a486d10eb2 0x1582368c88b1106 0x1c7c4ef838d0cea)) (q (w 0x5b41d283d90e56 0x89c3ff881f10ee 0x76c2728a5b042a 0x21d45e285bb0b72) (w 0x1a6444384490d3a 0x1524368888d10f6 0x2ee444588830806 0x1524368888d0d06))) (q (q (w 0x1b4644588830806 0x2e5a3acc36910e5 0x195444285e71702 0xe9c1ed872f14d2) (w 0x15243ac8877127a 0x5bc5df4b8183b6 0x2e044444bb98af6 0x2efe4a987949703)) (q (w 0x1d6443b893d1626 0x21d435088870c42 0x133c25481db1702 0x1ccc1ee4b139112) (w 0x1d6443b893d0e67 0x223434186970bce 0x2a9426788891626 0x12a42dd81db0da2))))) (q (q (q (q (w 0x100c2a48bc50b72 0x1ab2368c88b1106 0x1e941c68b138cda 0x4a40e186f70e42) (w 0x5ac1d884f30a4e 0x89c3ff881f10ee 0x139452d8621042a 0x21d40ed85b91112)) (q (w 0x100c2a485bb0d46 0x22344458bc51106 0x21f434f88870d36 0x17b45f14b818da2) (w 0x2e04439888509e6 0x220c201888b0a92 0x1b4443e869f04b6 0x18843ac8b629703))) (q (q (w 0x22345c08aa51112 0x1a8c34d888710ea 0x76c368887d0d3e 0x15245e285bb0b72) (w 0x1b4644184031116 0x2d8e0b6857b0ab9 0x4923fec1150ff9 0x6ec5c0c1b7020a)) (q (w 0x181c15e862e978b 0x2e964418ba497cb 0x10225f3c1fb13b5 0x124449f8be98036) (w 0x9742ef4beb8966 0x6c363874497db 0x12445f584f100be 0x12cc2ad855f127e)))) (q (q (q (w 0x2fbe09c852697d7 0x16962d185a50805 0x2e925f8c9510ea9 0x18843554bf3864a) (w 0x20fe41f87dc97eb 0x148c5fbc10f09f5 0x17bc2ee4bf98a56 0x13b42ae4bfb881e)) (q (w 0x9ba5ffc16917fb 0xf92600c031027a 0x80441f4c03865a 0x301620785dc907f) (w 0x301e33184390cc1 0x2fa62488be9091d 0x14aa604c32d0cc9 0x1d8c2c24c0b827a))) (q (q (w 0x62c52945858e12 0x30361df800e8ec7 0x2e140a3813b16a5 0x2e160a58bb096a7) (w 0x16c2607c6c90ef5 0x177a608c6af136e 0x2f9a609c5e50866 0x10642954be7874a)) (q (w 0x305e4ea81c2982b 0x269e21b843d134d 0x193a60ccaf70b79 0x16ea60dc4ad0c4e) (w 0x1b4260ecc190a6e 0x307e2dc84d909a6 0xfe4610c42f17f1 0xfe42078bf89847)))))) (q (q (q (q (q (w 0xfdc2f789f0984b 0x30a60948be0984f 0x1572615ca3f0921 0x16442014c299852) (w 0x25441ec4c2d8b2a 0x12a42d98c2f8ee6 0x51c60a4a4f949e 0x159c5c28bd89863)) (q (w 0x2bc0ff87b89867 0x27040ea8b530fba 0x27060ed881f03a6 0x21f25a9c4110a55) (w 0x2f342f54c358d3e 0x2b8428d856c979b 0x27c41fe847b186f 0x96c2f685dd0cbe))) (q (q (w 0x1d41fe8c369873 0x76407280d309c6 0x10bc439814903a6 0x177401a8bd91872) (w 0x123444185ed0bbe 0x20725ecc25b1116 0x81c43b893d074e 0x26dc3584c378412)) (q (w 0x26de2c183ab0b66 0x1ffc0c18c3703a5 0x18844398149136e 0x21fc5ec88890966) (w 0x1a8c43a888d110e 0x30d440f887d110a 0x21cc41f8b8297b3 0x60c4e0483f9116)))) (q (q (q (w 0x20fc5ec4c378ffe 0xd4137483f90fe 0xa0a5ecc5df0bba 0x9b461dc35d069a) (w 0x16d261fc145187b 0x1a6c43e4c418a5e 0x2eb4444483f907e 0x220c25484b31887)) (q (w 0x26dc61687fe988b 0x11342f5829f083a 0x2c7c304877b0e1e 0x19fc33486c90dc6) (w 0x1aac358827b057e 0x220c310864f0ca6 0x1d9c3be883d1102 0x1da43d2876d14d2))) (q (q (w 0x2b1a15fc56f0b66 0x2702226cbad0aca 0x113444482bf1866 0x220c62288730292) (w 0x2234443881f1116 0x150c295444d910a 0x21cc0a48ac7881e 0x11342c788851116)) (q (w 0x21fc4418c35107e 0x1eba226c87d103e 0x20fe0ec852b0132 0x197c1438bf309c5) (w 0x17dc2014bad8cc2 0x150c29c840297e7 0x311e2f985dc9867 0x3052602c5f31809))))) (q (q (q (q (w 0x144c5704c498296 0x31362f68b7f1897 0x2506286847f1281 0x313e1fc85f715c1) (w 0x2b82628c6330cbd 0x16446168c538be6 0x164644181e30ffe 0x177c5ec84f3176d)) (q (w 0x2ede2f68b7515c2 0x54606d8151038d 0x21dc62ac3a707b1 0x222c3ca895106d2) (w 0x109c13d8bcc98af 0x21d462b864f0ca6 0x16d42be85810d46 0x21cc43c88810b66))) (q (q (w 0x1f7213dc88d0966 0x2f8a5e6c1e906de 0x193c2f38ae109e6 0x2f3413d876d14d2) (w 0x2edc44484b310e6 0x2224310888b1106 0x222c4468883176e 0x1d8e0c3876284f7)) (q (w 0x12a42c18c390ffe 0x223444185b50b62 0x30e61d383da97c7 0x1dcc4a88b839706) (w 0x266c43a82f917c6 0x1f740f488730d46 0x177461985470832 0x222c44688830bda)))) (q (q (q (w 0x221c12d827b0a5e 0x7a42a387dc97c7 0x1d8c2b64c579116 0x146c20c8b4d088a) (w 0x179c3ff85dd080a 0x29a443a864f136e 0x315c2da876d0d46 0x2f8c44484b30c42)) (q (w 0x221c12d827b0a5e 0x21fc43e8885111a 0x9ba13dcc35089a 0x1784018828106b6) (w 0x1a6c13d47638a56 0xafc444427b90fa 0x220c6228bb70b22 0x2234443825b1116))) (q (q (w 0xafc6214591910a 0x31142a387dd03d2 0x250444688871116 0xafe2c888851106) (w 0x17cc2c8c40f0ec5 0x163c2c988851866 0x30d412d827b057e 0x21fc43e888b1106)) (q (w 0x10e4570427b889a 0x24f461c42bf87f2 0x25dc5eb844d90ee 0x179c327879512a2) (w 0x1b441fe84d515c2 0x188435182bf10ea 0x22242548c35110e 0x16ec60f85b903b6))))))) (q (q (q (q (q (q (w 0x21f413d888b1106 0x314c4424593911a 0x164c2c385890da2 0x220c445827b10fa) (w 0x17722c9c87d0d36 0x14fc2c94bb78bce 0x20fa13dc88b04f6 0x164e0a4852717fe)) (q (w 0x24fa5ebcc290385 0x13b42ac8523080a 0x2ffe1a1835c97c7 0xcd43274c298286) (w 0x1e943b68a690d56 0x2dd45d243358ed2 0xff45d6860f0c6a 0x17b45bf8ae10d0e))) (q (q (w 0x277c2c9460f9106 0x1c45294593946a 0x76c4e081d70226 0x149c2c987670b66) (w 0x207c4398c490292 0x2f5a2c9c27b0aea 0x1dcc3b3897713be 0x5e44398bcd0b66)) (q (w 0x183c44484b30b26 0x1554445848d184a 0x21fc13d888d0aea 0x1a6444286a110ea) (w 0x17e414386608b27 0xb14197460f8c62 0xfe41fe86d08c63 0x106c0048b3297af)))) (q (q (q (w 0x10cc5eb85ed1726 0x21d40bc8a40986b 0x82c3dc86a1103e 0x16e43ff84a909aa) (w 0x2bf40ed856f0af6 0x11dc23c8b6e9887 0xe3c4f1855c988b 0x1ffc40f816d17be)) (q (w 0x2dbc3dc859f042a 0x9ec44584a9096e 0x2cde59b865498af 0x10d4243807301a9) (w 0x135410a822516de 0x315c59b82f9127a 0xa4c3ac8877074e 0x310c350861d10ea))) (q (q (w 0x22342fa84190bae 0x2bf40ed84050bce 0x31142468c351112 0x2fe421986d116e6) (w 0x220c570827b0aaa 0x121e2c9888b17ae 0x1d662fe82510d15 0x10cc61a848716da)) (q (w 0x12344418ae117f2 0x2f5c445827b0aaa 0x2c7a243c6990b26 0x2dec3c586690efa) (w 0x222425986210c9e 0x222c2f388850bda 0x9ec2ba88870892 0x276625489d88b27))))) (q (q (q (q (w 0xb4435586650f56 0x16ca3d5c61f0c86 0x22242598621066a 0x21dc10087ab175a) (w 0xdbc1b48ba50fba 0xff433d868706da 0x2b8434b887307f2 0x221c445848d1106)) (q (w 0x22342c9827b0aea 0x2e922c9c48710fe 0xa7a3d5c3c70792 0x191a14fc81f02f2) (w 0xff452981b9010e 0x2fe4624850b09ea 0x19c42b081690a46 0x1e2c4ef877d0c0e))) (q (q (w 0x187c5b3864f080a 0x221444384490aaa 0x2dee44484b310e6 0x1eac5bd86910d75) (w 0x179c2b785770ffe 0x2dee44285f50bda 0x107c51a89df17d5 0x2d9c3278b650f16)) (q (w 0x149a5d6c4b30892 0x16cc2768bcd1776 0x1d4451c876d0ab6 0x2f8c2ad4bbb8e9e) (w 0x13f45fc4bcd8abe 0x107c5f4874307ea 0x2f3451c87690b5e 0x188c5dd893f080a)))) (q (q (q (w 0x22242598b7b175a 0x179c44288730bda 0x155441e88791102 0x9ec24388870892) (w 0x13f6445859310fe 0x197c2ee84a91765 0x44c084853a96f7 0x177c1ad852709f6)) (q (w 0xdb45d28c250806 0x221443986830d0a 0x220c2bb87ff0d2e 0x121c12d827b0aaa) (w 0x13f4445859310fe 0x2dec2548bba975b 0xdb45d286410cbe 0x1a5c34184030d0a))) (q (q (w 0x277c5e64bb39106 0x12cc2d98bbb0ece 0x21dc1008bb31112 0x30941b783690fba) (w 0x112412d855510e6 0x21fc13d8487110e 0x2eb427e888b0b26 0x12a45e344fd910a)) (q (w 0x2e245fc8b6f080a 0x179c2f688890c42 0x220c6298ae10da2 0x121c44384490aaa) (w 0x13f45eb888b04f6 0x207a2c9c885111a 0x195449e821710ca 0x10142478a350f16)))))) (q (q (q (q (q (w 0x16ec5fc84a909aa 0x222436889ef16de 0x220c2f385ed0be6 0x121c44384490aaa) (w 0x164c27e8bd704f6 0x254c3aa48659116 0x2224247893d1713 0x307c0ed84a909aa)) (q (w 0x21dc2028afd16de 0xda43b186d113de 0x220c4328873184a 0x221c224825b0aaa) (w 0x222c27e827b090e 0x2ba2243c8850b26 0x6fc0aa44fd89de 0x5560948149103e))) (q (q (w 0x6fe24386951115 0x14b4508842302a9 0x13b427784f10d7a 0x156c202801b00be) (w 0x277c24784911682 0x1dcc3b386eb146a 0x20f443c88810b5e 0x2e920aac8730aea)) (q (w 0x1994192832b06c6 0x12cc25a88890f72 0x14bc0aa44238952 0x101c2f4842c82ab) (w 0x1438486e3007a 0x18a41d482a10e1e 0x156435586af0722 0x19ac27784f10cea)))) (q (q (q (w 0x112441e88791102 0xe9c4ed403d8896 0x81c43b893d080f 0x5240e989c10412) (w 0x5bc0bc87ff103e 0x21cc01e855d02d2 0x1f744418c3308d6 0x1b3c3b5888b0a8e)) (q (w 0x1e943b389df0ee6 0x9ec2ba85af0ed2 0x2e0a01ec4870a5e 0xbe426b87b903fe) (w 0x222431986610cbe 0x25443508875007a 0x221c29785af0ee6 0x21cc21181550892))) (q (q (w 0x151c3ee81bf0aea 0x222c4418c3308d6 0xa7a01ec27b090e 0x14b430687110292) (w 0x13b427886710d8a 0x156c202801b00be 0x277c3be848f0abe 0x16bc3128767146a)) (q (w 0x20f443c8b1d16ca 0x3ba0aac4b310e6 0x16d404c87b903b6 0x271c0138491130e) (w 0x1e2c3c985e5146a 0x12045b3864f080a 0x1eac35d861f0912 0x5542b785770ffe))))) (q (q (q (q (w 0x12cc34c888704b6 0x1a3c2f685f51112 0x2234297827b0bce 0x220c619887f007a) (w 0x222c2a387dd0a86 0x1a6444641bf890e 0x10845f5429f807a 0x1d9c51a89df091e)) (q (w 0x20f443c85af02aa 0x207c0be812482ab 0x76c0f481b70376 0x2e943d58b4d0126) (w 0x1f742ee8b79080a 0x15bc2bb87ff06c6 0x14e44418c330a5e 0x18ec5bd44238a8e))) (q (q (w 0x5543b38889146a 0x21cc29784230b5e 0x22220aac8831866 0x55425484b31442) (w 0x6fc14f888704b6 0x21fc01e888d04f6 0x220c44584871866 0x112434c888682ab)) (q (w 0xf4446827b02aa 0x314201ec88510fe 0x14fc01e415595ee 0x1aba01ec88b090e) (w 0x2dd45ec41bf950a 0xa7e192866684f7 0xe9c52744238c7e 0x121e2598bdc885b)))) (q (q (q (w 0x2ee2277c1c10ab9 0x30dc40f45598756 0x22122c9c1e903ea 0x30cc22b85e993da) (w 0xda422646259106 0x254443986a110ea 0x22243dc877303fe 0x12a426184c50b5e)) (q (w 0x30cc2a387dd0c4a 0xf443d852f1106 0x189620985dc889b 0x1b8e01e887b110a) (w 0x60c375c0bd03a9 0x7fc40f87ff0f72 0x1c3e0ed81e903ea 0x2234226825b0dc5))) (q (q (w 0x96a226c87f0d2a 0x221431286e38d32 0xf443d876b8d2a 0x2cc537444d889a) (w 0x96c230849f094e 0x2ebc5bf835b0bca 0x104c5fc852b0a12 0x1e4e4428873172e)) (q (w 0x1eae20a896b0a55 0x1ee61fc868315cd 0x179241ec0b3094d 0x18942fa852b1802) (w 0x17b413848658826 0x1a0c20148758bf2 0x21ec2aa87929103 0x26d24b5c44d007a))))))))) (q (q (q (q (q (q (q (q (w 0x129c2c984a90132 0x117c3ee881f093e 0x294c094813d0292 0x104c62484f90a56) (w 0x21ec4428873172e 0xdbc13d4593807a 0x25ac2c9887c84f7 0x1292226c44d10fe)) (q (w 0x104c4f687ab17a2 0x25ae3b786528b27 0x104c2c9810f0a55 0x102c5fc4593972e) (w 0x1cc251498787f2 0x13cc0a18b3e936b 0xb42018a5304de 0x129421e845508be))) (q (q (w 0x104c441859313da 0x13b42964593850a 0xc2418586c89383 0x1136226888a9443) (w 0x2532529c4791589 0x2642514a8592ee 0x2c760a1852695d3 0x27b45a0c47b0cbd)) (q (w 0x127a5b2c4c30bda 0x130c54d4b7988ae 0x13242fb89f09537 0x13245644b7b8806) (w 0x2e0e4a987729593 0x12925d2c2870cc9 0x21a620989ed10d2 0x2eb6253807903a9)))) (q (q (q (w 0x27c23cdc47b0f35 0x1e6c5664b419682 0x2ebe10483e48f37 0x16d256fc47915bd) (w 0x2ee63278bb38ede 0x17942f385930952 0x2d5a2c9c4130c4a 0x4a43ca84a712ee)) (q (w 0x148c295864f0ad2 0x164c2f3852f0b5a 0x113443f84130c4a 0x1884442803d10f6) (w 0x21f434f88871112 0x164e43f844d0aea 0x2214443c5ed0c49 0x12742b648899116))) (q (q (w 0x222443d449d8a5a 0x1a7c12d8593007a 0x21fc226857510fa 0x13e424e4593911a) (w 0x21ca444caa70282 0x60c44481d90292 0x207c01e887b0ade 0x1ffc2ba887d0b26)) (q (w 0x21fc226888d0b06 0x1ffe1368b7c8b27 0x207e13684170bc5 0x1dae445876b0f25) (w 0x2cfc3c9c50509f5 0x14ac0878b969113 0x42c59f4aa78826 0x1dac43d4b578226))))) (q (q (q (q (w 0x2df62c9876b807a 0x2eee2ee843d12d1 0x164e2c9869b16f9 0x9ba5bec40d188d) (w 0x1dbc32a4bc784fe 0x2f4625f8b05179b 0x96c445854710c9 0x164c38787dd0d3e)) (q (w 0x1134446857510fa 0x221401e887b10fe 0x113434d876b089b 0x164e56b888a889b) (w 0x1134387c53f1115 0x1c3e38785b88ed7 0x21ec2268bd713f2 0x74a432c883007a))) (q (q (w 0x164c2df487d827e 0xf443d8bd713f2 0x1134432859f1106 0xf44c3887a8b27) (w 0x163436885930b6e 0x164e22688650b3e 0x164c2d484790bd1 0x2f5c4fc876b0b72)) (q (w 0x113401e887b1106 0x16de4f1838e8b27 0x102c24f85630a45 0xf443d8bd713f2) (w 0x11342c486d11106 0x2f5c4fc876b0b72 0x164c01e887b1106 0x269c4364593889a)))) (q (q (q (w 0x27ba2f4c3f70862 0x27e43b585b9130e 0x220c01e887b17ae 0x1c3a368c44d0b26) (w 0x27e42c986d10b16 0x21ec226888317ae 0x144c201403d807a 0x16f42a689ee889b)) (q (w 0x21345cf45938b7e 0x100c242865e8da3 0x1dae2f685dc8e1f 0x2c12426c4c115ad) (w 0x75a432c4bf12d6 0xa2c300487f826e 0x5bc2ae4883887a 0x22362f38654910b))) (q (q (w 0x25ae018810f046d 0x101a4d3c4150a55 0xe9461744078aea 0x2f8e0be884297af) (w 0x2d6a5f5c5410a55 0x160c4ed4b5b8b06 0x289c2d74c018762 0x28a62028a28944f)) (q (w 0x307e2ba89cb1871 0x25ba61ac3ab0d61 0x2b4420a852b0a0a 0x2f8e0bf8be2986f) (w 0x210a5aacb551871 0x1b2c55c4c438282 0x314638a82e0988f 0x314e0b881750d8d)))))) (q (q (q (q (q (w 0x1b0a62bc3ad07b1 0x30e2361c2fb05fe 0x1b1262cc3a71346 0x100a62dc17302ee) (w 0x16e462ec59f0b36 0x2f9e2bb8be698bf 0x91a1d1c3a307b1 0x210a123c2fb05fe)) (q (w 0x318644e8011001e 0x2f1e01682eb178d 0x2eda630c00b18c1 0xc7c17945c38b86) (w 0x318e18982f2976f 0xbda632c0c5094d 0x2af2633ca0504e6 0x2a5c17b4abd8a1a))) (q (q (w 0x55456b4a9785ea 0xc7c17a4c698a92 0x31b613185de98d7 0x1292637c20b03a9) (w 0x27842ad4c71819a 0x64c0c7884298e7 0x31de51b849098eb 0x16f2630c89d18c1)) (q (w 0xc845964c79899e 0x31ee0c281b4965b 0x3bc07982890869 0xf041df8c608513) (w 0x31ee08f8c7a98fb 0x4160db81050375 0xbba63fc28504e5 0xed46304c8184c6)))) (q (q (q (w 0xb343314c83876e 0xdc41bb8c60990b 0x32260b681c4990f 0x1fe2645c25b0bc9) (w 0x1c945564c8d83f2 0xb8a647c3ab14e2 0x1c42b64c9184ba 0x117c24f84a71282)) (q (w 0x312e62586969927 0x1d66570875915cd 0x14aa64ac61f0ca5 0xb8a64bc52312d6) (w 0xa6c4be471d8e3a 0x1a7c232497d9572 0x268e4d183da9933 0x8ea64dc7930a55))) (q (q (w 0x29ec2524c9d821a 0x25b64b684a494f7 0x2aca518c1411461 0x5942a94c9f89f2) (w 0xc346238c389943 0x328e232856c988f 0x329611c823705ed 0x128c209807b18cd)) (q (w 0x30c5d64ca7894a 0x1794142826e975b 0x8043f44ca98bba 0x32b614d890e9957) (w 0x32be1d281f707b5 0x105456885050a55 0x244426887c69963 0x2a52659c3050606))))) (q (q (q (q (w 0x32b44584a95832a 0x74a656c6a30d3e 0x5043ed4cb58282 0x32e620985e4996f) (w 0x32a265dc19503a9 0x27ec61d4cbd8826 0x330664d852c997f 0x1ef2661c583191d)) (q (w 0x171430e4cc5860e 0x174431289188b8b 0x118412d4cc78b9e 0x2aec4b68b3e9993) (w 0x1c5416f496d8826 0x10f4219852a8e2b 0x1436c807e9997 0xd3c1f0837e800b))) (q (q (w 0xbc558407f9612 0x30ea36cc52d0a4e 0x1792558ccbf005a 0x149a584c02d005e) (w 0x154c2934ccd822a 0x33461818c38999f 0x13244f884330949 0x334e2f685de93e3)) (q (w 0x119a66ac25d05bd 0x97456c4cd78c32 0x33660bf81d495b3 0x1e3a66dc5f70cbd) (w 0x2b43da478f860a 0x2743e14cdd8142 0x195266eccdd1052 0x12cc5dc4cdf896e)))) (q (q (q (w 0x31de63b85b49773 0x7b43df4ce18966 0x74a671c8c7104a 0x5ac4044ce58302) (w 0x205a673c8ad1052 0x33a645d883702d6 0x22c4416816b1019 0x33ae6738ce91772)) (q (w 0x1242676c5830b61 0xc144614cef8966 0x230c056882499e3 0xc54187800a99e7) (w 0xc5418787a099eb 0x3c005884699ef 0x31c0eb4cf9916a 0xbba67ec13519f7))) (q (q (w 0x3c0058239046e 0xbbc0388bca99ff 0x4467c4bcb85e6 0x34061a2839e99f3) (w 0x33fa681c2af0471 0x159c5724cff8022 0x2c007873a8acf 0x341641880111062)) (q (w 0x2c00780111095 0x31c4254d079196 0x19942408a8a9a13 0x63c0ec4d0b8cc2) (w 0x3046844d0d8262 0x63c0c9884a9a13 0xa1c14082ee9a1f 0x344e1068bd29a23))))))) (q (q (q (q (q (q (w 0x59a68ac4050bc9 0x4441ae40498092 0xbdc1548a969a2f 0x346e2f385e29a33) (w 0x347625a84bf11e5 0x347e2ba85771035 0x22c40c9818f10b1 0x2e165c286d89a43)) (q (w 0x14ac20d83f909f5 0x14142a94d238f26 0x349e66585fe9a4b 0x34a6232856d0d49) (w 0x177a695c2671875 0x15dc4014d2d84b6 0x28d42484d2f9162 0x34ce224848e9a63))) (q (q (w 0x32d269ac4490921 0x120c0dd4d3782fa 0x32d269cc59f0b7a 0xd464d4cb5831e) (w 0x31c0ec4d3b9586 0x2ef43ae4d3d828e 0x28725dec55b080a 0x99c1ae4d3f8292)) (q (w 0x2a9c34a86249a83 0x351627a84029a87 0x28726a3c5db0d2d 0x35260a480af016a) (w 0x3240178c9b1709 0x326e0c98197143a 0x7626a5c02f03b1 0x353e64e8d4d81a6)))) (q (q (q (w 0x33026a5c1471a95 0x13ec6674d51805e 0x149a667c3f707fa 0x160c4834d5389f6) (w 0x16a268fcd1f1016 0x34026aac5bb15fa 0x1dd26abc39f021a 0x16a26acc2310e06)) (q (w 0x2843dd4d5b8a1a 0x357e1ce82f69abb 0x16a26b0c3951a21 0x29aa2d4c3f707f2) (w 0x16a45804a6b9a3e 0x358e31088349a3f 0x359617782b11a15 0x359e2938b5d0299))) (q (q (w 0x35a6584826b05e9 0x35ae05b80b10e75 0x100a696c6a11a59 0x10a6b6c4d509b6) (w 0x13a200bc429002e 0x138a021c4e707ee 0x12cc2d944e787fa 0xbd403982b889d3)) (q (w 0xa041278d111adf 0x2bdc6134d71850e 0x1cac1ee4c2787f2 0x19826bac95d1ae7) (w 0xdb44104d778bda 0x35ee57b85b89af3 0x2082366c6cd05c5 0x35e46824d7d86c6))))) (q (q (q (q (w 0xd3c35d4d799afa 0x11242af4d7d8d0a 0x360626e84029aff 0x106a6c1c2f912a5) (w 0x361627d8bf90012 0x1a54147843d0c01 0xb8402f838e9b0f 0x362614d895d0e3e)) (q (w 0x177a6c5c5751055 0x2fc2514d8d8bea 0xf2435d4d8f899e 0xd464b4d918b4a) (w 0x10e43004d93800e 0x4fc68b887c9b2b 0xfe41fe84e49b2f 0x312c57085b91b33))) (q (q (w 0x6440ca82369b37 0x367e22489349b3b 0x15b26d0c1430e75 0x8da6d1c58908b6) (w 0x1cc1774da5801e 0x36a628484fa9b4f 0xff42cc86470d75 0x36b621d80509b57)) (q (w 0xbd2653c0c5194d 0x2c9c4e74da79b4e 0x137c66e4daf87ee 0xa1417a4db1899a) (w 0x5046524db38516 0x64c0c78a1c9b6b 0x27c26dbc149132e 0x17e468549f187ee)))) (q (q (q (w 0x36ee0608a569b73 0x1c0c1fa80030461 0x9e42f587750eee 0x80c41640038b92) (w 0x22524c8c9910f6a 0x31826dec8a30966 0x16fa6dfc321064e 0x2b444a4dc1959e)) (q (w 0xe940fd89cc9b87 0x2af629e8abc939b 0x4c609881351085 0x159a32dc2d10cb5) (w 0x174c32445678226 0x2e2e2e88b8a8c93 0x338a643c367190d 0x9dc00b49919322))) (q (q (w 0x4c609b8130802f 0x31ea13bc4d70845 0x443d044238776 0x31ee09a8d128f43) (w 0x3502671c2a918c5 0x10dc6114d138296 0x313e1fd8c4e9847 0x1e422f4c4370bd1)) (q (w 0x10043dc479187fa 0x30fe0048c3e8f73 0x3002653c007194d 0x95c6c84c0183f6) (w 0x2e160158b849a83 0x2cc26c8c24f1b71 0x150c4c34b3184ae 0x37163518cc09b73)))))) (q (q (q (q (q (w 0x2f7a570c69b15c1 0x32642314bdf8756 0x371e16586469933 0x2e9a67cc8b519f1) (w 0x176c63f4ba7800e 0xb2c15c4dc9806a 0x185e30b807b1b97 0x372e1778da71b95)) (q (w 0x2aca6e6c47708c5 0x174c3304dcf89da 0x1e945564dd18ba2 0x5f443e4dd38ed2) (w 0x375e0fa88049bab 0x18026ecc61b04b5 0x33626edc5df1826 0x13942dc4ddd8182))) (q (q (w 0x377e1fc83fd0a0e 0x36a6f0c13703a5 0x303c2f5409b8136 0x4fc0a28ca4981f) (w 0x1f1c25b88e89bc7 0x265605d89949bcb 0x379e06580c50e75 0x3c6f4c0111949)) (q (w 0x33d6187831519ea 0x2c00780110ec9 0x30ea6f6c9231bd7 0x345c0ec4def828a) (w 0x37c609f81d89a2f 0x149a6f9c4490c19 0x42c0cd4df58a12 0x369c01580d09bef)))) (q (q (q (w 0xaa41774df985ea 0x30ae2248c2a9bf7 0x3c2220c44100a5 0x167c5674dfd817e) (w 0x190c04a82d89bff 0x25e64bc80da812b 0x8f2700c57b1025 0x173c005800f0022)) (q (w 0x381619e87a09c07 0x1a2a703c011046d 0x15ec482468b8a12 0x144c3ac4e099032) (w 0x188435088a09c17 0x383e6e984e89c1b 0x2ae2708c12d0d8d 0xe7a35fcaad0d7e))) (q (q (w 0xe7a709c3bb067a 0xcd42744e15830a 0x385e510873e866b 0x2b1270cc0710e75) (w 0x2b16293852d0862 0x368270dc4b71571 0x99c17b4da19a26 0x38660158e189c3b)) (q (w 0x124a70fc3070f69 0xdcc7014e218952 0x51c65b4e2386f2 0x3c0058770996f) (w 0x8e2712c91b0022 0x2142713c0110016 0x23b4008800f0016 0x38ae0b5880a9c53))))) (q (q (q (q (w 0x24a2716c1c51316 0x112447c4e2f8536 0x5e47154e3191d2 0x38ce31e8c609c57) (w 0x38d61bc836906e6 0xda41bc837318c1 0x38e62f68bd89c6f 0x227a71dc29305dd)) (q (w 0x228271ec6610bda 0x38f271fc88f0536 0x38d471b832306d2 0x17541a98dea9c6b) (w 0x2c6c33086bb0646 0xd7c4524e379c6a 0x2c42c4e3d9bd6 0x2292720c00f0022))) (q (q (w 0x38f62e98e3d06ca 0x390e0b781790ff1 0x39162b084491129 0x2252723c16d1005) (w 0x38f2724c8a11a6a 0x38de71a8e370c7a 0x38f61ef86b90cc1 0x392e0f281e90f8d)) (q (w 0x393617089831315 0x4a727c09d0fa1 0x242c7204e51801e 0x394e1af8dec9c83) (w 0x19841918b1b1c6a 0x2c6e71e8e370d6e 0x3c008800b0e79 0x2c6c4524e379232)))) (q (q (q (w 0x274c2484b1b9c6a 0x38d445249d385c2 0x395604e8e4c9c7b 0xf9272bc4d10cc9) (w 0xac0e94e598426 0x397618283da9cb7 0x53272fc2790bd5 0x34003837506c6)) (q (w 0x398e05688e89cc3 0x3996181809d14a1 0x14621d80e100a1 0x3862ea85d10d2d) (w 0x399e555893d11a1 0x20ca198c2870661 0xf92734c7ef03ce 0xc841f24e6b8636))) (q (q (w 0x26ce10889b29cdb 0x157a56dc25515b5 0x15bc0db45b78b6e 0x39c604e81c49cdf) (w 0x85c0ea4e7382f2 0x395614d8e549ceb 0x1cd2315c7890c55 0xeb458c47358afa)) (q (w 0x16042be873e8f13 0x1cd62c087349633 0x12f432784270b69 0x177c6d98dda8c9f) (w 0x15f4259844e9b67 0x2ae432785750b02 0x1e9453489c7155a 0xf6c396872f0e62)))))))) (q (q (q (q (q (q (q (w 0x19ac355444f8c42 0x6c273bc5750ab6 0x4a40e14e798106 0x39f605d81d49cf7) (w 0x295a316c4730c59 0x15d42d94a578162 0x3a0606282f29cff 0x1d1636387450811)) (q (w 0x3a0e065826705e9 0x25aa57dc17f15f5 0x117c2514e8588be 0x1af2744c0b31d0f) (w 0x98c6c64e8b82ea 0x35dc1658d0a9b1b 0x3a3e26f86629d1b 0x35b2748c4cf0b7d))) (q (q (w 0x3a4e2df85bb0b36 0xbca74ac30d19bd 0x1d9c2744e9785f2 0xe3c4f281c89d33) (w 0x39fe25f8e7e9d37 0x1cda74ec4c1164d 0x140c07d8019084a 0x16cc357847100ae)) (q (w 0x69c0e281c30b62 0x1bf44e387a30352 0xe34391871f0de2 0x15e1d5816b0b06) (w 0x3ee0bc8575182d 0x385a0d3cb270b75 0x2c3c59444718972 0x31fa378c75b0a07)))) (q (q (q (w 0x27e42dc4737805a 0x31fe2bb88849653 0x385e60c85490b75 0x35b2288c5110375) (w 0x3a7e2dd85bd0a96 0x16f435d86990cb5 0x299424284029d43 0xcb472b44858cc6)) (q (w 0x5c60b88e8a9caf 0x273a745c5750d5d 0x2b5c2df4ea395ae 0x166c2cf89f91d4b) (w 0x16fc2cf8ad69d4f 0x1a0c54d4ea98b7a 0x3ab617c82e29d57 0x1212757c22718f1))) (q (q (w 0x27bc2dd44858a1a 0xfd43ab85349d63 0x3624227860a8a6b 0x1cac3be829b0c42) (w 0x113e1d3830507b6 0x198c332863f17e5 0x2fce26b8d808eaf 0xa6c1c54d818eae)) (q (w 0x2dde1478b769b13 0x3ace2f784dd0cc9 0x5c275ac6911a81 0x2b44c54eb7803a) (w 0x3aee3958c549d73 0x177a53cc44914f1 0x16ea66ac29b19aa 0x136c4f74ebd95ae))))) (q (q (q (q (w 0x3a7e1128e9e9d7f 0x3b062cd8af71d51 0x2c362ba8b0d1ce5 0x11d402d82c30009) (w 0xe3c358812b025a 0x1b3c3d28b390352 0x1dcc3b489770de6 0xb82002c16b0756)) (q (w 0x15d4482405b8142 0x25942da44759276 0x3b0e20285e28de7 0x3b160e3898305c9) (w 0x6e2763c9470389 0xec44044ec980da 0xb541668d769d97 0x3b3e06582f69d9b))) (q (q (w 0x228a768ca3916c5 0x1f3a769c89f0bda 0x347668e87c30966 0xa9476ac31105e5) (w 0x370e6e188209daf 0x71a76cc25d1d85 0x98417a4edb815a 0x3c7134edd862e)) (q (w 0x3b7e13f8bd89c4f 0x3b8609786c10dc9 0x2a4a771c95114e9 0x1bea772c3030142) (w 0xc145b54ba19742 0x230c05087be96d7 0x2b422488609dcf 0x13a43b78b4e9dd3)))) (q (q (q (w 0x3bb61828cf29dd7 0x3bbe2598bcd09d1 0x3bc63e985750f89 0x138a779c9cb14e9) (w 0x362c41d4ef588fe 0x205c1d889389b17 0x205c0b689029def 0x13a44e4897e9df3)) (q (w 0x15dc2818c889df7 0xa4c12e82e48a07 0x3bfe4bb8c889dfb 0x2022710c4051c41) (w 0x1562780c8e702de 0x3c164ef8f038f4a 0xf6c16ec2dd071d 0x2f02391c7310e46))) (q (q (w 0x2340db4bc1874a 0x2c0088e509e0f 0x3c260bc888e9ca3 0x3952783c3c91e0d) (w 0x2a644994f0b8606 0x3c36527889e9533 0xa8a372c6e5025d 0x13f42ae4f0f8892)) (q (w 0x80c3d944fd8abe 0xdbc41c4f1183f6 0x143428a81669e27 0xef41dd8d049e2b) (w 0x23c431088f29e2f 0x3c6e4a081b29e33 0x3c00580110e8d 0x2c00887409e3b)))))) (q (q (q (q (q (w 0xb546854f1f801e 0x1eb43574f218cc2 0x3c960f188049e47 0x20125c3c29b170d) (w 0x18ec5cd4f278aee 0x3cae16a86609e53 0x389a796c9dd0d55 0xdec4524f2f858a)) (q (w 0x3cce0b581c49e63 0x2ea277fceff0ec1 0x1f0a5d4c44902da 0x38b279ac8291ce6) (w 0x20ac40580ad03c6 0x24ca79bc8af11ce 0x322279cc8bd0536 0x1eca79dc57713aa))) (q (q (w 0x20da79ec1e303da 0x5ac5384e1f9c3e 0x22f449d88191072 0x3d066448f369e7f) (w 0x3d0e45d829b1261 0x1f343e9897d0f9d 0x3bfc5cf4f458f7a 0x3cf464687b49dff)) (q (w 0x22b40568822991b 0x331666288ba9e7b 0x3d1e47983070f85 0x38b47a0cf411005) (w 0x3d2e0ef880c9e93 0x3c0a586c1ed1619 0x322437b87211472 0x3d3604e81df1e07)))) (q (q (q (w 0x3d3e0f781e90fc5 0x3d460f782010fad 0xf9419083271ca5 0x3c0058854864f) (w 0x78c3ea4f538022 0x7d43fc4f5583d2 0x3c7a7aacf550fae 0xda441c4f1f923e)) (q (w 0x1ef475c87c49eaf 0x22ec75c89029eb3 0x3d4e47e8f529eb7 0x241447a8eb91179) (w 0x23d425a87d09ebb 0x1b840a84f5f8b66 0xdb4469415192ee 0x3d8e1b188d29ec3))) (q (q (w 0x39427b2c3211cb1 0xf0c7b247c98f92 0x208c79e8f409ca3 0x3d962c188189e83) (w 0x3d9e49c8583102d 0x202447b884f0009 0x163b989771d72 0x3da67af85751275)) (q (w 0x37b27b2cf651275 0x12cc49b4f6b8782 0x3dbe2d98f6d91ea 0x3dc60f681ff0fad) (w 0x3dc43da81e90f61 0x3dce78c88f69ee3 0x3dd63f981f5102d 0x3c6647b8f190d61))))) (q (q (q (q (w 0x3dde0e28b0f1afd 0x6c40db85150249 0x70c0568ce68a2b 0xc1c4be4ce7838e) (w 0x3cda7bcc09d097e 0x1dcc4bb8f41129a 0x3dee2d58a6b1ede 0x3d667ac83071eb5)) (q (w 0x277c7a484ef1e6d 0x3dbc3b9876712ee 0x13be2d58a6b1ef6 0x22f449d80fb1209) (w 0x3d040028f369eb7 0x3dbc1f5877312ee 0x2412002ca6b09de 0x33744b284ef9ed2))) (q (q (w 0xd6c29085e492cb 0x14ac2ed899a9e6f 0x2fec19185530806 0x3d647a34f6984ae) (w 0x1dcc4fe897705c6 0x241a7a3ccdd09de 0x1f427acc8bf02f2 0x24ec49b89331ef2)) (q (w 0x11ec3314f79917a 0xcb47bec86913da 0x2eec2954f7f89a2 0x3e0e0b481b89f03) (w 0x14aa596c21f1659 0x2c860298b21087e 0x1ef27c2c08501e1 0x70c04e87c502f2)))) (q (q (q (w 0xff42a94f87838e 0x50c0a5823c9f13 0x3e362ac88189f17 0x3e3e45e893b120a) (w 0x12a47ad4f918f4a 0x2cb46f64f9393da 0x28e43d28f8f1f2b 0x2b40e386f70e42)) (q (w 0x3e5e0f4896511ea 0x1a7c65c86191f25 0x21c42ba8f529f27 0x102c28c85ff14ba) (w 0x464254856f0e32 0x1d9c0a985b50b62 0x4a437c89450dd2 0x12a431a8acc94bb))) (q (q (w 0x3d6c4c389231bd6 0x3e1a6f5c1e90a5e 0x4a40f482db14ba 0x17fc3098ac894bb) (w 0xcb472b8dd114c2 0x3e5c7c98deb14ba 0x1a2409481e90d3e 0x3dec7ca89648c27)) (q (w 0x25947c9892c92cb 0xd7c1ad86130d3e 0xda409481e90296 0x25961e08c0c8c27) (w 0x1c8452ecf3f1265 0x198a606cce70dee 0xc8c2548519165e 0x54c6f685b50232))))))) (q (q (q (q (q (q (w 0x124a08cc6890252 0x101408c88f50b5a 0x177c5fd85d10bca 0x1d9c7af892d0ade) (w 0x1bec4a286e90ea2 0x7a466e81c70df2 0x184c12d83690252 0x32e208cc35b06be)) (q (w 0x393c0e3415384b6 0x4640a9892c8a33 0x4661ad861306d2 0x7a46f68b2d1819) (w 0x148a344c1290b5b 0x2b242058a650ad2 0x395c3528cb90bfe 0xda408c832d0d12))) (q (q (w 0xd6c1af861304b6 0x16b465c892c8233 0xd7c1ad81191ef2 0xda4094861304b6) (w 0x16b60c5856c8233 0x14663b989770a31 0x184e4568f3511cd 0x3d247a081c10721)) (q (w 0x1dcc14989770d9e 0x118c2da8b2d0c3a 0x12a427185d71f2e 0x29843318661167e) (w 0xff43d083230c6a 0x10c429785530802 0x45419c852d0a4e 0x16ac61d835d001a)))) (q (q (q (w 0x4641b4835f0d3e 0x138a0e0c14f03d2 0x301c33182d90906 0xc8c31a83c10526) (w 0x25dc7a48ded05ca 0x13bc66e877313fa 0x141454d44638b56 0x104c6638b430a56)) (q (w 0x32c427d4689967e 0x1a2413880091586 0x118e12e82db08c6 0x176407680750c39) (w 0x18d416c866107c2 0x37440078085055a 0x13d429642ad865a 0x198426b85c70806))) (q (q (w 0x8dc00886350cc6 0x9b47598b21055a 0xab61968dd106be 0x9c453086350015) (w 0x118c1968dd1055a 0xda416d869f0382 0xd7c0a781e90232 0x96c65c8d288383)) (q (w 0x125e24b856c88c7 0x2acc69386650d4a 0xff43d0832308c6 0x10c42a9850d0802) (w 0x44408a852d0a4e 0x30ec1ae8009001a 0x14b42ed866488c7 0x3da41fe84f309c6))))) (q (q (q (q (w 0xb6c3448ded0646 0x96c5fd814f0b56 0x1dcc3678a5c8dd3 0x14bc60484a90b6a) (w 0x13cc29685270bb6 0x16ac6f68f69165a 0x1a94374825b029e 0x16ac0a7835f08c6)) (q (w 0x14ac2828b308dd3 0x37b401a8ac30646 0x118c37482711a4e 0x16ac16d835f0382) (w 0x53c0f4811906d2 0x184e24986128383 0x2062002cb2d0009 0x21ac490893b00ae))) (q (q (w 0x1f4202bc8bd11c6 0x22f449d8905161a 0x22ec4c589028dd3 0x15c59686e894c3) (w 0x37b4293852f0d3e 0xd7419f81150672 0x7a408c83691876 0xd7c0028dec8dd3)) (q (w 0x9742d58f4701ae 0x160f483690382 0x141430c895913d9 0x104c663852b1776) (w 0x16ac34f8005167e 0x7040a7811906d2 0x2b467040058dd2 0xda4002892c8233)))) (q (q (q (w 0xda40e08f79000b 0x104c6638f808dd3 0x3d94647893292b3 0x24ec49b881902d6) (w 0xd7c6f68b2d117a 0xda40e080050dd2 0x706230883c800b 0x2e5c6128e8513d9)) (q (w 0x18945dd89691b2a 0x1ba66ed8413198e 0x20f661d826d1439 0x1ff461d8035197d) (w 0x161b2800492d3 0x270609484051381 0x277c0e384950ab6 0x1dcc3b38977146a))) (q (q (w 0x15d422480ad0b62 0x24cc482893b11ea 0x1a841b486a303d2 0x4a428c4b0d800a) (w 0x32e47bf85b10d12 0xb6c482893b0aea 0xd6c0a9451984b6 0x2c32590c0050d42)) (q (w 0xda435181e90a32 0x24b228cc0050d42 0x146628c8b2f86d2 0x1bce05684b30de5) (w 0x2cc6350825b0dd1 0x2eee350825b12b1 0x141b48b0d1662 0x16c228ccb2f0a32)))))) (q (q (q (q (q (w 0x1462586c5831ba6 0x12d4698451986ca 0x13bc3e88b318ece 0x20641af8ded165a) (w 0x23d405684490a06 0x24cc351890503d2 0x2c8429545038d42 0x141b485030826)) (q (w 0x1659785190a5e 0x12281c4130a55 0x2c703400586ca 0x134447a4519801e) (w 0x25dc7398eb90fa2 0x198c25485b50ee6 0x37b4482863d0646 0x1a22590ce35117a))) (q (q (w 0x2c82344ccb91efe 0x141b2869b06be 0x2c86002869d03d2 0x1bec20287511a65) (w 0x25342918b9711ea 0x3ba2603c1291e6e 0x1a2429588f5080a 0xc8c33184a9180e)) (q (w 0x5e41af8ded0c7a 0xb6c1b2869b120a 0x96c71a89330a5e 0x38d445e892d0d32) (w 0x140f48b210d3a 0x3cf40bc88e68d13 0x2c860e381c3015a 0x149c29684310aa5)))) (q (q (q (w 0x301e209896e8863 0x2b44828c2b1eb9 0x24cc259869b11ea 0x7a41b4893711ea) (w 0x1ba44ac4c0d8d32 0x96c606836906ca 0x2cbc34480050d32 0x2cbe69788ae8d13)) (q (w 0x30364b88df5068d 0x16002869d0d11 0xca4344c5f11a15 0x2d0c65c4c2b849e) (w 0x160028f5699c3 0x22ba694c6cf1e09 0x34c64018d2f82da 0x1f4440c8f4d1209))) (q (q (w 0x28b26e9c93b117a 0xc1c5e84a2d86ce 0x2ce44a6880a9bd7 0x381e2848b969beb) (w 0x177a727c4b50925 0xb8272bc2650516 0x204478e4e739342 0x160028a2c9d0b)) (q (w 0x28b63d984bf102d 0x32ea505c17f1415 0x5145e94cbb815e 0x3c160a481d69dd3) (w 0x30c4b64f1d9a92 0xc8c79583e49e6b 0x34c5ab8a1c9e57 0x9c46cb4f3780e2))))) (q (q (q (q (w 0x10ec02942718012 0x34a79fc0ed01e6 0x2b1459f856d00ea 0x36927a0c3fd09e6) (w 0x3d042188f6909f2 0x96c2318d9d03b2 0x36960a48c3f0d3e 0x1d9c4ef8f910ed1)) (q (w 0x16cc7a0c7730d9e 0x198c25485ab14d6 0x3d1e6e880110c6a 0x3c79a86351541) (w 0x3d1c61d8237199e 0x37440a48da50d4a 0xd9c1af85ab05b6 0xf8c0ed836506d2))) (q (q (w 0x2a860028c3f0412 0x3d7c18380a1142d 0x24dc7b287d111ea 0x96c6ed895904ba) (w 0x2a840a483650d3e 0x141b481db0412 0x29ac7a085b09543 0x1d9c2774da58b56)) (q (w 0x13b4442841313be 0x22f448285270a56 0x29ac6d2852f1032 0x8242d581491542) (w 0x24b41b481db000a 0xf045214aa186d2 0x36960bf81d29487 0x290e1af8a431bd9)))) (q (q (q (w 0x75a7a0c36506d2 0x3d1e0a481d31e6e 0x7540348f6b0a29 0x3d266ea876502fe) (w 0xb6c7a6cc3f1e8d 0x75a550caa1000a 0x3d5e0a482711562 0x2a861b48aa11259)) (q (w 0x1a927adc13f0495 0x3c745188d97055a 0xb4c79f80af1eb6 0xda41b38f41079e) (w 0x84c6018ee906ca 0x3d06550832d000a 0x3ba46ea8afb0ec9 0x2bc13887649eb7))) (q (q (w 0x3d6c1e782d31e7e 0xb6c601832d1e82 0x3ba41b2836906ce 0x9c60028aa10426) (w 0x3d061098ee91e91 0x14bc47a8f6d144d 0x2d5c2968527080a 0x2645358f570226)) (q (w 0x3c740e981d71462 0x84c1388f410292 0xd9c1b483651542 0x142d582db06be) (w 0x289e05088f484e3 0x30c0ec4aa18fa2 0xd741cd81d89e83 0x23d27a4c26d1612)))))))))) (q (q (q (q (q (w 0x371479a84051c9e 0x36dc04c8149143a 0x2ffc77e839e9eb7 0x5243e88f5b0686) (w 0x9c40028db70132 0x1dcc3b389fd146a 0x28d47274efd8b62 0x13bc47a87670fa2)) (q (w 0x14bc29584050826 0xf841f18dd11dfa 0x3d246db80990396 0x96c3518a6b0292) (w 0xda410481db0d42 0x393e2d58271000a 0x142148c2910881 0x3346f340518046))) (q (q (w 0x379e16d8e668883 0x32da70cc1cf1c31 0x3845704cb78272 0x309e1fd8c2695c3) (w 0x55257dc20715f5 0x5246d0415587fe 0xafe1fd82be9b43 0x377a607c5c9181d)) (q (w 0x172c5e74ddf8a0a 0x18b62e5862c979f 0x2ea2732c1eb1cc9 0x95c3ab4ba983be) (w 0x360612b8d808eaf 0x26fa0a8c1e502a1 0x42c70c49bf841e 0x2bfe10b8afe9c33)))) (q (q (q (w 0xafa6d7c3fb1b5d 0x374424242bf886e 0x36061928d80890b 0x3cea5adc1fb16b5) (w 0x84c7274e6783c6 0xd947294e4f800a 0x393c1b48e5397b6 0x64c50e4e4f84e2)) (q (w 0x52465a81d31e92 0x3cee25a84909dfb 0x24b2273c3f909cd 0x75a727c3691c9e) (w 0x326e65a81d31936 0x72c0cb8d3b1b6d 0xb646f641cb8292 0x352c50e806900e6))) (q (q (w 0x16ac6678dc50c86 0x2bba321c9970292 0x341a180d31776 0x190a5ddc2db0012) (w 0x5244cb8bbb0d46 0x190e1b4835f06ca 0xd741cb80951bd9 0x64c0c781cb199e)) (q (w 0x5242d58643032e 0xd9410782130412 0xf841b483e306be 0x393c13880050d42) (w 0x140a482711936 0x1f142bb87b2812b 0x9c61658e268397 0x110a1cbc63d0cc5))))) (q (q (q (w 0x2cfc6a743e1880a 0xa0c0068111022a 0x189451382e28c87 0x37ac3b985e713fa) (w 0x24dc3e88307160a 0x30fc321835d04ba 0xd7c0ed8149125a 0x25434e825b0426)) (q (w 0x3dba513c2db000a 0x24142bb8c7f13c2 0x13b44b484130d36 0x206445e852b0a4e) (w 0x76c0a48a270a5e 0x1404a869d0412 0x289e04a869905b6 0x289c58d83651a4d))) (q (w 0x2eee04a80050292 0x171c2958d250a59 0x332c1af864306ba 0x1a745dd8b1b187e) (w 0x2542d582db144e 0x1410782130292 0x5c786d2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,472924145463132199),(2,869295344000442415),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1188999232510689289),(19,109962371203209),(30,1425454),(33,1080987069898670224),(36,65289410570967669760229511),(40,114910240563337),(43,623996740063539175849483042847),(45,11142189231282564972561),(63,75264635255000071962632344),(74,1135013221251162159),(77,673463562802440916150167601159),(112,16711983320),(125,309514329630138465305336471574),(128,127242468005662085500534803),(130,8117414157133615882380),(140,279803768576604378913216659487),(152,87421443301514),(168,1072082975572320985181528924174),(169,128658364293286),(170,8892389116998885998797),(184,117570471193471488694116358),(198,707150362641645626),(211,8412728728487684472985),(223,4612208486566060326944),(224,1058459725174284427),(229,8043483056850581823504),(280,161630893957126),(283,91819019944070),(284,94018043199622),(285,98416089710726),(286,124804368777350),(291,122105197422654854925770786),(292,92918531571846),(293,95117554827398),(294,99515601338502),(301,1917155),(303,14295441555),(311,819750800968704134),(312,1067478468093370536),(313,1035927981128999046),(314,1035927981531652230),(315,1085495067303846033),(317,9187523510829667696793),(321,102266662445202),(324,62871485144761566481203340),(328,128103306305670),(331,2170465435547780508135207559380998),(335,8892393620597372199057),(336,10994736874783114616842),(337,10994736881380184383498),(342,337600155745882219840054294508004655153297),(346,1053944579064430763),(347,1053937981860438154),(348,1053944578930204810),(351,138555176919241),(366,94902890714776554564698127),(403,9150454358654395351185),(408,1080969475564880044),(409,1080969475564880016),(410,41376602678799061265625369024492331040),(418,100067639189650),(419,136355885252788),(420,102266595106962),(459,1139543210835968173),(465,1441187618846318624),(487,1135011022429847708),(496,8560262142083443261511),(506,14499591248083033849922),(515,309514329630174497402702397472),(516,179225227747334),(529,8117409665079062012051),(534,5050916748228279694518374927654944),(536,9150593983438795243670),(538,109412682498185),(544,932341339932188702),(550,1103507267864068296),(551,20771479611373918284407259527203119136),(552,262466865186225991416331452422),(553,12175328519691929477130),(558,1058466322915647686),(561,23021416408437424933376626407264086778978149531798),(568,153824247165813226898073070772647151149090),(570,1135043460169736285),(578,1085489020795486384),(579,111225787599529900205940815),(587,66499000698579723998519450),(590,66499000698578620929720463),(627,1008923428546789520),(628,12987016787981905813536),(631,871585959134110393705056444448),(638,7017961338679986557122570189225990),(641,127008090218646),(647,1103507267595632840),(648,66498926925102680015872140),(650,465519862336850895076083253388),(652,1026919682631073959),(666,30226429389155004641198104),(669,9334975834338937225364),(684,114860719424487787185266717),(691,14832787611),(706,2515266406971510306941989988876316),(711,1139536064883155144),(712,8560329705974465634478),(713,9335174022963675136160),(722,1139536064882999453),(724,1135028616763613340),(726,8117553796212875042955),(731,27808651491857247890653210),(737,127006881423459),(738,1062978720112394410),(739,869295344201769007),(742,1675407238955171892),(756,9335137988668561154249),(757,197919140020264),(765,1117024664621465768),(766,1080992019110232232),(767,1117020816129196200),(768,1117024664621220008),(775,1139547611097555113),(777,3724613767408013140317429329878113640213905422),(779,130305752514731),(786,127558852821199),(789,14905473674646081077292),(790,307042076882487431396084695084),(791,13429788193594314162220),(792,7084346957107501006992),(802,1135039063399415980),(803,1080994218401956012),(804,1135037413930541228),(805,1135039063399170220),(807,111234162421339913628229664),(813,130307833077937),(832,1058442130840871051),(836,76171219020334484220641449),(837,138554908500148),(838,3579064710499651502097),(862,14351864145614343323654),(863,37783101309053563100954672),(864,14499438098204019736582),(865,117269494144196338226946082),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3023169),(870,34230825710270524949803236613811257358),(871,3547451),(872,2535566147130843000300927109513230),(875,3219725),(876,1035943376841785487),(878,3481873),(879,3514641),(880,3547409),(881,2072803),(882,1765424249612419078),(883,3318039),(884,74962256293718162045993111),(885,932333094467485841),(886,3318043),(887,3416349),(888,2170445636063934371261629612638225),(889,279803768576604364068803043350),(890,3023135),(894,3514655),(895,1950141653927059470),(896,3187015),(897,3186983),(898,3252597),(899,788217906391629963),(900,14647165200672710262850),(902,3350823),(903,72846340947973834312122568),(905,3350827),(906,1445681871819456550),(908,62871780463815627174445190),(910,34155991687194967395319822),(911,3383611),(912,3416379),(913,1059696320886729280101571313679),(914,3121467),(915,3350845),(916,80273610948675),(921,4169432579004432777248),(922,122408351372412926619615298),(923,1049465169229701263),(924,80273610948709),(925,711649014735487006),(926,126453636219014),(927,15052993570294320398402),(928,1080944184179867760),(930,21763284487978060213207046),(931,702641815480746012),(932,1013416029702013078),(934,3023183),(936,3481935),(937,564568667813843078033297686688),(939,9187564032779745624237),(940,623997044287575777868986876104),(941,10551893412126692425745),(943,3514715),(945,8560329705974465609902),(946,136349240868998),(949,1121528813870399686),(951,3023201),(952,1053922586415644778),(958,3383659),(959,3416427),(960,3481963),(964,123617277192009961460531234),(966,936862532081139847),(967,34156139369243293977493518),(968,1013423729370775712),(969,119861331779730),(971,3416435),(972,2842959),(973,5111781311226121239412233716981960),(974,11585118278274758623261),(975,824256598411174023),(976,1026919683100868776),(978,3416445),(979,1441187618846146589),(981,118761216139399),(983,1504311682318065678),(987,1085489020191482032),(988,9335174029561080512725),(996,810742502202146832),(1005,684627416971264024),(1022,1035943925054292115),(1023,1040455772629557383),(1038,34156139261156903793066016),(1039,1044962121035997319),(1054,8523233532199885226122),(1055,100953275647418391828496463),(1057,100065357152390),(1059,837749804301860922),(1061,864771402066083904),(1062,9187505493132019638479),(1064,927821796849270862),(1066,981864992377716826),(1068,1008886590141939808),(1069,24181431311140196295327758),(1070,7822338331537795268742),(1072,23879015370781403396653070),(1074,34156139337730741036646417),(1076,8634116677870720508108),(1078,8634058125577939419334),(1080,1135006073687965820),(1082,9187564044322335940742),(1086,824246703410593939),(1087,824246703410585742),(1088,9335174032309725266120),(1089,1117024664621359281),(1090,12765561280206010277917),(1091,1121528813870399695),(1092,8523377666083483992210),(1094,1657452763560935472),(1182,864786795631353905),(1183,12322934001327489499206),(1184,125359158403281),(1185,113813011112078),(1186,3383583),(1187,2629919),(1188,2842945),(1189,1292568831210160160),(1190,10551947470165694996502),(1191,932357836364963985),(1192,3547457),(1193,238048629882912),(1194,157784281055264),(1195,8264979067335235330075),(1196,9150666051479267827862),(1197,125358889861273),(1198,3383599),(1199,12986944725439260139551),(1200,1035947773545144347),(1201,29319698112917294823981078),(1202,8412584596254762442891),(1203,1080990364070584401),(1204,69521020050158875686846614),(1205,116009685147786),(1206,1040456872140914830),(1207,8412692695292820635790),(1208,136355885293748),(1209,1026937277300465809),(1210,8412670174545636294795),(1211,3547423),(1212,111526358554691710335696904),(1213,1058448728514674830),(1214,309519165923712734181814820878),(1215,1441214007527989280),(1216,8855419025868775497821),(1217,2482463),(1218,8855139778499468304443),(1219,119861264638153),(1220,1026932878515314823),(1221,10551947470165694996494),(1222,11142315338119512449038),(1223,747772005199160331514836926478),(1224,1008911880251637793),(1225,119860660592730),(1226,1013406134097330321),(1227,100615985512590),(1228,1080959577744744497),(1229,132506722082992),(1230,14027399318),(1231,72846267160992591470190726),(1232,1364608281359892494),(1233,19647258443765338347929626),(1234,1013416029701980302),(1235,118761148563591),(1236,1445681871819423758),(1237,14508844000472858901004302),(1238,1044962122311065775),(1239,1017919076418715694),(1240,19647258394216945615552526),(1241,1013424278857834649),(1242,936862535503929483),(1243,37782916796570231252451357),(1244,1715924790516776992),(1245,1085491219751624864),(1246,87971601793177),(1247,106113543643278),(1248,5570617367),(1249,819742552953045038),(1250,7416311780993062305928),(1251,3514721),(1252,2892097),(1253,1445708812874547232),(1254,29319845686888028321480733),(1255,1085491219751575712),(1256,3514703),(1257,24181431311148993462222862),(1258,1292586425543950368),(1259,3121473),(1260,1932159145617358880),(1261,29319845722916825407553568),(1262,3121499),(1263,3383643),(1264,2892123),(1265,2842939),(1266,2580767),(1267,1134987379708313724),(1268,18112759891526742782501742838389424141),(1269,8412728729038447321295),(1270,127007553347786),(1271,1139536065151606984),(1272,9298244509316563935374),(1273,8043496567099238236206),(1274,3481903),(1275,8264857495984155508782),(1276,1026944424327389391),(1277,126455515504774),(1278,3547439),(1279,792729753295634571),(1280,1139516820342284448),(1281,1040432131183337622),(1282,96218677321870),(1283,14564114585),(1284,115460935983254),(1285,932333094467510411),(1286,932347937941610635),(1287,932341891634380959),(1288,14315123807345938333762),(1289,720663361889706131),(1290,842261101920067731),(1291,1589797059895279630),(1292,120411019985043),(1293,7084265876919165763648),(1294,824241204979908742),(1295,842260551895662682),(1296,123616834470152191827386402),(1297,788217356300238987),(1298,842269348257251467),(1300,1445764887162249230),(1301,932341340804694166),(1302,8855139796093801996316),(1303,19647258394225192422604814),(1304,120407261962387),(1305,986388934446801043),(1306,3383631),(1307,2892111),(1308,3416411),(1309,1135044010932404336),(1310,127007553347726),(1311,2744607),(1312,24181431293125797785845777),(1313,74962293016045881507709085),(1314,1139543209829310624),(1315,1044962120432017583),(1316,1040432130981970062),(1317,1134992872366907451),(1318,1035930179346112573),(1319,5050916748228279694518374927663136),(1320,2398292919958622093326),(1321,1026942225639629000),(1322,121508115734677),(1323,842269899086766219),(1324,1085495067303862445),(1325,8855450584058294812829),(1326,777502516148493539412584661039),(1327,118761551216787),(1328,708174246064032542235635736590),(1329,1035930179481075739),(1330,132505715417264),(1331,72543814295617704243101838),(1332,3481969),(1333,1135030266030686301),(1334,1135039063399211180),(1335,1080987070167130256),(1336,94905289007684416478355482),(1337,136351657074840),(1338,1441187618040840209),(1339,2398292928205429145614),(1340,109411771653779054783848495),(1341,70730204160228680669446282),(1342,716158662750707862),(1343,87421711761561),(1344,136352328237229),(1345,864788446912544912),(1346,15975290227836303171606),(1347,7969930299079226892424),(1348,240188175867049786649616834577),(1349,1135037413930401964),(1350,2398346977998832664602),(1351,1013428677709660310),(1352,11142315338119445266446),(1353,19647258394225192691040270),(1354,8265127720761850642528),(1355,8633913992245169733770),(1356,1117021362932006955),(1357,1085492868750647503),(1358,932333094467453063),(1359,1058466322848465038),(1360,1117005966949605391),(1361,1950091627960090666),(1362,1085491220020134095),(1363,127008090218643),(1364,69823878608786598065922194),(1365,1080943079768596527),(1366,14020088508102268911676),(1367,8412728722990328021142),(1368,69520097640890996886749327),(1369,1035943376841785478),(1370,123708951306390),(1371,8412728721340859244694),(1372,13577366650333239574576),(1373,127007486197902),(1374,1026944424931451097),(1375,123709756711120),(1376,7084252354570109820987),(1377,14094229639),(1378,1026942225169875094),(1379,136904701452438),(1380,132505044336841),(1381,8855301946026721869968),(1382,74962293209726508034818248),(1383,125359426838732),(1384,115462613680263),(1385,1013430876397363357),(1386,8043730777923791315082),(1387,1121521666642092236),(1388,100615380688935),(1389,136352328163480),(1390,7084387452663326171179),(1391,1026942225236975816),(1392,1121523865262686420),(1393,1026944424931451080),(1394,121510666330258),(1395,75264635363109006095352008),(1396,114363102478351),(1397,932356186829086879),(1398,1085491219147604166),(1399,8486326530506415587462),(1400,69519986919886462005698694),(1401,106115020226720),(1402,74960522106096258303393944),(1403,1085492869623087313),(1404,1135044010866049236),(1405,87421711687819),(1406,123709555318944),(1407,1013416029701955726),(1408,123709823721632),(1409,1013397337668722827),(1410,12987016787981636993041),(1411,986376289995956366),(1412,127008760782983),(1413,14094508182),(1414,309519165923789311319203905565),(1415,2842911),(1416,1013430876196315281),(1417,1711436585125773363),(1418,136904298872982),(1419,1441220604597633053),(1420,123315045737123898500644930),(1421,139104396050625),(1422,118761350160531),(1423,13356005721448725102666),(1424,5801308950768048777592174132060182),(1425,1121528813870252208),(1426,27808651491856696322809878),(1427,1026944424662892697),(1428,8412728728488490205391),(1429,76171219020335037466517712),(1430,106114483200145),(1431,8265123232005697019962),(1432,13023838208638473871374),(1433,129206845071506),(1434,29319698112917294823981070),(1435,309519165813032273038830600224),(1436,10551803340134145040406),(1437,5756068777307792465944),(1438,515043509127709532471063355532),(1439,127007687565462),(1440,9298244509318241714379),(1441,62871780463815627778539664),(1442,114363102093451),(1443,1562802403186245664),(1444,29319845736440270149648410),(1445,716156463458951310),(1446,29319698112943136233275424),(1447,13577312604388730871887),(1448,1085494518957400233),(1449,118760745910407),(1450,309517654212968340240143351840),(1451,127007485812883),(1452,9187577559523492823249),(1453,563003285641371677),(1454,14497235079),(1455,113813011087441),(1456,114363102478471),(1457,12765709898993713274909),(1458,1121528813870244045),(1459,34156139369260888311283782),(1460,1035946675645563080),(1461,111225344855148633803726895),(1462,75264635363109006095425736),(1463,136904298954960),(1464,1562802403186180128),(1465,130307229155533),(1466,136904701657257),(1467,127008761110697),(1468,1058460275534569670),(1469,623997044324487280414646984908),(1470,1121523315976560841),(1471,1121530463808970968),(1472,4462655056206179564921321405194380),(1473,194068164771872),(1474,945869183727558791),(1475,94904624852840169098043423),(1476,184172560121888),(1477,1080992019110232231),(1478,12765561280205473407007),(1479,74961665912330613857763511),(1480,1013428677173059743),(1481,9187514500330804592840),(1482,29319698112943135964528654),(1483,127008090243279),(1484,1418702609883824188),(1485,1121528814205984976),(1486,544757696257681158551681302668),(1487,104576695564619044209549341),(1488,1292595222710714416),(1489,123708816728209),(1490,132506722107561),(1491,981886983818403975),(1492,34156102417216046910119953),(1493,34155069322960336895287313),(1494,932353985255563403),(1495,869298093987979421),(1496,127007687098503),(1497,1661881594719895584),(1498,4612208486017445355549),(1499,1085463728873414798),(1500,34156139369260888915304480),(1502,60147454136610015368790030),(1503,202864257794080),(1504,1292568831142920221),(1505,2398346963154150572054),(1506,544757697290793403921059741836),(1507,100067437764751),(1508,14497136663),(1509,792729753094414482),(1510,1589832797848731696),(1511,277331515939597768003812868140),(1512,34155991763778151360233489),(1513,720663361621205127),(1514,123705729687694),(1515,1589806406549372957),(1516,8560329705972183711912),(1517,1085473625619144864),(1518,13577366650333239771216),(1519,562999986770894877),(1520,14496743507),(1521,819742553893200006),(1522,7383693401798483610300883088785451),(1523,29319808829428677921341469),(1524,12323893258702270578760),(1525,123708346933398),(1526,127558852821031),(1527,118761349963929),(1528,2744641),(1529,1085492868750647441),(1530,14020088509751939129436),(1531,119860996235415),(1532,119861264679110),(1533,132506655146185),(1534,1558361475721682970),(1535,842273746773524627),(1536,4612122915974116933661),(1537,1085473625686147217),(1538,136904701657289),(1539,8523422702080093708430),(1540,1085495067505336465),(1541,118760544854169),(1542,136355884990614),(1543,3874140543242431954978),(1544,37783211944482009621430304),(1545,127008761258150),(1546,127008089751687),(1547,29319845686869884500394006),(1548,8892357587952868163744),(1549,13577366650333038239821),(1550,1085492869623152800),(1551,309514329630138468605683433504),(1552,981903480251359433),(1553,14631444681),(1554,127008224510153),(1555,9298244509318174744777),(1556,102816619479187),(1557,9298244509318174482601),(1558,1026942225773822109),(1559,194068164870176),(1560,127008089825415),(1561,136904500256972),(1562,14020088505352482938909),(1563,1026934524561440903),(1564,11806479192865622065184),(1565,837770147146154130),(1566,8523233532199885226119),(1567,1040433780786192519),(1568,1585386372356243488),(1569,819742553490407558),(1570,136904298832075),(1571,309519165923712737481087778833),(1572,127008090022023),(1573,9298280537015480721624),(1574,76171514199764864455123160),(1575,1135044011470029001),(1576,1445681871819456526),(1577,123615100291544634567647238),(1578,1441220604597854240),(1579,1441220604597805088),(1580,37781330205425513064038426),(1581,122407096840658888262115334),(1582,1026944424931295389),(1583,8412728726288929980573),(1584,100067639132328),(1585,1085463729074946190),(1586,932356186829086859),(1587,8486322025257252274310),(1588,75264524660127665212891353),(1589,1085463728604979342),(1590,1044962122311000233),(1591,1013397337870123150),(1592,936862535235526815),(1593,1589821252104241226),(1594,842273196547989638),(1595,29319698112943136232964110),(1596,1013430876330262673),(1597,87421443252359),(1598,869298644146520221),(1599,12765583798204147130397),(1600,1040428282691272873),(1601,869298644482179240),(1602,1085497266528559277),(1603,12953419929),(1604,10551947455322220896270),(1605,128658364219558),(1606,711654512695975969),(1607,309519165923766777377276010522),(1608,1360178899908419598),(1609,68916852369334729495330955),(1610,1657454962584191024),(1611,118760544723082),(1612,113263389532298),(1614,98416425255046),(1615,8486488675484553076870),(1616,9150593986187708924065),(1617,579422437386256546727319519370),(1618,788210208669253766),(1619,936862534161784971),(1620,8523413684433464967302),(1621,8043465016613079097377),(1622,1008926719497068587),(1623,11806208973588706598929),(1624,117111881121927),(1625,67707557569739948162424879),(1626,102815075917971),(1627,87421308977176),(1628,127008761307302),(1629,986376289995858059),(1630,8523413689381267292294),(1631,69520097640890996886749318),(1632,119860056211602),(1633,309519165923789295375412863002),(1634,8855274904080005603375),(1635,1876175),(1636,124808462950539),(1637,15638012054),(1638,118759269515411),(1640,96718677547955175890878481),(1641,1121528813870399654),(1642,747785909949320968928634470447),(1643,1022436975872401546),(1644,720663362090942603),(1645,1121528814205796553),(1646,927828394320977935),(1647,13577312602188029493265),(1648,571996610133431802201134842000),(1649,1085496714558021774),(1650,842261101920100502),(1651,5801279234161443803717103689916438),(1652,8855274911783164182555),(1653,326708294806619842374464943902371619274779),(1654,12987070831177165439005),(1655,12322934001327489499150),(1656,7600923311624432263215),(1657,7600923336362504347663),(1658,8412584591307564245134),(1659,68915892971992665942253714),(1660,837768498281513018),(1661,788217906391597191),(1662,788217906391621767),(1663,8412526042313250930856),(1664,56826413423925238221193362),(1665,842269349062525062),(1666,810742502202261534),(1667,864790096045736000),(1668,7084337941660231131200),(1669,9298244509318241452204),(1670,842260551761551502),(1671,7084391984856363483200),(1672,11745444009),(1673,100617260753031),(1674,127008760971335),(1675,6752256015937081335950),(1676,6862977020473640075402),(1677,127006881923177),(1678,1080977169931051089),(1679,9298172442926029996188),(1680,8264857502583775559738),(1681,69521278358630096050471046),(1684,130881606417896453616132125),(1685,6863013050369096958087),(1686,127558852501670),(1687,8043618117555973234715),(1688,8043618171433854951451),(1689,12322906976431257542726),(1690,12322906976431257542670),(1691,87971601817747),(1692,8301958174457740894356),(1693,981876538055213191),(1694,96217939001479),(1695,824246152782233734),(1696,9335151509361906786461),(1697,1121523315976560787),(1698,1026936727209050259),(1699,9187577554024525258919),(1700,824246152782291087),(1701,109412078534791),(1702,510083890325488161882828259462),(1704,981867191937917063),(1705,981903480250876050),(1706,76170628652458287555674268),(1707,56826413423925238221193367),(1708,198464533487622),(1709,9298154428528594616476),(1710,819734302320615439),(1711,842269348727054478),(1712,103916399616169),(1713,8633787863964255625246),(1714,623994626140594960057253593254),(1715,7969939295830436675730),(1716,1040455770549117063),(1717,6457072074813548388382),(1718,1026944424327389329),(1719,70729023428980979902275750),(1720,128655344132265),(1721,226503757791264),(1722,166580374077472),(1723,1121528814205984944),(1724,136900741677086),(1725,8892357587952868196564),(1726,1139547610761887925),(1727,12765628834750780792858),(1728,1121528812594897041),(1729,238056146214944),(1730,69521278381151396816339144),(1731,16108036313),(1732,11585037196439035723823),(1733,9298140884736309698590),(1734,1121523315976298665),(1735,1013423729169260689),(1736,9298280541963685331113),(1737,14496882823),(1738,1117024664621293736),(1739,824250002012627091),(1740,1080981022584717456),(1741,5111783786803894559283983398060176),(1742,986380138286637190),(1743,9298212923638247186507),(1744,6752310067928769839134),(1745,8302021236950171861131),(1746,720663362091008139),(1747,96768768655499),(1748,134704805863570),(1749,626471413208890032881357258924),(1750,941344690761965702),(1751,1085491218744606873),(1752,8892344068353730928655),(1753,74962256293718159898493070),(1754,6457076581161753460870),(1755,842273746303697030),(1756,136903829086409),(1757,842269899086880907),(1758,1080977172481187921),(1759,869294795721678993),(1760,1026944424058912928),(1761,927841589400035343),(1762,108864201736338),(1763,1080994218401956011),(1764,128106460790951),(1765,8744810635517526139046),(1766,981899631557959818),(1767,1035941174060302419),(1768,16175112368),(1769,623996741244265936997616836639),(1770,824246703410618515),(1771,7084252339176946802713),(1772,1859755),(1773,9150666051479267508390),(1774,788217906391654539),(1775,8855450582408893153424),(1776,824246703410593945),(1777,6752296548333794738314),(1778,8265069165717538734161),(1779,1080969473349263407),(1780,564555066033151200969620537478),(1781,34155991763778151293124625),(1782,136351522848936),(1783,6863013045421898612871),(1784,824246153319178382),(1785,13355924648408021327914),(1786,86446239585456102966550550),(1787,8043492070650799120522),(1788,62266173752288553118916752),(1789,1058442681200779430),(1790,62871780364736984255660168),(1791,1026944424931434653),(1792,1035913684591550555),(1793,124806650757288),(1794,8412557571359201657000),(1795,1103508916796039375),(1796,1117012564825317469),(1797,5111783788315346990716298077077704),(1798,842273194265944173),(1799,309519165923789313519502458912),(1800,1012654900665982928595003260938),(1801,6899906541816393212058),(1802,6936818042713054355603),(1803,9187564041576979857568),(1804,85222285762590),(1805,111225787599529898527817745),(1806,824254950485901447),(1807,8855148803289835233310),(1808,1504317187862159374),(1809,136904432951468),(1810,1053941280395296874),(1811,1026919682631098536),(1812,927840490828922958),(1813,981870484633411611),(1814,86446239585456102966550542),(1815,1053968760601698347),(1816,8265123242997524987979),(1817,9335137999111572586664),(1818,139104932995265),(1819,126455918198952),(1820,75264524642109965081100456),(1821,96768768655403),(1822,139104395731126),(1823,1053944579600277547),(1824,1008905284121591904),(1825,711654509138894875),(1826,104579684274937754108444698),(1827,6862891406993494630427),(1828,100953939941889617062133774),(1829,1008885483583037465),(1830,225322920576877649162462814222),(1832,1139516820207952017),(1833,9150670534185556828320),(1834,264946673646399610962649014289),(1835,1040455771018895529),(1836,869298093987979409),(1837,720663361889624199),(1838,11806425149670160719904),(1839,197919140020263),(1840,1121495823622004875),(1841,8265069139324829949967),(1842,292759816382890001),(1843,3579078221848289452046),(1844,1035914785914888225),(1845,869298093920878737),(1846,869298093786661009),(1847,6936696433977169379421),(1848,10551749296938616569873),(1849,14508844018487257410519054),(1850,1013416029702013070),(1851,114860718573298112166322250),(1852,56825417187140972093513867),(1853,1288112508703596570),(1854,788217906391629969),(1855,106390084321065885076029457),(1856,932341891634380939),(1857,932345739992227975),(1858,810742502202245148),(1859,986402681496125579),(1860,986402681496150155),(1861,14020088509750865256508),(1862,623997044324487282614945054891),(1863,1085497267669303441),(1864,1013428677307007121),(1865,8412728726285708402833),(1866,13577312602188029632529),(1867,96218677100593),(1868,15200626076827052007456),(1869,18136064199188363872485390),(1870,8412728726838752960665),(1871,1026944424863801489),(1872,76473561115164140616687776),(1873,75264524628598617919791264),(1874,9187505493131415617696),(1875,75264044999739703767072925),(1876,9187505493131415257245),(1877,76473745672688417816322255),(1878,1360184397399375886),(1879,1013430876330533009),(1880,9335079445721628868768),(1881,1085494517279621265),(1882,76473745632151621244133533),(1883,963137300016940955029874106391),(1884,86441553765684210439553055),(1885,1855551770315939872),(1886,9187505493132220924064),(1887,9335079445721964486801),(1888,75264524628598619060306077),(1889,127558852329543),(1890,14206428078128464511811598),(1891,1445673074652561422),(1892,66497856824778177679360139),(1893,7600761188634916823101),(1894,1121528813870096557),(1895,932341341542989959),(1896,15385147557460469604381),(1897,136904835514480),(1898,788225053955334286),(1899,842269349196734606),(1900,127558851551271),(1901,10551893420373096783894),(1902,824254950418817166),(1903,70126220951324129169359015),(1904,19948530510337430280814598),(1905,1950094375933706257),(1906,23878683284360327426474001),(1907,7600923328665922953231),(1908,824246703410520199),(1909,34156139369260889183739936),(1910,62266763971508573785415695),(1911,34155991763780352463994912),(1912,9298140877039728304144),(1913,29319845686888027516043281),(1914,8265136755452319170704),(1915,9298239962829606625341),(1916,8855419025868774957083),(1917,34155733486838174628306976),(1918,8523413678386218008735),(1919,309517351944682983435171766286),(1920,8043708243427744768027),(1921,37782289436108549129478158),(1922,100616052662414),(1923,76472675437228434505547921),(1924,837769592356200475),(1925,264946673867810079443064709137),(1926,5050916733418938404239167537512480),(1927,737839769391406242160554893322),(1928,702640713217089569),(1929,100615918395422),(1930,8154420235271450837128),(1931,6973711525362110013470),(1932,940910601039015841510602686524),(1933,564566249851307184059699069068),(1934,824246703410528401),(1935,1080962878159519856),(1936,9298244509318241558704),(1937,1945623766286172220),(1938,7084252339176946802719),(1939,7084252339178893434944),(1940,9335174030110903369933),(1941,1085495066498539680),(1942,1562817797959811164),(1943,1026919682966642856),(1944,12953501849),(1945,10551803340134145040398),(1946,8523422696578978332811),(1947,571983612926258134354341519494),(1948,1117021362930966571),(1949,12322861933837510909966),(1950,7600896314764337471503),(1951,435805674616520401644369838214),(1952,932332544376094859),(1953,8855491099955487432747),(1954,41875550224941885146564326238527291406),(1955,69822218374790119299350662),(1957,8264843959342521901073),(1958,69822329095794654851621008),(1959,864774697848676383),(1960,711652310518341665),(1961,981883686357368922),(1962,711654513232846881),(1963,69520097640890998094823583),(1964,9298140900131283918875),(1968,105565398573120),(1969,105565398671424),(1970,1135043456008986717),(1971,9298239962829606887517),(1976,711652313672720417),(1977,9298240005716868702286),(1978,8855139800492855271457),(1979,264946977058585738679398121486),(1982,72846414748459278496555184),(1985,8117414155483744403483),(1986,62870636653077122505597064),(1987,708167595791243854139286085654),(1988,9150593986187239162008),(1989,124806851911818),(1990,940939013525957931114429112379),(1991,940939013525975996096715374748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521449,get4 s2521449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42321c3651ead 0xd941b384310802 0x20f479b81131ca2 0xd7c34e8643187e) (w 0x5240e981d700e2 0x1404a85c706d2 0x243a002c2db0b56 0x1a7c7c740958c42)) (q (w 0x190e0a28a9c8b8f 0x15b21dac3b51bd9 0x161c57b4a278a0a 0x166c28885ba953b) (w 0x2eee0f287b28a23 0xed259dcb3b0fad 0xefc6f643b5876e 0x326e40c83bf965a))) (q (q (w 0x2eee59d81dd1775 0x152e2dd854b1831 0x333e2dd89711d41 0x8ea692c4b712f9) (w 0x9a46ed4d278686 0x353c1af8e029a9f 0x20b218ac30f062a 0x323664687c71e96)) (q (w 0x13ea727c1dd1019 0x10145e44ddf9bbe 0x15e02b89129793 0x27441c81491349) (w 0xba425149a58132 0x2e0469c4f498b8a 0x1ba25c0cacf0b3e 0x189465c8959050a)))) (q (q (q (w 0x1ba61838d24850b 0x25661d5816b0719 0x3cdc5c287931829 0x74c0eb8f1d032e) (w 0x1a925c2c149196a 0x74c7a38f1d0322 0x2a3a692cc3f0292 0x2a3e26a8d6d159e)) (q (w 0x356a79bc2d31679 0x104c7578e910f22 0x74c0bf8a1c8f23 0x356e61f81491baa) (w 0x2e0457e8c250805 0xf041f282cf0a22 0x14466ed85cf1c06 0x3640d281a30d7d))) (q (q (w 0x1e544bb86e10eb6 0x1f4418384b71572 0x89c40c883919ba 0x23d40ed8223042e) (w 0xb8c12e8dda8347 0xd9455c879513fa 0x24cc3e88307096e 0x222c05689370d42)) (q (w 0xd941da41a591ea 0x2e1441c81a5064e 0x96c49982850346 0x68e44589370d42) (w 0x1c8451c87a50b8d 0x39cc0e28a990dee 0x1f440b58307134a 0x85c11388191072))))) (q (q (q (q (w 0x22f449b81db0446 0x222c00289130346 0x16f20d2c92d1276 0x3a6c2b78129151e) (w 0xe8464d816b191e 0x2b437487d1064e 0x2a64142883911ea 0x248c12d8d251266)) (q (w 0x22f41b2888b126e 0x14421dac93b0346 0x27d47c782e304ba 0x1bec3908a390f4a) (w 0x5e40f281c50dee 0x26943fa8f4d1072 0x1f441af8367060e 0x68c45e8365126e))) (q (q (w 0xed434f89051276 0x222c0028913034a 0x3cdc1e74511925a 0xd9c54783df1a3e) (w 0x2e061b281491ab6 0x71437b8bdf1da1 0x7741b387f4970b 0x1e4447a80ad1e06)) (q (w 0x241445e893b1032 0x244c1938b811072 0xefc4968923000a 0xed434f8511064e) (w 0x24b40d18365034a 0x222c00289131276 0x376418a82ee8347 0x68c1b282691bb6)))) (q (q (q (w 0x14bc5f041a3925a 0x36c451e8cdc834b 0x104c57643158132 0x13346704327888a) (w 0xc9c47a43b58826 0x1bdc51c8b9f0abe 0x2414704816d1912 0x206435086a31266)) (q (w 0x1e942e38a5c864f 0x71437b87211472 0xc5419388bd02d6 0x85c11388191072) (w 0x222c00289130446 0x68c49681db1276 0x1a8412d8efc864f 0x20f41568d96877f))) (q (q (w 0x1c41df8d251e9a 0x5240e981d706ce 0xb5c1e742ad86ca 0x3acc26f8b3d0cc6) (w 0x100a16bcc03065a 0x1a7c2c38589184e 0xd9c16b8dd2865b 0x248c60e832d1ca6)) (q (w 0x290c0d180051226 0xc9c156803d1072 0xab60d1892d06ca 0x3440a4821708c5) (w 0x3946ec8cb91612 0xaa4163866307ca 0xd9c67f8271054a 0xbd46d3836506be)))))) (q (q (q (q (q (w 0x3744496826905de 0x68e0d182ad063a 0x39ca156c98f1069 0x20643e8816b134a) (w 0x122a16bc03d1532 0xc1c16b408b8116 0xb5e01e89370fa2 0x2cec3fc81f10f69)) (q (w 0x35bc17743279776 0x13a44f08d7e865b 0x20aa1dfc16f0aee 0x204a1e7ce431c56) (w 0x68a231c8331672 0x1448945118d3a 0x1a6c45745c7807a 0x200c3de88ad1752))) (q (q (w 0x1e4645d88b91046 0x1e4416bc2d71071 0x24b434c825b050a 0x68c113822303b6) (w 0x144628885c7042e 0xd7c7a68e511bd9 0x20f649683650346 0x333c19085a10f21)) (q (w 0xc8667c83c307ca 0xf9216bc32705ad 0x1e462d083c5199e 0xb5c445c3c31cd9) (w 0xc843c883671bda 0x96c1b28285107a 0x144434e835f0b8e 0xb5e0d1892d0d32)))) (q (q (q (w 0xb5c12d83651a9d 0xb5e0d1892d0d32 0x37b42f28e21072d 0xbe4172835f04ba) (w 0x1bec73989f50ea2 0x20e47168e2b11ea 0xed449988bd0536 0x85c1118227062a)) (q (w 0xd9434d81db0b8e 0x1a7401e869904b6 0xc560d1892d05ae 0x291472089ef1839) (w 0xf4002831506be 0x2c6c2f785d106ca 0x1649682d70346 0x45418ac4e70861))) (q (q (w 0x50c068835d042e 0x92c1b380e50936 0xbd45228397005e 0xd7c67f85e51b4e) (w 0x1744002831d04d2 0xb5c58d836504b6 0x160d1892d0d32 0x28620d1c2a51c4d)) (q (w 0xb2479f42d78286 0x3d4441242c985e6 0x20c11543219e9e 0x1efa1afc0f501e2) (w 0x3bb4172436583fe 0x81c43e436785be 0xd0c0a18aee872f 0x128c1688a6c876b))))) (q (q (q (q (w 0x118406282f30b8a 0x83450a44318566 0x171e05d8b4a8a23 0x17be1ae81151875) (w 0x2ffa3c8c4b31a65 0x2ec117483d93f6 0x269610c8e78931f 0x28560c781810e8d)) (q (w 0x195238ac71507b5 0xd943f14a199766 0x6d41e38010947b 0x12c02685a51e0e) (w 0x3c944124a43823a 0x2cee0c88d3e948b 0x231259ec2190361 0x7bc3fc4b4b9e4e))) (q (q (w 0x20a2522ca4503f6 0x20ca5c0c8c303de 0x1cea5d9c8cd03de 0x265a5ddc84b03de) (w 0x1ec4da4be18182 0x309e0588bb6936b 0x2b32647cd231565 0x127c1fb83ff08f6)) (q (w 0x11145af4acd90da 0xc6413082ee96bf 0x333e3fe8cbe9937 0x1dca670ca9b093d) (w 0x65459d4cf99b06 0x80c10087b09677 0x348e0fd87469a3f 0x3c4440281f90f7d)))) (q (q (q (w 0x20c40f788ca9a4b 0x35be2688e889ab7 0x2a5a6e9c73107b1 0x1a8c34f8c3b0056) (w 0x2a5a6f6c009000e 0x68a710c2670196 0x68e17a82f7050e 0x32c400484fb15a1)) (q (w 0x39b60048d509ca7 0x171273cc0cd1949 0x1d4252464b8c96 0x3abe17c8da69d13) (w 0x27fe67a89ff001d 0x2aba67ac1250371 0x261a557cab51a8a 0x142c0b349878a7a))) (q (q (w 0xd7409b8384956b 0x93412482370476 0x3ace15f84e49a8b 0x1e6e3cd85d11681) (w 0x197a768c3251f09 0x327a776c5d10ba6 0xc144d44c9f8286 0x8f465c49a992fe)) (q (w 0x3bf62098aa7192e 0x15b2781c3050ca1 0x3d1a783ca9700ee 0x42c6514f119e3a) (w 0xbe471d4ca3801a 0x3c9622b8ace9c77 0x100a5d8c1291761 0x3c9e29f853d1246))))))) (q (q (q (q (q (q (w 0x3cde4f6847910d1 0x1ba2705ce0b15cd 0x7dc3d846e98142 0x2f4e0a38bd29e97) (w 0x74a7a6c1390b8d 0x7f43d94f578ace 0x3d2c3ea4f5b83e6 0x1f3c0fe87f29e97)) (q (w 0x1afe18686be9ebb 0x16e27afc4110a49 0x7f400945638ac6 0x1a5c33d81be9ed3) (w 0x3db62028bf89ed7 0x22543dd8e951145 0x2dee7768b7a9edf 0x177c7bcc27f1b21))) (q (q (w 0x16ea7bdce390bda 0x85c2dd4f7f8422 0x63c0c987409f03 0x3e4662e85ba9f0b) (w 0x129a7c9c2af18cd 0x10bc2914f9588ce 0x1afe1d886be9f2f 0x4927ccc91f0805)) (q (w 0x2cdc4474f9b8212 0x49a7cec8a71146 0x3d2a093c16706a2 0xb3c19b4f4b9eb6) (w 0xbc015852a9eb7 0x7ac0f087b29f3f 0x3e860bc855c8f67 0x106a7d1c94d161e)))) (q (q (q (w 0x5244cb852b1f3e 0x1fac725882c9f4b 0x2e044744e4b9ee2 0x243c0f788ce9703) (w 0x3e9e0f788c49ee3 0x23a446182030f85 0x3e9e7d3882a9f53 0x20927b8cf711069)) (q (w 0x3eae40287e303ba 0x23127d6c1e70fa9 0x3b641714cab9956 0x29c44f28e2c9db3) (w 0x16ca7d7ce2b015a 0x12d40508b319662 0x1fac0fe87c69f63 0x3e9c47c4d1f9a3e))) (q (q (w 0x1cac4a28eb89f4f 0x1ede23f87b69f67 0x181c24384050b85 0x28d43be8a691a66) (w 0x188425987a30f52 0xd222e1c449155a 0x3cb46bf4349821a 0xc343e547a98c42)) (q (w 0x2b9e0708ae69e5b 0x277655689dd1afd 0x2e326b1cd63106d 0x3eb27dac1ef16e2) (w 0x2544884fad83c2 0x3ede6ea8f1c812b 0x240a36bc6d70eed 0x2c7a7dcc8e70966))))) (q (q (q (q (w 0x2d1c5c64fbb8892 0x136c2df4b4783de 0x136c11285be971b 0x262620889889f7b) (w 0x3efe4738c7f1011 0x231c40681e11059 0x4cc0b34a45948a 0x12cc41b4133823a)) (q (w 0x52c5a94fc19052 0x347c51e88c696a7 0x3a664ef8e98947b 0x39aa5c6c2271719) (w 0x14f44f74e6b843e 0x26164c288d09f87 0x1fe2378c16d0de1 0x3eac7d687d703e6))) (q (q (w 0x3b2e76588f69f57 0x397235fc4b70d7d 0x2ea43de49d793ae 0x22e440188bb1046) (w 0x3be43684fad915a 0x2a22368c931106e 0x93c3444a89896a 0x14ac2768bbc8d13)) (q (w 0x60453f4bbd8a4e 0x1d743c08fba9f8b 0x1e0657d87da8ebb 0x2ae27e3c4b31261) (w 0x271c3c584e907aa 0xf5625987830efa 0x3f2620c826b0bc9 0x125424984491f8d)))) (q (q (q (w 0x25604a89149f8f 0x3f2e0c4818510a1 0x2a224ebc9d71559 0x14345b44a8983da) (w 0x33741704fcd8a0e 0x144e2898ae69f9f 0x16fa7e8c2b31f15 0x29427e9c4db042a)) (q (w 0x1ed27eac09f061a 0x20e27ebc7f903ee 0x20827ecc91303de 0x7627edc89903de) (w 0x197a4c7c1d3131e 0x29444144fdd8bf2 0x1ecc7eb4fdf9186 0x2da47e68d848f67))) (q (q (w 0x31746ff8c249faf 0x344c0a182389fc3 0x15c41c4fe386ba 0xd7419c8a8c80af) (w 0xac70e4a8d84d2 0x3f5e5718fd69c3b 0x20127f2c2f30079 0x7943df4fe78416)) (q (w 0x3fae57185b89fd3 0x2212139c02d04e5 0xdcc67f49e393c6 0x1cdc1794fed86f2) (w 0x2534723473785de 0x27c0e34e478386 0x3fc622a89ec9fdf 0x2cc7f9cc331df9)))))) (q (q (q (q (q (w 0x3fd655d89ed098a 0x3bf2736c02b1cd9 0x2f242494ff79f3e 0x2dfc1a9868a9793) (w 0x3fee04181b29ff3 0x3f827fec58b1845 0x14cc39f4fe18b1a 0xd4c1bf4fff8a62)) (q (w 0x112414d89d2a003 0x1a847bc8d2ca007 0x134c7944f798bda 0x401e4a38c54a00b) (w 0x162c5b750099316 0x365c1348f46a017 0x3b1c6574f478012 0x2cc2524ec782d6))) (q (q (w 0x121624285bea01b 0x8aa807c14314bd 0x194a808c0f1011a 0x1d9c3c585b308e6) (w 0x52c4d350138972 0x40560568492934f 0x16ca045c63f0115 0x36a80bc4ab0ae6)) (q (w 0x179c5e85019897e 0x406e23b84e097a3 0x1b1a2fecccb0bf9 0xd0c70a501d8256) (w 0x407e27c8b3e9c2b 0x3f400e80650d8d 0x3b6c0e282e305c2 0x4086056894512ba)))) (q (q (q (w 0x3d2642c63d1909 0x1a0c5bf40f5a022 0x2e6c1688b22a023 0x243fe8ab2a047) (w 0x60410381d2a04b 0x40a631a8d76a04f 0x3da815c25d14ed 0x6ea816c1671282)) (q (w 0x30463140e781ce 0x16ec52a8166a05f 0x6cc0af80f694ab 0x16ec7e98c5c82bf) (w 0x10fe21f8052a063 0x39725cac4b31729 0x83c0e950338762 0x33961058ce4a06b))) (q (q (w 0x2bba81bc5750ab5 0x2c476b479f8f3e 0x3b3c062823aa073 0x29ee53d84a69d9f) (w 0x2e7a81dc74d0925 0x52c425475d8eba 0x38561de8e14973f 0x15d4463857b1fcd)) (q (w 0x2ae43a684909fcf 0x2cc625a8b30a07b 0x76281fc2690bc9 0x13348114d5f9abe) (w 0x410e07584eaa083 0xb4e16682d301ed 0x2dfa587cb0f0ac1 0xf2822c5ed18d2))))) (q (q (q (q (w 0x2c6f4504785c6 0x338e6718de9801e 0xdfc03f82551b55 0x36ae1758c8a80ff) (w 0xdf61be83751c4d 0x1f25d2c5f91749 0x117c5a289b5018a 0xb0415e838ea093)) (q (w 0x179420284948583 0x228c34a89aca097 0x35b42de504d9256 0x8842dd504f842a) (w 0x42c42550518b42 0x8547e98eb0a0a7 0x168410585baa0ab 0x3ac64e78eb0a0af))) (q (q (w 0x2bda82cc6830d2d 0x1d6a82dcb9b0baa 0x199282ec491147e 0x183c12d505f8bee) (w 0x1a0c6c0460f96ea 0x262a830c63d1a82 0x416a831c179161e 0x124282dcb7f2022)) (q (w 0x15bc3a885b90952 0x11240e28f770df6 0x419e5ac86baa0cb 0x22b412d8cd511e1) (w 0x1cac4ae869d0d32 0xbe4189887b14ea 0x416c6bb87c31f52 0x230c714863d1b02)))) (q (q (q (w 0x1a1430785ed2022 0x2df442e487b96fe 0x44007800b0c76 0x2a6c8118b9b1c06) (w 0x183c2ea868510f6 0x38da42ecb7f2022 0x1a5c31e8ba50d0a 0x18f471b487b8cbe)) (q (w 0x38da66ac87b0bf2 0x2fba7d4c87b0bf2 0x1aec1bf90698a0e 0x11644cb84030d06) (w 0x2d160618b450946 0x1f2c53189451ce1 0xc9c1ee872b1066 0x1a446a0869d06de))) (q (q (w 0xf419282f9113e 0x92c5a286630626 0x17e466a8fa9190a 0x2334776887b0bee) (w 0x227c3fe8b1c8bf3 0x198c7d483130bf2 0x227a2fcc7ab19aa 0xe3a2fcc5f906c6)) (q (w 0x30c74347fd93ca 0x17e642e85f890f7 0x1cc44e385b31219 0x264446683d9163b) (w 0xf644664b458742 0x13342548b44990b 0x2d1642e85f909a2 0x231c45887a71019)))))))) (q (q (q (q (q (q (q (w 0x321452688cc99ab 0x2644254869d163a 0x419a58ec4d1099a 0x132454d85a50d06) (w 0x17e45a28b1d01c2 0x391c4574b1d90ba 0x17547554b459bea 0x269c6318aee990b)) (q (w 0xe3409480990672 0x251438f8df51c5a 0xf645a543399c56 0xe8419c4b4b99aa) (w 0x15dc41542c7858e 0x1cac16387f9105a 0x38dc1e48b2f1696 0x227c1b6869b0d3a))) (q (q (w 0xe8426884cd1322 0x15bc6429067069e 0xb1e2fc885d163a 0xd6c6a0822f03ad) (w 0xce606682f519fe 0x21d401a80071f29 0x2c760048dee90eb 0x32fa597d00f1a7d)) (q (w 0x2c74597800d0292 0x8ba43ac69710ea 0x2ac43d08af11a82 0x21d406481490f3e) (w 0x13342688a9b0672 0x1a6434e84c30992 0x2d641b680e10d36 0xdbc1b186970cba)))) (q (q (q (w 0x17e41638c85113e 0x2174477833990ba 0x1e7e18287328bf3 0x3b5242ec30d0ca5) (w 0x112481e48758552 0x2d2e2688662965f 0x2e72002c3690009 0x31742a543699b32)) (q (w 0x15d42d84b599b5e 0x2a262248a8899ab 0x3c6a6f7c72b12fd 0x17c433240dd81ba) (w 0x391e08e81b29beb 0x20dc41583bf1069 0x1fe44148823105a 0x3a1e80086969ce3))) (q (q (w 0xc144bf80ad18a1 0x1ebe3d785e298a3 0x9ce179827305dd 0x9f421584ff13d1) (w 0x1c7432985b301b2 0x12fc8099019160a 0x1e2c38d89c70dbe 0x9f618382e312ba)) (q (w 0xd1236fc57509d1 0x12fc2d94345822a 0x3aae2a78fbc93d3 0x16d276ace9f13de) (w 0x8745ac4f1b8966 0x3e565e384a496b3 0x3ea61de83bb19fd 0x15827b7cf6f1121))))) (q (q (q (q (w 0x2b8c2dd4fbd8892 0x404e04f905ca003 0x40f625884ad0e7d 0x1db282ecbe303a5) (w 0x419e06c85b50dba 0x3f5a665cccb15f1 0x13a835cb6f0a7e 0xa0406f802302c6)) (q (w 0x16fc22185e3094a 0x13e2a685f3081a 0x23cc68e84492025 0x1e9a06fc7cf1262) (w 0x9a4495416383c2 0x6140c48740881b 0x34441668f1e8887 0x24aa2a6c34f05de))) (q (q (w 0x1cac2248a352096 0xf74498825b1206 0x23440f586a10d46 0xbe467b88f30f9e) (w 0xbbc04c80c50162 0x20dc006891f05ee 0xabc1ae833d144a 0x2c245244cf7881a)) (q (w 0xa9412d892b2097 0xcf449b836d1e3e 0x1a8467b83430e82 0xd841b58f1e99ef) (w 0x103467b835ca0db 0xbdc0588336881b 0xdb478f4cf79b4e 0x37da837c93706c6)))) (q (q (q (w 0xe7c0e7844300e2 0x1a8c0d1854d1c3a 0x10341ac835b123e 0x68e83782a504aa) (w 0x10360a1814b0e81 0x2062221c5411d21 0x37de469854d83c2 0x387648181791175)) (q (w 0xbca7a7cf4f118d 0x189455d865d00f6 0x329e0608149194e 0x13aa837c30505bd) (w 0x1a642334437886e 0x181c46f50718d36 0x2daa303c3e907da 0x2d7c60b4b6b8d96))) (q (q (w 0x7125afc179164a 0x2e8604e84bf1742 0x13825b5cb6b1cb9 0x82c580507394b6) (w 0x41de04e8e72a0eb 0xb4140835704dd 0x39e07580e6a0f3 0x26aa83dc0ad0929)) (q (w 0x252c3ad507d813a 0xc4c3d0507f861a 0xcf464d82ef2103 0x3f3e6f38fce867b) (w 0x3d3a368c6d11205 0xc843f5882d03ce 0x3d3e1828ab88643 0x31745d182211d79)))))) (q (q (q (q (q (w 0x20ec6b186509d7b 0x21343dc5083906e 0xabc19e484d93f2 0x421e1d889d6a10b) (w 0x23ca16cc2ab05b1 0x362c4164cf199e2 0x3b6c51f907a9b17 0x356e6ad890aa113)) (q (w 0x379668e8de51221 0x2aea80dc4392035 0x3cfa664ccb91992 0x216a042c007010a) (w 0x422e4878f3f8892 0x1b42544c5751511 0x24e440b8837015a 0x85478e46d191e6))) (q (q (w 0x423e25b8492a11b 0xbcc848c2a51fd9 0x33fc130832ca127 0x129c23b84a4a12b) (w 0x41de0b59076a12f 0x27f44bb8e2d0559 0x3e843378e8a855b 0x28e43d2838d0cdf)) (q (w 0x262c0bc86f70e42 0x176c5c550998aea 0x426e22a84a09717 0xce284ec0c903b1) (w 0x9c219cc48d1866 0x403438c42718ba6 0x42861828f42a13f 0x201441281df0f7d)))) (q (q (q (w 0xff40aa50a38f66 0x3c9e29b8f2682ab 0x17e250ac1931429 0x131c02750a59c6a) (w 0xed600483b4809f 0x327a1cbc17d072d 0xa9c8174c9f8012 0x20f6004883ca05f)) (q (w 0x41624c4c3f71311 0x1a747bc45498a92 0x89611284429ef3 0x2caa042c24f0109) (w 0x38462544439dda 0x312e0de8ce69657 0x2bc2590c1bd1641 0x99c6f64af18012))) (q (q (w 0x328e0878ca299cf 0x3b1a6f6c3f91f99 0x1c84f4ec783c2 0x3ebe0d08fae9f9b) (w 0x41ca818c2072061 0x3843ac505987f2 0xb2612782c88eb3 0x2e82705c0e11c15)) (q (w 0x150c6654ba1860e 0x19842ec861c9997 0x18d463180750b8a 0x176618982a905de) (w 0x3f524c4c3fb1311 0x4346664fd583d6 0x40960a19024821b 0xb2282cc3fd20b1))))) (q (q (q (q (w 0x15d42e142c98622 0xc0c4a581c48b87 0x14bc78d494b813a 0x427e056803ca0e7) (w 0x29f2853c9c71e35 0x301c64b4a7d8306 0x32e45848413000e 0x88c2dd50a9997a)) (q (w 0x42ae0b7880c8447 0x19de2b086771be5 0x241470486f11265 0x1bc649d88190fa2) (w 0x39ba704c0690a29 0x39be2b0855b02d2 0x2e2a697ce2b1a5d 0x2843e74b8b8866))) (q (q (w 0x42be31089b6a15b 0x5e480950b18966 0x1f1c24688f91c62 0x52c0a1824a9c63) (w 0x3d5472787eaa167 0x9bc13f86889c9f 0x31b41458c808d13 0x3b5e76b803c9903)) (q (w 0x1f1274cce990ab9 0x1ef43df87d3183e 0x239c0bc88ac9eab 0x5e47de50b59052) (w 0x38b469881c49f7b 0x38b6038819e9a63 0x23a44878e311161 0x340684e31905a)))) (q (q (q (w 0xa9417b50b78012 0x42e604c8cdd007a 0x3b5a6cfcd9f120d 0x42e604c90b9015a) (w 0x42ee0ed81b71489 0x23a27eccfd911a5 0x422e41688f92116 0x408a85ec42f09c5)) (q (w 0x34747aa50bf8952 0x2a143c24d1d8f8e 0x20dc18687b4950b 0x8640994f55904a) (w 0x398e731882ca183 0x23ca861c57511ed 0x22fa862c837015a 0x292e52588030762))) (q (q (w 0x38b60348e2d0371 0x4202861d0c311cd 0x3b3c17b50818632 0x431e1038ee89d9f) (w 0x195432884b31ee5 0x2d561d38b54a193 0x3cc07882190869 0x13c22685b881e7)) (q (w 0x13340aa904518d2 0x2504387404f8bda 0x7dc3e341558a1a 0x1136692880d118e) (w 0x1c3e46884b31185 0x22ea286c50d0a25 0x18cc7ee45138966 0x33de1598cf698d3))))))) (q (q (q (q (q (q (w 0x16c42da84af1631 0x2a6c7448ac89a4b 0xc5c6824e898816 0x144104fdd8622) (w 0x3aa426d8ebca08b 0x35b426f9058a197 0x4144580850ea0b3 0x133c82c50cd8b42)) (q (w 0x41665d18dc1159e 0x3faa867c36f0451 0x1adc2214feb8a7e 0x55462650d18cbe) (w 0x1a8441a50d38bda 0x1e942ac8aad1046 0x1cac396871f13be 0x20dc1b78fab07b2))) (q (q (w 0x2b8c415856f21a6 0x1fe400288250762 0x20c44f7883b18ba 0x27e44f648319072) (w 0x3a4286ac50715be 0x76c3d98fab0aa2 0x20cc41888208f67 0x1f240ef8e849063)) (q (w 0x428c19383711a0a 0x16746118dc08f93 0x1f2412b89ef0b16 0x168419390a306ee) (w 0x1a645b98646864f 0xcdc75e83ca8f93 0x1aec1ef834f0d3a 0x27bc14585d10d22)))) (q (q (q (w 0xf2e2f985ed0ba2 0x1f0c4148e5511e1 0x337415687550926 0x34bc52042ad9f5a) (w 0x20ac473880b0f8a 0x2e44187803d055a 0x76c25482f90446 0xab62dc85bb01d6)) (q (w 0x20043dd8ba91141 0x208444a83df9146 0x8a41b78ba9912e 0x36145c94d2f81d6) (w 0x3a1434889ac9d0b 0x13041fb825b1d0b 0xccc12a83fd068e 0x42dc6d48d669d23))) (q (q (w 0x37245fc4ebd85ee 0x8747488e871d7a 0xd1c162824f1a5e 0xccc260825507fa) (w 0x1b2c6574d2f81d6 0x20043dd888f1ede 0x3a1474385e71122 0xccc69790571efe)) (q (w 0x1a6c34e824f05f2 0xfdc2dd80eb04b6 0x95435d83fd068e 0xb4434c85b90982) (w 0x400c41546cb859a 0x3db41564d2f906a 0x1a741fe84c10d96 0xab62dc86990d36))))) (q (q (q (q (w 0x93c21c88811b29 0x152445246cb84ae 0x1aec2dc82ad0d96 0x2ea2440c2cd05a2) (w 0xf8c1bf821d0422 0x93c12a888113f2 0x3ac34d869904ae 0x100a1bfc5b90b76)) (q (w 0x24b21f1c2571846 0xccc4d683e30a92 0xab4365837f000a 0x1a6412d869b0d76) (w 0xb442dc85bb01d6 0x337436642ad859a 0x97460681290292 0x17742ef8bd9080a))) (q (q (w 0x13342a4803d125a 0xab46bd865d0626 0x95c127825505f2 0x12a434c825b0d76) (w 0x16e42dd80eb03b6 0x2fe2156c2cd05a2 0x95c4f7837f8866 0xf8e156858b0b32)) (q (w 0xab41f186b50d2d 0x1ad600288a487c7 0x27bc2c58c251259 0xab615683e304ae) (w 0x423c2f3803907c1 0x1b743a88e9501b6 0xe618684b714d2 0x200a1f0c35102cd)))) (q (q (q (w 0x27ba365c16d1c86 0x1b2c45746cd9196 0xf8c57a46cb9c56 0x1412a83c307ca) (w 0x20241d288c28dbb 0x220614d88f09007 0x2bd600283c515e9 0x1eea5d4c1eb20fd)) (q (w 0x225a606c89103d6 0x7ac4a94e2b9e12 0x390e4688de70f9e 0x205a644cc89112d) (w 0x2172742c83703c2 0xc14329485d896e 0x3af65678c249d23 0x3bf2784c95112fd))) (q (q (w 0x1eac4f684a500ea 0x1efc6f38e1a8f57 0x12045914e1b91a2 0x1444c4fad9aee) (w 0xc1c04e8ec7118e 0x41fe488880d105a 0x12fc3b38ced1271 0x5ac7998b35128a)) (q (w 0x411441250d7813a 0x387c41d8c01208b 0x1b52600c0d721ae 0x20417181c71d6e) (w 0x2cd44fe897700b2 0x1dcc314862720ce 0x2c141838865013a 0x1fe440d88070ff6)))))) (q (q (q (q (q (w 0x41fc6008817145a 0x2f3a02cc0d7191a 0x238428084bb084a 0x30d435785b3052a) (w 0x160c538838f13d2 0x1e94390816b0756 0x3ccc4a287670dee 0x109c3164295813a)) (q (w 0x19544c682c10afe 0x12fc1838ba113d2 0x1d9c14a88e51272 0x25143908a6913ea) (w 0x5ac79986f70df6 0x27348224295813a 0x20ec41b8583097e 0xa5606b82951c3e))) (q (q (w 0x5c00e81710da5 0xb8c0e381c52032 0x27f44bb86e102a2 0x17aa00bc09d060e) (w 0x1de472f827d048a 0x27a432a84270e6a 0x27400b87730f2a 0x201c40787fb060e)) (q (w 0x205c51687f91036 0x323483f8059052a 0x25e432a401781ae 0x252a02cc4270852) (w 0x7ec3f1415183d6 0x2032122c7d50fd6 0x2e641c7427d83e6 0xb0662e8ad2852b)))) (q (q (q (w 0x3bf40b28d4315b5 0x156c3388df2884b 0x1c5c2248a390efe 0x10941728fe71186) (w 0x96c34e82b711aa 0x27ec01e86a1119e 0x8e4614825d05da 0x2640e9829300e6)) (q (w 0x7642aa88911cda 0x231c2e188d08853 0x34c46982151d9a 0x52457784251186) (w 0x2332212c3a1001a 0x2354462842504d2 0xd3c34e86a31a0e 0x74c1a18281073e))) (q (q (w 0xb40a4825b119e 0x14fc469402d932e 0x3f9c7d88bbd118e 0x233c0ed88c50892) (w 0x109434e88d4884b 0xf43df86a3084b 0xb46848a1b1a92 0x265c04c814903a6)) (q (w 0x2640a48424805b 0x1efc50d8d09007a 0xb45ff86a31a92 0xb60a481d3132e) (w 0xb421486a31189 0x2b8a016c1490d42 0xdec3ef44259d56 0x3f4c3e54429800a))))) (q (q (q (q (w 0x12ee05680a11066 0x27e42c5869f16f5 0x24a2280c5890b0e 0x24ac4eb857f8d3e) (w 0x27e42df81db0a02 0x162456b85870ade 0x162c49783b11232 0x332a280c58d1026)) (q (w 0x8544198edb0252 0x1cbc4a280390f96 0x16fc0ed90330e56 0x2b5c25d8813125e) (w 0x10e457c40399232 0x16342c585870072 0x162456b850111de 0x3daa01cc91915c6))) (q (q (w 0x24ac4e785f703b6 0x204c56b83b10072 0x16342c48ae3125e 0xe62b789190b16) (w 0x6c02f84f10e89 0x34d42478d7f0ab6 0x6e2248a3513be 0x23443e781eb106d)) (q (w 0x12ee606882080bf 0x104c280c46118c9 0x11242db45c39dfa 0x2d409a81d08b6f) (w 0x60c72d8b068da7 0x76c32183208dab 0x5e42b04643800a 0x1fee0a2909c8ef3)))) (q (q (q (w 0x26ea407c50502cd 0x10f62fd85ff087a 0x17ee3e7809d106d 0x17441ae828f1c09) (w 0x1fd40f3883892f3 0xb4e16983cc939b 0x243445b844f125d 0x207a4ebc8dd122e)) (q (w 0x361c60a49fb8bda 0x105c12d8a9f0056 0x105e40f89fb0ffe 0x1ffc0038f8b1ca5) (w 0x251c4a64417882e 0x24695481f98aa 0x286e29f89a693f7 0x1e4a3c6c02b0f19))) (q (q (w 0x2b445b08c3308aa 0x2477689a70296 0x190c67c85b4945b 0x151c465890b1ba2) (w 0x144d3852f1866 0x28b426184a91436 0x26645c185b4945b 0x105c516896705b6)) (q (w 0x2b4429789a695a3 0x30cc4b9909a95a3 0x10546588e531232 0x2e420b89a70296) (w 0x3a425240b995a2 0x52c20a8a67006e 0x32c13382f5134e 0x243201bca2d1436))))))))) (q (q (q (q (q (q (q (q (w 0xdc01e8a1b0172 0x105c4664037882e 0x269a01bc037000a 0x286c01b86430a8e) (w 0x1efc58288d0806f 0x142c40740b9918e 0x10560038e2081d3 0x3e4a20bc3051431)) (q (w 0xbba321c007018a 0x203e13382a50626 0x286e0028f131f55 0x28b60708a8f0b7d) (w 0x20c446581e11021 0x3aac2df85bb151e 0x3eac2a090a303b6 0x37dc50d4a8f948a))) (q (q (w 0x76c09e90a3145a 0x147d58a450a82 0x428c5168df69437 0x76c7d58541027a) (w 0x16fa568c005148a 0x145228ad383b6 0x2d842a88df696c3 0x428c52284cf1f56)) (q (w 0x3aac8004b61800a 0x2e66060803c96f7 0x2fa25d0ce970079 0x9445654bcf8e02) (w 0x25fc4e48f1a84a3 0x2b2e20985e29393 0x16ea5f4c25b1359 0x742600c5bd1d3a)))) (q (q (q (w 0x25b2606c17f015e 0x2a642db4c35817a 0x40d22dbc8bd1266 0x2dbc6f24cb18272) (w 0x397c1714ccb8952 0x233a67cc3070caa 0x334a695c7cd061a 0x3e526fbc5191c06)) (q (w 0x104c3128cb90cba 0x388684b84029c3f 0x2da272dc53f0b7d 0xc343e94e979f2e) (w 0x3a7662a83dd1272 0x3aae66380cd180d 0x1ca43b8844f1095 0x1ce64f387410e72))) (q (q (w 0x75a75bccc72151 0x2ec1038afb1b6a 0x104c6638e209b6b 0x2bc10980849c43) (w 0x3bb628f8e86810b 0x14fc44c4f138bba 0x3e4e1578a489ed7 0x39f27cac20b1ba9)) (q (w 0x8446f04e7d842a 0x26417587ae9bc3 0x7641048ba68f5f 0x34da5d3c14703ae) (w 0x1d3466f4f978412 0xee01d809a8e9b 0x8cc11a8df310c5 0x177424d90bc8137))))) (q (q (q (q (w 0x318c13980e504b6 0x120412782a517b6 0x1433086651a16 0x104c1768a7a846b) (w 0x424413948639972 0x1435a8d910bda 0x8d635382351ba2 0x2bcc5ed828f19fd)) (q (w 0x3fb445242739ba2 0x2f365e685b2851f 0xb925edc22120b1 0x1c844fa839115b2) (w 0x27d60e286f70df6 0x2a7660e8a9d1b81 0x285e1838a1713d1 0x2b662dd8b1115ad))) (q (q (w 0x152e6d78ae30a95 0x385c2c48ea315c5 0x2c460c18a7e8b13 0x57a242c4850b79) (w 0x15d4779415f8432 0x8d618e82349b5f 0x25644f2c9e51e65 0x3bce1a68a029d47)) (q (w 0x3ec6253807b14f5 0x3a327f3d01d1ffd 0x9a45ff4e8d8bda 0x17b424d85dca003) (w 0x27c80450199646 0xa2c13f85e2a03b 0x40ce2608b788517 0x12941f1865b0795)))) (q (q (q (w 0x18941428dab0a7e 0x180232dc25b0826 0xab461287c90796 0x14fc44142ad8d36) (w 0x343c01642ad855a 0x1c4829402d800a 0x38b47f0822c8797 0xd841a783510362)) (q (w 0x2c40028d091196 0x179c3d747c980d2 0xc4c46884b719be 0x156440287c91a0e) (w 0x28e43d28a690ea2 0x72437b86fb0e42 0x1a7c46a88c502f2 0x2c446187bf0d32))) (q (q (w 0x34244258825018a 0x344409486a11152 0x9a417782f90132 0x145018a490796) (w 0x3f8a0e4ca030286 0x344c13481c90566 0xd246c38ccc8393 0xf2e12a83130506)) (q (w 0x33dc03a86590c39 0xf2c3d0833f049a 0x1446589ad1f92 0x1a8414381c904d2) (w 0xd343d043cb9492 0x1f2600281c91196 0x175e2eb8d870a51 0x14bc29f8b95118d)))))) (q (q (q (q (q (w 0x101429381db11a6 0x3444618a471e8e 0x3408a8b3f0bae 0xa0c46883490012) (w 0x1f2412a83130622 0x72452480990796 0xd263508287000a 0x3cbc19f8b9f1875)) (q (w 0x232c14383490566 0x7243508269000a 0xaa47b087a08693 0x7241a482ef069a) (w 0x1443b82691196 0xd2634a85268393 0x92c64e811511a6 0x26b40398b090572))) (q (q (w 0x1443b81c904b6 0xbd47b18f2e8797 0x9a44658b770796 0x1443b81c904b6) (w 0x1446943cb8732 0x3cbc6d38fe28baf 0x2ddc13488cb06c6 0x21dc0e4825b0796)) (q (w 0x423a1e5c5d7000a 0x230c3df874d8e9a 0x50c42580c50162 0x10144d685e7135e) (w 0x72412d904b207e 0xbbc17c8a490132 0x1443b82690796 0x1d3465c88c28f93)))) (q (q (q (w 0x420418888d10f7e 0x1f24501834d1a0e 0xbbc640809905f2 0x179c20283cb1492) (w 0x232c12d89ad207e 0x140e4887704d2 0x1f2676683cc8797 0x1fd243bce0903a9)) (q (w 0x29cc68548838a7e 0x3a224d7c005063a 0x85c3eb4a7387f2 0x25dc58b8fef0fc6) (w 0x1eaa5cfc1db12a2 0x33de26687ab8826 0x1fb42dc8c4d0fe9 0x1f82684c8830fde))) (q (q (w 0x3c8c1d58d118d42 0x34425cfc57b173e 0x82c3f187d7203a 0x1f9c5cf87d50446) (w 0x137c3d887ef19ee 0x16ec0ed87f71a12 0xd6c3ef4b9f9106 0x4a45cf825b19a6)) (q (w 0x31347fc867b162a 0x1fbc3f687f516fe 0x40bc6b34b9f9106 0xd4c1ad8bd91bee) (w 0x17b45bf8cd316ea 0x328c3ed87f50a4e 0x2b8c2698cf704b6 0x13cc5ae852709b2))))) (q (q (q (q (w 0x342457b8b9f0fd2 0x1a7c3f788830fda 0x1a6c26ccb9f0fd2 0x35ec80887f496eb) (w 0x13643f68c2513de 0x13665ba87ef1106 0x1fbc8008c490fb5 0x220c3ef8149144a)) (q (w 0x1f6c61887ee96eb 0x2f66441818f173f 0x28740698aa70769 0x7643ef8aa79f3e) (w 0x2dd444180d717b2 0x32d43ed4bd9996e 0x2f643d8821517a6 0x74c0a487de97b3))) (q (q (w 0x20fa684cbd90326 0x1f9c25b89530eaa 0x1f8c18281cd0186 0x1f7a688c1db0326) (w 0x1ec46848d111b6e 0x2f6400381931606 0x1fcc4418b750fba 0x1a643f84b7589b2)) (q (w 0x16e4254881d0c0a 0x22142b7857b0fee 0x1cac4d189df0ac2 0x1f541868caf074a) (w 0x1ec40ed84ed0fd2 0x149c0b4819502fe 0x5244cb908d03ae 0x2dd43f087e30fbe)))) (q (q (q (w 0x220c26c87f3001a 0x20fc0ed8b88910b 0x1f7c5ecc14903a6 0x1ec43f38999096e) (w 0x2bc06180c100e2 0x13643f98883110a 0x85406948858fc6 0x149c4b481d31fee)) (q (w 0x220c3ef8f9f0a56 0xb6c4428cb716ea 0x1cac51a883e92d3 0x82c25b87d5195e) (w 0x28ac0e987b10fce 0x220c4b4803d1cfa 0x1f843f184d90fe6 0x25a64428cb716ea))) (q (q (w 0x13643f9830d03b2 0x2dd64428cb70fc6 0x1f740e8830512d1 0x2dd43d88995042a) (w 0x32dc3f184d90fe6 0x44c5cf4969910a 0x22144418cb70a4e 0x3f842dd488592d2)) (q (w 0x220c3f681db1f56 0xcec7704969910a 0x1861c7801900c2 0x5ac59c8f3312b2) (w 0x1a5c7038d9a92b3 0x12a459b85e715f2 0x3f843d885b9061a 0x1c7c4ac87d517b6))))))) (q (q (q (q (q (q (w 0xe9c1ec872b128a 0x1fb43f287d90fee 0x1f8c26c87f31106 0x25a43fa88850fae) (w 0x39543f449598fde 0x15244d68ae10fba 0x1f5c44186550bce 0x13643f9830d110a)) (q (w 0x1fc412d8bbf0fc6 0x16e434c830d0952 0x1fb45ed85a10f62 0x25a43f184d90fe6) (w 0x1841c645499106 0x251438f8b391e66 0xe940b583d90e56 0x25a44ac85490faa))) (q (q (w 0x1f643ef87ef0fea 0x22143eb87e30fca 0x43545cb40618fc2 0x1f6635087f08a93) (w 0x30942a487e713ba 0x13643f988830fda 0x1fbc3f4856f00c2 0x4a45e145498fee)) (q (w 0x3eac3f7840f0a56 0x1fb42a4858d15c6 0x22143eb87e31106 0x1e9455687d88a93) (w 0x15bc3f983d90e5a 0x13642c68fab0fee 0x1f6603088850fc6 0x2fe42198af90fe9)))) (q (q (q (w 0x5b43ea8c5d0b36 0x220c3f687d90fd2 0x15262a488850fae 0x1fba3ecc4fb1acd) (w 0x15241d887d51fc2 0x15263f187ed0fee 0x27bc2ce8ebd0fdd 0x15262a4858b0fda)) (q (w 0x2ae23eec69d00c1 0xf23f2c30d177e 0x1f6c40e83051f26 0x3943ea900f0762) (w 0x1f943d88bdb1ada 0x312435087f10c42 0x12a40ed87ef0fbe 0x1f8c3f685b90b76))) (q (q (w 0x1fdc26c87f300c2 0x18644185490fba 0x136604f8bc91fdd 0x11fc7598ffd09c9) (w 0x1f5600287de8a93 0x15cc50847db80c2 0x37543c047dd8ae2 0xf4c12287df1dd2)) (q (w 0x76c68f87eb1ea2 0x1e0634f8c8a848b 0x1f5612287d50fc5 0x1f963dd809f1129) (w 0x1fae3e8809f11e9 0x2c123f8c7550925 0x3f0c60e48858ee6 0x96c7bd49599d62))))) (q (q (q (q (w 0x1b6636c81d892d3 0x3cca4eec1df20ed 0x2740b581df0ffa 0x2e7e26684a296eb) (w 0x17fc21984c91599 0x132634e88b48867 0x2b622ffcedf0bbd 0x164e11385931d7e)) (q (w 0x2bfe57f819d1ce9 0x9ce1f282731e41 0x3572645ceb30b7d 0x342600288951b7e) (w 0x1774252865d1b29 0x3576524892c9a23 0x1d926cac0c5114a 0x24b406582691852))) (q (q (w 0x35766ca88a51aba 0x24b40388a491149 0xbc0a58dc49b2b 0x29241348c290eca) (w 0x36564528d95125a 0x3f246cdc6a104b5 0x22941348c290eca 0x366c6ed4dab925a)) (q (w 0x248c8428269050e 0x4f41c24ddb84d2 0xe7c501834f1ac2 0x1413482ef1bb6) (w 0x24b44528dab1b2a 0x24b26cac2b11ac3 0xd0c09f8dab9406 0x229406080c70eca)))) (q (q (q (w 0x2dc05887649bb7 0x8e41748d68816f 0x96c6b0892d055e 0x376c06b90b71b2a) (w 0xbb461488a49ad3 0x1f4405b8d611b2b 0x36546ae40b79ad2 0x2dc06280cb0eca)) (q (w 0x20945688890816f 0x2dee2a88b7a9abb 0x1f8a6b0c3cb1199 0x2c401e4d69848a) (w 0x376e6b1883a9b2b 0x1ec63da81e70f61 0x1ec40fe81eb0fad 0x381e3f28e488f63))) (q (q (w 0x38260bc83a70719 0x4262716c3131bf5 0x27547f74e55874e 0x1a6c2184e89896a) (w 0x3ace0f190ae9d63 0x3af622f8c2d0b59 0x3acc3ea8f4d1065 0x3af440990af03ea)) (q (w 0x22dc4978eb11252 0x25cc27986a30d36 0x243425189430952 0x117c05989191b1e) (w 0x15fa758cd6f1256 0x1a8c45b892b1986 0x2afa2bfc69b125e 0x35bc2bf890d099e)))))) (q (q (q (q (q (w 0x23ca2bfceb1007a 0xdcc6844abfa15a 0x411a661c005114a 0x109474f493d927a) (w 0x34264c288ba884b 0x240c480829b20dd 0x8041b24eb1915e 0x3afe09f8d1686cb)) (q (w 0x3afe75f82691219 0x34841528e15131d 0x4fc00480051162 0x3a745f8908e9a43) (w 0x101429d8a591222 0x14b44c786951866 0x44408a81070a4e 0x26409f890d1406))) (q (q (w 0x347c3e382db13ee 0x446908005118e 0xdbc485836d06c6 0x3fca4fbcebf0176) (w 0x25b252cc00d0012 0xd46e24d21819a 0x357e0a380091abe 0xd464b87931585)) (q (w 0x357e0638d5e9c2b 0x9ca33bc4490ced 0x3342714273863a 0x26bc2409093057e) (w 0x85c6e886650cc2 0xc74139820f0426 0xa9439b420f8d42 0x374400285ed1fda)))) (q (q (q (w 0x1410788a5063a 0x32d4421420f8d3a 0x2e4464542738e0e 0x198610b8e7d0a7e) (w 0x9ce0028d5f04e5 0x28d400d84211a65 0x16cc31087671dd6 0x225c45188a1114e)) (q (w 0x224c4208899112a 0x143518a6b0037 0x379410481db0d42 0x1ad433082730426) (w 0x27fa107c20f0d3a 0xde46528cc706e6 0x83c0668a2b0282 0x31d2107cd5f0d6a))) (q (q (w 0x83e1078d5f000a 0x32940e78a1d18c1 0x357c1258249049a 0x210a0e7c18f0326) (w 0x2cc47b542739a7e 0x82c4004661977a 0x19842ba857b1132 0x229c45088970892)) (q (w 0x229434e86a10d46 0xb6c4e1809903b6 0x73c0ec80bb0f76 0x156a330ccb50282) (w 0x277c2248fa91c02 0x1cac47f8919125e 0xe841ec892911de 0xbb4276839f0d3a))))) (q (q (q (q (w 0x98464f86d905d6 0x40041a18bff0d42 0x28ac0ed8661005a 0x9cc0a08cb503b2) (w 0x228a130c1cf1abe 0x22943d28a4f155a 0x22641ed85750e5a 0x22444508897114e)) (q (w 0x319c350870703b6 0x1a746af82af0182 0x1a8c0e78be1041e 0x19861308dbb05f2) (w 0x14fc5568ed31d0d 0x15ec39688a50f4a 0x225c453880107b6 0x198463788911142))) (q (q (w 0x1c1c0ed8a250272 0x83c34e86a1140a 0x2f846dd82f90d46 0x98406082af039e) (w 0x2f841a68d00841f 0x83c1d0839f001a 0x73e0e78261055e 0x288a107c9e30f39)) (q (w 0x288c11b426182fe 0x1ec50746619a7a 0x1b660668abb1cf2 0x308c075865b09d5) (w 0x329c5d6846108be 0x3cd463890970db2 0x1c66384131576 0x26da32dc0c1001a)))) (q (q (q (w 0x85440088990966 0x188418687bb1b6a 0x22840e7888f000e 0x30417c82f30566) (w 0x228c74688a48e6f 0xbcc44a82b30e6e 0x3400382f90db2 0x3c4a39bc8a70182)) (q (w 0x4e44528d8d1da6 0x2f84511860304b6 0x13bc2ba8a4e8f3b 0x15644008c6f1132) (w 0xacc34f8c27112e 0x1c7c060879d1142 0x1cb43d2872b13be 0x1cdc1ed8731138e))) (q (q (w 0x223c45383a70e0e 0xace32681cf17c2 0x133444b8c1f1131 0x2aec638845f0952) (w 0x229c06082b30826 0x1c1c0e78737111e 0x1a9c62388a317c2 0x12a40e7888f07a6)) (q (w 0x30455d84611142 0x104c63880eb0f76 0x1c00686d90e0e 0x96c32d42b397c2) (w 0x2aec23082b3114e 0x2262159cbe10182 0x3dbc32a82150966 0x179c5df88a3112a)))))))) (q (q (q (q (q (q (q (w 0x1a6412d8d8d1e26 0xf4c5f088a50566 0x288c09c870703b6 0xf6e03b8ec88567) (w 0x11247348a850c15 0x23fc46688b71066 0xe2c39286ac89df 0xe2a392c6730cd2)) (q (w 0x1df436787a31626 0xe9c39286090f0a 0x1a8c34d88b7125e 0xe2e44f8005119a) (w 0x2f842778129191d 0xdbc003800d00ee 0xa4c47782b9056a 0x39dc48644ef800a))) (q (q (w 0x24bc1fb848120d6 0x1e8c277869d1516 0x182c3c1877d0ebe 0x24b41c588ff0892) (w 0x23bc16585d3113e 0xe2e30f82930c2a 0x24a2277cd8516d1 0x353a1c5c6150716)) (q (w 0xbd4138865906c6 0x96c13489ad16ee 0x185416582b500e6 0x182e1348fe28c13) (w 0x3a3208fc11f0371 0x2294392ccd305ce 0x96c32286090e6f 0x185416582b50716)))) (q (q (q (w 0x372c32c85de8f07 0x1e8e13488a48f3b 0xb2c15a825b0f3a 0x2dfa3cec38b0c2a) (w 0x174c31d879d1866 0x1e763c186b30716 0x26be71887e51669 0x2a3c6f28e7119d6)) (q (w 0x147c1ed80f11446 0x3fb41a8852f087e 0x174c2ee869706fa 0x1b403b80070c3e) (w 0x1acc35c869b00e6 0x9a412d8d8d04e2 0xb2c15a82e70716 0x12043c186b716de))) (q (q (w 0x26de30a879d1b8e 0x22547698bb91131 0x53438381db1387 0x2fe4296852f0a8e) (w 0x187c5b789b71b92 0x120435b8077000e 0x1e746e383fd09f6 0x9a400687830d36)) (q (w 0x185416582b50716 0x36341b98270936f 0xb2c15a838b04b6 0xdd46b349e38c2a) (w 0x270e85d89c30a5e 0x278c4e182b31121 0x177c17c860916de 0x363413889b71b96))))) (q (q (q (q (w 0x1dc1c5825b0c3e 0x1ae416582b500da 0xff427d84810d6e 0x1a6c30a879d1b8e) (w 0x36ca159c00d0f06 0x96c3ce82b30f46 0xb2c15a80730716 0x174c14742b38c2a)) (q (w 0x96c2ef82e7135a 0x185416582b50716 0x379436589ae851f 0x12041af90bb1ce2) (w 0x10d46198a230c76 0xdf4297853f0a3e 0xd441ed88a50d2e 0x1adc34d807300da))) (q (q (w 0x2aa463685dd0d66 0xb9c147800d0ba6 0x96c1c589ad0bbe 0x185416582b50d72) (w 0x1e0c15985e700ee 0xace7bd88a4851f 0x1914157838b04b6 0xb2c30a828f0d3a)) (q (w 0xb7c6ba88d2856b 0xbe432c8d2d04ba 0x2dbc114803d01e2 0x1cc03682931b6e) (w 0x30640ed8005055e 0x12042dc843f0ba6 0x96c15a8b510c92 0xff400386450716)))) (q (q (q (w 0xb2c147869d1516 0x2d4413883610c2a 0x19141c5825b056a 0xb2c30a828f0d3a) (w 0x2d441b082708527 0x19141c5825b056a 0xb2c30a828f0d3a 0x23d4378883885bf)) (q (w 0x36dc85d822b01de 0x14c00286a30d3a 0xa4c16f825b16a2 0xe54039806d00ee) (w 0x9c41b184810c92 0x2a2c1fb82b516a2 0xa3c165869d0c8a 0x185412d838b000e))) (q (q (w 0xa4c1a881b88527 0x191415a8b5104e2 0xa3c34e83950c92 0x96c165807700da) (w 0x1cda036c38b0c2a 0x96c15b83990c16 0xae434e86450716 0x1b6165861500da)) (q (w 0x227a138c4ed1f79 0xae41cc82ed1fc6 0x26d415b847b0946 0x18540368a8b0986) (w 0x1a8c12d88630596 0x130c4da82b9056e 0x1b416586151516 0x185c0398aba851f)))))) (q (q (q (q (q (w 0xa3c34e82b900da 0x24b2149c6150596 0x195c58d82930672 0x1a7431d82b9136a) (w 0xb2c30a85d3051e 0x26d415c428f80da 0x371c32284810d3a 0x1854165806d051e)) (q (w 0xa3e1b7889e80db 0x67c0db4293925a 0x32a444f4105820a 0x1a6434e832c833f) (w 0x2314758803c856b 0xae612e800504d2 0x1f12165c69b1209 0x7f447c880b2196))) (q (q (w 0x23f40ed8cab03e6 0x333216fc7e9118a 0x369c7f188552166 0x3794399435f85de) (w 0xd7c17c8311055a 0x10644c98d870bce 0x3d4c1b782df0bbe 0x23145bb82cb06c6)) (q (w 0x17944818897000a 0x1a6c47f869904b6 0x5242f78526855b 0xf414d8c511056) (w 0x361c4c988e7055a 0x22bc48085df0bca 0x1a7447f88c51206 0xdbc16f869904b6)))) (q (q (q (w 0x1a6c1658897000a 0x25746f7803c855b 0xb7c15682b904d2 0x240c34c869d06de) (w 0x225c00288c50596 0x265a156c69b11fe 0x365c559822f017a 0x17bc3208d410222)) (q (w 0x100c71b835d1876 0xd8c1b68b1d0292 0x1a7444f8919000a 0x14e429f85470a86) (w 0x12f423842b98d26 0xd7e3208d4085bf 0x253a122c2010489 0x2d1c01e87cb088a))) (q (q (w 0x15dc182830d11de 0xd7c4098be7077e 0x227c1b1836d1c6e 0x24ac419890d0806) (w 0xc8448c8929116e 0x150c29782ad07a6 0x1a6429c853f0a8e 0xae615c869d0d26)) (q (w 0x23341b0c005113d 0x31841af88008717 0xae615c838a8733 0xe2e68382451c81) (w 0x11241edc4b31699 0xae46c385de886b 0x225215cc69904b6 0x11c645088a30f22))))) (q (q (q (q (w 0x16ac3ea81f51001 0x44c5044481800a 0x4e481a8071033a 0x1434d869d137e) (w 0x20040f188210902 0x2bec5e988428903 0x20843dd86099a6e 0x182e0ed81e903fe)) (q (w 0x182c30ac4291149 0x4c482e44818902 0x2004305cafb18f6 0x9140fd8fdb0f76) (w 0x76c24088910406 0x159c29444818b56 0x185e35188968acf 0x1d9c33589df16c6))) (q (q (w 0xec42c18ced1822 0x2004297869d114e 0x73c41085471c9e 0x1906452853f1132) (w 0x19261d885831e19 0xbcc35180991911 0xdcc63082a5061e 0x33b43b9837912ee)) (q (w 0x1904448869d114e 0x151c72788010a5e 0x14fc44c81cf1042 0x27b444f430f914a) (w 0x19a47dd88948c83 0x228412d8bf51d6e 0x195e30b889f0d42 0x22441918e230bfd)))) (q (q (q (w 0x228c76986491f5a 0x227c44e8c33061e 0x22640fa869d114e 0x20042a387df0a7e) (w 0x1da43be87a50cae 0x229c2c18ced0ece 0x1f7c44c81f50d3a 0x14bc2a385390a7e)) (q (w 0xc3e452830f1002 0x2292191c69b112d 0x192644c85ff8a7e 0xc8e40085770645) (w 0x7ec1918c2f0b61 0x223c40083a50a5e 0xc8e4538649061e 0xc8c400852f16b5))) (q (q (w 0xfdc7c443238c92 0x229c1d58b0c8c93 0xc3c447852f0d36 0x20042ff889903ea) (w 0xc747bd46579142 0x189232cce351f5a 0xefc44a86b39b0e 0x19644518657112e)) (q (w 0xc3c44788a104b6 0x20042ff889903ea 0x2244452889d1866 0x1a64191c89f0646) (w 0x196634f88968caf 0x1b3c4ef87a50ab2 0x33b43b987670ed2 0x7d41918657114e))))))) (q (q (q (q (w 0xc3c44788010a5e 0x1f7a187c5ff1132 0x1eea187c30f140e 0x120c5ce43239daa) (w 0x16f429b86578806 0x82c0c1858d20ea 0x27b43ad88948d6f 0x6d423e848302d2)) (q (w 0x25dc3dd83510376 0x70c5d888428d73 0x23c0db81690312 0xc3c21187930d72) (w 0x33543b98977113e 0x225c45388a51866 0x17fc44c852f0d46 0x1a8400d46b9913a))) (q (q (w 0x2e6c4f68ccb0037 0x11f42448483011e 0x15d418786b9178a 0x14e444e8c33113e) (w 0x7a434e88a7114a 0x226435188970fbe 0x383445146b98bfe 0xee43588891149e)) (q (w 0x229444f85750742 0xee666a87690f4a 0x228c44a84b30035 0x250423c90d313da) (w 0x30cc2a183b90d72 0x229c2ba889f114a 0x281c3ef81e90d3a 0x14bc44e86a3112e)))) (q (q (q (w 0x20842ff8899061e 0x1f7c1bd88908037 0x39621dcc1e903de 0x2084448837918fa) (w 0x169223cc1e90402 0x20042cb85a31842 0x22744a0889903c6 0x3b5419345a39042)) (q (w 0xc9e44e81db0b46 0x27142928109024d 0x27bc2cc842f0876 0x149609c894120ae) (w 0x250421785671379 0x22422b3c139113a 0x7ec1468051137e 0x169420188011e2a))) (w 0x4e429288990ace 0x11fc44e81db064e 0x20040fa8898864f 0x149644e85a513de))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,472924145463132199),(2,1581239),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,623994323613861535828511416337),(13,977383935691718814),(19,109962371203209),(22,842273746303631424),(27,136903090692231),(28,75264118786715999409807407),(29,673463562802440916150704545799),(30,1425454),(33,1080987069898670224),(36,65289410570967669760229511),(39,75264524660127115457077455),(40,114910240563337),(43,623996741465626866982448414752),(44,279801350429790208583092281358),(45,11142189231282564972561),(47,8855301933380123099169),(48,123707944271896),(54,1941675),(63,23112771415227591158027360992714638318463511437464),(66,58337164829529960352981131),(69,72845898136035275971076235),(74,9298240005718076661856),(77,1630431714076123171),(91,136351992635535),(92,871582331471090706600543387680),(110,4624926718781908451817054773846159),(111,39881586467469552325583787078661169178),(112,16711983320),(115,66498631664601462463430801),(116,7859263322892843270280),(121,515043206896254627164032450700),(122,37222603098597378193688949778312970376),(125,309514329630138465305336471574),(128,127242468005662085500534803),(130,4462669911486872350414054800588938),(134,14496981139),(140,279803768576604378913216659487),(143,66497856869814173953056908),(147,534854175943384603354314457224),(152,87421443301514),(153,7969714102104837218440),(168,2398346971400487780369),(169,128658364293286),(170,8892375604000712237256),(175,4462667441651053929332178511077516),(177,1441187618846138397),(184,117570471193471488694116358),(198,707150362641645626),(207,1017922379652120710),(209,1080966727188471920),(210,10067058771),(211,8412728728487684472985),(223,4612208486566060326944),(224,1058459725174284427),(228,1058472918306521134),(229,8043483056850581823504),(231,12550791327),(263,37782326473739374294351901),(273,1013430876934512797),(274,123708950913169),(280,161630893957126),(282,72846414716920335800066173),(283,91819019944070),(284,94018043199622),(285,98416089710726),(286,124804368777350),(290,1008889885924794401),(291,122105197422654854925770786),(292,92918531571846),(293,95117554827398),(294,99515601338502),(296,1080969475833340048),(301,1917155),(303,14295441555),(304,788217356501565579),(311,819750800968704134),(312,104579868404599722252656671),(313,87420973432966),(314,1035927981531652230),(315,1085495067303846033),(317,9187523510829667696793),(318,8264843959344669401113),(321,102266662445202),(322,1117024664487215311),(324,62871485144761566481203340),(325,127006882013353),(327,16711991449),(328,128103306305670),(329,1884313),(330,37783211921946417352228890),(331,2170465435547780508135207559380998),(335,8892393620597372199057),(336,10994736874783114616842),(337,10994736881380184383498),(342,16980508762),(345,76171219020334487576166574),(346,1139507474493440166),(347,1053937981860438154),(348,1139547611030298790),(351,138555176919241),(352,8412728721890346262685),(355,626472924402976964624937893966),(356,52896887902249042893193350),(357,16980574298),(361,5111682261211976713559625432178824),(363,120411020255379),(364,71333560175304735051579531),(366,94902890714776554564698127),(367,18777373921608059924054163248659177506),(391,14564114588),(394,614085967080020912123780710544),(400,1008911880251703329),(401,9335079445719346782224),(403,9335047911725862166561),(406,8633913992795529773222),(408,1080969475564880044),(409,1080969475564880016),(410,41376602678799061265625369024492331040),(412,76473745654666871071932608),(414,596756014607177867081553363110),(418,116010692018355),(419,136355885252788),(420,136904835743894),(431,9335151492319476555933),(432,1884353),(434,864770299802165273),(435,747778050492341194612722188326),(436,326707630253518696933628729457309870325900),(446,1121521663084945561),(447,1049458574442004681),(453,67706930258886040453578785),(459,824246153520504977),(460,626471411917464801692643295260),(465,1441187618846318624),(474,1035930730914758803),(476,1121496369283211295),(479,279806791223248854758038175773),(485,127005874454574),(487,981871590654828571),(490,7362824205291480153206371719323709),(493,34155733468823776722993184),(495,594281947732747471301391278111),(496,7969808679346279465096),(497,9335174021313803460781),(506,14499591248083033849922),(515,309514329630174497402702397472),(516,179225227747334),(518,1080964526017429616),(522,8634008573885799587975),(523,279805884528870633537433624608),(529,8117409665079062012051),(530,1026944424796692625),(532,16711688216),(534,5050916748228279694518374927654944),(536,76171182131349388753494155),(537,614091105900306089425457766568),(538,279806791223248859707182989344),(539,8855446081008154804368),(542,74961998034796980729086112),(543,977373488317800582),(544,932341339932188702),(545,9298244509318241820880),(550,1008911880117420065),(551,20771479611373918284407259527203119136),(552,262466865186225991416331452422),(553,12175328519691929477130),(558,1058466322915647686),(561,86446682316374399376424982),(568,827016490425814969464474263622),(570,1135043460169736285),(572,616549152182872901335575175193),(576,139100435521569),(578,1085491219214500000),(579,111225787599529900205940815),(587,66499000698579723998519450),(590,66499000698578620929720463),(605,864791194617643041),(612,16980418618),(620,827030392408090240864179445777),(627,1008923428546789520),(628,12987016787981905813536),(631,8486484177386645078216),(638,7017961338679986557122570189225990),(640,1058459725174530187),(641,127008090218646),(646,9187559539076595622088),(647,1103507267595632840),(648,842260551761551505),(649,8855274878243026100282),(650,465519862336850895076083253388),(652,1026919682631073959),(658,9335047906778058858521),(666,30226429389155004641198104),(669,9334975834338937225364),(676,75264487721597472930906256),(677,8892357587952800628889),(678,1116978473857196063),(684,114860719424487787185266717),(689,8302021240249109840075),(703,569518614619144127647968370714),(706,2515266406971510306941989988876316),(708,9187564041576979849376),(711,1139536064883155144),(712,8560329705974465634478),(713,9335174022963675013265),(722,1139536064882999453),(724,1135028616763613340),(726,8117553796212875042955),(731,5030616993865470316506677456109594),(737,8671010164918560612486),(738,1062978720112394410),(739,788217356233130129),(742,1675407238955171892),(747,16644497472),(748,1085496714558021771),(756,9335137988668561154249),(757,197919140020264),(759,950361788238839958),(764,9335174030109896605774),(765,8855148803294063091727),(766,1080992019109970070),(767,15101272246),(768,1117024664621220008),(771,199027308986435),(772,819743103783248017),(773,6715335506192367820945),(775,1139547611097522345),(777,3724613767408013140317429329878113640213905422),(778,12953501720),(779,12550848602),(786,127558852821199),(789,14905473674646081077292),(790,307042076882487431396084695084),(791,13429788193594314162220),(792,7084346957107501006992),(800,114363102478518),(801,8486434621845811880075),(802,1135039063399415980),(803,1080994218401956012),(804,1117015867454496920),(805,623994324020014191021168885930),(807,111234162421339913628229664),(811,37887460534932656155746163390791499928),(812,15772074074),(813,76473081504314676097573003),(816,6457112614357624340626),(823,63145347823020697107979014712485896223),(827,896373164474025087224644976666),(832,1058442130840871051),(836,623994626214580098034163835014),(837,138554908500148),(838,3579064710499651502097),(857,1080990919330308303),(858,2031809),(859,68917073739274658333827224),(862,14351864145614343323654),(863,309519165923766788373600247825),(864,14499438098204019736582),(865,117269494144196338226946082),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,8043618172539943247899),(870,9335065932722649694272),(871,3547451),(872,41875550224951558840868848560834469920),(873,5903674260600472608903),(874,986376289995956359),(875,2957581),(876,69823103827521102949793926),(878,76472860098342098593644696),(879,106390084321065885076414496),(880,3547409),(881,2072803),(882,1765424249612419078),(883,3318039),(884,37783101309046414865981457),(885,932333094467485841),(886,3318043),(887,3416349),(889,279803768576604364068803043350),(890,3023135),(894,3514655),(895,1950141653927059470),(896,3187015),(897,3186983),(898,3252597),(899,788217906391629963),(900,14647165200672710262850),(902,3350823),(903,8855365002463449587776),(905,3350827),(906,19647258394225192691089440),(908,62871780463815627174445190),(910,34155991687194967395319822),(911,3383611),(912,3416379),(913,1059696320886729280101571313679),(914,623997044324487282064853688491),(915,3350845),(916,80273610948675),(921,4169432579004432777248),(922,122408351372412926619615298),(924,343044507442738779007729504566237886537760),(925,711649014735487006),(926,126453636219014),(927,15052993570294320398402),(928,1080944184179867760),(930,21763284487978060213207046),(931,702641815480746012),(932,1013416029702013078),(934,34155991682703462462791694),(936,3481935),(937,564568667813843078033297686688),(939,9187564032779745624237),(940,76171514195260714266558664),(941,10551893412126692425745),(942,309519165923793816569373777949),(943,3514715),(945,8560329705974465609902),(946,136349240868998),(949,1121528813870399686),(951,3023201),(952,1053922586415644778),(956,12765556771658043711519),(958,3383659),(959,3416427),(960,127008291471526),(964,123617277192009961460531234),(966,114363102060679),(967,34156139369243293977493518),(969,119861331779730),(971,3416435),(972,2842959),(973,623996742093032377856596467912),(975,4169432579004432769056),(976,1026919683100868776),(978,3416445),(979,1441187618846146589),(980,309520072839559989372977274906),(981,127008090226895),(983,827014072463364667529470017615),(984,711652313672458273),(985,616562149279289524306938699809),(987,132505983885488),(988,9335174029561080512725),(996,623997044324473749823011897524),(1004,65894427117300319712903314),(1005,15100739608),(1006,117269494288334069109948482),(1010,927841588460380175),(1013,1117005966949474319),(1016,1945599024791339022),(1021,932345738851205255),(1022,1292566082363932698),(1023,1040455772629557383),(1025,7600923335263932358715),(1031,8892172917275381571719),(1038,34156139261156903793066016),(1039,37782289463144990367801366),(1048,1013431425616298014),(1054,8486344547653704138899),(1055,100953275647418391828496463),(1057,100065357152390),(1059,837749804301860922),(1061,864771402066083904),(1062,626472924366146538419389079759),(1064,927821796849270862),(1066,981864992377716826),(1068,1008886590141939808),(1069,24181431311140196295327758),(1070,13577312604387052888081),(1072,23879015370781403396653070),(1074,34156139337730741036646417),(1076,8634116677870720508108),(1078,8634058125577939419334),(1080,1135006073687965820),(1082,1058442131310518414),(1083,3813538712263556332951467646402699),(1085,986402681496264843),(1086,824246703410593939),(1087,824246703410585742),(1088,8634004010904221769771),(1089,123709621993496),(1090,15938495839775165251601),(1091,1121528813870399695),(1092,8523377666083483992210),(1093,1139516820207960209),(1094,1657452763560935472),(1182,91280983714334314741415950),(1183,12322934001327489499206),(1184,125359158403281),(1185,113813011112078),(1186,3383583),(1187,2629919),(1188,2842945),(1189,19647258389713345988214801),(1190,10551947470165694996502),(1191,932357836364963985),(1192,3547457),(1193,238048629882912),(1194,157784281055264),(1195,8264979067335235330075),(1196,1139543212178546848),(1197,125358889861273),(1198,3383599),(1199,12986944725439260139551),(1200,1035947773545144347),(1201,29319698112917294823981078),(1202,8412584596254762442891),(1203,1080990364070584401),(1204,76171514199766513923571886),(1205,116009685147786),(1206,1040456872140914830),(1207,8412692695292820635790),(1208,136355885293748),(1209,1026937277300465809),(1210,8412670174545636294795),(1211,3547423),(1212,8597025012095827361942),(1213,1058448728514674830),(1214,309519165923712734181814820878),(1215,1441214007527989280),(1216,8855419025868775497821),(1217,2482463),(1218,8855301932278463569979),(1219,123709689553097),(1220,13490135175),(1221,10551947470165694996494),(1222,11142315338119512449038),(1223,554655172496268449266531500182),(1224,1008911880251637793),(1226,1013406134097330321),(1227,100615985512590),(1228,1080959577744744497),(1229,132506722082992),(1230,14027399318),(1231,72846267160992591470190726),(1232,1364608281359892494),(1233,19647258443765338347929626),(1234,56825306493165181198278795),(1235,118761148833927),(1236,4169256920475211399182),(1237,14508844000472858901004302),(1238,1044962122311065775),(1240,19647258394216945615552526),(1241,1013424278857834649),(1244,1715924790516776992),(1245,1085491219751624864),(1246,87971601793177),(1248,5570617367),(1250,7416311780993062305928),(1251,3514721),(1252,34155733468823776118824992),(1253,1445708812874547232),(1254,1116979579207557153),(1255,1085491219751575712),(1256,3514703),(1257,24181431311148993462222862),(1258,1292586425543950368),(1259,5111736740245000817941400785379360),(1260,1932159145617358880),(1261,29319845722916825407553568),(1262,17833426938439130755080209),(1263,3383643),(1264,2892123),(1266,11621714496409299034126),(1267,1134987379708313724),(1268,12987016787981905428497),(1269,8412728729038447321295),(1270,127007553347786),(1271,1139536065151606984),(1272,9298244509316563935374),(1273,8043496567099238236206),(1274,3712052357313431324092304363569166),(1275,75263897236610637752328288),(1276,1026944424327389391),(1277,837770147750133895),(1278,3547439),(1280,1139516820342284448),(1281,1040432131183337622),(1282,96218677321870),(1283,14564114585),(1285,932333094467510411),(1286,932347937941610635),(1288,14315123807345938333762),(1289,720663361889706131),(1290,842260551895662620),(1291,279803768724034196522601160718),(1292,34155991763778153507848224),(1293,100615918420001),(1294,824241204979908742),(1295,842260551895662682),(1296,123616834470152191827386402),(1299,8117553800061904306330),(1300,1445764887162249230),(1301,932341340804694166),(1302,9187491977381509513361),(1303,19647258394225192422604814),(1304,120407261962387),(1305,986388934446801043),(1306,3383631),(1307,2892111),(1308,3416411),(1309,1135044010932404336),(1310,1008911879848984609),(1311,2744607),(1312,24181431293125797785845777),(1313,5132014178744612506526785484234889),(1314,1008911880251736097),(1315,1044962120432017583),(1316,1040432130981970062),(1317,1135009371148263485),(1318,1035930179346112573),(1319,5050916748228279694518374927663136),(1320,2398292919958622093326),(1321,1026942225639629000),(1322,557138306314228841378277933192),(1323,842269899086766219),(1324,9187519005579498061971),(1325,8855450584058294812829),(1326,777502516148493539412584661039),(1327,118761551216787),(1328,708174246064032542235635736590),(1329,1035930179481075739),(1330,132505715417264),(1331,72543814295617704243101838),(1332,3481969),(1333,1135030266030686301),(1334,1135039063399211180),(1335,1080987070167130256),(1336,94905289007684416478355482),(1337,1085492868415037579),(1338,1441187618040840209),(1339,2398292928205429145614),(1340,109411771653779054783848495),(1341,8634058125027579117706),(1342,986375740105891990),(1343,87421711761561),(1344,136352328237229),(1345,864788446912544912),(1347,7969930299079226892424),(1348,37782879903088132489469969),(1350,4685689757393953241241532473016346),(1352,11142315338119445266446),(1353,19647258394225192691040270),(1354,8265127720761850642528),(1355,8633913992245169733770),(1356,1117021362932006955),(1357,1085492868750647503),(1358,8892357587952800989344),(1359,1058466322848465038),(1360,1117005966949605391),(1361,1950091627960090666),(1362,1085491220020134095),(1363,534846621005643302456234467466),(1365,1080943079768596527),(1367,8412728721340858810515),(1368,69520097640890996886749327),(1369,1035943376841785478),(1370,65289853522512868277403784),(1371,8412728721340859244694),(1372,13577366650333239574576),(1373,127007486197902),(1374,1026944424931451097),(1375,8855364976076176875535),(1376,7084252354570109820987),(1377,14094229639),(1378,1026942225169875094),(1379,136904701452438),(1380,132505044336841),(1381,127558852665510),(1382,614091105900292572028834799814),(1383,125359426838732),(1384,824245603696648223),(1385,123709555343393),(1386,8043730777923791315082),(1387,1121521666642092236),(1388,75264044999739153071734929),(1389,136352328163480),(1390,7084387452663326171179),(1391,1026942225236975816),(1392,1121523865262686420),(1393,1026944424931451080),(1394,121510666330258),(1395,9187577558973267247304),(1396,114363102478351),(1397,932356186829086879),(1398,1085491219147604166),(1399,8486326530506415587462),(1400,8486326528306452881555),(1401,106115020226720),(1402,76473708544979550105477272),(1403,1085492869623087313),(1404,1135044010866049236),(1405,87421711687819),(1406,123709555318944),(1407,557138911256871090398849777802),(1408,123709823721632),(1409,1013397337668722827),(1410,12987016787981636993041),(1411,986376289995956366),(1412,127008760782983),(1413,14094508182),(1415,1292583126337929242),(1416,120407194837145),(1418,136904298872982),(1419,1441220604597633053),(1420,123315045737123898500644930),(1423,13356005721448725102666),(1424,708167596529302768272017711126),(1425,1121528813870252208),(1426,27808651491856696322809878),(1427,1026944424662892697),(1428,8412728728488490205391),(1429,1135044010866090200),(1430,106114483200145),(1431,309519165923762285324668370958),(1432,29319845682389374684241934),(1433,129206845071506),(1434,29319698112917294823981070),(1435,309519165813032273038830600224),(1436,10551803340134145040406),(1437,986388934379659398),(1438,56825306493165181198278796),(1439,127007687565462),(1440,9298244509318241714379),(1441,62871780463815627778539664),(1442,86446239720617418101612566),(1443,240188176272918688670088126495),(1444,29319845736440270149648410),(1445,1085497266461343889),(1446,29319698112943136233275424),(1447,13577312604388730871887),(1448,1085494518957400233),(1449,118760746180743),(1450,37782916774043986778521632),(1451,127007485812883),(1452,1085492869622636697),(1454,14497235079),(1455,4198949041531298524770264944992278),(1456,7637776292119451017247),(1457,12765709898993713274909),(1458,1121528813870244045),(1459,34156139369260888311283782),(1460,1035946675645563080),(1461,279807093454649707523289243680),(1462,75264635363109006095425736),(1463,136904298954960),(1464,1562802403186180128),(1465,130307229155533),(1466,18136064221712409658892305),(1467,127008761110697),(1468,1058460275534569670),(1469,75264044999738601101271185),(1470,1121523315976560841),(1471,1121530463808970968),(1472,8265069192108837552161),(1473,194068164771872),(1474,309512515060601234468685168654),(1475,94904624852840169098043423),(1476,184172560121888),(1477,131957033328807),(1478,1013428676904624273),(1479,74961665912330613857763511),(1480,1013428677173059743),(1481,9187514500330804592840),(1482,34155733468823776454246414),(1483,127008090243279),(1484,87420772114478),(1485,1121528814205984976),(1486,544757696257681158551681302668),(1487,1085491219147604110),(1488,93468018221102),(1489,123708816728209),(1490,136905372598441),(1491,8043649713130699866247),(1492,34155069282443883503108113),(1493,34155069322960336895287313),(1495,869298093987979421),(1497,1035933478015475745),(1498,4612208486017445355549),(1499,1085463728873414798),(1500,34156139369260888915304480),(1501,58034269170230913495998497),(1502,65287528696793287098974222),(1503,202864257794080),(1504,1292568831142920221),(1505,2398346963154150572054),(1506,544757697290793403921059741836),(1507,100067437764751),(1508,12323397862743259406350),(1509,792729753094414482),(1510,34155991763780352531103776),(1511,14353071135607340220488),(1512,70424098393610353373347857),(1513,87971601719431),(1514,123705729687694),(1515,1589806406549372957),(1516,534845411194289861809184186416),(1517,125359426347153),(1518,13577366650333239771216),(1519,562999986770894877),(1520,824254949747802251),(1521,819742553893200006),(1522,7383693401798483610300883088785451),(1523,29319808829428677921341469),(1524,1053969871657164975),(1525,123708346933398),(1526,127558852821031),(1527,118761349963929),(1528,2744641),(1529,1085492868750647441),(1530,14020088509751939129436),(1531,119860996235415),(1532,119861264679110),(1533,132506655146185),(1534,1558361475721682970),(1535,842273746773524627),(1536,8412728728487885799577),(1537,1085473625686147217),(1538,136904701657289),(1539,8523422702080093708430),(1540,1085495067505336465),(1541,118760544854169),(1542,5903674262249538723979),(1543,3874140543242431954978),(1544,37783211944482009621430304),(1545,127008761258150),(1546,127008089751687),(1547,29319845686869884500394006),(1548,8892357587952868163744),(1549,13577366650333038239821),(1550,1085492869623152800),(1551,309514329630138468605683433504),(1553,14631444681),(1554,127008224510153),(1555,1085463728873414795),(1556,102816619479187),(1557,9298244509318174482601),(1558,1026942225773822109),(1559,194068164870176),(1560,127008089825415),(1561,136904500256972),(1562,8523422696578978332817),(1563,1026934524561440903),(1564,11806479192865622065184),(1565,837770147146154130),(1566,8523233532199885226119),(1567,1040433780786192519),(1568,1585386372356243488),(1569,819742553490407558),(1570,136904298832075),(1571,309519165923712737481087778833),(1572,127008090022023),(1573,708163969013839053447290413078),(1574,76171514199764864455123160),(1575,1135044011470029001),(1576,34155069282436737415774239),(1577,123615100291544634567647238),(1578,1441220604597854240),(1579,1441220604597805088),(1580,37781330205425513064038426),(1581,122407096840658888262115334),(1582,1026944424931295389),(1583,8412728726288929980573),(1584,100067639132328),(1585,1085463729074946190),(1586,932356186829086859),(1587,8486322025257252274310),(1588,9187564045424129581225),(1589,1085463728604979342),(1591,1013397337870123150),(1593,1589821252104241226),(1594,842273196547989638),(1595,29319698112943136232964110),(1596,1013430876330262673),(1598,869298644146520221),(1599,12765583798204147130397),(1600,1040455770481967273),(1601,869298644482179240),(1602,9335174032310597722319),(1603,12953419929),(1606,1008893188419747873),(1607,8486484171884925698182),(1608,1360178899908419598),(1609,68916852369334729495330955),(1610,1657454962584191024),(1611,118760544723082),(1612,113263389532298),(1613,1085468127255675049),(1614,98416425255046),(1615,1035948324644380819),(1616,9150593986187708924065),(1617,70730278001249820706267283),(1618,788210208669253766),(1622,1008926719497068587),(1623,11806208973588706598929),(1624,106113543651481),(1625,67707557569739948162424879),(1626,102815075917971),(1627,87421308977176),(1628,127008761307302),(1629,986376289995858059),(1630,8523413689381267292294),(1631,69520097640890996886749318),(1632,119860056211602),(1633,927847637989056527),(1634,8855274904080005603375),(1635,1876175),(1636,1040445324517294219),(1637,9187559533578030284881),(1639,69521019991610430659412102),(1640,96718677547955175890878481),(1641,1121528813870399654),(1642,12987070831177367224352),(1643,1022436975872401546),(1644,720663362090942603),(1645,1121528814205796553),(1646,927828394320977935),(1647,13577312602188029493265),(1648,8892357580805170086086),(1649,72846451628415734097707150),(1650,1013412731167154326),(1651,120408805597319),(1652,8855274911783164182555),(1654,12987070831177165439005),(1655,12322934001327489499150),(1656,8855365002462174257199),(1657,7600923336362504347663),(1658,4462655056206179551408873255616652),(1659,1085494518890561743),(1660,7464818142250168895203232654172174),(1661,788217906391597191),(1662,788217906391621767),(1663,8412526042313250930856),(1664,56826413423925238221193362),(1665,842269349062525062),(1666,810742502202261534),(1667,864790096045736000),(1668,8855301948774091194429),(1669,9298244509318241452204),(1670,842260551761551502),(1671,7084391984856363483200),(1672,614088083290492036487918715022),(1673,100617260753031),(1674,127008760971335),(1675,6752256015937081335950),(1676,6862977020473640075402),(1677,127006881923177),(1678,343044507239979073989135416893476788502544),(1679,1008889889078911009),(1680,8523422696580052148374),(1681,47153494035810483368894497),(1682,8276094665860160089353458796740640),(1683,842273747645841542),(1684,130881606417896453616132125),(1685,8633940996796946661425),(1686,127558852501670),(1687,38884340833215619192012538881155252238),(1688,86446239720617418101612558),(1689,12322906976431257542726),(1690,12322906976431257542670),(1691,87971601817747),(1692,8301958174457740894356),(1693,981876538055213191),(1694,96217939001479),(1695,824246152782233734),(1696,9335151509361906786461),(1697,1121523315976560787),(1698,74960485190077466081837190),(1699,9187577554024525258919),(1700,824246152782291087),(1701,109412078534791),(1702,510083890325488161882828259462),(1703,74962256293718160435437736),(1704,981867191937917063),(1705,981903480250876050),(1706,76170628652458287555674268),(1707,56826413423925238221193367),(1708,198464533487622),(1709,1031447472856350753),(1710,864778000343236641),(1712,105565397712942),(1713,8855491084563197567006),(1714,623994626140594960057253593254),(1716,1008911879848075288),(1717,6457072074813548388382),(1718,1026944424327389329),(1719,1085487920612253835),(1720,128655344132265),(1721,226503757791264),(1723,1121528814205984944),(1724,136900741677086),(1725,8892357587952868196564),(1726,1139547610761887925),(1727,12765628834750780792858),(1728,1121528812594897041),(1729,238056146214944),(1730,69521278381151396816339144),(1731,16108036313),(1732,11585037196439035723823),(1733,9298167939323516395550),(1734,1121523315976298665),(1735,1013423729169260689),(1736,9298280541963685331113),(1737,14496882823),(1738,79724190720046),(1739,824250002012627091),(1740,1080981022584717456),(1741,1859771),(1742,986380138286637190),(1743,9298212975317508284491),(1744,6752310067928769839134),(1745,8302021236950171861131),(1746,720663362091008139),(1747,96768768655499),(1748,134704805863570),(1749,1116993324848636054),(1750,941344690761965702),(1751,309514329630138468604877996049),(1752,8892344068353730928655),(1753,74962256293718159898493070),(1756,136903829086409),(1758,1080977172481187921),(1759,869294795721678993),(1760,1026944424058912928),(1761,927841589400035343),(1762,108864201736338),(1765,8744810635517526139046),(1766,981899631557959818),(1767,1035941174060302419),(1768,16175112368),(1769,235299850911776),(1770,824246703410618515),(1771,7084252339176946802713),(1772,1859755),(1773,9298240005713647476766),(1774,788217906391654539),(1775,72543851193611650849718416),(1776,1013410532143874201),(1777,6752296548333794738314),(1778,1080987069696835665),(1779,1080969473349263407),(1780,8412526041763293757582),(1781,34155991763778151293124625),(1782,126458669998286),(1783,1855545173246074912),(1784,824246153319178382),(1785,13355924648408021327914),(1786,1085494517749383337),(1787,75264524642111064458494120),(1788,62266173752288553118916752),(1789,1058442681200779430),(1790,62871780364736984255660168),(1791,1026944424931434653),(1793,124806650757288),(1794,8412557571359201657000),(1795,827014676003959772110796750879),(1796,94905288935630121780789279),(1797,76171514195260714602135752),(1799,309519165923789313519502458912),(1800,1012654900665982928595003260938),(1801,6899906541816393212058),(1802,981876537786712199),(1803,9187564041576979857568),(1804,85222285762590),(1805,7464521003396424265348751385165871),(1806,8855419042361449373723),(1807,8892371099300633428145),(1808,1040448076048302222),(1810,1053941280395296874),(1811,1026919682631098536),(1812,927840490828922958),(1813,981886985562218523),(1814,1085496714558021798),(1815,1053968760601698347),(1816,38884462676264130927647717288361721888),(1817,9335137999111572586664),(1818,139104932995265),(1819,126455918198952),(1820,75264524642109965081100456),(1821,96218407903275),(1822,139104395731126),(1823,1053944579600277547),(1824,1008905284121591904),(1825,130875075275209289555632159),(1826,104579684274937754108444698),(1827,66496823744058005826723980),(1828,100953939941889617062133774),(1829,1008893188151312417),(1830,225322920576877649162462814222),(1832,1139516820207952017),(1833,119860660191367),(1834,309514329630070911310925914126),(1835,1040455771018895529),(1836,869298093987979409),(1837,136904298856608),(1838,11806425149670160719904),(1839,197919140020263),(1840,1121495823622004875),(1841,8265069173412978876431),(1842,292759816382890001),(1843,3579078221848289452046),(1845,869298093920854161),(1846,14630903943),(1847,856711332602670283501880361034),(1848,39881586512057762335909090680954421278),(1849,14508844018487257410519054),(1850,1013416029702013070),(1852,7637740263871517638790),(1853,1288112508703596570),(1854,1013406134097363089),(1855,106390084321065885076029457),(1856,932341891634380939),(1857,932345739992227975),(1858,8855148809891133005857),(1859,75264192533143952200892568),(1860,29319845682366284872990737),(1861,14020088509750865256508),(1863,1085497267669303441),(1864,13577312604387119996975),(1865,8412728726285708402833),(1866,13577312602188029632529),(1867,1035946675645587662),(1868,279803768724232379098615513114),(1869,18136064199188363872485390),(1871,1026944424863801489),(1872,76473561115164140616687776),(1873,37781108803955435071840270),(1874,9187505493131415617696),(1875,75264044999739703767072925),(1876,9187505493131415257245),(1877,8523373159735077757087),(1878,1360184397399375886),(1879,96218408640561),(1881,309519165923789306921090277405),(1882,76473745632151621244133533),(1883,8523413692131724148910),(1884,86441553765684210439553055),(1885,1855551770315939872),(1886,68916852337807882366197899),(1888,75264524628598619060306077),(1889,127558852329543),(1890,14206428078128464511811598),(1891,19647221500728248306376718),(1893,9298086840439994327101),(1894,1121528813870096557),(1895,7637758287067730985106),(1896,72845455256518530608226440),(1897,136904835514480),(1898,1139536065151049873),(1899,842268247806033966),(1900,91282459710525253729247246),(1901,10551893420373096783894),(1902,824254950418817166),(1905,1950094375933706257),(1906,23878683284360327426474001),(1907,7600923328665922953231),(1908,824246703410520199),(1909,34156139369260889183739936),(1910,616564264604325957923587162263),(1911,34155991763780352463994912),(1912,9298140877039728304144),(1913,1040432131384664214),(1914,8265136755452319170704),(1915,9298239962829606625341),(1916,8855419025868774957083),(1917,34155733486838174628306976),(1918,1040450275071049862),(1919,309517351944682983435171766286),(1920,8043708243427744768027),(1921,13577312604388730609711),(1922,100616052662414),(1923,38884381549102805915778324874065657998),(1924,1950120765420855328),(1925,264946673867810079443064709137),(1927,737839769391406242160554893322),(1928,69822218374790119299367046),(1931,6973711525362110013470),(1932,940910601039015841510602686524),(1933,12987016787981637378080),(1934,824246703410528401),(1935,1080962878159519856),(1938,8670996659068152176843),(1939,15101272268),(1940,9335174030110903369933),(1941,1085495066498539680),(1942,1035907086716248113),(1943,1026919682966642856),(1944,12953501849),(1945,10551803340134145040398),(1946,8523422696578978332811),(1947,8634116679520659046607),(1948,1117021362930966571),(1949,12322861933837510909966),(1950,7600896314764337471503),(1951,264946674421302465400494309390),(1952,932332544376094859),(1953,8855491099955487432747),(1954,41875550224941885146564326238527291406),(1956,584378731421040985658298343599),(1957,702645114417717281),(1959,111225787599529898595065903),(1962,8855301933380122583070),(1963,995411526864330902),(1964,9298140900131283918875),(1965,8855301943827094438029),(1966,8855121781696299016225),(1967,972892981723054215),(1970,1135043456008986717),(1971,9298239962829606887517),(1972,44131105699797613446176793),(1974,119861264678983),(1975,111230030769548353227325544),(1976,8634085138376321482785),(1977,9298240005716868702286),(1978,8855139800492855271457),(1979,264946977058585738679398121486),(1980,1121528813870080169),(1981,623997044324487282064853745838),(1982,72846414748459278496555184),(1983,1013430876934234265),(1984,1013430876934512799),(1985,8117414155483744403483),(1986,8855279415932480438384),(1987,708167595791243854139286085654),(1989,124806851911818),(1990,940939013525957931114429112379),(1991,940939013525975996096715374748),(1992,8412728726288392781981),(1994,1013410532143898771),(1995,106113543676051),(1996,1080980472493310064),(1997,954879131560116373),(1998,5111761487560843624708091878440992),(1999,14496686215),(2000,12765561280206010277919),(2001,27808651527885493341773846),(2002,69521204549132506755227802),(2003,8265123235304366096417),(2004,68915745429563624255717533),(2005,864778000343957537),(2006,1121528813870227632),(2007,4421874810947566023482420779802653),(2008,8634058125027579355278),(2009,97019654687312215718232095),(2010,240188176272882659873069162527),(2011,824246703410618513),(2012,8855419053355559501905),(2013,109412398870107956041179215),(2014,104576031409769848825667615),(2015,856720401243413320762238025787),(2016,8855364983771751915550),(2018,102815008792729),(2019,827016490425324027076103684110),(2020,127008761045127),(2021,7600900817820719300686),(2022,7674777888649368551563),(2023,747788326878469900157426458666),(2024,8670992132375961755799),(2025,1013428676904345745),(2026,4169319980765129392145),(2027,69521647356570215791575240),(2028,1117015865776390177),(2029,1008906382692851745),(2030,6641625099887354978334),(2031,510089330454440609912405016590),(2032,1040456873349456029),(2033,6752310067930112245898),(2034,96768432914478),(2035,136129065463146919049809389030130734678022),(2036,7084198277837396107289),(2037,9187505493132153848008),(2040,1040451924406165709),(2042,75264155693707247989432454),(2043,1040450275071090826),(2044,9298280541963484332243),(2045,66496823744058005491163275),(2047,123314123386405014953541657),(2048,8523238035801190350995),(2049,264946674421302480245042307086),(2050,9335174030110903509197),(2051,1292601816894627872),(2052,37782289463144990367801358),(2053,1139547610023682256),(2054,936862535235281035),(2055,118761551487123),(2056,9335174030110903435477),(2057,24181431311140196295327761),(2058,12322785372643577421855),(2059,12986944727088460570656),(2060,75264524642109966758838415),(2061,8855486617253091852491),(2063,1040451924338589843),(2064,8377647825138995449960361045000223),(2065,1121528813870252205),(2066,1035941176275222675),(2067,842260552030011537),(2068,9187564045425672847533),(2069,6161505280986202767374),(2070,37887480728195765903539943364824760456),(2072,8412728726285641293969),(2073,1058469621383405766),(2075,12765709902292852555850),(2076,842269349196734603),(2077,1661872248266997774),(2078,123314603015258981840576578),(2079,1040455772025577647),(2080,9187564043226247192749),(2081,72543814259587258091184289),(2084,8080610766818475344011),(2086,9187559536877303619696),(2087,8412728728488221335697),(2088,1139534415279661201),(2090,9335079445721628532881),(2091,1139534415279677597),(2093,76473745654671270729228504),(2095,1121528812326690992),(2096,76473745654651475627057297),(2097,27506087995559712257204238),(2098,4564076983260720467581598351704078),(2100,995414279200170137),(2101,75264118800228996578132168),(2102,1080964527426838640),(2103,11142342363015744405542),(2104,139101912785034),(2105,12987485171139580911648),(2106,1013430875927601309),(2108,98417968996495),(2109,12322780866295170981919),(2110,14508844000472858901004305),(2112,8892357563211104788655),(2113,911200040096166688525549699102),(2115,309519165923766780675810918429),(2116,23879015370789649801011222),(2117,38884462676264129894350790795062362126),(2118,1013410532143808657),(2119,12322933991431280402446),(2122,579424854020289055635369484460),(2123,113813212414094),(2124,309514329630048393312789061646),(2126,932332544376094855),(2127,95662813470735),(2128,72544183090809514660061227),(2129,864778000343892001),(2130,1139547611097399374),(2131,15827815375332908326944),(2133,8264843959346414444571),(2135,309519165923789306921090285597),(2136,309519165923789306371334471709),(2137,100616925012106),(2138,8043708259925788049435),(2139,927828394523099279),(2140,510087819850964791080725504015),(2143,1121528813869965393),(2144,7969700589106529181832),(2145,9298140911124588765262),(2146,8855364983772758269967),(2147,824246153520488583),(2148,7464550728467797728579036809797680),(2149,9187505493128194007185),(2150,626471714997582534824546246801),(2151,75262716644982223692595344),(2152,1085496168627806416),(2153,76171514199764864455123144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521449 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4c7cb8afb1085 0x16661b988a48acf 0xf141f285a39b7e 0x7d444887bb1002) (w 0x1ae60ed820103fe 0x1eec410830f1fa5 0x168440081f103ba 0x1f7c29286b91132)) (q (w 0x1ae67288c868a4b 0x7dc191c3231131 0xc8a378c89d03f6 0xc8e44e81e303be) (w 0x7e444c859d1b81 0x208435c87bb064e 0x227437888910646 0x2242193c52503b6))) (q (q (w 0x149410187379e62 0xc9c40085a11132 0x30344c488428f07 0x13409c85452182) (w 0x1e4657d8130809b 0x13644e804d0b49 0x3f6c4488b2d190d 0x16843c187bb009a)) (q (w 0x76c29283271002 0x20841dc88a4809b 0x227476a8899064f 0x20821dcc1db0c16) (w 0x1bc419188910d72 0x4152191c3b91002 0x7d44108899061e 0x1f7c44e880103ba)))) (q (q (q (w 0x122432343b98646 0xd4435d81bb0d32 0x39646018dbf06a6 0x4142244c3c51ca2) (w 0x224410088990bfe 0x1f7c02681db0912 0xf92244c3b90646 0x2e8c1e290cd1d42)) (q (w 0x7a40f388991122 0x1f7c1dc84891042 0x1340ed889d0646 0x2c9c0b08d3883d3) (w 0xf143ef88990b76 0x208425d81e503da 0x1eec02681db113a 0x58457a432383d2))) (q (q (w 0x3a8469c869306a6 0xe621dcc3c50446 0x1f7c2148371068e 0xff41fb82870342) (w 0x7fc1dc8898868f 0x1eec02681db068e 0xc8c1e28baf03d2 0x88c2878ea0868f)) (q (w 0x22621ccc3c51602 0x2ebc1a383990902 0x1340ed889d078a 0x17fc82b43478646) (w 0xd1c44882031132 0xc8e0f487bb0646 0x3dfa1a3d0031141 0x1f7c4108899061e))))) (q (q (q (q (w 0x20040f881df03f2 0x1340f487bb0646 0x7a62ff8b90809b 0x1eec26a85ff0b81) (w 0x76c0f4882103be 0x7d430a43239002 0xc8c1ccc8991002 0xee63b385ae8647)) (q (w 0x7d444c8ad91149 0x76c44e8f310fbe 0x2c9c7bf41f59002 0x7c40fc87df1132) (w 0x200444e81f50f76 0x3a7c3dd41f58646 0x78c0ef87df1132 0x22740fa882103ba))) (q (q (w 0x7a41cc41df9002 0x210c0a08a2c83d3 0x2b8c0428aff016a 0xde426d8c8318c2) (w 0x77c44e8ea515ae 0x2bcc0f48f310732 0x168c4528e5903b6 0x1eec0f88614810b)) (q (w 0x1852042c801010a 0x214410880103ba 0x15048348d54810b 0x7cc3ef84251d3e) (w 0x76c02681e11042 0x7ec44c81f70f76 0x227440080851122 0x2bc05a8842810b)))) (q (q (q (w 0x77e015884283bb 0x22920f0c0710216 0x7d67ed81e9a196 0x6ea0fcc5ff1fb5) (w 0xddc6df8c7d205a 0x2140ed889d06e2 0xcc2191c16102ba 0xcc607680ef17e6)) (q (w 0x2cf406e834f05a5 0x574813817d03a2 0x76c44e81f902c2 0x3764488085009a) (w 0x7e6143834f18c1 0x167c54080f70376 0x76c44e90cb1ada 0x39a169c3fd010a))) (q (q (w 0x3bc1988941059a 0x3f6c2e381dd01da 0x22741fe80dd05a6 0x5840ae808503b6) (w 0x37644e895b1122 0x227406e808f12b5 0x23419140dd810a 0x37604280dd190e)) (q (w 0x4740d586d31085 0x3740ed813102ce 0x22440fa80850106 0x76c44e808d190e) (w 0x77c076415d810a 0x31841e682870312 0x6cc0dd810b069e 0x2274865859b1502)))))) (q (q (q (q (q (w 0x586042804d03b6 0xf4c0b087911fb5 0x5860ac815d010a 0x31f407681e10361) (w 0x76c1b883771b7e 0x3da0d5c159010a 0x35b459e8a8103f2 0x210c7ed810b2196)) (q (w 0x2140ed889d0262 0x6ac448816102b2 0x2bc0fa41b182ba 0x76c44e802b0362) (w 0x5740d58891010a 0x2cf416683308363 0x4c409a8be31bba 0x3b40778d6d1fb6))) (q (q (w 0x6ac44881610362 0x2140ed889d02b2 0x75c7ed413582ba 0x57444e80ef1ada) (w 0x76c09a81670246 0x3da0acc08501ba 0x432c6b68381050e 0xf4c0ac81dd1fb6)) (q (w 0x48c1f0815d113a 0x76c09a8167023a 0x37639b808501ba 0x3f6c0ee8be31425) (w 0x76c452837b1122 0x7a406e8045010a 0x4d604281db113a 0x227404281db03d1)))) (q (q (q (w 0x3f6c5f181d482b3 0x2140ed8c7d1122 0x4d406e804b008a 0x2694098415d82b2) (w 0x76c5f181d102ae 0x4d406e8045010a 0x56444c832702ba 0x7b40d3889881bb)) (q (w 0xb3c0498baf1042 0x227464383c10376 0x3743dd808503b6 0x22642ff8f7e826b) (w 0x224425d81578406 0x4d606e87bb026a 0x31744d9843b1389 0x224425d82031132))) (q (q (w 0x1eec04281db113a 0x4d6798813501ba 0x22420acc17f1379 0x74c0d68f3102ae) (w 0x3743dd81db0262 0x76c0ac8085026a 0x3cc425d4131810a 0x3e4206ec0dd0262)) (q (w 0x22742df8131857e 0x76c02680850bfe 0x11e44524135914a 0x7fc44887bb1b7e) (w 0x21409a88990402 0x40c209ac0dd0fbe 0x20843dd88990bfe 0x22740f381fd0402))))) (q (q (q (q (w 0x21606e87df010a 0x4d404285991121 0x37618f905e810b 0x22742ff82211d25) (w 0x55e5f181d0826b 0x3aa42ff90570261 0x56644e820b114a 0x57617c861f16a9)) (q (w 0x1a5c18685e70e65 0x33dc59485091146 0x12a4042889d172e 0x28d426c416196de) (w 0x17b47b741a7928a 0x315444741ab8bce 0x228c30788a71aca 0xf7453a830d10e6))) (q (q (w 0x3a1c12782870502 0x69c395878b0356 0x224410e8161112a 0x1eec11185bb0952) (w 0x229409a8fe116de 0x5644108085113a 0x1ab209ac89f0bfe 0x58639681598f4a)) (q (w 0x41842fb84dd053d 0xc4c71c41ad8c7a 0x3a020d8c24f1aee 0x42ac47c41bb854e) (w 0x20640b7890483bf 0x18ec261866283c3 0x136002804c83cf 0x7a642c81ed0025)))) (q (q (q (w 0x34dc57d8bd31095 0xc846b488c706ca 0x2120fac5a103b6 0xc840fa8d1f1f6e) (w 0x7d60ed85a1009a 0x231a0fcc20104f9 0x7e66b481f91bae 0x7c43df8acf1fa5)) (q (w 0x232c40287e30d9a 0x7d40fc859d1f56 0x1fb40f9881083ff 0x9f4567905484fb) (w 0x7e42ce81ff1e96 0x13602681f51f56 0x96c45186a70565 0x227461988a483eb))) (q (q (w 0x9f634d88a683ff 0x2842da8a371c91 0x227c75b8895096a 0x1a64439808504b6) (w 0x227a14fc8a707fa 0x12cc451863b1736 0x12a40ff85ff1132 0xb3675b889e8567)) (q (w 0xff422b82d384b6 0xacc44a864103fe 0xace45388a50952 0xb342098b7904b5) (w 0xc8e44f83fd12e6 0x19c46c483a11cdd 0x38fc2248df30ce6 0x208410386991142))))))) (q (q (q (q (q (q (w 0x1df419188951d72 0x1d9c4bb86cf13be 0x23c15985b50ee6 0x9f444b829f0f76) (w 0x2274042852f111e 0x229c43985ff1132 0x229c34e81ff061e 0xa7e76c849284fb)) (q (w 0x2844fe82b3946a 0x16d43dd87730ece 0xbe45cd84a909ae 0x2d947d68633112a) (w 0x14bc4518ed303ea 0x7fc2ff8899010a 0x227c452827d10e6 0xb8c5e98dc283eb))) (q (q (w 0x179c2f1825d04de 0xbe4075828b1432 0x27f4259848d10e6 0x3ae0428f1b0ee6) (w 0x22440138d1b082d 0x370c103856701da 0x12cc24680850132 0x9be3268d8681db)) (q (w 0xde463e821f07c9 0x97417183051122 0xfdc07580ed0bc6 0x3c6c3b989fd10e6) (w 0x55a075c483010a 0x124c04c8dc3040e 0x3ac202851f0832 0x7fc187804304de)))) (q (q (q (w 0x22942a3889f10e6 0x28d4259848d0c9a 0x17fc44c8f1b0ece 0x10e297808503ea) (w 0xa2407780270bc5 0x2f1c01380f681d7 0x2645ca84050bc6 0x3c2444840eb81d6)) (q (w 0x23c13780eb043e 0x21478d877307ee 0x1b5c67c40eb8a5e 0x10ac314805d0102) (w 0x28406c80db1e76 0x1eec6f5830710ca 0x28d4534804301d6 0x1d9c3b689fd0dc2))) (q (q (w 0x14bc2598f1b0ee6 0x226418781a1010a 0x21cc0ff846b0bfe 0x7d4452854704fa) (w 0x32445654043913e 0xc1c3b985e713fa 0x2643dd8b051bd6 0x2142978c070646)) (q (w 0xff42ff8899113a 0x7d444f887303fe 0x174021889480bb 0x1762f38bdc8087) (w 0x228c5348625097e 0x8d444f876d112a 0x1a8c44b8cd51512 0x21435088a104b6))))) (q (q (q (q (w 0x1eec34e88a71132 0x121c7694081843e 0xc7c7d640d98bce 0x1014238861681d7) (w 0x18845dc85e70bba 0x1d9c51a88a104b6 0x21444a88a31e36 0x229c44f80eb0d42)) (q (w 0x301c44f40ed8d3a 0x20411680ed017e 0xc3c44e852f0c92 0x7fc1fe85ff1132) (w 0x20650388210086 0x12d445180eb0f75 0x6a076c8950966 0x62c421401b8102))) (q (q (w 0x27041ed4081830e 0x3c6c3b389df0ac2 0x112434c88a081ef 0x15d445380f702af) (w 0xaec15040f7810a 0x35fc33a838d0722 0x1b1438880f71f42 0x1d9c09586cf13be)) (q (w 0x12cc78d89630ee6 0x2a405280eb1146 0x26460388950fca 0x227404288931082) (w 0x1f7c44f817907fa 0x208400d888f0a8e 0x17fc44c81ff05b6 0x301a075c0430a5e)))) (q (q (q (w 0x12fc44a87bb017e 0x229c79488a30966 0x2514254876719aa 0x227c075898b166a) (w 0x2274042852f02f2 0x7fc1fe85ff1132 0x6c44788210086 0x12a47f880ec81d7)) (q (w 0xc7461c889081db 0x1a6c7d688a705f2 0x3de02181ff010a 0x361c2ee8405211d) (w 0x39ac12d87bb0fca 0xc3c1bc8c7d0d3e 0x7d645188950086 0x229c0fa8c551121))) (q (q (w 0x3fc43b38a351042 0x16d43b9895101ee 0x2140ff804301da 0x227c2ff88990a5e) (w 0x6c44780eb112e 0x6e07588970d36 0x1dac2ee805d1145 0x3f24040856d0a36)) (q (w 0x165434f88a104b6 0x16d43b68a69061e 0x2140ff804301da 0x229c2ff88990a5e) (w 0x227c00d84770d36 0x2294075889703fe 0x81467e8be28037 0x227a02ec64914fe)))))) (q (q (q (q (q (w 0x60c3c9852d0832 0x6c00481471a7a 0x1f2075c30f0086 0x22412d8dd90c32) (w 0x50428f82730bba 0xc341ee40ed83b2 0x1ebc7d688a301ef 0x28d453481ab01da)) (q (w 0x1dcc3b3876d12a2 0x3aac44a84b50b6a 0x2264042852f113e 0x7fc021805d07fa) (w 0x1eec0758be30bfe 0xc3c1048891040e 0x34dc139405d8036 0xc3c075805d1bba))) (q (q (w 0x25c2021c0430036 0x348c425405d8d26 0x2164101884a81d7 0xd4c6fb40ed8026) (w 0x7d618c831316fe 0x2352101c4751225 0x382102ca4b1582 0x87e1ff89231e4e)) (q (w 0x38da11ac54117dd 0x9be12b825304b2 0x173c13789ad1139 0x2e0c66a426f8ba2) (w 0x35dc297824505f2 0x248c48c8af906de 0x174c2e88401113a 0x21c410f890b1a0e)))) (q (q (q (w 0x23f412c825704a6 0x8042da427d8d46 0x1cc41b789c70fda 0x2be429783d703fe) (w 0x174420083ff1246 0x341c1d3821f1216 0x96412b825310e2 0x197c6e884a905f2)) (q (w 0x9f445a85d30ba2 0x974100871483ff 0x24641b785df0fda 0x374417c889d1246) (w 0xf434c891b0536 0x94c68385d10b9e 0x87c485825704b2 0x331c271427d83fe))) (q (q (w 0x9f432f8dd1063e 0x174c2e883ff07f6 0x11245a6427d843e 0x14bc02688ed080a) (w 0x2dfc1b78cc70bba 0x173c44e89231232 0x23f425485d10baa 0x20442cb90d11236)) (q (w 0xe841d286bb0d32 0x174c2e885d504fa 0x95c12c82531a0e 0x13240ff821f1216) (w 0x52c4fd404d83fe 0x9f60a58e5283ff 0x14bc12284050869 0x3841b785dd11da))))) (q (q (q (q (w 0x22744918919198e 0x94c68385d10b9e 0x87c485825704b2 0xab448d804d123e) (w 0x429a122c04d0d32 0x1fb447687310402 0xdbc312852f07ae 0x2274491891915f2)) (q (w 0x10042e7803d060a 0x247c10f890b0ba2 0x91443883a7009a 0x95c12c82531a0e) (w 0x2042122c26f116a 0x7ec6ad87ed1f8a 0x9641298d070402 0x91410f890b04ae))) (q (q (w 0x3d3c26489268513 0x14bc78d876d14d2 0x1a8448d828901c2 0x246431288ed0966) (w 0x242c2e885cf1246 0x341c1228387043e 0x247c12b825904a6 0x136137803d009a)) (q (w 0x13602680051139 0x2eec42c40e19daa 0x3fe45378b32843f 0x27b441c85ab0d32) (w 0xac28e873b00ea 0x1c72122c10f1066 0x189412e88370bce 0x96a129ccb9110e)))) (q (q (q (w 0x12a441c8253048a 0xac39d807513da 0x1441283031066 0x43c220803d0f6a) (w 0x1eac41942458132 0x94e026851d13f2 0x1ccc41c85e70d2d 0x12a426787b11eaa)) (q (w 0x141c55288370b72 0x1441282530a12 0x3322129c51d027a 0x13ac059825786b6) (w 0x20cc41c87ab16fe 0x94c1fc83fd0a12 0x147408789a70e76 0x9be63985b284b3))) (q (q (w 0x134539897519c1 0x96422f84fa8513 0x43c28e89a70e76 0x91455d88328517) (w 0x9161458253105a 0x91405989730941 0x148439d82590516 0x134087851d134e)) (q (w 0x1424573892c848b 0x96677e873c84a7 0x269c08784a70166 0xcdc177428b8a3a) (w 0x25ac11c82492166 0x269c002810f018a 0x223456542a18a3a 0x22dc34f8e2e8577)))))))) (q (q (q (q (q (q (q (w 0x1e0452888cc863b 0xc8e00289ab04ba 0x76c4c889f90b7d 0x379c5fc8323009a) (w 0x4a467082a1007a 0x914145851d000a 0x912150c04d0132 0x2332191c12914a2)) (q (w 0x2bb419188d10576 0x71c37d8a69000a 0x319401e89ab04ba 0xaee0948099048a) (w 0x23144638e671009 0x8b40d98a510647 0x4f400284a90576 0x142c283807100d2))) (q (q (w 0x4a414582a109e6 0xaee24f8099048a 0xc9e0ed81b32145 0x32cc18181cb0b65) (w 0x8b425481b30646 0x379c3b38aed093e 0xc9c0e382bb128a 0x31940388069007a)) (q (w 0xa2c09e80050252 0x142c2798099048a 0x29420e5c2a10a0e 0x1ec4150c2ef05f2) (w 0x25ac11c884b019e 0x43c09480990396 0x4f428e89a7000a 0x1f2a0e5c2450516)))) (q (q (q (w 0x72c253428b9cca 0xaee00288cc8397 0x2332191c179161d 0x1f6a145c0050516) (w 0xc9e4c887b11fd2 0x91414582571df9 0x95e28e89a70252 0xbda145c3231299)) (q (w 0x269c652807b06b6 0x95c01e810f0a3a 0xa8406742578396 0x1d44b582391096) (w 0x4a419382570132 0x269c1228005021e 0x72e0e5813d0a3a 0x14744d3810f04b1))) (q (q (w 0x132c6648252848b 0x1474252897309a2 0x9140e580b306b6 0x5c45441cb809a) (w 0x14840e542458f7e 0x86610c8ffa8397 0x8161028a4b1151 0x94e3e38ef10b65)) (q (w 0x129c254844504dd 0x15d401580330f1a 0x95e44b88a71132 0x13b40a68e4b0d32) (w 0x6ca12cc10f0396 0x3e8c458421b8436 0x15d4453426f8b66 0x12a43b3826f1132))))) (q (q (q (q (w 0xb6c7c38719128a 0x15d45af426f89da 0x140442c89e7108e 0x225c350826f007a) (w 0x1a410d426f9042 0x86e23084a700e2 0x323410d81e90e75 0x1a6413741e99322)) (q (w 0x4a412c813b03d2 0x141c285810f0396 0x7a628e852117f2 0x43c0e5813b1085) (w 0x53427682568437 0x1a6408781cb0436 0x7a40e081cb010a 0x227a0e0c69f0a42))) (q (q (w 0x86e4b581e99972 0x70412bc25b0396 0x96463282cc84b3 0x96c27985210396) (w 0x117c10d42598382 0x7040e5825b04b2 0x9660e588208437 0x9be44b828b111d)) (q (w 0x387c0628fb11d01 0x319a150c25b197a 0xa8413a80c51f62 0x32f413a42a1992e) (w 0xa14730800e859b 0xb3432182632072 0x3a02191c04d0062 0xc8c1378a450636)))) (q (q (q (w 0x1ec03c8219059a 0x29bc05984a7088a 0xc40a6886d0542 0x72c2768129192e) (w 0x70412d810f04b2 0x2fe4283850b07fa 0x7a410d851d0a42 0xc60e081cb04b6)) (q (w 0x13cc4fc85630941 0x2aec44f41c1809a 0x117457285b883d3 0xc412b85210a3a) (w 0x1a64325421b821e 0x86c26684c10932 0xac7fb82390496 0x95c018851d021e))) (q (q (w 0x227c66b8cb88437 0x86c54f84a7212e 0x14840e5896b04ae 0x86c2908fcc8437) (w 0x56e0ad85ba84af 0x147412b89f90a0e 0x86c003814d0062 0x95e026810f0396)) (q (w 0x12942638adf02b5 0x53412b80c518ca 0x1484018821b000e 0x13408781cb0a3a) (w 0x319c32d86a48063 0x2bac280807b04b6 0x73c29084f3194a 0x3344fc810f028e)))))) (q (q (q (q (q (w 0x22920adc04d0062 0x72e12d8cbd15ce 0x14842538619033d 0xc40e6815b028e) (w 0x67c0a381ca833f 0x141428484cd098e 0x1340ad803113f2 0x27e428285070b76)) (q (w 0x70427d415b809a 0x16fc2dc81cd0a0e 0x56c087851d0a42 0x524018415b8062) (w 0x7061438336833f 0x23520adc19f02b5 0x233c46888a9215e 0x1c1a0e5c805118e))) (q (q (w 0x32f421c86d92086 0x1dbc73f41cd8c4a 0x117c421421b9572 0xc40a3819f021e) (w 0x73212ccbf704af 0x227c45287ab16fe 0x1424233825b00f2 0x43c12b825907fa)) (q (w 0xc40a3819f02b6 0x118442140798a3a 0xc4087814700f2 0x30c4214079833e) (w 0x1e42908147094e 0xc60cf8031021e 0x229a03cc4bf0435 0x226444b888f01f6)))) (q (q (q (w 0x317a087c821010a 0x1344b2415b809a 0x86e0028d56839b 0x53212bc04d17b5) (w 0x96600280071e62 0x267a137c04d0805 0x1344f742a1809a 0xc8e026895a859b)) (q (w 0x2ada193c04d0ea5 0x1342c74331809a 0xdc602689f886cb 0x25ba1bbc04d15ed) (w 0x1345b64391809a 0xf060268ad68733 0x3a008c04d0021 0x134005400f809a))) (q (q (w 0xf160268c4c8017 0x30721e6c04d1865 0x13460c43d3809a 0xf6e026894087af) (w 0x16921fdc04d1859 0x13464943ff809a 0x100e0268c368803 0x1e82214c04d12d9)) (q (w 0x1346b6442b809a 0x10e60268d7a886b 0x2a6a22ec04d13d5 0x1345294467809a) (w 0x11e60268cfe88eb 0x2b12240c04d1c09 0x1347534489809a 0x12860268ea88933))))) (q (q (q (q (w 0x3cd2252c04d1c4d 0x13455744bb809a 0x13260268f24898f 0x37fa265c04d15c5) (w 0x13462e44db809a 0x13ae0268ce289bb 0x2fca1bec04d06f9 0x1347fa4501809a)) (q (w 0x143e0268de88a17 0x413a28ec04d20a9 0x1347eb4525809a 0x159e0268fa88ac7) (w 0x37022c7c04d16b1 0x1347974599809a 0x1696026906a8b47 0x42522d7c04d12e5))) (q (q (w 0x13428c45c7809a 0xcf6026833c8a33 0xce22e7c04d1099 0x1347f54339809a) (w 0x55602681548ba3 0x432a027c04d009d 0x13484045d3809a 0x182e02690d28bab)) (q (w 0x2ca230ac04d1bed 0x1341604617809a 0x18a60268c348583 0x152a320c04d1801) (w 0x1342c4454b809a 0x190e0268a9c8b13 0x2562323c04d1c2d 0x1342c9464b809a)))) (q (q (q (w 0x109602684248b27 0x2dea32dc04d1fc1 0x1347604673809a 0x1ae60268ebc8d27) (w 0x3482366c04d14b1 0x13452146d3809a 0x195e02686568daf 0x4c235bc04d0d6d)) (q (w 0x13455e4131809a 0x13602681f48db3 0xa6c0fac69d1155 0x1dfc58f88e50c1a) (w 0x1b861f683e90e2e 0x1bc6370898d03e9 0x1df43c580030ca1 0x1bc44728621163e))) (q (q (w 0xfb41f486e105c6 0xfbe1f983ef07e2 0x27b4331847b0645 0xc4281447b8f56) (w 0x1b861e68503972e 0xfa43bc46f196ca 0xfa481b470787d6 0x14fc281471787d6)) (q (w 0x1c768198f268e33 0x5a40b78c6f100d 0xfa43838561104e 0x1d9c2d8470787d6) (w 0x15d44ef83b88e6f 0x7ac3e043b98e2e 0x230238bc82720c6 0x2544449800501ee))))))) (q (q (q (q (q (q (w 0xfa41f384950eaa 0x1c142e6867881ef 0x22ac3c383a30712 0x183415e869d0c5e) (w 0xfa446c85610c0e 0xfcc1f583f107da 0x1a9c44980051182 0x3dc34c869b11be)) (q (w 0x1dfc51c875512a2 0xf9c24a874f0f2e 0xc0c5ec40f787d2 0x13e43948be110f2) (w 0x3dc472857511b2 0x2d3429785271f3e 0x81c3e084b51662 0x265c0e9809903b6))) (q (q (w 0x1446083e907ce 0x1ca207bc8930292 0x5fc0be8c3b1a76 0x224c0a481830302) (w 0x238207bc0f7057b 0x1b342978b65160a 0x1dcc46e88e30a06 0x21e4394830312a6)) (q (w 0x235c06680c30192 0x265c00288c101ee 0x74c10387c103b6 0x236c4498149057a) (w 0x24fc1828b8881ef 0x1446083e907ce 0xaf60e788791126 0xe6c6969079132d)))) (q (q (q (w 0x73c15e88e10bda 0x38c7d643899126 0x74c4c783cd01a6 0x4540888527132e) (w 0xdbc1b18283001a 0x30fc0a480f7000a 0x2fc41ec42839126 0xe9414188e1127e)) (q (w 0xf9c46b83891156 0x7ec47188dd07d2 0x1446080f7100e 0x1ca2141c8db1126) (w 0xdc59f84bb022a 0x52446e88e30506 0xc0c53b42839126 0x18a443c80990f82))) (q (q (w 0x144608a030852 0x224c0a4835d04ba 0x7d4472438991ba 0x160c1d88a4e83eb) (w 0xaf4470869d11ca 0x224c00288c103f6 0x123c85f88e0857b 0x1e9c3958a35127e)) (q (w 0xd8c28c82bd1156 0xe2446b88dd11c6 0x524141835d0502 0x201c0fd83e907ce) (w 0x224c00288c101ee 0x26421440f791b6 0xa2c83182818252 0x209c0f783eb07d2))))) (q (q (q (q (w 0x224c00288c101ee 0x2362141c8dd11b6 0x22ac14182bd8d3e 0x2b483182bc8507) (w 0xfa4455828311ae 0x3dc41381ef07d6 0x224c46d80051182 0x140c1ed89ec8507)) (q (w 0xa0e3508282857b 0x23641dc828b03e9 0x14bc7e684010952 0x50c28184130e52) (w 0xfac1f48129033e 0x230407b882703de 0x1ffc16d88db000a 0xa0c12d88dd1126))) (q (q (w 0x230418283ee833f 0x238a0fac893000a 0x2640fa88e1110e 0x96c46e88df0852) (w 0x35da0cfc283033e 0x334c30f825d1d5a 0x27f43bf88e10c0e 0x1d543a781f511c6)) (q (w 0x67c46b907b015a 0xf9c14188df04b6 0x237407b882707d2 0x183471d8654833f) (w 0x1d3c51a877f0f16 0x238446b893f0966 0xf9c4718cd30826 0x9a446d83ed07d2)))) (q (q (q (w 0x96c4d685e7207e 0x67c43c88930c06 0x1a5456541f591ba 0xe2613485030507) (w 0x2644708c6b0f81 0x235c24a893f013e 0xf9c3aa88e30712 0x3dc41388db07d2)) (q (w 0x67c43c889304d2 0xbe41ee438991ba 0x209c0f7809905ea 0x9a41c489511182) (w 0x236c0cf887911ba 0xe8e449800501ee 0xf7421582f91bf5 0x4a4501834d06da))) (q (q (w 0x7bc47183a3038e 0x1446080f7104e 0x21e4449826911b6 0x7d446f88dd033e) (w 0x3de1c4897712a2 0x238426f8b2311c5 0xbe418183050f82 0x1407b88c112a6)) (q (w 0xf9c24a87551126 0x854782419f87d2 0x2b405088270f82 0x224c07b819f0132) (w 0x140c29b8390833f 0x14fc47141f58826 0x3dc0cf88d70a06 0x52451687c0833f)))))) (q (q (q (q (q (w 0x196c4038a1b03ee 0x14460853f0b76 0x7de07b81db1126 0x67e43c819f11c6) (w 0x23721c4c4c913d9 0xe460e7819f833e 0xc3417a80e50f81 0x12a40ed873305f2)) (q (w 0x238415c85b90b76 0x304c66985e7059a 0x230434c825b135a 0x224c13480f7000a) (w 0x7dc1ec40e5833e 0x2c7c3c283a392a2 0x237c12d8cd311c2 0x1446083ed07d2))) (q (q (w 0xee6449819f04d2 0x277c24a80990e0d 0x235c1ec872b146a 0xfa41f38cb903ee) (w 0x9a407b80051182 0x1c5a0fbc893033e 0xfac1f48d8f019a 0x3dc44980051182)) (q (w 0x1d521f5c099033e 0xfac46b84950746 0x186c30c8a490132 0x23041f483e703ee) (w 0x23640cf8893000a 0x23941d383b90d3e 0x238c00288c101ca 0x39646e88931156)))) (q (q (q (w 0xbe432d8ccb165d 0x238440390b92072 0x17b41d8800f1b4e 0x1ca41b6836311b2) (w 0x239469688df0772 0x14fc62488270d46 0xe4434e86a11852 0x1446088dd04d2)) (q (w 0x224c471819f01ee 0x32e207bc8d701ca 0x224c46e81f784d2 0x394350825b033e) (w 0x5dc0e240e581ee 0x4ac70840f7814a 0x2bec425417781ca 0x198a0cfc397218e))) (q (q (w 0xdb468343918a02 0x2e121d1c63706c6 0x20940bc88051aba 0x1c3c19a43b99152) (w 0x231c1b783210aea 0x309413783b914b6 0xe8c46a861f0aaa 0x1a84461863511a2)) (q (w 0xf3428181c919e6 0x1a7c46243358c72 0x351a19ac3350773 0x149c29585ef0d16) (w 0x18e41e683350292 0x1a841d1836d1a0e 0x19c3a2433586c6 0x2cd407e801f0842))))) (q (q (q (q (w 0x2b408c86f3172a 0x712033c0e50966 0x329484f411992aa 0xe8e04c88510e76) (w 0x1ec21f3c4350b71 0xfa61908fab04ae 0x12221f5c2071f6d 0x70a1f6c5a70a0e)) (q (w 0x79441243ef8ffa 0x7963d887e30f7e 0x35321f8c143203d 0x5f40068009072e) (w 0x139c57c43f3827e 0x3c9c21b448f9646 0x129c24f85230166 0x24dc1b788a2886f))) (q (q (w 0x140c2a38284893f 0x8741468132894f 0xd8c008428d8a82 0x205c58b89388993) (w 0x20dc0e289450e56 0xb0c362862a8b4f 0x3fc00c846f00c6 0x2d8c2af81a90d62)) (q (w 0x277c37787a50386 0x15ec395872d128a 0x169c58b801981ca 0x180c43389391dee) (w 0x18e4818817106e 0x58a07fca030079 0x1a6c7b341a992a2 0x23440d487730b62)))) (q (q (q (w 0x66445d88a3000a 0x20dc0c3881703c6 0x42c293852f0322 0x2c5449b41998226) (w 0x44c0cc89110353 0x2b44fa41998216 0x96c826803d1e86 0x103459f869f11e6)) (q (w 0x228c49b84f905ae 0x2a4a0f1c8bb001a 0x3c47a180ad05f2 0x10fc01e80d51996) (w 0x11dc5bb904d169a 0x15b412d844508fa 0x1a7c4798405074e 0x14b449c83fb1222))) (q (q (w 0x14fc2a383cd167e 0x234434d852f0a86 0x1427c82d7081a 0x78c67489371146) (w 0x66400680091176 0x2a8a06ac1bd1256 0x33b460887730cda 0xfcc7a188171ece)) (q (w 0x41341d38911007a 0x234459f8b150a5e 0x13e416b825b1272 0x1a7c15680050292) (w 0x35441b89371146 0x1a8c45d892b0aaa 0x127c29f832081ab 0x228c002887d05ae))))))))) (q (q (q (q (q (q (q (q (w 0x3540ed8199126e 0x6662a784dc81ab 0x78e4798d351261 0xb0e4c08f750b61) (w 0x10fe2ba89cb18a9 0x40aa237c6d31255 0x17bc7ae89990132 0x24ac59f86290852)) (q (w 0x14468846f007a 0x5041c3849f1146 0x1741af893888df 0x149c21f8f1f079a) (w 0x9a42f7836306da 0xfcc49b892b158e 0x4fc1c380d51206 0x76c451800511a2))) (q (q (w 0x81c1058de51222 0x31fa02ecd3708de 0x240c48882c3034a 0x34c4cb435f902e) (w 0x149c4958113151a 0x3424237800d0012 0x23440f9816f070e 0x240c3f98817000a)) (q (w 0x35424f805d027e 0x11be29f8936887f 0x1d7c4e3835f087e 0x7cc1c38d091ba6) (w 0x1fcc40b800511a2 0x35424f805d027e 0x11de7a18ee4887f 0x85443e81130351)))) (q (q (q (w 0x1d7c4e3835f087e 0x234468481f31ba6 0x127c3f98005027e 0x35402e8817070e) (w 0x1a7477b405d9146 0x3c3a0d4c05d1176 0x3ffc5de87130896 0xb9416190170a5e)) (q (w 0x1cac398895d138e 0x260447981a907b2 0x379c17d8397017a 0x30a4016825d14ee) (w 0x76c04c88a3000a 0x73c65a81d9007a 0x240c48e80090282 0x63c24f87f301aa))) (q (q (w 0x394488805d1176 0x24dc29f8aa68353 0x32d445181d9042a 0x63c0068141039e) (w 0x1760d4805d1176 0xdc20ccc1990c81 0x6642df85bb0b36 0x1f3c4a5803c8333)) (q (w 0x24ac2068257151a 0x234402e8837001a 0x8740cc41a9800a 0x38741d381a88333) (w 0x35402e88371176 0x6d20d4c00511a2 0x47410e906d077a 0x4c4250411d830a))))) (q (q (q (q (w 0x4c621183850a7e 0x8844cc85fb14ed 0x99432d811d0262 0x10346148aef04ba) (w 0x6a41a181a3007a 0x17400680090d4e 0x46208ec00511a2 0x20dc01e89990bf6)) (q (w 0x35c458a83848263 0x280c34c8115067e 0x387400288d10262 0x103406a805d106e) (w 0x24e434e892b001a 0x24da08ac257023a 0x45410e85bb0aa2 0x45608e89390b42))) (q (q (w 0x17c0ed85d3126d 0x228c02e8005022a 0x1b446a1828480bf 0x18c01e83b504b6) (w 0x35441b8ef90346 0x17400288d11d0a 0x115c57485a680c7 0x3be426384c10d4a)) (q (w 0x144688e85106e 0x3420680d500ba 0x45602f88a300c6 0x219c2d3801918a9) (w 0x17474288371df2 0x24e400288d11dee 0x6640b80d51206 0x3ebc01e8a8d1255)))) (q (q (q (w 0x22ec08a88f30032 0x205c006840d00c6 0x3a1406a88371df2 0x17c77b893900ba) (w 0x66451800511a2 0x18e2cc859d0b79 0x3541668c251255 0x403c1f380198032)) (q (w 0x16ea08ac8a308de 0x17423782290032 0x454451800500be 0x23cc2548a40823b) (w 0x6420286170b72 0x4742a08beb04be 0x3a1420681150f9e 0x34451800511a2))) (q (q (w 0x17441b805f1df2 0x2f946f9401981aa 0x39414b405f8892 0x47607286c4822b) (w 0x1612098c0e50d8d 0x39438441a981ca 0x8760728a10836b 0xfd212fc0e50e7d)) (q (w 0x39435e429781ca 0xcfe07286c08587 0x314a1afc0e518b5 0x39439a437181ca) (w 0xfd60728b1887cf 0x5c2211c0e5089d 0x394316417181ca 0x112e0728ffe887f)))))) (q (q (q (q (q (w 0x14d2227c0e52041 0x39481e446f81ca 0xb7e07282de893f 0x1f72250c0e51a49) (w 0x3947f3453581ca 0x153e0028c7c81cb 0x2b422a8c1bd0d95 0x3412c455f837a)) (q (w 0x161600285f884b3 0x3a222cec1bd16c1 0x140cf41ed83da 0xce671a8338833f) (w 0x35122d3c6930c8d 0x13342e745cd800a 0x9d634482748b9f 0x140a2fcc00d10ed))) (q (q (w 0x141420045fb9112 0xa2620985030512 0x119c66780892091 0x1ae401884f304de) (w 0x100622f8ac9000e 0x314303c1510079 0x21ec251883314c6 0x25dc231460d88be)) (q (w 0x52422685b30ee6 0x14e42c185270252 0x1334233890d09e6 0x1004409860d0952) (w 0x23343e5892f074e 0x35bc002892d116e 0xc72144c6a30512 0x208c200c9a31576)))) (q (q (q (w 0x5a4002845f104a 0x1ef2231c19500e2 0x5a422f894b0802 0x146f3846300e2) (w 0xa6c34f88ce8803 0x1efc4028b750c1b 0x379c23184011152 0x100600282050512)) (q (w 0x24a43e58c47125d 0x12a446688b71256 0xf452490490862 0x1dc00282890802) (w 0x204a200c06b00e2 0x29244a1826f0afe 0x1dc0b4845f129e 0xc1462c446380e2))) (q (q (w 0x24ac18e88b7125e 0x1c40b4845f1576 0x1004231803d0512 0x118e55d88cc8803) (w 0x1c4002845f0802 0x428c1128faa8803 0x140ca8401148a 0x3eac3398838844b)) (q (w 0x7540ed8a452146 0x10062ce81db000a 0x100405980c32145 0x1c644194401800a) (w 0x208c00b88390aff 0x1c6418e40178f6a 0x18344ee459d9526 0x167445487bf100a))))) (q (q (q (q (w 0x3b1c40c459d800a 0x167446987d1117a 0x104c3c0459d800a 0x28bc549831d04ba) (w 0x379c00b859d048a 0x2cc06180c5007a 0x89420082890132 0x252a00bc005040a)) (q (w 0x265c3e5883314c6 0x1410284631576 0xa9c19b8da68187 0x29241348db306da) (w 0x140e04245800a 0x171c1b1892c8383 0x3a020e0c2a70382 0x70403e8a051eb6))) (q (q (w 0x96c002845f048a 0x30c01e41c18d3e 0x1004144845f0382 0x2aea061c225002e) (w 0x24b20e0c01708be 0x16bc279856d0a1a 0x117c0e089430946 0x30c11280170512)) (q (w 0x13cc3ac892c802f 0xc42f782690a36 0x31463289430d72 0x30e00b828908be) (w 0x1ae41fb840b086d 0xc466741c188be 0x1aca018c0070382 0xc4281869f04b6)))) (q (q (q (w 0x1a8c14480170186 0x117c0f440178d36 0x1eea018c017018a 0x224444788a7188e) (w 0x2262061c8a31142 0x223c40088a71d66 0xf6c51341c19142 0x89615e889e83d3)) (q (w 0xb4a122c017113d 0xc400b84f30d3e 0xc4112856c8063 0x91200bc01708be) (w 0x117c00b80711576 0xc6181805a802f 0x1dc0608a49125d 0x8442a5405b914e))) (q (q (w 0x17b4026848e8183 0x1a8401589fa844b 0xbd4143850e848b 0xd8c1a68daa8513) (w 0x99c0038d190512 0x52c133824512f6 0xb4e0a58402848b 0x208a18ecadd119d)) (q (w 0x23521edc8a903de 0x3baa0f7c83b03de 0x27544c544018c42 0x151c60a44038aea) (w 0x102e4c4813b0c02 0x2dfa21bc9b90d55 0xd4c22fcfad079a 0x123e4a281c288c7))))))) (q (q (q (q (q (q (w 0x2924286c0990231 0x152e14382f90b46 0x37d22cec4bd0a69 0x9041d9432b8656) (w 0x15cc22580e50e4e 0x872120c12d0aea 0x124420484470e02 0x16cc3b38a350926)) (q (w 0xf741ec83090482 0x3dc4c581c7025a 0x14cc298895112ee 0x2d3a10ec4b31cce) (w 0xc2c18485eb087e 0x1ddc0e289451ae6 0x16cc14b85750aae 0x1e542488d35202e))) (q (q (w 0x14c410e87550ee6 0x194a10ec4b30a66 0x1d543ca8d33087e 0x1bd40e1424192a6) (w 0x4c42f581730caa 0x90411f824302ee 0xa5c38087770812 0x15d42b985350896)) (q (w 0x29425985330a62 0x13f211fc21d0152 0x1be2120c5b313c2 0x70a080c11b0202) (w 0x10da07bc0f702ee 0x12a4453861f0aea 0xa1c5d2860f1aee 0x3b4c5bf8e870cf6)))) (q (q (q (w 0xdbc3f7411b9146 0x3f1c7dc84928387 0x23140bc88a88613 0xcfe19f86e48767) (w 0x10de13684190bc9 0xf8221fc0050109 0x3f62223c13b008a 0xdbc04245578a8e)) (q (w 0x136c5ce46019fb2 0x27b421e460d8a6e 0x14fc0aa84750652 0x26ec1e984850a7a) (w 0x7c43e84329899a 0x2ad4293443d9032 0x4ec0244127824e 0x103c13740498a8a))) (q (q (w 0x14f62a08a5488eb 0x11340a38a7d1cd9 0x14f42a2c43f016a 0x76c0a381d30046) (w 0xf842a085448a7b 0x8c0a381db0a7a 0x8e0a381db03ae 0x330404286a3187d)) (q (w 0xf8620c81470012 0x51c2948f570b75 0x14a429f892c8a53 0x76c05a802f147a) (w 0x8e1f08023087e 0x3d2c3df81f11009 0x76c01181d6816b 0x26241fd4023828e))))) (q (q (q (q (w 0x8c21f8321148a 0xf8436c85be87c3 0x95c0f243e183b6 0x150429ecfab0a53) (w 0x10fc0ed83e10b82 0x155c19043e18046 0x10fc01183e10a8b 0x2c2088a868c2f)) (q (w 0x2e047808d04de 0x2c046cf9f01dd 0x185c22381670246 0x29144c8813b008a) (w 0x10fc0ed83e10642 0x11404643e18046 0x262426e441183b6 0x76c20889910b82))) (q (q (w 0x232208c023087e 0x7942e084dd008e 0x10fc0ed84110642 0x2d4c3ec40478046) (w 0xc842e0859b09ba 0x8c004843f03b6 0x6bc024408d87c2 0x2a024c5c109ba)) (q (w 0x11422381670246 0x23409d80491322 0x8c21f81db008e 0x4ec02281268017) (w 0x76c0058fab2146 0x2e0118009087e 0x22c2023cbb31219 0xf84736404987b6)))) (q (q (q (w 0x23c0ed804501de 0x10fc4c88a450646 0x2e011800b0a82 0x10fc005853d0641) (w 0x13742dd400b8046 0x7944c890a30a82 0x10ec011843f03b6 0x14dc295408d8016)) (q (w 0x2340228321086a 0x8c21f8029004a 0x305449640258016 0xa40a588a48053) (w 0x7942e984350a6e 0x8c21f81db1f56 0xa1c2d1400b8016 0x3d7a014c2f505ee))) (q (q (w 0x16ec2c684dd09f6 0x4ec0b380090246 0x940ed800b0a82 0x2c09d8541024e) (w 0x2e012800903b6 0xc8409d8c15008d 0x155c21f80230016 0x10fc011800b0642)) (q (w 0x13e40c3856c8017 0x10fc30083208047 0x1160f78914804b 0x16340ed85410b75) (w 0x9421f8529004a 0x3eac21290a2811b 0x236012808d087e 0x3be2c686b70b75)))))) (q (q (q (q (q (w 0x117421a85490879 0x2bf42df85870c86 0x49e3ed81db0b76 0x14946d18f4b1095) (w 0x49c29b8f270db2 0x4e40778a310016 0x3be21f81db03a6 0x3bc093cb3b0109)) (q (w 0x2c09340ef8016 0x7cc65b81d2824f 0x76c518800b0e8e 0x26f465d8f4a8277) (w 0x1efa09dc1db0276 0x26f43ed81f11976 0x10fc09d88051096 0x4ee0ed8a310016))) (q (q (w 0x163483a86570581 0x13cc093813b137a 0x29f2077c1db01de 0x212c1008d69196e) (w 0x28c4005843f10b2 0x49e04680ef03b6 0x2c440ed8cbb1479 0x234077843f024e)) (q (w 0x2bc0758858824f 0x7e4226813903a2 0x28c4005843f024e 0x49e04680ef03b6) (w 0x6540c180eb1529 0x23451880ef024e 0x236005843f03b6 0x151c46981fb1031)))) (q (q (q (w 0x2340ce811317de 0x244a075c43f03f2 0x44c0758bef0a8e 0x10fc0fc808d033a) (w 0x7e409c81db03a6 0x16bc25140eb887e 0x3ac05781d681df 0x76c0fc844d0272)) (q (w 0x14bc28140eb887e 0x3ac1f58084824f 0x59e0ed8d368277 0x3b20d7cb0b04dd) (w 0x369421f800b02ce 0x10fc51e813903b6 0x1372075c0eb0276 0x3b679385bb1846))) (q (q (w 0x8d44ce850704dd 0x2d43ed413b8272 0x10fc076813b02cf 0x4ee0ed8f270b76) (w 0x18320e8c1db0b31 0x7be2a0817f0112 0x220c0f78f691095 0x167c69b85c10a82)) (q (w 0x7be005843f03b6 0x2b520b3c43f02cd 0x8d45ea81d300e2 0x76c0b3c1670272) (w 0x7c40f781d083e3 0x2f540288a5483a3 0x18465b854114fe 0x4c126824903fa))))) (q (q (q (q (w 0x34dc005843f1096 0xf4c1b4405183b6 0x167c09d41ef94fe 0x282c66c806903de) (w 0x7440ed805102fe 0x3ac04681db02ce 0x3c74126838080a3 0x2fbc07484f50096)) (q (w 0x28b4005843f086a 0x12e09c854103b6 0x12c2e08f570469 0x12e0ed81390a82) (w 0x2062074c1db0b79 0x3a426d88d303e6 0x1f6c569853f087e 0x3c74042404b8096))) (q (q (w 0x75a09dc1db01d3 0x4ee0ed813b0282 0x38920b3c14114bd 0xc14536897d0c3a) (w 0x92c12489e70e82 0x8f411c8847049a 0x2ec01e81671096 0x10d428e813b0132)) (q (w 0x137c254800b087e 0x133c26a8dcd1e4e 0x144075808d0096 0x76c00680e88097) (w 0x234a025c0510096 0x28fc80a4051939a 0x3ae50d808481d3 0x36b209dc04b04ae)))) (q (q (q (w 0x2c0ed8133051a 0x4f46a941678a82 0x59c2c78d99010a 0x4ec0f290a30a82) (w 0x4ee025808d087e 0x11fc2418e4709f5 0x86410f416787fa 0x9bc1f6900f0246)) (q (w 0x291400581db02ce 0x10fc190813d1322 0x13847fc8fd882cf 0x59c08984fb07fa) (w 0x2c20d808d0d4e 0x10fc025813b085e 0x44c36b41678a36 0xf1c00741338266))) (q (q (w 0x1d3c51c8e6f0792 0x1a647b88d330892 0x114099821f0106 0x13b428d836b02ce) (w 0x264452284a903b6 0x10145c0808d1f4e 0x12c09d83210016 0x155c2934045887e)) (q (w 0x4ec190813d008a 0x862022c04b087e 0x11404241238246 0x12c09d8544808b) (w 0x302c0424133887e 0x4ec19080450266 0x11a022c43f0096 0x264426283230a06)))))))) (q (q (q (q (q (q (w 0x114025843f0642 0x140c0f587ca8267 0x12c21f81e50a82 0x20cc0998045099e) (w 0x133c0f285410a06 0x4cc022804b087e 0x7942a08503119a 0x10fc0228133099e)) (q (w 0x15346ae40458096 0x4ee05f803c8267 0x76c4968e5b008d 0x11e022804b087e) (w 0x20c20b3c5410aad 0x1704612865b0266 0x23421f81db1cb6 0x180402380450096))) (q (q (w 0xf2023c04b087e 0x59c023408d863e 0x142023c04b087e 0x11402383211cb6) (w 0x11621f81db0096 0x3eac0f285d311a5 0x10fc01281db029e 0x12e12b8024808f)) (q (w 0x2094025855f0109 0x1a8c076404b887e 0x15042df8afd00a3 0x11c030804b2146) (w 0x10fc0ed8045004a 0x2bf402880ea808f 0x76c1f485410b7e 0x11c0128045087e)))) (q (q (q (w 0x74c0a48084804b 0x940ed80450326 0x76c65a8272808f 0x11c01280450016) (w 0xfac10386088017 0x11620c8cc0804b 0x10142954047828e 0x398c845404b8a5e)) (q (w 0x3c403881b880a3 0x1c0068053024a 0x13e40a0852681d7 0x364c7cf8a9681db) (w 0x5fc2fc4125800e 0x2282099c209039a 0xd4c5bf4167800a 0x746189803c839b))) (q (q (w 0xf20f5c2a50079 0xbe419641ef901e 0x7ce2f3841683e3 0x23e20fdcc630079) (w 0x2ddc6a741fd92ae 0x8d606a8740843f 0x2a343958129091d 0xa3640683a507b2)) (q (w 0x200445090b11145 0xb8a152c895111e 0xf2191c2e52142 0x3bcc014432d951a) (w 0x31ac3f5436984d2 0x101443043818132 0x96c499903f0892 0x1a6472a893a87b7))))) (q (q (q (q (w 0x9a41c083db07c3 0x2e1a1f4c179091a 0x5e44998a990cee 0xf84208c03d117a) (w 0x1bdc3908a390efe 0xfa401e80ad1d72 0x24144898fd9117a 0xf860de88d3114a)) (q (w 0x10c45082710a4d 0x9a41c083da84e3 0xf6e452848d0d32 0x28e43bf86990821) (w 0xf475c86f70e42 0xf6e45e817907b6 0x50c4d88eaf0ec9 0x2a341c081290296))) (q (q (w 0x95c7c6414b84d2 0x1f443908a390f4a 0xf475c81510dee 0x229449d83a70296) (w 0xf6c0bc848d11a6 0x54600583e1117a 0x2d141edc1291519 0x54448243e18aa2)) (q (w 0xfa685b8c3a82a3 0x5e41d383db103d 0x3ccc140894c87b7 0x54447a42819782) (w 0x23c071810482a3 0x3df479b8d11201a 0x416268841310d2 0x3df41d082f91345)))) (q (q (q (w 0x3c2c3e884d1020a 0x24cc54c82811032 0x5e401e825b037a 0x7dc5a888bd11a6) (w 0x229434c825b02a2 0x7de4e38722820b 0x14bc01e909919aa 0x140c0bc83db074e)) (q (w 0x234c48988bd1276 0x33da140c10502a2 0x54414084cd0712 0x41645281050d4a) (w 0x32e20a8c3db0079 0x8145e14281846e 0x41448243898aa2 0x3f4452441058016))) (q (q (w 0x1b8c10f441186d2 0x24dc4a28dee882f 0x23d420b803d1d72 0x10661ed893a882f) (w 0x24dc49d84b30805 0x106401e443b815a 0x244c08288f50876 0x41445e8905082e)) (q (w 0xc3408c4417914a 0x10660bc87eb0fa2 0x251475c83e10079 0x20641d283d90e56) (w 0x23d449b841904ae 0x229420b8105117a 0x26459a43e1920a 0x244c3e88a67097e)))))) (q (q (q (w 0x2fc20844178a5e 0x2aec2308f8a817f 0xc1428684198852 0x96c20b80bf007a) (w 0x140c209828502f2 0xf840828937120a 0x106414240bf917a 0x3c9c819825a882f)) (q (w 0x10662818413050a 0x2fe1f08105017e 0x41628184130e39 0x22921f0c57908a1) (w 0x2fe469800b017e 0x10a604c812906d1 0x10ee2e485cb0ca1 0xda2090c1210431))) (w 0x10cc26907d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,472924145463132199),(2,1581239),(5,33),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,14698537099),(12,131956496031856),(13,14564114590),(17,990912328102027411),(18,10671595665),(19,109962371203209),(20,98967791911054),(22,842273746303631424),(24,11142189240628413808657),(27,136903090692231),(28,75264118786715999409807407),(29,673463562802440916150704545799),(30,1425454),(33,1777846),(34,1040451370757537927),(35,1040451371361517703),(36,8265006138415519318049),(37,10067058759),(38,9187564043225642967215),(39,9187564045425673248975),(40,38884462676264129894350790796069044250),(43,623996741465626866982448414752),(44,279801350429790208583092281358),(45,9297947230505981272188),(46,131952066846832),(47,7383693401798483610300884095459404),(48,123707944271896),(49,139103322112160),(51,2292172281940586796185709946601503),(54,1941675),(60,309519165923789312967666040849),(63,23112771415227591158027360992714638318463511437464),(64,986388384489627782),(66,1490977),(69,72845898136035275971076235),(70,132503030603822),(74,9298240005718076661856),(77,1630431714076123171),(90,7084252369418885275673),(91,136351992635535),(92,871582331471090706600543387680),(95,9150625511933514039327),(96,1085491219952558233),(97,5111761502068322764316366005207072),(106,131956093378672),(108,911199133143313355199371550799),(110,9187564030580252598417),(111,39881586467469552325583787078661169178),(112,139103321661585),(114,16617317561419300461217300369379508230),(115,66498631664601462463430801),(116,10588791429714879569951),(117,20098011675439123163007810833927713608538002653323),(118,120411020058771),(119,954876934013198478),(121,515043206896254627164032450700),(122,37222603098597378193688949778312970376),(123,8296213657101981575848109505986585),(125,309514329630138465305336471574),(127,1040432131183132718),(128,710602367484690443780088840211),(130,129208120254671),(134,14496981139),(135,623989487689348263517159555094),(138,264949393471234821048244518918),(140,2398292919958622126094),(141,41376907140272082205924159075878920224),(142,1823976541990764550),(143,66497856869814173953056908),(144,66497598507309101627875467),(145,66498779098929819039178891),(146,1053961072544178311),(147,15503843417),(152,1841990940500246534),(153,58337312380964552228143243),(154,15100985501),(157,113809185431598),(165,2765620475205146062035953114539021687754842138),(168,4685689742280203780257419433869343),(169,128658364293286),(170,1085495068377948360),(171,1139510767390416971),(172,1878069771875745852),(173,1013428677374443677),(174,71635385522569407101362208),(175,4462667441651053929332178511077516),(176,1445724207648178236),(177,1441187618846138397),(179,15705055338),(184,14351832620417824284678),(187,15089589791725851959306),(198,707150362641645626),(204,123708950945945),(207,824246153520488512),(209,1080966727188471920),(210,10067058771),(211,124829560228981707861385233),(212,307039356319764441765379637276),(213,911199133143534076117038579856),(214,9335174030107010637969),(215,116562327077014),(216,75264524664630714949877933),(218,1787984033285242952),(221,932341891634405515),(223,4612208486566060326944),(224,5111746643765315411758915523313695),(225,136904634195992),(228,1058472918306521134),(229,41875550224953371713215537228148113440),(230,1121528813870317749),(231,12550791327),(232,132503030833198),(238,819742553154920591),(239,8265123215508995792923),(240,1117012564824776731),(241,827016490425814930981164548110),(242,864778000075456545),(243,1139543210769096880),(244,8080651302515938771098),(245,102815948431406),(246,3579082724898160951313),(247,8892172917275247042606),(248,8633913992245572583473),(249,576914214040456032428866527264),(250,127008694198414),(251,874005314993922238866702680079),(252,1008911880117485601),(253,1085462629361762350),(254,8265123232001669980187),(255,102266863739015),(257,1135043460573380701),(258,1135012671697158205),(263,37782326473739374294351901),(268,571990564692568890775526621328),(269,58337607614449670245531799),(270,153824247165830560476732955221043043311630),(271,9150666051479267631279),(273,1013430876934512797),(274,5111783787106089102680146289483920),(280,161630893957126),(282,1080984316354281584),(283,91819019944070),(284,94018043199622),(285,98416089710726),(286,124804368777350),(287,1260128232782524521199386660859652375734116377),(288,136129065524031290294843721980588562006022),(290,129204898619527),(291,122105197422654854925770786),(292,92918531571846),(293,95117554827398),(294,99515601338502),(296,1080969475833340048),(297,871585958248666644077842006032),(299,15100780689),(300,106113476518027),(301,1917155),(303,1837523629186318408),(304,788217356501565579),(311,14228750536),(312,856725236061221038844377784351),(313,87420973432966),(314,76171219020307546051502214),(315,1085495067303846033),(317,9187523510829667696793),(318,119860660461703),(320,8523413689378851078278),(321,1121523315372581030),(322,1117024664487215311),(324,810744151738204302),(325,27506087995559712257204246),(326,314458129130943401518254047142306923143194),(327,16711991449),(328,128103306305670),(329,1884313),(330,37783211921946417352228890),(331,1769969634775760968),(335,6775072593529606585026371066912782),(336,8892366588004559020166),(337,10994736881380184383498),(338,4868357723081329178405718027149344),(342,16980508762),(345,8377382952218088548518203918508046),(346,1139507474493440166),(347,1053937981860438154),(348,1139547611030298790),(349,15436537920),(350,127008425763018),(351,138555176919241),(352,1013424278790725789),(353,1751918947952836614),(355,626472924402976964624937893966),(356,52896887902249042893193350),(357,16980574298),(358,139103322218696),(361,113811735560327),(363,120411020255379),(364,71333560175304735051579531),(366,94902890714776554564698127),(367,2292159902540046377447467346436130),(388,6774919089568719059797132448415758),(391,14564114588),(394,614085967080020912123780710544),(398,8633941019883402027051),(400,1008911880251703329),(401,747788327911460495553596801038),(403,68009899709672679297040544),(404,1085491219147530400),(405,1085494517749325969),(406,4685689749835030899639020742246426),(408,1013423729303707798),(409,1080969475564880016),(410,75264377086174523364401216),(412,1139547611097325772),(414,72844680538322124993282214),(415,1254486696048898162694),(418,116010692018355),(419,4746534484934804988725136711868430),(420,136904835743894),(431,14942272545964605792262),(432,1884353),(434,139103053766856),(435,747778050492341194612722188326),(436,1040432130981806222),(440,15089702383366206349318),(443,132506252378321),(446,136900741783705),(447,1049458574442004681),(448,74962293074588278481739791),(452,5111707020012651605529461826773014),(453,67706930258886040453578785),(456,1085497266796888209),(459,824246153520504977),(460,9187577558973267321032),(465,7600770207383070752783),(473,8043645209524696244251),(474,1035930730914758803),(476,129205501902912),(479,279806791223248854758038175773),(480,136904298930380),(482,9298280541963484373208),(485,127005874454574),(486,16711885004),(487,981871590654828571),(489,132506252443808),(490,7362824205291480153206371719323709),(491,1085491220020101280),(493,4685689757393031021134186086137887),(495,594281947732747471301391278111),(496,17614157433571938891911315331521527814),(497,9335174021313803460781),(499,14942425704640249831496),(501,100615985537169),(502,9298167940976811278486),(503,18136064199188913963876374),(504,1040451924338860179),(505,7600882812768327278739),(506,15053106169082507141192),(509,121510733349021),(511,139103053611165),(512,309519165923820841466545692704),(513,309514329630138465305336471566),(515,309514329630174497402702397472),(516,179225227747334),(517,8855486621098630652039),(518,1080964526017429616),(520,8671010170964263952526),(522,8634008573885799587975),(523,74962256311735309334667406),(524,1117024664487207119),(529,2535581007247792759326507889188896),(530,123709756219537),(532,1040432130980765711),(533,98968060395688),(534,5050916748228279694518374927654944),(536,76171182131349388753494155),(537,614091105900306089425457766568),(538,123709286916241),(539,127008761110663),(540,1085491220020134100),(541,202317723639856),(544,932341339932188702),(545,9298244509318241820880),(549,15052993577442018426905),(551,1022662088029581465168818470943),(553,12175328519691929477130),(559,1121530463808970928),(561,1121528813870031024),(563,132505379938511),(567,3689749681293335527448),(568,827016490425814969464474263622),(570,127007821758663),(571,39881586417942278129982417954968698897),(572,810744701695393960),(573,8892371089405028728985),(576,842273747646120104),(578,1085491219214500000),(579,111225787599529900205940815),(580,121510129402006),(587,66499000698579723998519450),(588,9187491980133442781341),(590,66499000698578620929720463),(591,15053052125886106181711),(592,1010265462141132823407404638240),(594,98967590625448),(595,1080990919330226329),(605,1040445324047597707),(611,1013423729303273619),(612,1121496924073296019),(613,123709890977992),(620,827030392408090240864179445777),(621,123709890961565),(622,123709890822301),(627,1008923428546789520),(628,12987016787981905813536),(629,8892389088408227872910),(631,8486484177386645078216),(638,7017961338679986557122570189225990),(640,132505379938449),(641,15503917263),(645,9187518994034289942662),(647,810744151738220686),(648,842260551761551505),(649,8855274878243026100282),(650,465519862336850895076083253388),(652,98967590600871),(654,1139534415279677585),(666,14315123814493904920648),(669,9334975834338937225364),(676,75264487721597472930906256),(677,4685689758906107135338505235062810),(679,106115557032093),(680,981886983817388059),(684,114860719424487787185266717),(689,8486515705333084176584),(691,6973711529761297465501),(703,1121520016166207518),(706,9335174030109896532046),(708,1121528813467689120),(711,132506251927705),(712,8560329705974465634478),(713,1139547610023469201),(718,117269973917192983598030929),(721,98967926169768),(722,9187514500330670375112),(723,1121528813467205789),(724,1135028616763613340),(726,8117553796212875042955),(727,116562259992721),(731,5030616993865470316506677456109594),(737,8671010164918560612486),(738,1062978720112394410),(739,70729023460508926341406892),(742,9150409306712719835270),(743,9335174024063186772175),(744,1121520016971923656),(745,1121520013012082833),(746,1085466478256726191),(747,16644497472),(748,1085496714558021771),(756,9335137988668561154249),(757,197919140020264),(759,950361788238839958),(765,1040451374582775954),(766,1080992019109970070),(767,15101272246),(771,6419759704614132465681),(773,9298280541963484373192),(775,1139547611097522345),(777,3724613767408013140317429329878113640213905422),(778,9187564043223227007144),(786,127558852821199),(788,1040445324047597713),(792,7084346957107501006992),(802,1135039063399415980),(803,1121528813467697312),(804,1117015867454496920),(805,139104395993248),(807,111234162421339913628229664),(811,4462655062553777987662172801679512),(812,15772074074),(813,127008694313117),(816,6457112614357624340626),(823,63145347823020697107979014712485896223),(832,1058442130840871051),(837,138554908500148),(838,3579064710499651502097),(857,1080990919330308303),(858,2031809),(863,309519165923766788373600247825),(865,117269494144196338226946082),(868,15089887040847405711394),(871,3547451),(874,986376289995956359),(878,76472860098342098593644696),(879,106390084321065885076414496),(880,136904701501644),(883,3318039),(884,37783101309046414865981457),(885,932333094467485841),(886,3318043),(888,136905372786895),(894,3514655),(895,1950141653927059470),(896,3187015),(897,3186983),(902,3350823),(903,8855365002463449587776),(906,19647258394225192691089440),(908,136904701649103),(911,3383611),(912,3416379),(914,623997044324487282064853688491),(921,4169432579004432777248),(923,1855536378965327904),(924,343044507442738779007729504566237886537760),(925,711649014735487006),(926,126453636219014),(928,1080944184179867760),(931,702641815480746012),(932,1013416029702013078),(934,34155991682703462462791694),(936,3481935),(939,9187564032779745624237),(940,76171514195260714266558664),(941,10551893412126692425745),(942,309519165923793816569373777949),(943,3514715),(945,8560329705974465609902),(946,136349240868998),(949,1121528813870399686),(952,1053922586415644778),(958,3383659),(959,3416427),(964,123617277192009961460531234),(967,34156139369243293977493518),(972,2842959),(973,623996742093032377856596467912),(975,4169432579004432769056),(978,3416445),(980,309520072839559989372977274906),(984,711652313672458273),(985,616562149279289524306938699809),(987,132505983885488),(988,9335174029561080512725),(996,623997044324473749823011897524),(1010,927841588460380175),(1016,1945599024791339022),(1021,932345738851205255),(1023,1040455772629557383),(1025,7600923335263932358715),(1038,34156139261156903793066016),(1054,8486344547653704138899),(1055,100953275647418391828496463),(1057,100065357152390),(1059,837749804301860922),(1061,864771402066083904),(1064,927821796849270862),(1066,981864992377716826),(1068,1008886590141939808),(1069,24181431311140196295327758),(1070,13577312604387052888081),(1072,23879015370781403396653070),(1076,8634116677870720508108),(1082,1058442131310518414),(1086,824246703410593939),(1087,824246703410585742),(1088,8634004010904221769771),(1090,15938495839775165251601),(1093,1139516820207960209),(1182,91280983714334314741415950),(1186,3383583),(1187,2629919),(1188,2842945),(1189,19647258389713345988214801),(1190,10551947470165694996502),(1192,3547457),(1193,238048629882912),(1194,157784281055264),(1198,3383599),(1199,12986944725439260139551),(1200,1035947773545144347),(1201,29319698112917294823981078),(1203,1080990364070584401),(1204,76171514199766513923571886),(1211,3547423),(1212,8597025012095827361942),(1213,1058448728514674830),(1214,309519165923712734181814820878),(1215,1441214007527989280),(1216,8855419025868775497821),(1217,2482463),(1218,8855301932278463569979),(1219,123709689553097),(1222,11142315338119512449038),(1223,554655172496268449266531500182),(1226,1013406134097330321),(1227,100615985512590),(1228,1080959577744744497),(1229,132506722082992),(1230,14027399318),(1232,1364608281359892494),(1233,19647258443765338347929626),(1236,4169256920475211399182),(1238,1044962122311065775),(1240,19647258394216945615552526),(1246,87971601793177),(1251,3514721),(1252,34155733468823776118824992),(1255,1085491219751575712),(1256,3514703),(1257,24181431311148993462222862),(1259,5111736740245000817941400785379360),(1260,1932159145617358880),(1261,29319845722916825407553568),(1263,3383643),(1266,11621714496409299034126),(1267,1134987379708313724),(1268,12987016787981905428497),(1270,127007553347786),(1272,9298244509316563935374),(1273,8043496567099238236206),(1275,75263897236610637752328288),(1277,837770147750133895),(1278,3547439),(1280,1139516820342284448),(1286,932347937941610635),(1290,842260551895662620),(1291,279803768724034196522601160718),(1292,34155991763778153507848224),(1294,824241204979908742),(1295,842260551895662682),(1296,123616834470152191827386402),(1300,1445764887162249230),(1301,932341340804694166),(1302,9187491977381509513361),(1303,19647258394225192422604814),(1305,986388934446801043),(1306,3383631),(1308,3416411),(1309,1135044010932404336),(1310,1008911879848984609),(1312,24181431293125797785845777),(1315,1044962120432017583),(1316,1040432130981970062),(1318,1035930179346112573),(1320,2398292919958622093326),(1323,842269899086766219),(1325,8855450584058294812829),(1326,777502516148493539412584661039),(1328,708174246064032542235635736590),(1329,1035930179481075739),(1330,132505715417264),(1332,3481969),(1333,1135030266030686301),(1336,94905289007684416478355482),(1339,2398292928205429145614),(1340,109411771653779054783848495),(1341,8634058125027579117706),(1343,87421711761561),(1345,864788446912544912),(1348,37782879903088132489469969),(1350,4685689757393953241241532473016346),(1352,11142315338119445266446),(1353,19647258394225192691040270),(1354,8265127720761850642528),(1355,8633913992245169733770),(1356,1117021362932006955),(1360,1117005966949605391),(1362,1085491220020134095),(1365,1080943079768596527),(1368,69520097640890996886749327),(1369,1035943376841785478),(1375,8855364976076176875535),(1377,14094229639),(1379,136904701452438),(1382,614091105900292572028834799814),(1389,136352328163480),(1392,1121523865262686420),(1395,9187577558973267247304),(1399,8486326530506415587462),(1400,8486326528306452881555),(1404,1135044010866049236),(1405,87421711687819),(1408,123709823721632),(1409,1013397337668722827),(1410,12987016787981636993041),(1411,986376289995956366),(1412,127008760782983),(1418,136904298872982),(1419,1441220604597633053),(1424,708167596529302768272017711126),(1425,1121528813870252208),(1426,27808651491856696322809878),(1429,1135044010866090200),(1434,29319698112917294823981070),(1435,309519165813032273038830600224),(1436,10551803340134145040406),(1437,986388934379659398),(1439,127007687565462),(1440,9298244509318241714379),(1441,62871780463815627778539664),(1442,86446239720617418101612566),(1443,240188176272918688670088126495),(1444,29319845736440270149648410),(1445,1085497266461343889),(1448,1085494518957400233),(1451,127007485812883),(1454,14497235079),(1459,34156139369260888311283782),(1460,1035946675645563080),(1461,279807093454649707523289243680),(1463,136904298954960),(1464,1562802403186180128),(1465,130307229155533),(1468,1058460275534569670),(1470,1121523315976560841),(1471,1121530463808970968),(1473,194068164771872),(1475,94904624852840169098043423),(1477,131957033328807),(1478,1013428676904624273),(1479,74961665912330613857763511),(1481,9187514500330804592840),(1482,34155733468823776454246414),(1484,87420772114478),(1485,1121528814205984976),(1487,1085491219147604110),(1488,93468018221102),(1491,8043649713130699866247),(1492,34155069282443883503108113),(1493,34155069322960336895287313),(1498,4612208486017445355549),(1499,1085463728873414798),(1500,34156139369260888915304480),(1502,65287528696793287098974222),(1503,202864257794080),(1504,1292568831142920221),(1505,2398346963154150572054),(1506,544757697290793403921059741836),(1508,12323397862743259406350),(1509,792729753094414482),(1510,34155991763780352531103776),(1511,14353071135607340220488),(1512,70424098393610353373347857),(1515,1589806406549372957),(1518,13577366650333239771216),(1519,562999986770894877),(1521,819742553893200006),(1523,29319808829428677921341469),(1524,1053969871657164975),(1526,127558852821031),(1530,14020088509751939129436),(1532,119861264679110),(1533,132506655146185),(1534,1558361475721682970),(1535,842273746773524627),(1538,136904701657289),(1540,1085495067505336465),(1543,3874140543242431954978),(1545,127008761258150),(1546,127008089751687),(1547,29319845686869884500394006),(1549,13577366650333038239821),(1551,309514329630138468605683433504),(1553,14631444681),(1554,127008224510153),(1555,1085463728873414795),(1556,102816619479187),(1557,9298244509318174482601),(1559,194068164870176),(1560,127008089825415),(1564,11806479192865622065184),(1565,837770147146154130),(1566,8523233532199885226119),(1567,1040433780786192519),(1568,1585386372356243488),(1569,819742553490407558),(1570,136904298832075),(1571,309519165923712737481087778833),(1572,127008090022023),(1573,708163969013839053447290413078),(1575,1135044011470029001),(1576,34155069282436737415774239),(1578,1441220604597854240),(1579,1441220604597805088),(1584,100067639132328),(1588,9187564045424129581225),(1589,1085463728604979342),(1594,842273196547989638),(1595,29319698112943136232964110),(1596,1013430876330262673),(1600,1040455770481967273),(1602,9335174032310597722319),(1607,8486484171884925698182),(1608,1360178899908419598),(1610,1657454962584191024),(1611,118760544723082),(1612,113263389532298),(1613,1085468127255675049),(1614,98416425255046),(1615,1035948324644380819),(1616,9150593986187708924065),(1617,70730278001249820706267283),(1618,788210208669253766),(1622,1008926719497068587),(1623,11806208973588706598929),(1624,106113543651481),(1626,102815075917971),(1628,127008761307302),(1629,986376289995858059),(1630,8523413689381267292294),(1631,69520097640890996886749318),(1632,119860056211602),(1633,927847637989056527),(1634,8855274904080005603375),(1637,9187559533578030284881),(1639,69521019991610430659412102),(1640,96718677547955175890878481),(1641,1121528813870399654),(1642,12987070831177367224352),(1645,1121528814205796553),(1646,927828394320977935),(1647,13577312602188029493265),(1650,1013412731167154326),(1651,120408805597319),(1652,8855274911783164182555),(1655,12322934001327489499150),(1656,8855365002462174257199),(1657,7600923336362504347663),(1658,4462655056206179551408873255616652),(1661,788217906391597191),(1664,56826413423925238221193362),(1665,842269349062525062),(1666,810742502202261534),(1668,8855301948774091194429),(1669,9298244509318241452204),(1670,842260551761551502),(1671,7084391984856363483200),(1673,100617260753031),(1674,127008760971335),(1675,6752256015937081335950),(1676,6862977020473640075402),(1678,343044507239979073989135416893476788502544),(1683,842273747645841542),(1684,130881606417896453616132125),(1685,8633940996796946661425),(1687,38884340833215619192012538881155252238),(1688,86446239720617418101612558),(1689,12322906976431257542726),(1690,12322906976431257542670),(1691,87971601817747),(1695,824246152782233734),(1696,9335151509361906786461),(1697,1121523315976560787),(1700,824246152782291087),(1701,109412078534791),(1704,981867191937917063),(1707,56826413423925238221193367),(1708,198464533487622),(1710,864778000343236641),(1712,105565397712942),(1713,8855491084563197567006),(1716,1008911879848075288),(1717,6457072074813548388382),(1720,128655344132265),(1721,226503757791264),(1723,1121528814205984944),(1724,136900741677086),(1726,1139547610761887925),(1727,12765628834750780792858),(1728,1121528812594897041),(1729,238056146214944),(1730,69521278381151396816339144),(1731,16108036313),(1733,9298167939323516395550),(1734,1121523315976298665),(1736,9298280541963685331113),(1738,79724190720046),(1739,824250002012627091),(1740,1080981022584717456),(1741,1859771),(1742,986380138286637190),(1743,9298212975317508284491),(1744,6752310067928769839134),(1747,96768768655499),(1748,134704805863570),(1751,309514329630138468604877996049),(1752,8892344068353730928655),(1756,136903829086409),(1758,1080977172481187921),(1761,927841589400035343),(1762,108864201736338),(1765,8744810635517526139046),(1767,1035941174060302419),(1769,235299850911776),(1770,824246703410618515),(1773,9298240005713647476766),(1774,788217906391654539),(1775,72543851193611650849718416),(1776,1013410532143874201),(1777,6752296548333794738314),(1778,1080987069696835665),(1779,1080969473349263407),(1782,126458669998286),(1783,1855545173246074912),(1784,824246153319178382),(1788,62266173752288553118916752),(1790,62871780364736984255660168),(1793,124806650757288),(1795,827014676003959772110796750879),(1796,94905288935630121780789279),(1797,76171514195260714602135752),(1799,309519165923789313519502458912),(1801,6899906541816393212058),(1802,981876537786712199),(1804,85222285762590),(1805,7464521003396424265348751385165871),(1806,8855419042361449373723),(1808,1040448076048302222),(1812,927840490828922958),(1813,981886985562218523),(1814,1085496714558021798),(1816,38884462676264130927647717288361721888),(1817,9335137999111572586664),(1818,139104932995265),(1819,126455918198952),(1820,75264524642109965081100456),(1822,139104395731126),(1823,1053944579600277547),(1824,1008905284121591904),(1825,130875075275209289555632159),(1826,104579684274937754108444698),(1828,100953939941889617062133774),(1830,225322920576877649162462814222),(1835,1040455771018895529),(1837,136904298856608),(1838,11806425149670160719904),(1839,197919140020263),(1841,8265069173412978876431),(1842,292759816382890001),(1845,869298093920854161),(1846,14630903943),(1848,39881586512057762335909090680954421278),(1849,14508844018487257410519054),(1850,1013416029702013070),(1852,7637740263871517638790),(1853,1288112508703596570),(1854,1013406134097363089),(1855,106390084321065885076029457),(1857,932345739992227975),(1859,75264192533143952200892568),(1861,14020088509750865256508),(1863,1085497267669303441),(1864,13577312604387119996975),(1866,13577312602188029632529),(1867,1035946675645587662),(1868,279803768724232379098615513114),(1869,18136064199188363872485390),(1873,37781108803955435071840270),(1882,76473745632151621244133533),(1884,86441553765684210439553055),(1885,1855551770315939872),(1889,127558852329543),(1890,14206428078128464511811598),(1893,9298086840439994327101),(1894,1121528813870096557),(1895,7637758287067730985106),(1896,72845455256518530608226440),(1897,136904835514480),(1899,842268247806033966),(1901,10551893420373096783894),(1902,824254950418817166),(1905,1950094375933706257),(1906,23878683284360327426474001),(1907,7600923328665922953231),(1908,824246703410520199),(1910,616564264604325957923587162263),(1911,34155991763780352463994912),(1913,1040432131384664214),(1914,8265136755452319170704),(1917,34155733486838174628306976),(1919,309517351944682983435171766286),(1920,8043708243427744768027),(1921,13577312604388730609711),(1923,38884381549102805915778324874065657998),(1924,1950120765420855328),(1928,69822218374790119299367046),(1931,6973711525362110013470),(1932,940910601039015841510602686524),(1933,12987016787981637378080),(1934,824246703410528401),(1939,15101272268),(1940,9335174030110903369933),(1941,1085495066498539680),(1942,1035907086716248113),(1945,10551803340134145040398),(1947,8634116679520659046607),(1948,1117021362930966571),(1950,7600896314764337471503),(1951,264946674421302465400494309390),(1952,932332544376094859),(1953,8855491099955487432747),(1954,41875550224941885146564326238527291406),(1956,584378731421040985658298343599),(1957,702645114417717281),(1959,111225787599529898595065903),(1964,9298140900131283918875),(1970,1135043456008986717),(1974,119861264678983),(1977,9298240005716868702286),(1979,264946977058585738679398121486),(1980,1121528813870080169),(1981,623997044324487282064853745838),(1982,72846414748459278496555184),(1984,1013430876934512799),(1985,8117414155483744403483),(1986,8855279415932480438384),(1987,708167595791243854139286085654),(1991,940939013525975996096715374748),(1994,1013410532143898771),(1996,1080980472493310064),(1997,954879131560116373),(1998,5111761487560843624708091878440992),(2000,12765561280206010277919),(2002,69521204549132506755227802),(2005,864778000343957537),(2006,1121528813870227632),(2008,8634058125027579355278),(2009,97019654687312215718232095),(2010,240188176272882659873069162527),(2012,8855419053355559501905),(2013,109412398870107956041179215),(2014,104576031409769848825667615),(2015,856720401243413320762238025787),(2016,8855364983771751915550),(2020,127008761045127),(2021,7600900817820719300686),(2023,747788326878469900157426458666),(2025,1013428676904345745),(2026,4169319980765129392145),(2028,1117015865776390177),(2030,6641625099887354978334),(2031,510089330454440609912405016590),(2033,6752310067930112245898),(2034,96768432914478),(2044,9298280541963484332243),(2048,8523238035801190350995),(2049,264946674421302480245042307086),(2050,9335174030110903509197),(2051,1292601816894627872),(2052,37782289463144990367801358),(2053,1139547610023682256),(2055,118761551487123),(2056,9335174030110903435477),(2057,24181431311140196295327761),(2058,12322785372643577421855),(2060,75264524642109966758838415),(2061,8855486617253091852491),(2063,1040451924338589843),(2065,1121528813870252205),(2066,1035941176275222675),(2068,9187564045425672847533),(2069,6161505280986202767374),(2077,1661872248266997774),(2079,1040455772025577647),(2080,9187564043226247192749),(2093,76473745654671270729228504),(2097,27506087995559712257204238),(2098,4564076983260720467581598351704078),(2103,11142342363015744405542),(2104,139101912785034),(2105,12987485171139580911648),(2106,1013430875927601309),(2109,12322780866295170981919),(2110,14508844000472858901004305),(2113,911200040096166688525549699102),(2115,309519165923766780675810918429),(2116,23879015370789649801011222),(2118,1013410532143808657),(2119,12322933991431280402446),(2124,309514329630048393312789061646),(2126,932332544376094855),(2127,95662813470735),(2129,864778000343892001),(2130,1139547611097399374),(2135,309519165923789306921090285597),(2137,100616925012106),(2138,8043708259925788049435),(2139,927828394523099279),(2145,9298140911124588765262),(2146,8855364983772758269967),(2148,7464550728467797728579036809797680),(2151,75262716644982223692595344),(2152,1085496168627806416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521449 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa625585810b65 0x128221ec44b0941 0x1cc44e383e901ca 0x10fe096817718aa) (w 0x111e34d8c551275 0xf2226c69f017d 0x2fec1b24451843e 0x2a6414a445d84b6)) (q (w 0x15c0b5866d0296 0x15e0de893b1032 0x2fc45e845d040a 0x427a14ac56f089a) (w 0x103c5e08f33207e 0x24ea22ec8f51032 0x20642598365215e 0x24dc22e89131266))) (q (q (w 0x96c14a88bd11ea 0xa5645280bf089a 0xd96226825b17f5 0x108c22ed03f0079) (w 0x244c499893b081e 0x22f412d89371242 0x165c1fd8365114a 0x3f6422680bf052a)) (q (w 0x1a6c05f4295837a 0x15c7b2891286cb 0x113445e8365040a 0xc7c05880f280af) (w 0x3ce0418b51207e 0x1eb41b2c95118a9 0xbe4331861f0d62 0xf454c80ad1526)))) (q (q (q (w 0x31243e8876501e6 0x14bc25484b505ae 0xe9c47a85b10b66 0x3ce12d869b1276) (w 0x24ec07983650ee5 0x14842f740f38d36 0x1d544a88446881f 0x103c2b68445092a)) (q (w 0x9a40b484050702 0x3aea0a5c14b207e 0x3c42548491146a 0x1114137812300a6) (w 0x16b422d807500de 0x135c0af406f8316 0x61c232847d0c92 0x57e3b2802305ae))) (q (q (w 0x1dcc4bb843f038d 0x4843fa844b12be 0x91c36483e7095e 0x1404045800f0696) (w 0x1bc279856904de 0x10dc0af80550316 0x1f4417c82ff05f6 0x2a640568ee51526)) (q (w 0x3cc2c0814b007a 0x21ac489893b074e 0x2d4434d88f51242 0x2a5a037c8bd04b6) (w 0x15a03dca4900f6 0x2fc226829500de 0x2294226825b17f6 0x1be54c8c5080af))))) (q (q (q (q (w 0x87c01e88f5126e 0x229402b844d04b6 0x2f040948b3880af 0x22e1d3816b151a) (w 0x234c0de8fd900ad 0x1ffc1f8876480af 0x113405f801704b6 0x8da090c8a501e7)) (q (w 0x1ffc00b8cb907e2 0x15e090805682bf 0x2f0a090cf090079 0x279452e418782d6) (w 0x3b943e882211032 0x52c01e8a99015a 0x1a6c1e9893b074e 0x96c0de8bfb0996))) (q (q (w 0xf20a5c8bd11ea 0x52c49b821f00de 0x15c05f825b11ea 0x3cc00588d3089a) (w 0x31e40f24057914a 0xf2037c1db0332 0x19bc70440bf93f6 0x1cb438f89df0f4a)) (q (w 0xf62079c3a70e56 0x58630f814b82c2 0x231202bc0571259 0x1cca0ccc8d50d36) (w 0x228210fc4bf061a 0xf214ac8971c8a 0x251c72e434b882a 0xf9e741803c8703)))) (q (q (q (w 0x1bda1f8c79b173d 0x27c41f8415982b2 0x69466a43f1899a 0x251451c87670aba) (w 0x2d2a0d2c5750dee 0x2f040e24415863e 0xf341128a82886f 0x408c5918b9b0c66)) (q (w 0x1f4c7ac868c888f 0x181a226c91511ee 0x23e40fe83db074e 0x2e0c129895f1162) (w 0xbe42978043089a 0x138c2738fad15f2 0x1a6422384a9057e 0x732129c0570bda))) (q (q (w 0xcac3198615079a 0x18520e6d0231736 0x1f241b680e72052 0xd4c28b810f0712) (w 0x3fe42938b7f0252 0xafc280860b0a72 0x1a640de81cd0952 0x9ba073c25300ae)) (q (w 0x34c20e6c3cd2022 0x33745e282e31306 0xc4c1b7803d045a 0x35f428c81b11d9a) (w 0x11fc24182f904fe 0xff47d68f290c76 0x9740de8c05039a 0x96c352805719a6)))))) (q (q (q (q (q (w 0xd8c71c41b181ce 0x2c8c1958615063e 0x14e480841cda046 0x28ba0e6c1cd0a02) (w 0x7343524253874e 0x15c073825b0362 0x6c651a908e81cf 0x16cc3b68a690355)) (q (w 0x22540d3878a84ff 0x240a189c1ab0f76 0xa206fce1d01be 0xc4c195c36304d2) (w 0x11240bc885b0132 0x34ac3de87c50f86 0x179c399821f1332 0x149a10fc0df00ae))) (q (q (w 0x294412e8129081e 0xf44cc8cdd1352 0x29021a9c1bd135a 0xe263dd88951c56) (w 0x96c5fc840506a6 0x37c10f86970d06 0x37940de86991c62 0x2cd206fc05701ce)) (q (w 0x3a5210fca191c3a 0x1f1c48889530f2a 0x266466e821f11d2 0x87e6f281bd007a) (w 0x37c1a9c69500ad 0x257c4cc8b82888f 0x1a6412d8e31135a 0x37c29784470086)))) (q (q (q (w 0x37e0738de5037a 0x9442a587331c39 0x9a410c8df905f2 0x36bc49c4447837a) (w 0x69c861444d9206 0x113432a8bcd0f16 0x379401e89991a3a 0x111c189446181ce)) (q (w 0x39c6f2805708c2 0x2ea2189c5e701be 0x1f1c48a8911074e 0x11fe45888e903fa) (w 0xc4e07380df0626 0x104417c809914a1 0x8644d681291bf2 0x223a247c1bd04d2))) (q (q (w 0x229c3f288970806 0x13fc0018a76892b 0x257c2d98473084e 0x11343b987951d22) (w 0x118466e8d1d12a6 0x11fc0de803d1332 0x2fa2226c0e71bca 0x12542268461891e)) (q (w 0x379406f847f0626 0x111c10f431381ce 0x39c6f2852f0086 0x26644a9421f8626) (w 0x10c10f85e708c2 0xc4c297895f0ee6 0x39c6f280df08fe 0x42cc2598e2881bf))))) (q (q (q (q (w 0x103c0588527081a 0x9a412d903f0656 0x2e1a10fc3630d32 0x1bdc83187210cea) (w 0x24c48628eb90892 0xc4e0de88f31176 0x200c07a82d11d69 0xa6c73989a30132)) (q (w 0x22b485a8e2911e2 0x12a40de84b3060a 0xa4434c803d0be6 0xdbc2fa821f1892) (w 0x39c06f8dbd06c6 0xf434c831300ae 0x39c7dc8dbd043e 0x3d602b85f501be))) (q (q (w 0xa342a58dcb1d69 0x22c42f9869904d2 0x462146c5f51c82 0xf47318291860a) (w 0x6f41b1828d05a3 0x3d444c891103fa 0xae207ac0e700ae 0xa44488428d84d2)) (q (w 0x3d2148ce6303fa 0x1a6418940f586a6 0x14d42d843139f72 0x253409580e50586) (w 0x28c0538945138e 0x1f9c08c872b0e62 0x23ac456884f216a 0x12cc25e830512fe)))) (q (q (q (w 0xf4189832b837a 0xdb41b78fb9043e 0x1a645f4421f80ae 0x7f448882d106a7) (w 0x37c07381bd043e 0x1a0c612826f08d6 0x3d602b80f50d2e 0x39c07a8dbd1131)) (q (w 0xc4c25c832a81eb 0xa3401e82911f72 0x3d42a380e7037a 0x3d607a804300ae) (w 0x4a485981f114a1 0x103c04c80b10a4e 0x9a412d80290bca 0x8744e441f18d32))) (q (q (w 0x2b445988bb0fc2 0x1e7c34c81e2843f 0x87c75c86fb0ea2 0x240a0f1c0ad06de) (w 0x23ca0f1c1e30f3e 0x29820f1c1e30f3e 0x1d544a8897712fe 0x257a10fc0ad202a)) (q (w 0x25144e38b2101ca 0x1cac39880a3014e 0x1f9c182897f0232 0x87c479884f216a) (w 0x2fe4137840508d6 0x17242f386970d06 0xdbc61281bd03c6 0x7f434c805083c7))))))) (q (q (q (q (q (q (w 0x7c401e81e300a3 0x2cd20f1c1bd06c6 0x25fc0de8e1d218a 0x14bc4af877312a2) (w 0x78c146803d00a2 0xcec0804051837a 0xb0c07b8a2109e2 0x15cc29a825f01ca)) (q (w 0x2940548241047e 0x406299821d0a62 0x11c20abc15710b5 0x1d44237841f0d32) (w 0x305c37d85710ae6 0xa9c17841e3929a 0x14ac07c85db1086 0x2a40f18129067e))) (q (q (w 0xc440ab8099014a 0x1f7c1ba840b18c2 0x8762fa88410202 0x9c210fc2a90949) (w 0x1d9c09489df0d32 0x226c10e895f12c6 0x1444478e2b112e 0x8fe028888e843b)) (q (w 0xcfc29380f91b51 0x78c4b140f98252 0x55c05280a901f2 0x225c34b8e87029e) (w 0xc5c15a40a59082 0x226c052824f04c6 0x228c10e823f1c56 0x15c06f80f500a2)))) (q (q (q (w 0x3d4028889501ce 0x29602b80e701be 0x2b444b8347111d 0xf41828699112a) (w 0x1444518899014a 0x15c07380df01ea 0x37c07a80510086 0x4262028c05701ce)) (q (w 0x22ec1d383db213e 0xf62052c4b31272 0x430c06fc3a701e6 0x29407ac8ad11ee) (w 0x3ecc01e40a59f72 0x24541d383db07b2 0x3e645888e911f2 0x28841b7844b0fc1))) (q (q (w 0x211445986551836 0x303c18583dc82af 0xebc4228157084e 0xd8c10f415787b2) (w 0x2f7417c88b905de 0x9a42f385f50caa 0x104404c8b9483c7 0x26b4523825b080a)) (q (w 0x315c090815703c6 0x1dcc3b6895114d2 0x22fc45d85750b66 0xf6c84f4121915e) (w 0x55e48189390806 0x8764b184291669 0x874080836f0fed 0x5e41ed892510de))))) (q (q (q (q (w 0xc144aa8eb8843b 0x71a10ec21d007a 0x5d41b881770152 0x2a473d8a8c8153) (w 0x214c1b787e90896 0x10841fa421f91f6 0xc142279015166e 0x16cc1f4821f007a)) (q (w 0x251451a89c712be 0xe9c1ec872b0e62 0x87442988fb120e 0x239a090c12102ae) (w 0x3e4052812101ea 0x149c4ef8bfc814b 0x16cc09480430ece 0x225c0bc857501f6))) (q (q (w 0x22646de888f114e 0x39c02b8051014a 0x29628988ac80a3 0x1dfc0da878700bd) (w 0xa2c37b85710ce2 0x39e224894d164a 0x14ac06e81ff0835 0x2d1c056852f007a)) (q (w 0x37622481791eee 0x1dfc7de867100bd 0x3dc0e1405f9472 0x97c3c3805f0dee) (w 0x4a406e8571036a 0x245c42f87cb01ce 0x12d40bc864d1252 0x17e25484ab095e)))) (q (q (q (w 0x1b434283c70d75 0xc7c76e8bb708f2 0x2b440981ad007a 0x15bc2bb87cb0132) (w 0x11247da901310b6 0x23bc02f81791252 0x15c3538699116e 0x24bc2ba80de80bf)) (q (w 0x17e028805f116e 0x17e02f805111fd 0x24aa06ec699125d 0x37e75c89451bde) (w 0x15d44958c2f09d1 0x23bc45b80dd074e 0x3ef40948dce81cf 0x3d64a289df129a))) (q (q (w 0x107420d87b917f1 0x3c6c297810108de 0x15c42b980f50ece 0x217c25984491f6a) (w 0x5e44958929122e 0x11242ba8fb481eb 0x24a407a892f0966 0x23bc02b88b71256)) (q (w 0x37c47740f583fe 0x39c45b80f5007a 0x14447f805f00a2 0x25dc5e481c680bf) (w 0x37e3b38a350ee6 0x39e43a8edd0a1d 0x17e02f80511219 0x14602f8051113d)))))) (q (q (q (q (q (w 0x17e30585430789 0x117c1e6868b0a4d 0x1d546c180f59f5a 0xd6c81184a9202a) (w 0x334c34d83630a32 0x10144d6803d06da 0x3de2f6825b0bba 0x3e634f8057115a)) (q (w 0x40ea07dc69f00a1 0x26b481f81e3080a 0xc145df8f4e8203 0x406080803d0243) (w 0x1dc200856f0ad9 0x1ec54b85e7081e 0x9a44d6903f1492 0x40404c8f3d007a))) (q (q (w 0x22e412d869b117e 0x22b402b81bd01f6 0x14407c80a51176 0x14434f80f680ef) (w 0xd6c07a40a580ae 0x3de38a82f908c6 0x26b412e803d0536 0x1a7c12d88f119a6)) (q (w 0x17b434d88f7074e 0x1dc02b8051014a 0x33a421b8816814b 0x4062a1859081f3) (w 0x30ba0abc69b00a1 0x15bc1fd84e9040a 0x15b404c807a82f3 0xbe40c583fb1362)))) (q (q (q (w 0x22c6d38129102e 0x28ec3a08c3b074e 0x22e13485f301aa 0x14bc3aa86ff0a4d) (w 0x6b62598b950926 0x264524807b1e0d 0x103c0458179035a 0x9a40ff903f080a)) (q (w 0x1ee02b85f304b6 0x22e0de83fb01f1 0x30f207cc1bd01f1 0x35606a8235081a) (w 0x191416a825501d5 0x15b42798f990916 0x20c0c580f100ea 0x1792041c00700a6))) (q (q (w 0x10fc76240eb881e 0x406c2b680eb04ba 0x62c1b787f30106 0x22c07c80d500aa) (w 0xe9c54982f91bce 0x219c48e8a3b1e86 0x15c2f9825b06da 0x3ec03d803d015a)) (q (w 0x14403b80a502ae 0x20c259879e8107 0x1442f3807b007a 0x3ec0ab80a500ee) (w 0x10fc8038eda80f7 0x24e406a87f300aa 0x1d8a041c867123a 0x405478d84050a5e))))) (q (q (q (q (w 0xc144a987550ee6 0xf41b780830966 0x3ec03d825b135a 0x1dc028805702ae) (w 0x19fc16f407b814a 0x1ab45ee90c90afa 0x1e9453485e71e32 0xf4396872f135a)) (q (w 0xe9c211862107b2 0x96c478869b11ee 0x213c47988eb0d3e 0x1dc02880a500f6) (w 0x204c531843680ef 0x1b41c8407b837a 0x1f2c39e8c27063e 0x2acc09481ed0107))) (q (q (w 0x22e2b78ded0aca 0x296279853916d1 0x6dc0d983551f35 0x116c0c580890ada) (w 0x20c13780d7045a 0x313a044c73d014a 0x27c03d40d58a86 0x2940de80890106)) (q (w 0x7fc1b7808b00ae 0x1a6c06a8c9f116e 0x20e02b805100ee 0x36046c883631c6d) (w 0x3b9454987cb05f2 0x24a4497829b074e 0x2b406a80a50d3e 0x22dc02b8083007a)))) (q (q (q (w 0x20e02880770d36 0x3ccc4a2872b02c5 0xa9c1b1850e8113 0xbe40588edd05e6) (w 0x1884623881d0f96 0x12cc34d892f074e 0x1cf434f89291256 0x22dc02b8c9f03fe)) (q (w 0x22e041807700a2 0x13a40ba846d08a5 0x7144c68cef0e96 0x257451a844f0ee6) (w 0xc146b98953128a 0x217c045803d015a 0x20c45b85551256 0x1dc477805100ee))) (q (q (w 0x336c0ae866480ef 0x20e2b783fb0bee 0x26b4045c69f04b5 0x4a407a40b18bda) (w 0x97417c8ec508c6 0x96c14d8cd31526 0xf4731869f121e 0x1a6c48a83a70162)) (q (w 0x22c402b8051037a 0x288424f40b180ee 0x19f433f8bdd0ca2 0x2544d686ad0bce) (w 0x215c34f890f04b6 0x1cb43d288e91212 0xe9c1ec872f14d2 0x22c4028869b122a)))))))) (q (q (q (q (q (q (q (w 0x35e03b80b11222 0xc144c6869f121d 0x257406b803d1cc6 0x24541d383d90e56) (w 0x6f405889110d36 0x243403b88b100a2 0x96c0e6407780ee 0x38cc6bb40b18d32)) (q (w 0x183c0268e8706ea 0x35da06bc5ed0086 0xe9c33d80f982c2 0x10c4538b7f009a) (w 0x3ec34f896881f7 0x227c44780570d36 0x35ca0aec07700a2 0xa0b0c30d034e))) (q (q (w 0x189c27484270afa 0x2dac06f8067145e 0xe9c056879f060a 0x534091846482c7) (w 0x13cc293856d1946 0x1e52091c3fb04de 0x2be42f3848706ca 0x704040812307fa)) (q (w 0x30147e4869f1142 0x1eec0b1803d0116 0x229c4518dbd02c2 0x225444788410086) (w 0x1dc0ab815d00a2 0x1dc44f81bd00ae 0x16ec5c684ca80a3 0x19b4107408b844e)))) (q (q (q (w 0xe22091cbb50af6 0x164c71a82cd1996 0x13b42028123114e 0x225c2ff85270a56) (w 0x1444781351002 0xe246cc8f6c82af 0x38d41668ccb16de 0x1e942ac88a70b26)) (q (w 0x2d1437b87211472 0x200461281570252 0x4d42ff8897111e 0x22820abc6b5000a) (w 0x216c302815d8d3e 0x1ab42b78b6f0952 0xeac33683ef0d5e 0x4d4400816b1d46))) (q (q (w 0x1014665849282c3 0x149c295856f1ff2 0x58433681290d5e 0x1a6c4538ea30756) (w 0x1bdc37d87a50ea2 0x5ac3dd87e50eb6 0x225444788010116 0x1ad40ab81350bfe)) (q (w 0x33547dc408b800a 0x3a6445141578b6a 0x10c4538ff90aea 0x1e64238416189da) (w 0x38d434c8897052a 0x14ac276840502c2 0x10c44a88970a4e 0x30243dd4161800a))))) (q (q (q (q (w 0x12a46de84b50bda 0x381a0b1c005112a 0x5d600286991cd6 0xf405686991c91) (w 0x15dc400854f02ea 0x1d440b1810f182e 0x584094894d0df6 0x38ac44786b506f2)) (q (w 0x1444c8897112a 0x11d2087c08b037a 0x586293852b09e6 0x1e2c18d81a70f75) (w 0x3b4c2ed84871b4e 0x228457088a70bce 0x5d6002869f0d36 0x2b8445080d9114d))) (q (q (w 0x28d43c5869f0d36 0x210c0ba803d202a 0x149c1fe840509f2 0x225460a81610a56) (w 0x4a406cc163000a 0x226435a8043021e 0x305a0bac0050116 0x6e20bcc16b0b06)) (q (w 0x40c0118ca308fa 0x153c1fd82591086 0x30140bc88010102 0x1a6c12d8125114e) (w 0x58c44781bd0d3e 0x206002804306f2 0x53c20480150299 0xa5c23784f90e86)))) (q (q (q (w 0x101420f846d0a46 0x1d4427f90150922 0x37c37d85b30b6a 0x20401e8dc31db6) (w 0x225408781bd01b2 0x1ad40b180431136 0x5d4002808b1132 0x20611e8280802b)) (q (w 0x22e28185391c41 0x1406cc0430a05 0x407c0404015802a 0x11ec2a94081802e) (w 0x299459f850508ce 0x179c76141038a06 0xb8c66f908f04ba 0x22ec66287bd021f))) (q (q (w 0x16f458084e4824b 0xd840058014829f 0x22fc73f88ba802b 0x227a0b1c8af0f7a) (w 0x5e6002817581b2 0x18520c5ce6d174d 0xde42f68f2b06e6 0x34dc09988428367)) (q (w 0x20041b9813386f6 0x1b3c4ef87a50ab2 0x1dcc3b387690316 0x15d445284e906f2) (w 0x1a64453869f112e 0x544108895111e 0x5e400288991146 0x227c0d988a48317)))))) (q (q (q (q (q (w 0x62e0c580050367 0xc1c66190030559 0x28043dd83e5007a 0xde4630888b0786) (w 0x228c6de88a506e6 0x59c44a8899111e 0x5e40c58e3d000a 0x30c40994167800a)) (q (w 0x227c452837906e6 0x544108899054a 0x229c02181790316 0x140d9800502ce) (w 0x59e6dc808a8267 0x13720c5c5490b75 0x6ce1e984db139e 0xf20dac2a90079))) (q (q (w 0x99c01e41bd8562 0x32e065803c8383 0xf20e1c26b0079 0xb6c06940c7818e) (w 0x33e16d80ce81a7 0xf20e6c2ef0079 0xc6401e41e385ea 0x83e16d82b683db)) (q (w 0xf210ec2db065d 0xabc01e421f85ee 0x8fe134803c844f 0xf205dc0bb0079) (w 0xbac01e424185da 0x316062803c849f 0xf2066c0cd0079 0xc5c01e425985d2)))) (q (q (q (w 0x98e188803c84bf 0xf2133c2db0665 0xb6c541426985ce 0x9c6340803c84d7) (w 0x9ea140c2db1685 0xb6c65f427b85b6 0xa3616d8aee8517 0x2ac2148cca50079)) (q (w 0xb6c65e429585b6 0xa9e68c803c852f 0xf2154cbcb0079 0x35c401e42af92f6) (w 0xad6689803c8563 0xf215bcda70079 0x28ac01e42d18882 0xb7e6f1803c85ab))) (q (q (w 0xf2173cdfd0079 0x265401e42e99492 0xbb64d6803c85d7 0xf2177c2db1c71) (w 0x3d2401e42f19b42 0xbd616d83b485e7 0x2bc217bc2db199d 0x326c01e430785b6)) (q (w 0xc46218803c8617 0x20f2164c2c90079 0x339c01e431385b6 0xc6616d8f10862f) (w 0xf218dc2db1ef5 0x363401e431f931e 0xcbe7e4803c8657 0xf2199c2db0c61))))) (q (q (q (q (w 0x13ac01e433f9fc6 0xd5616d9024868f 0xf21b0c50f0079 0x68c01e43658ace) (w 0xdc62ec803c8347 0xf21bac5c70079 0x295c01e433d867a 0xe46767803c8713)) (q (w 0xf213ac2db04e9 0x175401e43ab9ad6 0xed67ee803c875f 0x16da1e1cc810079) (w 0x31ac01e43c785b6 0xf6e2e1803c87a7 0xf21f2cddd0079 0x400401e43ef9cfa))) (q (q (w 0x2de05b803c87eb 0x24f21fdce2d0079 0x340c01e440b85b6 0x1046330803c881b) (w 0xf2026c04d0079 0x1c9401e41bb8376 0x107e4fb803c883b 0xf2213ce790079)) (q (w 0x98401e41cf839e 0xfce16d83f284c3 0xf202dc05b0079 0xa2401e4225844a) (w 0xa6014803c8513 0xf2214ccfb0079 0x91401e44319de6 0x40616d8100848b)))) (q (q (q (w 0xf216dc3530079 0x86401e41f183e2 0x39e073803c8433 0xf21a9cdf90079) (w 0x7fc01e436986d2 0x35e06b803c83ff 0xf207dc0fb0079 0x140ae403d882a)) (q (w 0x1d9c694876882bb 0x225425a85b30ee6 0x15dc34c88a702f2 0x223c450815d112e) (w 0x1eec10488011132 0x208404281330426 0x8920aec005002a 0x96c18788a505de))) (q (q (w 0x229c152889f1856 0x57430182090d36 0x214099821302f2 0x1444c80151042) (w 0x15dc5b88d7e844b 0x12d4112889702de 0x1eec0ae8179112a 0x4cc10482131002)) (q (w 0x223c04288211132 0x48a099c015000a 0x225c453812397be 0x1b74630415d8d32) (w 0xde4002837b06e6 0x826091889682df 0x5bc45382bf0996 0x20041878f810b7e))))))) (q (q (q (q (q (q (w 0x1ad40028217026a 0x54099888f1042 0x137c3e54015800a 0xf343dc826e8267) (w 0x8842e9416f9b72 0x16ec15f8e0a8443 0x1ba112c53f1cb6 0x198a037c1db0932)) (q (w 0x18cc261845705e6 0xbce38f8eba857f 0xf3462780a504dd 0xc3e04c8166814b) (w 0x208a1bdc2cd0b71 0x5445488b100a2 0x6460c882d4882b 0x12600a80490829))) (q (q (w 0x149a21bc5750859 0x4e62a381391ff2 0x10fe00a806f1ab9 0x3c9a220c5550559) (w 0x85428e806309aa 0x111e2a3850280c7 0x169a177c60f05dd 0x7443ab444d8416)) (q (w 0x137c046848488a7 0x117e2c790a288b7 0x118623384f7092d 0x8f611e823719a5) (w 0xf9c15382510511 0x81c0be84270382 0xb5406681d7002a 0x5402b883884a3)))) (q (q (q (w 0x94613082508513 0x2294130c14906d1 0xa9e4968289019a 0x26461c81b51741) (w 0xd8c84c80f30022 0x23fc39e83a70aea 0x22dc466892f1066 0xdc34c836d002a)) (q (w 0xa9c34c83110d3e 0x8ba16ac90d113e 0x9441b7836301ce 0x33444f814903ae) (w 0x39e153801505aa 0x8b42d7826305cd 0xff41ff8093178a 0x36e40b7836f00a6))) (q (q (w 0xd8c1b68037002a 0x27a2049c3c90d36 0x26416487cb17ae 0x8ac409857700f6) (w 0x24344198e370126 0x24ac14988b7119a 0xdc00a8363055a 0x24e153889f06da)) (q (w 0x3bc2548c470f95 0x14e41e684550946 0xdc00b829105ae 0x233445b892f0d4a) (w 0x259c62340ef802a 0x2434077813b0f96 0x24ac45b88cd125e 0xa9c00a80931252))))) (q (q (q (q (w 0xb9a049c89f01ce 0x8bc13185af0122 0x75c12883fd00a6 0x5240b7836f1b72) (w 0xd8c1b08037002a 0x3be34d836d019a 0x5c16f81910521 0x3bc3528191819a)) (q (w 0x39c44f80370126 0x6ec1ba4093854e 0x3be0798c3881cf 0x168a0ddc0d90125) (w 0xdb417481e306c6 0xa0c1ed422b847e 0x24c0dd823f006e 0x8fc0a94251854e))) (q (q (w 0x8fc12881528507 0x22a049c0930376 0x30a0a9c6e107ee 0x228c00a87bb097e) (w 0x24e00580928377 0x14fc6dc900f0eb1 0x1a7c188873d04a3 0x227c122892d0d32)) (q (w 0xf8c07342458126 0x128c62283c120e2 0x24c1b185cf06c2 0x13e458a40e7848a) (w 0x5c14882938286 0x9141a580e70d4a 0xdea073c09306da 0xa4629f8db90b9e)))) (q (q (q (w 0xa9e49680930d36 0x1a9414980c50e79 0x24c49680e7054e 0x39e122889f0696) (w 0x39a049c093020a 0x334130424581b2 0xa9e12d845084c3 0x39c12280930505)) (q (w 0x10c85280fa8127 0x24c448888f114a 0x39e44f8015091a 0x3541e6900f04dd) (w 0xa0e1b18346848b 0x212c4f3900910a9 0x26401b824505a2 0x39c0498015018a))) (q (q (w 0x1a7c15f8699116e 0x39c144836d0506 0xd8c28c42bf8126 0xd8c1b041fb83f6) (w 0xce429c84c308a6 0xce404942c98126 0x1a5432f42d18512 0xb4416ac63b0986)) (q (w 0xa240498015058e 0xd2c39e42d1891a 0xafc16886a5002e 0x114c26442bf81ce) (w 0xafc12283fd0986 0x24c14482d106da 0xb2485242bf81ce 0xdb40c882830d4a)))))) (q (q (q (q (q (w 0xafc066892d006e 0x3360738093091a 0x33407382610511 0x96c0e890288323) (w 0xd8c1b68cd30c2a 0x33411f80930322 0xa2a049c00b01ce 0x5244cb828d0222)) (q (w 0x39e00a831c819b 0x28f442c8afb1019 0x254c44287d08323 0x105c28180bd0a5e) (w 0x234c49b83051226 0x24b40498015114a 0x36449642618512 0x25c1a7811e8507))) (q (q (w 0xfb41178adb070a 0x9940e98b7902ca 0x17ec2f7811308ce 0x2cfc28284bb0c52) (w 0x5420985030292 0x1a7c144892d0d32 0xafe3af8dd2812f 0x25e13080970505)) (q (w 0x13d40898ca110f9 0x2fec0af852d0bf6 0x104c2818149050a 0x2294496809704b6) (w 0x41449640978512 0xe944d14105812e 0x3df440c81e105f2 0x96c5fd815f0582)))) (q (q (q (w 0x41479c8419099a 0x25c45e88a511a6 0xa244968093002a 0x429418d40978016) (w 0x41644f804304b6 0x149a130c0151199 0x15d4077428385ee 0x24ac18288ff125e)) (q (w 0x20cc48680930d3e 0x3be45b82610d32 0x2cc4a9877302c5 0x5445488bb060a) (w 0x12a420141638126 0x59c209809916f2 0x231c46a88c50dc2 0x25c00a88a9104a))) (q (q (w 0xb0634f869901de 0x115c0b1850b019d 0x24c45886e102ce 0x3bc04b8175006e) (w 0x8120b1c69f0d32 0x4a44d883a1036e 0x8b400680710bf6 0x142c15e8483019e)) (q (w 0x264370845716f2 0xc1422381670826 0x5d401b8093002a 0x1a7c34c80ef012e) (w 0xc3c84c41678582 0x244449c8903074e 0x1a64077809702ce 0x59e0b182c10d3e))))) (q (q (q (q (w 0x20ec1828127080d 0x59c41b882d1056 0x1a6434f82c102c6 0xa44077c0ef0126) (w 0x1f2a093c69f012e 0xe9c5b7894b099e 0x261c49789611c16 0x98445b80970a7e)) (q (w 0x3bc049869f024e 0x1c6404b41279066 0x3be00580ef024e 0x1be21f806f0f65) (w 0x1104093c9d71251 0x8d4077809304c2 0x5c0ba8097006e 0x2d242ce85b482c7))) (q (q (w 0x4ac07286750586 0x1c7c4e3894d170e 0x25fc3958731128a 0x1fbc23580a70146) (w 0x243447f89611c9a 0xdbc0b7885f122e 0x24ac49483050536 0x24c0778175012e)) (q (w 0x20cc0b18261116e 0x984093892a81cb 0x39607280ef0126 0x2a4205cc9c70171) (w 0xecc12e81c51306 0x54c0af8cb90132 0x22a404b809304b6 0x3bc0ba8015119e)))) (q (q (q (w 0x23c0dc412781ca 0x16c41d080cf0ade 0xf64370800d0212 0x17ec59f8d3103fa) (w 0x71c0b481290102 0x1bf44e3872b038a 0x264191871b12ba 0x32e4045852f04ba)) (q (w 0xdc12d8b7d0a06 0x3940938093012e 0x2162045c17501de 0x3cdc35d40cf8e72) (w 0x1e3c1d084a90c3e 0x1a3c04c87151432 0x57c12e85e70a5e 0x32e4312850302a6))) (q (q (w 0xa6c41d830504b6 0x20dc41688350846 0x22c411882f104a 0x5d404b801501ca) (w 0xa42045c09301de 0x1c6404580970882 0x24aa072c08b012e 0x3be04580970e32)) (q (w 0xdc00b82930e79 0x426045809702ea 0x25143958c39125d 0x2c540948f86824f) (w 0x2b9c5b78509099e 0x14fc4c38e0b0eb2 0xc1409380970126 0x24c45b810904c2))))))))) (q (q (q (q (q (q (q (q (w 0x1c6407780e50116 0x25a072c08b012e 0x2c072808b0afe 0xbcc16e8c388117) (w 0x23fc2ba909901e6 0x9841d38961121a 0x24c34f88b701ba 0xb1c16a833881bb)) (q (w 0x25c045848d002a 0x1ec041802281cb 0x130c22a84a30132 0x24bc466873d048a) (w 0xdc00a8017116e 0x394045809702ea 0xe9c179838e8047 0x22dc49789610536))) (q (q (w 0x39401182611252 0x1aea011c09301ba 0x18f48118ecd190a 0x334c1b6807b8a32) (w 0x17a40aa869904b6 0x123416383630d36 0x1bc401140838bda 0x1bc4419808b012e)) (q (w 0x313a011c08b012e 0x123429f85d10b0a 0x38c10e40dd899a 0x48c0ad881281cb) (w 0x23fc497853f01aa 0x3742668291116e 0x25c0ba808b0046 0x2e7c072864681df)))) (q (q (q (w 0x2d04221825b1cae 0x41040278b230106 0x5d400a80ef0bda 0x8c26680970126) (w 0xdbc19040238116 0x8c04b8175002a 0x25c00a802300de 0x14bc3b985b48047)) (q (w 0x2f4086895312ce 0x524066828b051a 0x24ac48688cd060a 0xdc0118093002a) (w 0x364027c097113e 0x29dc05c871a80df 0x17bc02e825d0816 0x330429780991bce))) (q (q (w 0x54c0408629167e 0x5420985030292 0xdc011804f0126 0x350a027c09700de) (w 0x10c852406f84b6 0x1962040c097091a 0x20444f88a7086e 0x223c00a8891012e)) (q (w 0x24c2468899020a 0x1712040c097009e 0x130c63486630666 0x2f412284570c66) (w 0x1bc40a480cd0516 0x1a6401b8093002a 0x20402780970046 0x8bc29d826a8107))))) (q (q (q (q (w 0xc1c083811103ce 0xa3417b81af017a 0xdbc29c80cd0516 0xdc04980150292) (w 0x8c04b848d214a 0x1ea045c04f0102 0x334c1b6836302aa 0x17a412d808b0bda)) (q (w 0x13c24690a50d36 0x1ee04180970102 0x91424e8595045d 0x34fc17b80bd10fa) (w 0x5241b780cd1676 0x8c01b8093002a 0x2043528017012e 0x22e041807b009e))) (q (q (w 0x2f480c90230439 0x8dc3058df108c2 0xdb43b58b7d1b3a 0x1a9400b808b19a6) (w 0xdc049801504b6 0x25c011804f0102 0xa0a027c07b0106 0x227c01b853f0292)) (q (w 0x13c01180970126 0x2c04b804f0e32 0x13e02888988047 0x8c00a88911042) (w 0x540e488cc80a3 0x1a7c6c5407b80a2 0x1cc44e384e90103 0x20b441d83a707b2)))) (q (q (q (w 0x105403b8829106e 0x14434c8023002a 0x100c1dc407b80f6 0x33cc34c88d50107) (w 0x5441288c70e1e 0x22e011807b0092 0x20ec60f869f1055 0x20b425983050d32)) (q (w 0x22c03b8829106e 0x1ec00a804900a2 0x546b0407b8046 0x24e2f981008117) (w 0x230c1d98f3f1189 0x56204bc0150046 0x1b240e3867f0752 0x37c1f440b982ee))) (q (q (w 0x2ee205ec52f0896 0x2e405e406780ce 0x312406787e300aa 0x19c29782d706de) (w 0x18844be830105fa 0x233404b869b11aa 0x1c3c02b808b19e6 0x209446188c7119e)) (q (w 0x5442488c911a2 0x8c03d841500a2 0x149c64e82f080ab 0x2d9c30f8d4080af) (w 0x34142248e710d22 0x179c156869b080a 0xb6c22e8c0506c6 0x20d441b88291066)))))) (q (q (q (q (q (w 0x1dc416883906da 0x14400a802300aa 0x15a045c07b04b6 0x15e11f81ff01d6) (w 0x8fc17682b70d2a 0xe9c40e82f91066 0x20e4045883b1ac6 0x20a4259841504b6)) (q (w 0x15403b8837105a 0x14400a802300f6 0x14cc001879e8117 0x188c2f081f30a62) (w 0x20ac6998a79080a 0x1f5c1b3825d0d36 0xdbc4ae8a350efa 0x20e441d88331ae6))) (q (q (w 0x22c14d83050846 0x20dc41688350966 0x15403b882f1052 0x5412d8051082a) (w 0x2242028c02300f6 0x23d202ac0151ac2 0x1742978405172a 0x30ec04c85270a5a)) (q (w 0x52411f83690bde 0x1444528023125a 0x1eec012880080f7 0x225c60f830d0246) (w 0x223c34c869f114e 0x14d451a8bce8117 0xc34299827f1ae6 0x29fc3dd87df1d0e)))) (q (q (q (w 0x1124400802517c6 0x226c4478015077e 0x10c6188023112a 0x6ec01282a48173) (w 0x2f60288023114e 0x1eec743830d17a1 0x20040128be314fe 0x2f415683bf0172)) (q (w 0x5444f8c310656 0x2254021888f00f6 0x36f404588a104b6 0x14402a88a30046) (w 0x106c1fc8af88117 0x2e634c81490a56 0x2e42978c2f1e35 0x23bc45b892f074e))) (q (q (w 0xdb402a80230bfa 0x5240ff807b0d32 0x27ca05cc08b00a2 0xbe445688f7183e) (w 0x14bc20281cd172a 0x1a7c293852d036a 0x10c42f780990856 0x2e411f822b01fe)) (q (w 0x1a641b680550046 0x22c028814900f6 0x2ec11588ee8173 0x8c05c84b31bca) (w 0x2e6045807b00a2 0x28d41f58f2d1ae5 0x3361df8d331026 0x264066804b18ed))))) (q (q (q (q (w 0x323c2248113132e 0x12e0a48ab311fe 0x52464f8b3b0821 0x24a402588b6819b) (w 0x265c05d8de511de 0x17bc0668c8f0226 0x8c05c80551566 0x22c028814903fe)) (q (w 0xbb407583488097 0x1440a4804b047e 0x2e412d807b0116 0x8fc0668c8e8097) (w 0x8c0ff81491876 0x22c025805d00ab 0x107c489404b80a2 0x144025889900aa))) (q (q (w 0x229c60f86588097 0x36f4182888f0d32 0x5444888a30046 0xefc156407b8096) (w 0xc43dd80251002 0x1ec71f88a1017a 0x1444478d7312ba 0x8c0258305112a)) (q (w 0xc645180151122 0x24ec60f869f1209 0x30ea03dc8bd0d32 0xb8412e80991a2e) (w 0x257403d8f3920de 0x234c25983051ae6 0x8c025801511ea 0x1ee01880510292)))) (q (q (q (w 0x67c6f38ee713a5 0x23141df8449100a 0x1a6446780e70d36 0x8c38788c31152) (w 0x3b9c648408b802a 0x67c4fe8c3b1bce 0x13a4402877307e6 0x230c45485750246)) (q (w 0x1efa05cc0150046 0x233c0e586e9033e 0x235405c88c50d3e 0x22a4461870f0116) (w 0x524011804b002a 0x7da045c03100a2 0x60c1718f1b149a 0x33040b4895d0a5e))) (q (q (w 0x265c6b9825d0a56 0x23bc45b8c3b006a 0x8c1aa828b052a 0x6a205cc3050292) (w 0x68427f84730d52 0x16d42d9865300b2 0x37947a2822f145e 0x5461d8d4904ba)) (q (w 0xdbc21d81d30aaa 0x254c3ca87730d3e 0x2cec4cb869b0132 0x14405c8c3f0292) (w 0xc4011808b060a 0x28ba02cc07b0096 0x1641f9820517da 0x1a7c12d90c90bce))))))) (q (q (q (q (q (q (w 0x2644a987950d36 0xc1400a8b3b132e 0x8c04580b9187e 0x16601880510096) (w 0x1ee01188811159 0x13a469985771029 0x41bc0bf807b0966 0x257451a89c7132e)) (q (w 0x26a439587310132 0x97420282ad12fe 0x52461d82731982 0x268a05ec699187e) (w 0x22b4780807b1006 0x272203dc023002a 0x52408985270a5e 0x33e839883e819b))) (q (q (w 0x3344a987550ee6 0x2f41f9807b0966 0xc140a480230d32 0x3364a987f0817b) (w 0x13a42768fbf1159 0x14bc4ef89c70a4e 0x39744ed872b0e62 0x8c00a8a6b040a)) (q (w 0x33486140e5860a 0x10144cb8099142e 0x379468e825d02fe 0xfac61d82731982) (w 0x16405e80e507e6 0x22c18280b9187e 0x8c02580150292 0x254a02cc0510062)))) (q (q (q (w 0x24da045cd491bce 0x16449540b980b2 0x379c1298938817b 0x265c04c8d490d36) (w 0x22ec00a88d11676 0x276407840e580ba 0x26144c0806b1ba6 0x2aac6a483eb132e)) (q (w 0x1ae02e88d105f2 0x23cc6f28abf0199 0x1d7c29984fc81df 0x28bc6e98be70156) (w 0x261440b898102d2 0x3bc6a483eb132e 0xdbc3f9802700d6 0x3944818cc1080a))) (q (q (w 0x2f461f8ac70e82 0x12c0a48c3b04ba 0x54468891d10ce 0x23cc028805d1176) (w 0xc405c80590046 0xe9c6568a92804f 0x265c04c869b122a 0x5446388b1152a)) (q (w 0x28406640319132 0xc144748de50f8e 0x1a6448740599222 0x48c4d189150536) (w 0x23e440681df074a 0x3304202805880d7 0xc403583f307d6 0x22c40a4890d187e))))) (q (q (q (q (w 0xc1402888990046 0x9c4888015118e 0x2e6411d40278096 0xc61b480ff018e) (w 0x12e0ca80af03b1 0x106c217900b15f1 0x2c542fe852b09e6 0x95c3e540518a7e)) (q (w 0x298c5268bc280b3 0x54466883304ae 0x3f543e5406b804e 0x20cc46688ef00d6) (w 0xdb400a80510252 0x8c496889f03fe 0x293415f4051804e 0x2dbc2b785a11f42))) (q (q (w 0x13d46c2842f15f2 0x17f4647852b09da 0x9c29f8023162a 0x23fc45b8015119a) (w 0x204c5d480588157 0x1f2a02cc123074e 0x24a4224806b1756 0x18402c892f0d32)) (q (w 0x25840558129027a 0x233445b88ef11fe 0x540ff80511066 0x9c011889f06da) (w 0x195a028c92b125a 0x41d42de8de107fa 0x82c2c68183029e 0x1ae0a280be80b3)))) (q (q (q (w 0x374c25b89d1107d 0x2c5452687cb0226 0x1540a48f9505d6 0x227c46688ef0a7e) (w 0x24b40118027002a 0x25a028c92b00a2 0x230c3df88cf013e 0x25e0118015104a)) (q (w 0xf942e681450851 0x30a055c20b1f2a 0x3ccc40240b99996 0x54454882519e6) (w 0x69c6f740bd8046 0x12a427984350f96 0xe429f8b6f1d2e 0x24ac4778833119a))) (q (q (w 0x8c0138015125a 0x3a5c5b740bf80a2 0xc1405681188187 0x8c49588ef12c2) (w 0x20cc13080bf00a2 0x32ec77485cc817f 0x30ea063c2151466 0xd546608c8f006a)) (q (w 0x3c72072c0230292 0x2fc0288215060e 0x392078c027113e 0x2fc078805100b2) (w 0x2fe0118027113e 0x8472f82791ab1 0x29a48478cdf0842 0x28bc395872f146a)))))) (q (q (q (q (q (w 0x379c05f8a4d1cba 0x1f2c0508261002a 0x14401188ef01e2 0x365401440219256) (w 0x96c1b181f100ae 0x88410286990572 0x9c1e5823f002a 0x78419640518042)) (q (w 0x206434f8149074a 0x841e582a7117a 0x229401382890156 0x2fe00a88d280af) (w 0x3c606383eb1f1d 0x3c43e88aa1021d 0x28d44ef87a514d2 0x1cb4397895d0e3e))) (q (q (w 0x229449d8c390e56 0x22f401188f5060a 0x12dc80182ca81e3 0x18c49987d11542) (w 0x23d445e80f10d32 0x9c05f83050046 0x24dc14480570042 0x3c634f815c80af)) (q (w 0x58426584d516dd 0x3c444740f3958e 0x328a080c1351002 0x132c0a68b6f09aa) (w 0x1fa082c42501e6 0x2dbc2dd84350d06 0x48c45380e1059a 0xcbc6028105112e)))) (q (q (q (w 0x10c080825b0656 0x8402b8023002a 0x9c09a8801111e 0xe940b58ba90f76) (w 0x4d444a88211002 0x8c00a8891111e 0x6d40e6407f804e 0x251469883b51a0a)) (q (w 0x88402883d90e56 0xa404c836d0796 0x1a7c010823f06c6 0x386013805700fe) (w 0x101439581b10f69 0x148c1ee8a511fbe 0x4a41a98ddf05f2 0x1a7c0708219216e))) (q (q (w 0x2641e58023002a 0x15c29f83630052 0x8403f823f004e 0x211c0c3874681c3) (w 0x8840288d950756 0x841e58057004e 0x3f7c3a687b480a3 0x1441a982f914a2)) (q (w 0x101458a81290286 0xbb422e80eb0bce 0xa404c80e104b6 0x8c00a81ff06c6) (w 0xf2c11f802700ae 0x3cca028c02100fe 0x370c40083a50702 0x224444781351042))))) (q (q (q (q (w 0x235203fc023002a 0x1a7c46281230d32 0x88400a88051152 0x4194538819881c3) (w 0x5ac39080e1119e 0x33cc05e88050dee 0x5445488251186 0x2f6110853f0046)) (q (w 0x208c79e85510231 0x1582070c3050046 0x239c4048fa107c2 0x8c69880ad014e) (w 0x48c34c883a81d7 0x19d4075882b0ff2 0x1c7c4ef838d0676 0x1cac1198299128a))) (q (q (w 0x180c1828e5d1346 0x1a6410240eb879e 0x5434f80e101d6 0x376a070c0bd0442) (w 0x207439589451896 0x12a434d82051cba 0x3cc265812916de 0x14fc0108023002a)) (q (w 0xc1401380570442 0x154483240eb80a2 0x208c79e88af1172 0x3ae448041018046) (w 0x1cac14d8945106a 0x4161828e5d1346 0x205440580ad20c9 0xf3c08283a50ff2)))) (q (q (q (w 0x24c075807b0202 0x2f418280e104b6 0x14fc02880210442 0x290203dc02700ae) (w 0x1dd438081710812 0x337c020803f0bd6 0x1b6c3c580db0076 0x230c3df84b7034e)) (q (w 0x544548849104a 0x260c092403b8046 0x12dc3aa879509b2 0x208c45687bd12a6) (w 0x337400a8de70042 0x62c72d403f8046 0x101430940418a7e 0x2f60118cdd17f2))) (q (q (w 0x20d43e681a711e1 0x28d405e898d0d3e 0x332c6f7894512ba 0x104114865b14b6) (w 0x379c66e803b007e 0x14fc1b7806100f6 0x15c0108023002a 0xee013805100fe)) (q (w 0x26c401fc0990051 0xadc1d3836305f2 0x30ec3a089390252 0x5446883170d36) (w 0x8fc41b80191176 0x15c013803b1146 0xfc83240518042 0x1a6415c893106c6)))))))) (q (q (q (q (q (w 0x240c70e81511272 0x15c010823f00a2 0x5446888a3004e 0x20dc01188f31176) (w 0x4a474d403f8076 0x8840798ce91a12 0x15c0108027002a 0x8c86288371176)) (q (w 0xfc01d869f1e86 0x1c6c37e84d880a3 0x1f3c7218fcf0eaa 0x132c5b784a900a2) (w 0x1a7c7a1825b0126 0x9c02b8021002a 0xec01f883711e6 0x14fc01340518046))) (q (q (w 0x34241ec406180ae 0x1cac00a88d10442 0x23cc45d8eb9128a 0x20dc4818023007e) (w 0x144013803b00ae 0x1a6449c407b80c2 0x1cac03d8de71872 0x3ae483289451262)) (q (w 0x18402889031c3a 0x23cc41b803f218a 0x5401d88d11176 0x2e201dc0270046) (w 0x30140ca84cb07de 0x1a6c12d80551086 0x8c00a869f01da 0x9c02b853f1862)))) (q (q (q (w 0x223a01fc03b0042 0x67402d88010412 0x88403181490282 0x3a1a028c2eb07de) (w 0x96c534832b0356 0xc3465780f10e5e 0x224444787bb1002 0x2c5202dc023002a)) (q (w 0x16c0a4823f0bde 0x14402082110416 0xec0108023007e 0xfe01380570a7e) (w 0x8547e984cb0b75 0x29a40d5829e80a3 0x1cac397895d146a 0x200425b80a1195e))) (q (q (w 0x224444788950f76 0x2b8202dc023002a 0x14ac61d84f31716 0x82c02d8149162a) (w 0x3b40288de70082 0x15c29f8023002a 0xfc010803b004e 0x22441828f9c80a3)) (q (w 0x12a459581490bce 0x18c72d85bb145a 0x14fc01d8015042a 0x18601f802700ae) (w 0x3408980d3132d 0x16c0a48b151bbe 0x1846f380410416 0x14fc618803f00a2))))) (w 0x15c0108023002a 0x1fc03b004e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,472924145463132199),(2,1581239),(5,33),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,1581242),(11,14698537099),(12,131956496031856),(13,14564114590),(16,131956831895584),(17,1695930),(18,10671595665),(19,131956429242400),(20,98967187734574),(22,842273746303631424),(24,8523220008206863581230),(27,136903090692231),(28,75264118786715999409807407),(29,131953878876192),(30,1085497266461089838),(31,131953878507552),(32,9187559536326809485456),(33,1777846),(34,1040451370757537927),(35,1040451371361517703),(36,1008919578712195130),(37,986375739636064395),(38,9187564043225642967086),(39,554659404363948010452384219167),(42,837770146676359214),(43,136355549495328),(44,594279229014937601266664317072),(46,131952066846832),(47,1135044011470151901),(49,139103321710737),(51,2292179709580822508467359341346847),(53,837770146676269102),(54,1941675),(55,1121524965579546771),(59,554659404363948011002140033055),(60,309519165923789312967666040849),(64,9298217482217952354334),(65,39049966908340134111508768357670445070),(66,1490977),(68,2398342459554523226126),(69,71949333525587737330375918928666157088),(70,132503030603822),(73,1121523315976511535),(74,9298240005718076661856),(75,579421831705627409274095796256),(77,1630431714076123171),(82,76171514199764314095206604),(84,8296213653474466247241273599811609),(85,9150598471092081500206),(88,1139547611097522321),(90,7084252369418885275673),(91,136351992373294),(93,87420906364974),(95,16644522048),(96,1085491219952558233),(97,75264118786715449453854926),(98,113809051181102),(99,9150598490884901429393),(101,113809051148334),(102,24181431293143940868603918),(103,58492806533055399737027381877854036000),(105,7600707155339020124207),(106,138555177181385),(107,76473745654668519332560942),(108,15503843510),(110,9187564039927309656247),(111,106695672934762270240792590),(114,8486484160892024119343),(115,1053944571681431595),(116,10588791429714879569951),(118,120411020058771),(119,39881383643373515808757936123632017440),(122,76171514199764861233528982),(123,2810232856299990833318673660322877879234117664),(124,5050916748230161388527877007835168),(125,5111783787106088913445938945966112),(127,1040432131183132718),(129,74962293187205209953534102),(138,264949393471234821048244518918),(140,2398292919958622126094),(141,41376907140272082205924159075878920224),(142,1823976541990764550),(143,66497856869814173953056908),(144,37783101309046965024448544),(145,68725584125981),(152,1841990940500246534),(153,1085493969134690320),(154,15100985501),(156,9298280541963483865241),(157,113809185431598),(165,4612208495362153349152),(169,136904701501582),(170,1085495068377948360),(171,871582331249792817666055667744),(173,1013428677374443677),(175,1040455773435060407),(186,1695926),(187,15089589791725851959306),(188,1695937),(198,707150362641645626),(200,4543735168253469558468882267906076),(207,824246153520488512),(209,1080966727187955758),(210,86745962143575041993080858),(211,124829560228981707861385233),(214,519968972233288001887087616014),(217,132506251952285),(222,129205167022126),(223,4612208486566060326944),(224,100616522227758),(225,127004801294382),(230,96768433111086),(231,12550660142),(232,132503030833198),(238,819742553154920591),(240,1117012564824776731),(241,96768164479022),(242,864778000075456545),(244,8080651302515938771098),(245,102815948431406),(246,132503030800430),(247,8892172917275247042606),(250,127008694198414),(252,1008911880117485601),(253,616566984097025193592073863214),(255,102266863411246),(257,1135043460573380701),(263,1053936882281431087),(269,58337607614449670245531799),(271,93469629595694),(272,136904298438801),(273,1013430876934512797),(274,9298280541413661483168),(275,102815813951534),(280,161630893957126),(283,91819019944070),(284,94018043199622),(286,9187564043220945027206),(287,127005875298350),(288,94019452526638),(290,9298280541961672122515),(291,122105197422654854925770786),(292,92918531571846),(293,95117554827398),(294,99515601338502),(295,97317987409966),(296,5111783786803820758793040782876819),(299,15100780689),(300,97318255845422),(301,1917155),(303,97318121644078),(304,15436562496),(305,97318390079534),(307,1080969475564634159),(308,97318256042030),(309,864788446778097711),(311,14228750536),(312,1058437182568620078),(313,87420973432966),(314,76171219020307545581469743),(315,1085495067303846033),(317,9187523510829667524655),(318,119860660461703),(320,62871780463811778883747887),(322,1117024664487215311),(324,16644522142),(325,69520097640877802478682159),(326,8486326530504804843567),(327,16711991449),(330,69520097640877802478755887),(331,8523413689381266964527),(336,8892366588004559020166),(337,10994736881380184383498),(340,792727003308638254),(343,1058448727910498350),(344,128655344082990),(345,8377382952218088548518203918508046),(346,100617260425262),(349,15436537920),(361,113811735560327),(364,71333560175304735051579531),(365,1139538264577204270),(372,1040432130646196270),(374,1044962122311065646),(375,76473745654668521614262319),(378,1035930730914537519),(388,6774919089568719059797132448415758),(389,1085468126920122414),(393,8486344547652093501487),(394,614085967080020912123780710544),(396,69822218311739173887852591),(397,623997044324487282064853745711),(399,554655171905959127009297874990),(400,1008911880251703329),(403,68009899709672679297040544),(404,1085491219147530400),(405,1121523315976249390),(406,4685689749835030899639020742246426),(407,127008760717358),(408,1013423729303707798),(410,75264377086174523364401216),(414,72844680538322124657705006),(415,6752310065730753216558),(418,116010692018355),(426,1035941176275001391),(431,14942272545964605792262),(434,6973711529760827613230),(440,1085496714423525422),(443,132506252378321),(446,136900741783705),(447,1049458574442004681),(452,842269897073451054),(453,67706930258886040453578785),(456,7637758284318683316270),(459,824246153520504977),(460,9187577558973267321032),(465,7600770207383070752783),(471,1085466478256726062),(480,136904298930380),(481,1040455770146414638),(482,9298280541963484373208),(483,5030616993862445045968391117332506),(485,127005874454574),(489,1085458779393343534),(490,7362824205291480153206371719323709),(491,1085491220020101280),(495,594281947732747471301391278111),(500,12987070831176561827872),(504,623996742093032377857737351310),(505,7600882804521855770671),(506,8523238035799512604718),(509,1085496714423746606),(512,309519165923820841466545692704),(518,842267148361449518),(519,950368935265886374),(522,8265069188810302504992),(523,74962256311735309334667406),(524,1117024664487207119),(526,623997044324487282064853655598),(534,5050916748228279694518374927654944),(536,1040432131384459310),(537,614091105900306089425457766568),(540,1085491220020134100),(542,8276094665860160089348510792810521),(549,15052993577442018426905),(550,1121528813467197597),(551,1022662088029581465168818470943),(552,9150666051479267631150),(553,9187564032779745599534),(557,1085491215993020462),(559,72846082531392577216839713),(571,39881586417942278129982417954968698897),(576,842273747646120104),(580,121510129402006),(592,1010265462141132823407404638240),(594,98967590625448),(595,1080990919330226329),(611,1013423729303273619),(622,123709890822301),(627,1008923428546789520),(628,12987016787981905813536),(631,8486484177386645078216),(641,15503917263),(648,842260551761551505),(650,465519862336850895076083253388),(652,98967590600871),(689,8486515705333084176584),(708,1121528813467689120),(722,9187514500330670375112),(724,1135028616763613340),(742,9150409306712719835270),(747,16644497472),(759,950361788238839958),(765,1040451374582775954),(775,1139547611097522345),(778,9187564043223227007144),(803,1121528813467697312),(804,1117015867454496920),(805,139104395993248),(807,111234162421339913628229664),(813,127008694313117),(857,1080990919330308303),(858,2031809),(863,309519165923766788373600247825),(865,117269494144196338226946082),(868,15089887040847405711394),(874,986376289995956359),(879,106390084321065885076414496),(883,3318039),(885,932333094467485841),(886,3318043),(888,136905372786895),(894,3514655),(897,3186983),(902,3350823),(903,8855365002463449587776),(921,4169432579004432777248),(923,1855536378965327904),(925,711649014735487006),(926,126453636219014),(932,1013416029702013078),(940,76171514195260714266558664),(942,309519165923793816569373777949),(946,136349240868998),(949,1121528813870399686),(952,1053922586415644778),(964,123617277192009961460531234),(975,4169432579004432769056),(978,3416445),(980,309520072839559989372977274906),(984,711652313672458273),(987,132505983885488),(996,623997044324473749823011897524),(1021,932345738851205255),(1055,100953275647418391828496463),(1064,927821796849270862),(1070,13577312604387052888081),(1072,23879015370781403396653070),(1076,8634116677870720508108),(1087,824246703410585742),(1186,3383583),(1188,2842945),(1192,3547457),(1193,238048629882912),(1198,3383599),(1200,1035947773545144347),(1211,3547423),(1212,8597025012095827361942),(1215,1441214007527989280),(1227,100615985512590),(1229,132506722082992),(1230,14027399318),(1232,1364608281359892494),(1236,4169256920475211399182),(1240,19647258394216945615552526),(1246,87971601793177),(1251,3514721),(1263,3383643),(1267,1134987379708313724),(1270,127007553347786),(1286,932347937941610635),(1290,842260551895662620),(1294,824241204979908742),(1295,842260551895662682),(1300,1445764887162249230),(1303,19647258394225192422604814),(1305,986388934446801043),(1306,3383631),(1310,1008911879848984609),(1312,24181431293125797785845777),(1320,2398292919958622093326),(1332,3481969),(1333,1135030266030686301),(1339,2398292928205429145614),(1341,8634058125027579117706),(1348,37782879903088132489469969),(1360,1117005966949605391),(1362,1085491220020134095),(1369,1035943376841785478),(1377,14094229639),(1379,136904701452438),(1382,614091105900292572028834799814),(1389,136352328163480),(1395,9187577558973267247304),(1404,1135044010866049236),(1405,87421711687819),(1409,1013397337668722827),(1410,12987016787981636993041),(1411,986376289995956366),(1412,127008760782983),(1418,136904298872982),(1419,1441220604597633053),(1429,1135044010866090200),(1437,986388934379659398),(1448,1085494518957400233),(1451,127007485812883),(1454,14497235079),(1463,136904298954960),(1465,130307229155533),(1471,1121530463808970968),(1479,74961665912330613857763511),(1481,9187514500330804592840),(1485,1121528814205984976),(1502,65287528696793287098974222),(1530,14020088509751939129436),(1533,132506655146185),(1535,842273746773524627),(1545,127008761258150),(1553,14631444681),(1556,102816619479187),(1560,127008089825415),(1565,837770147146154130),(1567,1040433780786192519),(1568,1585386372356243488),(1569,819742553490407558),(1572,127008090022023),(1576,34155069282436737415774239),(1578,1441220604597854240),(1579,1441220604597805088),(1584,100067639132328),(1594,842273196547989638),(1607,8486484171884925698182),(1610,1657454962584191024),(1611,118760544723082),(1612,113263389532298),(1624,106113543651481),(1626,102815075917971),(1628,127008761307302),(1632,119860056211602),(1637,9187559533578030284881),(1640,96718677547955175890878481),(1641,1121528813870399654),(1642,12987070831177367224352),(1646,927828394320977935),(1650,1013412731167154326),(1656,8855365002462174257199),(1657,7600923336362504347663),(1658,4462655056206179551408873255616652),(1664,56826413423925238221193362),(1666,810742502202261534),(1668,8855301948774091194429),(1669,9298244509318241452204),(1670,842260551761551502),(1671,7084391984856363483200),(1674,127008760971335),(1683,842273747645841542),(1687,38884340833215619192012538881155252238),(1690,12322906976431257542670),(1695,824246152782233734),(1700,824246152782291087),(1701,109412078534791),(1704,981867191937917063),(1707,56826413423925238221193367),(1716,1008911879848075288),(1721,226503757791264),(1724,136900741677086),(1727,12765628834750780792858),(1730,69521278381151396816339144),(1731,16108036313),(1736,9298280541963685331113),(1739,824250002012627091),(1740,1080981022584717456),(1741,1859771),(1743,9298212975317508284491),(1748,134704805863570),(1752,8892344068353730928655),(1756,136903829086409),(1758,1080977172481187921),(1761,927841589400035343),(1762,108864201736338),(1770,824246703410618515),(1775,72543851193611650849718416),(1778,1080987069696835665),(1779,1080969473349263407),(1793,124806650757288),(1797,76171514195260714602135752),(1799,309519165923789313519502458912),(1801,6899906541816393212058),(1802,981876537786712199),(1804,85222285762590),(1805,7464521003396424265348751385165871),(1819,126455918198952),(1825,130875075275209289555632159),(1837,136904298856608),(1839,197919140020263),(1842,292759816382890001),(1846,14630903943),(1850,1013416029702013070),(1859,75264192533143952200892568),(1861,14020088509750865256508),(1863,1085497267669303441),(1864,13577312604387119996975),(1867,1035946675645587662),(1884,86441553765684210439553055),(1893,9298086840439994327101),(1894,1121528813870096557),(1896,72845455256518530608226440),(1897,136904835514480),(1899,842268247806033966),(1901,10551893420373096783894),(1905,1950094375933706257),(1906,23878683284360327426474001),(1908,824246703410520199),(1910,616564264604325957923587162263),(1911,34155991763780352463994912),(1914,8265136755452319170704),(1917,34155733486838174628306976),(1919,309517351944682983435171766286),(1921,13577312604388730609711),(1924,1950120765420855328),(1931,6973711525362110013470),(1934,824246703410528401),(1948,1117021362930966571),(1952,932332544376094859),(1957,702645114417717281),(1959,111225787599529898595065903),(1977,9298240005716868702286),(1980,1121528813870080169),(1982,72846414748459278496555184),(1985,8117414155483744403483),(1986,8855279415932480438384),(2002,69521204549132506755227802),(2005,864778000343957537),(2008,8634058125027579355278),(2013,109412398870107956041179215),(2016,8855364983771751915550),(2021,7600900817820719300686),(2034,96768432914478),(2044,9298280541963484332243),(2050,9335174030110903509197),(2055,118761551487123),(2065,1121528813870252205),(2069,6161505280986202767374),(2093,76473745654671270729228504),(2098,4564076983260720467581598351704078),(2109,12322780866295170981919),(2110,14508844000472858901004305),(2113,911200040096166688525549699102),(2115,309519165923766780675810918429),(2116,23879015370789649801011222),(2118,1013410532143808657),(2126,932332544376094855),(2145,9298140911124588765262),(2146,8855364983772758269967),(2148,7464550728467797728579036809797680),(2151,75262716644982223692595344),(2152,1085496168627806416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521449 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x228c01380192119 0xc2028c03b007e 0x9c00c80210292 0x8601d803f1146) (w 0x16434f8d0908ed 0x23cc00a88d1004e 0x1f3c01d88a30046 0x86010803f00a2)) (q (w 0x8c6ef81491629 0x228c00c80510042 0x9c02b803b007e 0x2bec2e640218016) (w 0x8040c84027872e 0x7e40d08397033e 0x76c774836f1ad2 0xc41b78a3c8063))) (q (q (w 0x1f8a018c085002a 0x13a01dcf4b016a 0xfe011801500ee 0xa3c144404f84c2) (w 0x15e2fb8b2a80a3 0x8c5b785a50b42 0x3a3a02cc53f0042 0x8a4052808d16e6)) (q (w 0x8c00a85890d36 0x16e144853f0042 0x16c05284d300b1 0xa2401080230d36) (w 0x24a41b8800e80b7 0x403c832873d06c6 0x1643e58377013e 0x8429f836d0442)))) (q (q (q (w 0x23431e8e8e80b3 0x192c1b182291c6e 0x1644098123125e 0x22dc02d88ff12c2) (w 0x8c00a88ef03fe 0xa2444f836d00a2 0x15a028c021009e 0xddc21c85a50b16)) (q (w 0x14fc010802309e6 0x15c01c80c280af 0x54466853f0046 0x169466881328073) (w 0x1cac34c80d5125e 0x3ae483289451252 0x22dc01c88ff12c2 0x5447780ad119a))) (q (q (w 0xa2429f80210046 0xe6419804f00a2 0x1052027c3fb1c05 0xf2c44840518046) (w 0xb6c06b4057802a 0x16601085ed002a 0x8fc1b6804f04b5 0x3ec027c2ed06c6)) (q (w 0x17b4028805700b2 0x1a6c04b40518042 0x2c43df84b50d32 0x8c46388c30042) (w 0x16e1448039002a 0xcd45cd84a90105 0x8400a88d51122 0x1de1f4843c80c3))))) (q (q (q (q (w 0x1bf44e381c50152 0x334c12e82e50e36 0x1f8c030825b01ce 0x33cc02d88d506de) (w 0x23244618891118e 0x12401080151092 0x8c144803900a2 0x3ec447403f807e)) (q (w 0x13c02c80570042 0x2002024c0210bda 0x223c09a8dc30112 0x12401180151122) (w 0x416c31e8614809f 0xd8c80283c106da 0x21c7c18a4080a3 0x8a411e87c9080a))) (q (q (w 0xd8c30a85230f7e 0x12a426f900f0a2e 0x10e45bf836d1ff2 0x14fc624864716de) (w 0x13c028836f00be 0x8c4618021007e 0x15e1448039002a 0x39940e380e90f85)) (q (w 0x2c542918129080a 0x3fe425484df1b62 0x8c02f853f16de 0xfc02780510092) (w 0x15c01082890072 0x1a6434d8d2e807f 0x1ed466e84a90606 0x846bc80b12046)))) (q (q (q (w 0x20a400a88251046 0x97407b404f8046 0x20d412d829b19a6 0x10b202bc83b074e) (w 0x16641d882d0102 0x36c42918a2918a9 0x14fc5b78ff90952 0x20ec02b805f00b2)) (q (w 0xe40108049009e 0x209441188210512 0x8c01f8829002a 0x8fc45240398016) (w 0x8401c80bb07a6 0x13e0b28384807f 0x2d4430883150ccd 0xebc18585f106d6))) (q (q (w 0x10c407f85ef0022 0xfec13885cd027e 0xe461f80210046 0x13c6cb4057847e) (w 0x15420785270862 0x96c5a885e50292 0xfc452823f00ae 0x844968039002a)) (q (w 0x12c51985cc807f 0x15b2027c137041a 0x13e432484891932 0x2cec02585cd01da) (w 0xe402780230292 0x24b401c88a5187e 0x3b9434f8f388097 0x24ec3e883a7009f)))))) (q (q (q (q (q (w 0x2fc01188bd11ea 0x12e01f804b0d36 0x15dc49d8699078d 0x78440c8123074a) (w 0x8c47a88bd120a 0x12c01f80bf00af 0x24b44528c3f004e 0x33202cc9130072)) (q (w 0x16e0508303096a 0xfcc66084050199 0x2a840a48303096a 0x2fc47a87d100ae) (w 0x2294025803f0046 0xfe48980590072 0x24ea025c0c70071 0x241440c80630246))) (q (q (w 0x10c7748027117a 0x85401084df0b7e 0x16fc021804b0072 0xfc01c821509be) (w 0x1d40f440278042 0xf5c2dd86d50b9a 0x60c1f98b070b7a 0x84011820b0b1a)) (q (w 0xac41c2404b8072 0x24b434f81490862 0x8406088a5002a 0x13a02bc039007e) (w 0x15c0258819074a 0x2fc45e88f50fa2 0xfc0138023114a 0xe940a4832c8097)))) (q (q (q (w 0x24b405581e11032 0x229400a88bd11a6 0x13e01c803f0096 0xe4010820b0365) (w 0x1a6449d403f807e 0xe9477281231e72 0x24143e8803f1032 0x13c45e88d311ea)) (q (w 0x12c0138023002a 0x12444f40278016 0xfc6ea8054807f 0x9c010844d0062) (w 0x1a544cd404b8072 0xa844ce84e30a56 0x444cb824f08a6 0xd8c0be84f50bde))) (q (q (w 0x8c0a480551566 0xfc035836d0092 0x9c010844d0062 0x12e01c804b040e) (w 0x9ec12d86990271 0x3642027c0210bda 0x225c30782870d3e 0x17b4027811b1d0e)) (q (w 0xc43268015113e 0xe422688990096 0x15e0218021004e 0x3b342738ef519e9) (w 0xd8c03486152046 0x5fc563826503b2 0x52469f828b1876 0x8c1f98021004a))))) (q (q (q (q (w 0x9c010844d06de 0x166025803900ae 0xa540ec818301c9 0xfcc02c8c3f028a) (w 0xe4011804b00ae 0xfe042803e8097 0xc7a02bc02706de 0x52402a8ab30226)) (q (w 0x16ac0358023002a 0x9c01c804b007e 0x114a02bc90d00ae 0xd8c807801106ee) (w 0xdb401080550a7e 0x15c0138039007e 0xfc0058048807f 0x15ac4cb403f804e))) (q (q (w 0xa2c61d82951586 0x8c072814906aa 0x12601c889f007e 0x183c14380f9114d) (w 0x2dfc33d804f1d0e 0x223c0218801074a 0x842f680151122 0x75c00680d2809f)) (q (w 0x8c00a822f0632 0x14fc7fc40158292 0x1852011c051162a 0x2c407a836d064a) (w 0x13c010814906c6 0x9c025803f0092 0x8c00a40558072 0x30fc0a4836f00aa)))) (q (q (q (w 0x840138039009e 0x56024803f0096 0x16241e285a902a9 0x214018864700a2) (w 0x1242f6801503b6 0xe401080270096 0x52010c387002b 0xd0400a40238d42)) (q (w 0xc61dd8014804f 0x5201cc1bd0029 0x65c00a403f8736 0x12e0c980148093) (w 0x52027c1890029 0xe7400a40518302 0x15e0c7801480ab 0x5202cc1850029))) (q (q (w 0xe7c00a405f8d3a 0x18e01082a280c3 0x52035c02102f5 0xe5400a40758d46) (w 0x1fe0f5801480f7 0x52040c2270029 0xd0c00a4083876e 0x2261c98014810b)) (q (w 0x5204bc2ab0029 0x840c6409f877a 0x29650f80148043 0x52054cc750029) (w 0x371400a40ab9a1e 0x2d668680148163 0x5205ccd570029 0xabc00a40bb9a02))))))) (q (q (q (q (q (q (w 0x2fe5ff8014817b 0x52060ccb50029 0x384c00a40c38902 0x35e76b8014818f) (w 0x5206dcf170029 0xc4c00a40e185ea 0x39e288801481cb 0x52074ca150029)) (q (w 0x3e1400a40eb9f96 0x3c6614801481db 0x52079cf790029 0x68c00a40f786ca) (w 0x3ee19e801481f3 0x5207fc2d90029 0x25e400a41018712 0x41e0f78014820b))) (q (q (w 0x52016c02d0029 0x2dc00a410987ea 0x4362068014816f 0x52087c21b0029) (w 0x283400a4111839e 0x48e67280148237 0x52092cd270029 0x32c16940159b36)) (q (w 0x1fc1b184a48197 0x38540f1412786da 0x30a095c0091cda 0x1c15a812b03da) (w 0x1641264107820e 0xd3c030412b809e 0x4e609d80d68267 0x4e43e5830d00f1)))) (q (q (q (w 0x24bc46683631c6e 0xdb4002892911fe 0x4e607c805f0046 0x4ec01e806d1fc9) (w 0x130c229403d811a 0x7ec10f406d87fa 0x43439e80c506da 0x9140368e36818b)) (q (w 0xdc062406d86c6 0x17c1b6813900da 0x1d444f892d0016 0x19c42ad406d921a) (w 0xf543b38fbb13be 0x11242ba8e0f09d2 0x24a447f892f119a 0x1407c805f11de))) (q (q (w 0x227c011806d00ea 0x2443db848a818b 0x91400884d70c7e 0x404234873d06c6) (w 0x24bc54487cb011a 0x24a4083883311fe 0x1d4062805f11de 0x227c496802306da)) (q (w 0x444005890d00da 0x2366ef852680db 0x76c22d845f03c9 0x31604180ba8123) (w 0x4e66118d851d2d 0x3a5c09c85090731 0x2caa09cc53f1846 0x16945b783f906fe))))) (q (q (q (q (w 0xcc209cc53f0272 0x126c014413b88b2 0x1a1c58a852306b6 0x382c3ac8da916de) (w 0x14fc1288db90732 0x27c19b414f80be 0x53c036415181ee 0x53e44f892d00ea)) (q (w 0xcfc02f824107e1 0x32c040812500da 0x147c1ae40cb913e 0x43441f88aa5049e) (w 0x19940e880c300be 0x2b34065830b0866 0x1b4266889f00ea 0x556093889e8197))) (q (q (w 0x36e472d815b219d 0xf426680050a7e 0x32c44f806d01ba 0x30a01ec023029e) (w 0x492065c25f04c6 0x32c08081cd0382 0x1d402f81388197 0xf4036892d01bb)) (q (w 0x1a5c32e80f68203 0x191c26f85090452 0x158c2d28b9309de 0x1429f80d506de) (w 0x1d402f836d007a 0x554030889f00da 0x3ea07bc101125a 0x24b40aa80f706ae)))) (q (q (q (w 0x2c207bc89f0202 0x2e4c20d811306b6 0x26410f40fb81aa 0x20cc47f80fb20ca) (w 0x24a4477853f020e 0x55402f8075007a 0x5a449681010122 0x14036802301ee)) (q (w 0x146201ec111113e 0x3ec2036c09f0062 0xe42098cb90482 0x3de2ba87368123) (w 0x114412d80b70179 0x2f601e88a5047e 0x96c5a880c3067d 0x8fc01c807f0102))) (q (q (w 0x2f601e88a5017a 0x229405e80b705d1 0x1d404840b7807a 0x24601e803904b6) (w 0x2f62ee8d870a55 0x2f42ed851b15f1 0x325a05ec11709ea 0x3bb207dc5dd1b0e)) (q (w 0xd4405e80fb0bb6 0x9c02f808106fa 0x96c19584a506e6 0x2dc03f803d0072) (w 0x22642008894804f 0x15bc45188a1114e 0x17c110808f023e 0xe412d832b094a)))))) (q (q (q (q (q (w 0x23e03f803d016e 0x225c4008eff1129 0xe441088a1114e 0x22540d68898817b) (w 0x9bc41084f51146 0x34405e8221011e 0x78c2f384050132 0x9c2ef8c130bca)) (q (w 0x20403a807b0122 0xe412d810d00be 0x54a013c03d016e 0xf405b802704b2) (w 0x22642ba8eee80f7 0x228c4538897112a 0x88c19b408185f2 0x1ea2047c25709ba))) (q (q (w 0x15ec0b680918cd2 0x225c40088950eba 0x208405ec8a1114e 0x20400c853f011e) (w 0x304c2f3807b00ea 0x17c01382690bbe 0xe412d832b021a 0x6603f803d016e)) (q (w 0xe412d832f0079 0x9c0058018804f 0x9e00d85268033 0x53200cc0550031) (w 0x140a01cc5fb094e 0x318202ac03d0036 0x9a03dc0bb013e 0x27c03080b9068a)))) (q (q (q (w 0x96c1e1807b0022 0x4600c803d0046 0xf7c77f809901ad 0x229c44b8801112a) (w 0x9e4108c611142 0x44011825b0786 0x1d400c803d00be 0xd34030401180aa)) (q (w 0x4600c80110062 0x4441080bd1145 0x17c03a80550046 0x1d45ab80388023) (w 0x4401e802304b6 0x112468a88608063 0x8dc39d87710746 0x164027802101d6))) (q (q (w 0xf0c0138169007a 0xf402f802304b6 0x6400880750062 0x15ec048875c8043) (w 0x229c44b8801112a 0x8c41088a31142 0xc403a80210256 0x4602f801102d2)) (q (w 0x70c10f80151611 0x8400580108043 0xaa2008c03d0032 0x74407a80b90216) (w 0x107407986151d9a 0xf4011805f04b6 0x342c00d804c8033 0x17b4011801904aa))))) (q (q (q (q (w 0xf405b805f0022 0x1454046822c8023 0x32c0448391059e 0x14084835d020a) (w 0xbb403a869506de 0x49c0e6802304b6 0xf405b823f06c6 0xe2c4d840198022)) (q (w 0x27c0a880db0442 0x4a41ac80610742 0xdbc1e580050032 0xdb40e682f90132) (w 0x8fc1b18029024e 0x66008803d016e 0x8a439980411bc9 0x4241ae80cb0722))) (q (q (w 0x29a48418a510252 0x647d583dd0e5e 0x8c12d82ed0bce 0xdbc1e5800500be) (w 0x49c0e682f90132 0x8fc05b83630052 0x6600880f9007a 0x26408c8e6d0e75)) (q (w 0xc8411087b08037 0x1403a80590036 0x73417c836f0796 0x640388169024e) (w 0x8fc05b83630052 0x66a00dc03d0022 0x46470c810900ea 0x5a4038801b1f56)))) (q (q (q (w 0xdbc1e580050032 0x49c0e682f90132 0x8fc05b83630052 0x185200cc03d0022) (w 0x49c0e6801903a2 0x4411f836d06c6 0x46088803d016e 0x1cac2f3895d0565)) (q (w 0x66182897f0f3e 0x1c44118824300c5 0x464032811d0e16 0x6e1828c511352) (w 0x1b7a010c11505c9 0x4d444c8dbd01be 0x1d444b8eff1002 0x225445380431146))) (q (q (w 0x2292013c0231142 0x8c12d80270636 0x208444f80111b86 0x227c021850300be) (w 0x50c81580be804f 0x2b41828a508053 0x3f400e801a8063 0xc14056811914ee)) (q (w 0x6625980188037 0x7647a80ad1226 0x1b7c01cc0751189 0x1884033852f01be) (w 0x212446788c70e1e 0xf6056800511aa 0x52a00cc0ad0031 0x9e433e877b0f12)))))))) (q (q (q (q (q (q (q (w 0x12b44d480031cbe 0x1e547488f030962 0x242404a891512a6 0xf4182801910ae) (w 0x15f43554019815a 0x26a425c80030cfa 0x1eb48648e910c9e 0xf64a987730f2a)) (q (w 0x4c433581730ab9 0x55c861844b17ea 0xdbc3f3807511ce 0x1e543d68e910972) (w 0x29c05187610ee6 0x23ac4748f73007a 0x144618cf111e2 0x230c784884f11ee))) (q (q (w 0x9c00c8011000a 0x6602f80230022 0x24bc48686210079 0x23bc18280ad1252) (w 0x9c0028019119a 0x6602f80230022 0x24b4002801d11a5 0x6600880270032)) (q (w 0x1284225836f0fe5 0x24441f48911123a 0x19fc7458902803b 0x743c486c900ea) (w 0x219c48e87730f5a 0xbfc17d89111272 0xf6008800511a2 0x240c184801f06bd)))) (q (q (q (w 0x743b38a3500ea 0x7141d68789048e 0x25444bb83d9038e 0x23cc433891d007a) (w 0x234417f89111272 0x35ca01ec011000a 0x1dcc00e8041889e 0x219c008803d12a6)) (q (w 0x14468893911e6 0x17c00c90c5126e 0x660118011004e 0x8844028eff0071) (w 0x764678011015a 0x1efc3c584b7034d 0x235429f801d1c36 0x14467801100be))) (q (q (w 0x7601380230032 0x12a40b6815b1035 0x367c483849120ca 0x24d44a9875500ea) (w 0xc201cc011015a 0x2cac5b7401b8036 0x3d3c78184a90bce 0x1e5400d86210063)) (q (w 0xc1429f803912a6 0x26c429401b8022 0x96c04980750036 0x4418289530f0a) (w 0x19f43c486ac8037 0x397c13c80030ef6 0x26a478184b1095a 0x72001c6211e9e))))) (q (q (q (q (w 0x8c00c805f0036 0x7629f80308037 0xf643e182211d95 0x743ca89511dc6) (w 0x23dc46188f11ee6 0x44002805f0036 0x37401380190046 0x9c2eb801b8032)) (q (w 0x17c001893a8063 0x1eb4499886b1242 0xc1405689530f2a 0x8c008803111ea) (w 0x1d5469a40038036 0x196c7218ccb0037 0x240c77f88170442 0x1402f893900ea))) (q (q (w 0x24dc49888f30022 0x6400190c51256 0xe0118011004e 0x20ea00ccf090f29) (w 0x20b47e0805f0242 0x144128023106a 0x440018837004e 0x188400c801c8063)) (q (w 0x8c41a805f1076 0xc41b8005104a 0x20e401880270022 0x5a44d040038006) (w 0xb1466e806105c6 0xd5c07a82f9064a 0xd8c30a8ecd06b6 0x17c669836d04ba)))) (q (q (q (w 0xc013802304b6 0x1e241ec40198022 0x1cac3b3807705fe 0x8c414e82e48063) (w 0xe6096870d02ee 0x1b0c38182310041 0x1dcc4a88c5705fe 0x4b417f803900ee)) (q (w 0x25140e28edb01fa 0xc44ae80ad0062 0x1dcc02080768043 0xdbc3f7802112a6) (w 0x217c48b892f121a 0xaec47780231252 0x23fc771801a8063 0x12a426f80750f96))) (q (q (w 0xaec49480d50b4a 0x23bc0088023015a 0x4400c805f0062 0x241200cc003004e) (w 0x4224224801b80ea 0x1284297852b080a 0x1d9c490886b0d92 0x315c05681c7128a)) (q (w 0x2514395893b1226 0xc600880ad038e 0xc201cc1a50035 0xbfc01087f5027a) (w 0x21ac00288d305f6 0x17c49d89131242 0x9c00c80231266 0x440568a510022)))))) (q (q (q (q (q (w 0x9c00c800511a6 0x15d42c1806a8063 0x28d429780f6807b 0x2b4224907b177a) (w 0x7c01e801b8036 0x1b9c376812f0002 0x24ec0108129048e 0x44499892110d6)) (q (w 0x1d4101400181fa 0x19fc1d681bf003f 0x649d89130002 0x2b400080390389) (w 0x4a449d89130022 0x14ac202801a8003 0x244c00f85b10a5e 0x44a987731276))) (q (q (w 0x8c49980310252 0x17c00c800511a6 0x175a000c011004e 0x41f200dc0270032) (w 0x2c42f2812904ba 0x1d54014907b080a 0x95c3e88ee30606 0x24142248eff1032)) (q (w 0x96c00d893b1266 0x2b4000802300ea 0x9c02f80190022 0x64496801911ea) (w 0xc9466e80cc8003 0x408c07a84a905f2 0x10141b18d0506b6 0xdb400a876b0bbe)))) (q (q (q (w 0x20a400288250bda 0xc02f80110002 0x20cc0008839004e 0x1acc28140018002) (w 0x1446686f10007 0xe12d80028033 0xa00dc35700c1 0x1bc4001c0010046)) (q (w 0x19ec573401f8002 0x15d466a8bf50a5e 0x29a44e3801d121a 0x1cb439787310f4a) (w 0x25fc495892f0c42 0x96c00c805f1256 0x36e447f80231252 0x44070873d002e))) (q (q (w 0x7c0008027006e 0x862688ed0803b 0x145403e813b0459 0xa344098089010e) (w 0x464094816902da 0x843e583031cca 0x25c00b88ff000a 0xc601b80e10e7a)) (q (w 0x1454116853f02b5 0x2c440980890936 0x464094816d051a 0x2cc3e583031cca) (w 0x14c018807100d2 0xdb41b1836f1c6e 0x1cf400b88ff000a 0xc601b801101c2))))) (q (q (q (q (w 0x26404e80210f95 0xdbc0188e3700a6 0x36e400e836d06c6 0x7c070873d002e) (w 0x44011825b0032 0x5e0138001006e 0x1dcc58280b30fa1 0x254c297827d0eca)) (q (w 0x105c281869f0052 0x10644698913060a 0x40028011126e 0x105a00cc027002e) (w 0x9c00b80190132 0x96c14240198002 0x24b400b80010032 0x335449d4019802e))) (q (q (w 0x2e3a00ec913120a 0x11141fe855b09da 0x1f4426889ed10d2 0x1dcc3b38ee313be) (w 0x234c02f801d0406 0x96c5fd8413000a 0x7648285030a5e 0x3df419380e30501)) (q (w 0x7426681f50a6e 0x140c0af8cb917f6 0x44011825b0826 0x400c8017004e) (w 0x20e200bc017125a 0xc00b80010de2 0x600580171066 0x12402b80470151)))) (q (q (q (w 0x22842c190868007 0x224440088a71146 0x4401280231132 0x76200bc05f0002) (w 0x400880d31886 0x228403c88968033 0x226445388a30f76 0x446f3805f00ea)) (q (w 0x227a00bc023002e 0xc1402e40038006 0x3ba00ec9530116 0x27c20280ff192a) (w 0x8bc063800f0162 0x379c6f2879506de 0x1cc034801d04ce 0xb418c8d3f015e))) (q (q (w 0x7e1b68149132e 0x97404c89a90059 0x17409f80bf132e 0x361c618401f803e) (w 0x9b44cb802f0bc6 0x5c0008011003e 0x1dcc620883e803f 0x5244cb808b0eaa)) (q (w 0x233448684b301c2 0x4400f88ef1256 0x287200fc0170002 0x860008149008a) (w 0x24ac4668efb1219 0x15c535802111de 0x7c025804900a2 0x4008805f002e))))))) (q (q (q (q (q (q (w 0x29ea00fc0d9002f 0x227a010c02300ea 0x8c037401f803e 0x5247a08d3f01c2) (w 0x4012c0370022 0x34fa013c01f002e 0xdc013804b00ae 0x2c0008017003e)) (q (w 0x39c06980b4802f 0x5c452401f801a 0xbe00b88d2804f 0x1dcc48984b3019d) (w 0x265c00e88f50eaa 0x5c00080110292 0x5c49b8027005e 0x24b400a8284805f))) (q (q (w 0x24b200ac017005e 0x5140248057008a 0xbe02580570eca 0x5c0008015004e) (w 0xbbc18d40158016 0x8c12d889f0022 0x330200bc8a5002a 0x240a380279a96)) (q (w 0x1b400d403180ea 0xdbc6698073045e 0x323c1398d4906da 0x6e0a481d3132e) (w 0xdb42f682770c29 0x3841b1824501a6 0x54008801b001a 0x1f4200dc001132e)))) (q (q (q (w 0x101448988f500b6 0xb40a48cc11a92 0x83c09985188073 0x3840788adb16a2) (w 0xe40068085003e 0x400889970036 0x8c03a805f04b6 0x9a00dc015002e)) (q (w 0x1d400d8009028a 0x227a004c001002e 0x96c0048011052e 0xcc010401b8046) (w 0x6c00380c9213a 0x2003c0090002 0xa200dc0070292 0x94016810305f2))) (q (q (w 0x4414681d90132 0x3d04092835d046e 0x1c00a80010036 0x2400387fb0012) (w 0x12402240078002 0xd72004c14700ae 0x1246608035007e 0x52402b804b04e6)) (q (w 0x252458b40158002 0x23fc409892f1afe 0x1a00dc8ef1252 0x227a003c017002a) (w 0x2c00340098012 0xde41b984a4800f 0x84c0ee81d4802b 0x25c00a4017800a))))) (q (q (q (q (w 0x43c041800e802b 0x31200fc1d306e6 0x3a010c00504aa 0xde400a802106e6) (w 0x1400b8019114a 0x7a007c0070002 0x560ea807306f2 0x3040ec821301a5)) (q (w 0x44007800d0282 0x2007c0070002 0x2a2007c00f0062 0x40078007000a) (w 0x1c0028008802f 0x2600b8001001e 0x1e0048179000d 0x1baa004c0d303b1))) (q (q (w 0xf4405c400f842a 0x74c1258239049a 0x1c00082151606 0x2be46cc8b6e802f) (w 0x421a00cc53f1656 0x22844538ed30af6 0x644488801112e 0x66003801100ea)) (q (w 0x6413a8cd3113d 0x5c008802304b6 0x1c09a88a500be 0x50410a8008802f) (w 0x5c004c00d0182 0x3600880070002 0x3e9200bc0751bbd 0x2c5400b8ff901aa)))) (q (q (q (w 0x265c6a481490a7e 0x24dc310885c802f 0x24cc49d88f50fa2 0x30a00cc01d0f2a) (w 0x9745a8835d15b6 0xc0c1d88a2f125a 0x643e8893b1032 0x2646a4805f002e)) (q (w 0x265c01680090246 0x8c006825b0292 0x260088001000e 0x9ac7be400d82ea) (w 0x394260828515b6 0x947a08a1d098e 0x3c12d80110292 0x3403a8001000e))) (q (q (w 0x401880230012 0x2410889bc8013 0x310a004c0070002 0x39d401580051606) (w 0x3600380010e92 0x85c06980150d69 0x3e73a87490056 0x92412682250705)) (q (w 0x3c08d82970652 0x14008814100be 0x1d2473a802b042e 0x8c12d80070002) (w 0x360008cb1001a 0x26006800b0011 0x8540018ee91a7d 0x2402b804b000e)))))) (q (q (q (q (w 0x14fc5ae400b8002 0x40018008801b 0x3b42bd86be801f 0x1dc4428801313ce) (w 0x12c05280e90156 0x15c6ef800d00ae 0x1c00080090092 0x8f42bd801a801b)) (q (w 0x29407480ab13ce 0x12402b804b02d2 0x14401d805f001a 0x8c00580010012) (w 0x561368cd28027 0x1124050857b1779 0x204c3e5892f0a7e 0x54477892911fe))) (q (q (w 0x17c0068013028a 0x144003800b001e 0x96c00080090092 0x1732005c0110046) (w 0x400480570096 0x2c01788a4801b 0xa005c0010012 0x2c000800906de)) (q (w 0x5602b8f1c8027 0x21fc00a8d5101a5 0x84400988a5026e 0x12c00380110016) (w 0x4004804900ae 0x1c0028002800f 0x32002c0010012 0xdc69f400784fa)))) (q (w 0x1402b804b001e 0xa005c0010012 0x40048049000e 0xb000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h92 h95 h97 h107 h111 h119 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u121 := (R u57 Z2912 57)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u63 (R u59 (R u57 Z3019 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3029 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3031 57) 59) 63)
  have good : Claims4 f s2521449 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3944 u27 27),(R u1 Z8 1),(R u1 Z8 1)⟩,Z796,(R u98 Z1742 98),Z2699⟩,⟨⟨(R Z272 u2 2),Z4026,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u92 (R u82 Z998 82) 92),(R u98 Z1943 98),(R Z2991 u60 60)⟩,⟨⟨Z429,Z4128,Z429,Z429⟩,Z1189,(R u34 Z2131 34),Z3488⟩,⟨Z647,(R u92 Z1442 92),Z2343,Z3806⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3964 u27 27),(R u1 Z104 1),(R u1 Z104 1)⟩,Z818,(R u34 Z1802 34),Z2755⟩,⟨⟨Z310,(R Z4045 u27 27),Z310,Z310⟩,Z1046,(R Z2006 u111 111),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z497,(R Z4149 u60 60),Z497,Z497⟩,Z1222,(R u107 Z2211 107),Z3591⟩,⟨Z671,Z1500,Z2371,Z3868⟩⟩,⟨⟨⟨Z159,(R Z3983 u27 27),Z159,Z159⟩,(R u18 Z887 18),(R u98 Z1841 98),Z2799⟩,⟨⟨Z340,Z4065,Z340,Z340⟩,(R u18 Z1094 18),Z2039,Z3319⟩,⟨(R u107 Z551 107),Z1267,(R u107 Z2256 107),Z3642⟩,⟨Z735,Z1540,(R Z2487 u128 128),Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4006 u51 51),(R u1 Z206 1),(R u1 Z206 1)⟩,Z948,Z1894,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,(R (R Z1153 u31 31) u55 55),Z2058,Z3399⟩,⟨(R u92 Z607 92),(R u92 Z1423 92),(R (R Z2302 u47 47) u61 61),Z3741⟩,⟨Z780,(R u92 Z1644 92),(R Z2644 u123 123),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,(R (R Z1770 u43 43) u51 51),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z282,Z4030,Z282,Z282⟩,(R u82 Z1008 82),(R u98 Z1950 98),(R Z3013 u121 121)⟩,⟨⟨(R u65 Z441 65),Z4133,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,(R u98 Z2151 98),Z3498⟩,⟨Z652,Z1464,Z2357,Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3969,(R u65 Z118 65),(R u65 Z118 65)⟩,Z824,(R u34 Z1814 34),Z2768⟩,⟨⟨Z318,Z4050,Z318,Z318⟩,Z1053,Z2011,Z3197⟩,⟨⟨Z512,(R Z4153 u51 51),Z512,Z512⟩,Z1226,(R (R u107 Z2220 107) u123 123),Z3613⟩,⟨Z695,Z1507,Z2380,Z3877⟩⟩,⟨⟨⟨Z176,Z3987,Z176,Z176⟩,(R u82 Z901 82),Z1866,Z2804⟩,⟨⟨Z344,Z4071,Z344,Z344⟩,(R u82 Z1108 82),Z2043,Z3328⟩,⟨(R u107 Z557 107),(R Z1287 u121 121),Z2261,Z3661⟩,⟨(R (R Z750 u31 31) u47 47),Z1546,(R u34 (R u18 Z2557 18) 34),Z3911⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,Z961,(R Z1904 u97 97),(R u59 (R u57 Z2914 57) 59)⟩,⟨⟨Z398,Z4105,Z398,Z398⟩,Z1158,Z2062,Z3434⟩,⟨Z618,(R u92 Z1427 92),(R u125 Z2319 125),Z3759⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),Z2666,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,Z810,(R u107 Z1781 107),Z2733⟩,⟨⟨Z289,(R Z4035 u27 27),Z289,Z289⟩,(R u82 Z1012 82),(R (R Z1982 u47 47) u55 55),(R u92 Z3112 92)⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1211,(R u98 Z2158 98),Z3524⟩,⟨Z657,(R (R Z1473 u31 31) u61 61),Z2362,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2781⟩,⟨⟨Z329,Z4056,Z329,Z329⟩,Z1064,Z2017,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z539,Z4158,Z539,Z539⟩,Z1230,Z2236,Z3618⟩,⟨Z718,Z1516,(R (R Z2458 u47 47) u64 64),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z907 82),Z1875,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z348,Z4075,Z348,Z348⟩,(R u82 Z1115 82),Z2047,Z3341⟩,⟨Z574,(R u92 (R u82 Z1328 82) 92),Z2268,Z3684⟩,⟨(R Z772 u111 111),Z1552,(R u98 (R u82 Z2583 82) 98),(R Z3916 u60 60)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4016,(R u65 Z231 65),(R u65 Z231 65)⟩,Z966,(R u34 Z1918 34),(R u59 (R u57 Z2926 57) 59)⟩,⟨⟨Z402,Z4109,Z402,Z402⟩,(R Z1178 u119 119),(R u57 Z2083 57),Z3456⟩,⟨Z630,(R u92 Z1432 92),Z2330,Z3763⟩,⟨Z788,(R u34 Z1715 34),Z2680,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3959 u60 60),(R u1 Z99 1),(R u1 Z99 1)⟩,Z814,(R u107 Z1792 107),(R u125 Z2743 125)⟩,⟨⟨Z300,(R Z4041 u27 27),Z300,Z300⟩,Z1037,Z1988,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z459,(R Z4142 u51 51),Z459,Z459⟩,Z1215,Z2166,Z3540⟩,⟨Z663,(R u125 Z1491 125),Z2367,Z3845⟩⟩,⟨⟨⟨Z141,(R Z3979 u60 60),Z141,Z141⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2789⟩,⟨⟨Z333,Z4060,Z333,Z333⟩,Z1074,Z2025,(R u125 Z3212 125)⟩,⟨⟨(R u107 Z545 107),Z4164,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1235,(R u107 Z2252 107),Z3633⟩,⟨Z722,Z1529,(R (R Z2482 u111 111) u128 128),Z3900⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4000,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z914 82),Z1882,Z2898⟩,⟨⟨Z377,Z4083,Z377,Z377⟩,Z1126,Z2054,Z3375⟩,⟨(R u92 Z594 92),(R u92 Z1370 92),Z2294,Z3733⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2624,Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4020,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z974 18),(R u98 Z1936 98),(R (R u57 Z2937 57) u61 61)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,Z1182,(R u107 Z2103 107),Z3463⟩,⟨Z634,(R u92 Z1438 92),Z2338,Z3799⟩,⟨Z792,(R u98 Z1736 98),Z2691,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3945,(R u1 Z11 1),(R u1 Z11 1)⟩,Z797,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700⟩,⟨⟨Z275,Z4027,Z275,Z275⟩,(R u82 Z999 82),(R u98 Z1944 98),Z3003⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,(R u34 Z2137 34),Z3491⟩,⟨Z648,(R u92 Z1444 92),Z2345,Z3808⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3965,(R u65 Z115 65),(R u65 Z115 65)⟩,Z819,(R u34 Z1803 34),Z2756⟩,⟨⟨Z314,(R Z4046 u27 27),Z314,Z314⟩,Z1048,(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z498,(R Z4150 u60 60),Z498,Z498⟩,Z1223,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3595⟩,⟨Z679,Z1501,Z2374,Z3873⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3984 u27 27),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z890 18),Z1850,Z2800⟩,⟨⟨Z341,Z4067,Z341,Z341⟩,(R u18 Z1095 18),Z2040,Z3321⟩,⟨(R u107 Z554 107),Z1273,(R u107 Z2257 107),Z3644⟩,⟨(R (R Z747 u31 31) u47 47),Z1541,Z2488,Z3906⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4007,(R u1 Z207 1),(R u1 Z207 1)⟩,Z950,(R Z1900 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z387,(R Z4099 u60 60),Z387,Z387⟩,(R (R Z1154 u31 31) u55 55),Z2059,Z3405⟩,⟨(R u92 Z608 92),(R u92 Z1424 92),Z2307,Z3745⟩,⟨Z781,(R u92 Z1649 92),(R (R Z2645 u119 119) u123 123),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z807,(R u107 Z1777 107),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z283,(R Z4032 u60 60),Z283,Z283⟩,(R u82 Z1009 82),Z1955,(R Z3015 u121 121)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,(R u98 Z2152 98),Z3505⟩,⟨Z653,(R (R Z1469 u31 31) u61 61),Z2358,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3971,(R u65 Z125 65),(R u65 Z125 65)⟩,Z826,(R u34 Z1815 34),Z2776⟩,⟨⟨Z319,Z4051,Z319,Z319⟩,Z1057,Z2013,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z513,(R Z4154 u51 51),Z513,Z513⟩,Z1227,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3614⟩,⟨Z702,Z1510,Z2435,Z3878⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,(R u82 Z902 82),Z1867,Z2805⟩,⟨⟨Z345,Z4072,Z345,Z345⟩,(R u82 Z1109 82),Z2044,Z3335⟩,⟨(R u107 Z558 107),Z1288,Z2262,Z3670⟩,⟨Z752,Z1547,(R u34 (R u18 Z2560 18) 34),(R Z3912 u51 51)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4013 u60 60),(R u65 Z225 65),(R u65 Z225 65)⟩,Z962,Z1905,(R u59 (R u57 Z2915 57) 59)⟩,⟨⟨Z399,Z4106,Z399,Z399⟩,Z1161,Z2063,Z3439⟩,⟨Z621,(R u92 Z1428 92),(R u125 Z2321 125),Z3760⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),(R (R Z2671 u51 51) u60 60),Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3955 u51 51),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z811,(R u107 Z1789 107),(R u125 Z2734 125)⟩,⟨⟨Z293,(R Z4036 u27 27),Z293,Z293⟩,Z1023,(R (R Z1983 u47 47) u55 55),(R u92 Z3113 92)⟩,⟨⟨(R u65 Z450 65),(R Z4139 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1212,(R u98 Z2160 98),Z3525⟩,⟨Z658,(R u125 Z1480 125),Z2363,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3975 u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2782⟩,⟨⟨Z330,Z4057,Z330,Z330⟩,Z1065,Z2019,(R u125 Z3208 125)⟩,⟨⟨(R u107 Z542 107),(R Z4160 u60 60),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1232,Z2241,Z3619⟩,⟨Z719,Z1525,(R (R Z2459 u47 47) u64 64),Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3997,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),Z1877,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z349,(R Z4077 u60 60),Z349,Z349⟩,(R u82 Z1119 82),Z2051,Z3351⟩,⟨(R Z588 u28 28),(R u92 (R u82 Z1329 82) 92),Z2275,Z3686⟩,⟨(R (R Z773 u95 95) u111 111),Z1606,(R u98 (R u82 Z2586 82) 98),Z3917⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4017 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,Z967,(R u34 Z1922 34),(R u59 (R u57 Z2927 57) 59)⟩,⟨⟨Z403,Z4110,Z403,Z403⟩,(R (R Z1179 u95 95) u119 119),(R u107 Z2091 107),Z3458⟩,⟨Z631,(R u92 Z1433 92),Z2331,Z3764⟩,⟨Z789,(R u34 Z1716 34),Z2681,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3960,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,(R Z1795 u97 97),(R u125 Z2744 125)⟩,⟨⟨Z307,(R Z4042 u27 27),Z307,Z307⟩,Z1038,Z1991,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z462,Z4144,Z462,Z462⟩,Z1216,(R u107 Z2198 107),Z3542⟩,⟨Z666,(R u125 Z1492 125),Z2368,Z3854⟩⟩,⟨⟨⟨Z146,Z3980,Z146,Z146⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),Z2793⟩,⟨⟨Z334,Z4061,Z334,Z334⟩,(R u18 Z1081 18),Z2026,(R Z3229 u128 128)⟩,⟨⟨(R u107 Z547 107),(R Z4167 u60 60),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u57 Z1254 57),(R u107 Z2253 107),Z3635⟩,⟨Z723,Z1532,(R (R Z2484 u111 111) u128 128),(R Z3901 u27 27)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4003,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 (R Z916 u66 66) 82),Z1887,Z2901⟩,⟨⟨Z378,Z4085,Z378,Z378⟩,Z1129,Z2055,Z3392⟩,⟨(R u92 Z597 92),(R u92 Z1375 92),(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),Z2630,Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4022,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z983 18),(R u98 Z1937 98),Z2965⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1184,(R (R Z2115 u97 97) u121 121),Z3464⟩,⟨Z643,(R u92 Z1439 92),Z2339,Z3800⟩,⟨Z793,(R u98 Z1737 98),Z2695,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3946,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z804,Z1746,Z2710⟩,⟨⟨Z276,(R Z4028 u51 51),Z276,Z276⟩,(R u82 Z1000 82),(R u98 Z1948 98),Z3004⟩,⟨⟨(R u65 Z437 65),(R Z4131 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,(R u98 Z2145 98),Z3495⟩,⟨Z650,(R u92 Z1446 92),Z2354,Z3809⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3966,(R u65 Z116 65),(R u65 Z116 65)⟩,Z821,(R u34 Z1810 34),Z2757⟩,⟨⟨Z315,(R (R Z4048 u27 27) u60 60),Z315,Z315⟩,Z1051,(R (R Z2009 u111 111) u119 119),(R u125 (R Z3175 u121 121) 125)⟩,⟨⟨(R Z509 u66 66),Z4151,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1224,(R (R u107 Z2218 107) u111 111),Z3596⟩,⟨Z680,Z1503,Z2375,Z3874⟩⟩,⟨⟨⟨Z172,Z3985,Z172,Z172⟩,(R u18 Z891 18),Z1852,Z2801⟩,⟨⟨Z342,Z4069,Z342,Z342⟩,(R u82 Z1103 82),Z2041,Z3325⟩,⟨Z555,(R Z1285 u121 121),(R u107 Z2258 107),Z3651⟩,⟨(R (R Z748 u31 31) u47 47),Z1542,(R (R Z2538 u97 97) u121 121),Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4008,(R u1 Z211 1),(R u1 Z211 1)⟩,Z952,(R Z1901 u97 97),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z388,Z4101,Z388,Z388⟩,(R (R Z1155 u31 31) u55 55),Z2060,Z3424⟩,⟨(R u92 Z610 92),(R u92 Z1425 92),(R u125 Z2308 125),Z3756⟩,⟨Z782,(R (R Z1656 u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3952,(R u65 Z28 65),(R u65 Z28 65)⟩,Z808,Z1778,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z287,Z4033,Z287,Z287⟩,(R u92 (R u82 Z1010 82) 92),Z1958,(R Z3016 u121 121)⟩,⟨⟨(R u65 Z446 65),(R Z4135 u51 51),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1202,(R u98 Z2154 98),Z3506⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),Z2359,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3972,(R u65 Z126 65),(R u65 Z126 65)⟩,Z828,Z1824,Z2778⟩,⟨⟨Z320,Z4053,Z320,Z320⟩,Z1059,Z2014,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z517,(R (R Z4156 u51 51) u60 60),Z517,Z517⟩,Z1228,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3615⟩,⟨Z704,Z1513,Z2446,Z3879⟩⟩,⟨⟨⟨Z185,Z3991,Z185,Z185⟩,(R u82 Z903 82),Z1868,Z2859⟩,⟨⟨Z346,(R Z4073 u51 51),Z346,Z346⟩,(R u82 Z1113 82),Z2045,Z3337⟩,⟨Z559,(R u92 (R u82 Z1316 82) 92),Z2266,Z3680⟩,⟨Z755,Z1548,(R u34 (R u18 Z2561 18) 34),Z3913⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4014 u60 60),(R u65 Z226 65),(R u65 Z226 65)⟩,Z963,(R u34 Z1910 34),(R u59 (R u57 Z2916 57) 59)⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,Z1167,Z2064,Z3447⟩,⟨Z622,(R u92 Z1429 92),(R Z2324 u111 111),Z3761⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),Z2678,Z3933⟩⟩⟩,⟨⟨⟨⟨Z88,Z3956,Z88,Z88⟩,Z812,(R u107 Z1790 107),(R u125 Z2735 125)⟩,⟨⟨(R Z295 u66 66),(R Z4038 u27 27),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1025,(R (R Z1984 u47 47) u55 55),(R u92 Z3117 92)⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1213,(R u98 Z2161 98),Z3536⟩,⟨Z659,(R u125 Z1482 125),Z2364,Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2783⟩,⟨⟨Z331,Z4058,Z331,Z331⟩,Z1071,Z2020,(R u125 Z3209 125)⟩,⟨⟨Z543,Z4161,Z543,Z543⟩,Z1233,(R (R Z2247 u43 43) u60 60),Z3620⟩,⟨Z720,Z1527,(R (R Z2460 u47 47) u64 64),Z3897⟩⟩,⟨⟨⟨Z194,Z3998,Z194,Z194⟩,(R u82 Z910 82),Z1880,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z352,Z4078,Z352,Z352⟩,(R u82 Z1120 82),Z2052,Z3372⟩,⟨(R Z590 u28 28),(R u82 Z1331 82),Z2276,Z3688⟩,⟨(R (R Z774 u95 95) u111 111),Z1620,(R u98 (R u82 Z2587 82) 98),Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4018,(R u65 Z233 65),(R u65 Z233 65)⟩,Z969,(R u34 Z1924 34),(R u59 (R u57 Z2928 57) 59)⟩,⟨⟨Z404,(R Z4112 u60 60),Z404,Z404⟩,(R (R Z1180 u95 95) u119 119),(R u107 Z2094 107),Z3460⟩,⟨Z632,(R u92 Z1436 92),Z2332,Z3793⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2682,(R Z3938 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3962,(R u1 Z102 1),(R u1 Z102 1)⟩,Z816,Z1799,(R Z2749 u119 119)⟩,⟨⟨Z308,(R Z4043 u27 27),Z308,Z308⟩,Z1039,Z1997,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,Z1217,(R u107 Z2200 107),Z3543⟩,⟨Z669,(R u125 Z1493 125),Z2369,Z3861⟩⟩,⟨⟨⟨Z150,Z3981,Z150,Z150⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z2794⟩,⟨⟨Z335,(R Z4063 u60 60),Z335,Z335⟩,(R u18 Z1083 18),Z2028,Z3317⟩,⟨(R u107 Z548 107),Z1262,(R u107 Z2254 107),Z3639⟩,⟨Z724,Z1534,(R (R Z2485 u111 111) u128 128),Z3902⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4004,(R u1 Z201 1),(R u1 Z201 1)⟩,Z917,Z1892,Z2904⟩,⟨⟨Z383,(R Z4091 u51 51),Z383,Z383⟩,Z1132,Z2056,Z3395⟩,⟨(R u92 Z601 92),(R (R Z1393 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3738⟩,⟨Z778,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3922⟩⟩,⟨⟨⟨Z244,Z4024,Z244,Z244⟩,(R u18 Z986 18),(R u98 Z1938 98),(R u57 Z2971 57)⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1186,Z2117,Z3465⟩,⟨Z645,(R u92 Z1440 92),Z2341,Z3801⟩,⟨Z794,(R u98 Z1739 98),Z2696,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,Z1753,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z281,Z4029,Z281,Z281⟩,(R u92 (R u82 Z1007 82) 92),(R u98 Z1949 98),Z3007⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1192,(R u98 Z2148 98),Z3496⟩,⟨Z651,Z1447,Z2356,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3967,(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,(R u34 Z1813 34),Z2767⟩,⟨⟨Z317,(R Z4049 u27 27),Z317,Z317⟩,Z1052,(R (R Z2010 u111 111) u119 119),Z3177⟩,⟨⟨(R Z510 u66 66),Z4152,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1225,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3604⟩,⟨Z694,Z1504,Z2376,Z3875⟩⟩,⟨⟨⟨Z174,Z3986,Z174,Z174⟩,(R u18 (R Z900 u2 2) 18),Z1854,Z2802⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,(R u82 Z1107 82),Z2042,Z3327⟩,⟨(R u107 Z556 107),(R Z1286 u121 121),(R u107 Z2259 107),Z3654⟩,⟨(R (R Z749 u31 31) u47 47),Z1545,(R (R Z2539 u97 97) u121 121),Z3909⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,Z960,(R Z1903 u97 97),(R Z2911 u128 128)⟩,⟨⟨Z395,Z4104,Z395,Z395⟩,Z1156,Z2061,Z3428⟩,⟨Z613,(R u92 Z1426 92),Z2309,Z3758⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),Z2647,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3953,(R u65 Z29 65),(R u65 Z29 65)⟩,Z809,(R u107 Z1780 107),(R u125 Z2731 125)⟩,⟨⟨Z288,(R Z4034 u27 27),Z288,Z288⟩,(R u92 (R u82 Z1011 82) 92),(R (R Z1979 u47 47) u55 55),Z3111⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1210,(R u98 Z2157 98),Z3521⟩,⟨Z656,(R (R Z1471 u31 31) u61 61),Z2361,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,Z829,(R u98 Z1826 98),Z2779⟩,⟨⟨Z328,Z4055,Z328,Z328⟩,Z1063,Z2016,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R Z536 u27 27) u43 43),(R Z4157 u51 51),(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,Z1229,Z2223,Z3617⟩,⟨Z715,Z1515,(R (R Z2456 u47 47) u64 64),Z3881⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3993,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z906 82),Z1874,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z347,Z4074,Z347,Z347⟩,(R u82 Z1114 82),Z2046,Z3339⟩,⟨Z565,(R u92 (R u82 Z1325 82) 92),Z2267,Z3682⟩,⟨Z761,Z1551,(R u98 (R u82 Z2577 82) 98),Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4015,(R u65 Z227 65),(R u65 Z227 65)⟩,Z964,(R u34 Z1911 34),(R u57 Z2922 57)⟩,⟨⟨Z401,(R Z4108 u51 51),Z401,Z401⟩,(R (R Z1177 u95 95) u119 119),(R u57 Z2070 57),Z3452⟩,⟨Z628,(R u92 Z1430 92),Z2329,Z3762⟩,⟨Z787,(R u34 Z1714 34),Z2679,(R Z3934 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3957,(R u1 Z91 1),(R u1 Z91 1)⟩,Z813,Z1791,Z2736⟩,⟨⟨(R Z296 u66 66),(R Z4040 u27 27),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1027,Z1985,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z455,(R Z4141 u51 51),Z455,Z455⟩,Z1214,(R u98 Z2163 98),Z3538⟩,⟨Z660,Z1490,Z2365,Z3835⟩⟩,⟨⟨⟨Z139,Z3977,Z139,Z139⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2788⟩,⟨⟨Z332,(R Z4059 u51 51),Z332,Z332⟩,Z1072,Z2021,(R u125 Z3211 125)⟩,⟨⟨Z544,(R Z4163 u60 60),Z544,Z544⟩,Z1234,(R u107 Z2250 107),Z3632⟩,⟨Z721,Z1528,Z2474,Z3899⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3999,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z912 82),Z1881,Z2897⟩,⟨⟨Z353,Z4079,Z353,Z353⟩,(R u82 Z1121 82),Z2053,Z3373⟩,⟨Z593,(R u92 Z1369 92),Z2285,Z3726⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2623,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4019,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z973 18),(R u98 Z1932 98),(R u57 Z2932 57)⟩,⟨⟨Z405,Z4113,Z405,Z405⟩,(R (R Z1181 u95 95) u119 119),Z2097,Z3462⟩,⟨Z633,(R u92 Z1437 92),Z2333,Z3794⟩,⟨Z791,(R u98 Z1735 98),Z2690,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3963,(R u1 Z103 1),(R u1 Z103 1)⟩,Z817,(R u34 Z1801 34),Z2753⟩,⟨⟨Z309,(R (R Z4044 u27 27) u51 51),Z309,Z309⟩,Z1044,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,Z1218,(R u107 Z2205 107),Z3589⟩,⟨Z670,(R Z1494 u95 95),Z2370,Z3866⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,(R u18 Z886 18),(R u98 Z1840 98),Z2795⟩,⟨⟨Z336,Z4064,Z336,Z336⟩,(R u18 Z1087 18),Z2031,Z3318⟩,⟨Z550,Z1264,(R u107 Z2255 107),Z3641⟩,⟨Z726,Z1538,(R (R Z2486 u111 111) u128 128),Z3903⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4005 u51 51),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z941 u27 27) u51 51),Z1893,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z384,Z4093,Z384,Z384⟩,(R (R Z1151 u31 31) u55 55),Z2057,Z3397⟩,⟨Z606,(R u92 Z1421 92),(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨Z779,(R u92 Z1643 92),(R (R Z2642 u119 119) u123 123),(R Z3923 u27 27)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4025,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z997 82),(R u98 Z1942 98),(R u57 Z2972 57)⟩,⟨⟨(R u1 Z421 1),(R Z4127 u51 51),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1187,(R u34 Z2128 34),Z3467⟩,⟨Z646,(R u92 Z1441 92),Z2342,Z3803⟩,⟨Z795,(R u98 Z1740 98),Z2697,Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
