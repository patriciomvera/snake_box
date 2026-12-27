import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2577934 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4058562945234340462606) (lf 53332287348761) (lf 3326245)) (node (lf 113809185431687) (lf 4501284810151336165402) (lf 4722803383716721393744) (lf 102265050841116)) (node (lf 118207768879239) (lf 127007486173319) (lf 1062978719843958954) (lf 12482797626)) (node (lf 87421510402190) (lf 62128917192777) (lf 1990871) (lf 133055940280416))) (node (node (lf 11208302727) (lf 16174686383) (lf 123709622395033) (lf 3342691)) (node (lf 1187857) (lf 139100906021021) (lf 128658297348290) (lf 13087522846)) (node (lf 119309428007049) (lf 14564270217) (lf 7584210991) (lf 14362894422)) (node (lf 352291) (lf 123709085524113) (lf 16711884985) (lf 133057014022256))) (node (node (lf 2885902347) (lf 133053122240658) (lf 68725987057755) (lf 9664413712)) (node (lf 5570256915) (lf 1507504) (lf 15504007335) (lf 737315)) (node (lf 87421711769747) (lf 14832738507) (lf 132506990739664) (lf 16912449603)) (node (lf 7046897705) (lf 1744981) (lf 4722929499900524331068) (lf 7046897705))) (node (node (lf 13758603405) (lf 66524279136309) (lf 1135030266232471708) (lf 13087473688)) (node (lf 30238650343447) (lf 1745097) (lf 136355549880520) (lf 136351119769646)) (node (lf 121506572181645) (lf 114912858300559) (lf 2007157) (lf 128657222615126)) (node (lf 1400973) (lf 48934106488855) (lf 909375) (lf 1400973)))) (node (node (node (lf 1204363) (lf 96768768688294) (lf 66526963769369) (lf 3350935)) (node (lf 96217938911371) (lf 103366643826858) (lf 123709890961617) (lf 10469720092)) (node (lf 118208171532423) (lf 5436416071) (lf 68727060930637) (lf 12482986042)) (node (lf 87421510402190) (lf 132505178595533) (lf 1761463) (lf 15704342629))) (node (node (lf 13355835527) (lf 16174686353) (lf 51133398278219) (lf 3219847)) (node (lf 114910844559497) (lf 16980091037) (lf 860261) (lf 123155906297886)) (node (lf 972878684850667656) (lf 58829979639883) (lf 7449927759) (lf 15033983072)) (node (lf 1368103) (lf 8855378520966094717072) (lf 8389615723) (lf 138554706460786))) (node (node (lf 10403045515) (lf 30239992635415) (lf 53332555767837) (lf 128652524994576)) (node (lf 10403111059) (lf 680003) (lf 1908841) (lf 102266258800686)) (node (lf 102814874558603) (lf 14027432077) (lf 1085497268139327664) (lf 123159127523406)) (node (lf 58827026554891) (lf 14832804051) (lf 139104597409980) (lf 58827026554891))) (node (node (lf 43432789811215) (lf 12416639129) (lf 6510338135) (lf 123155503644696)) (node (lf 30238650327059) (lf 47834058006599) (lf 4501501009324950700106) (lf 13087719478)) (node (lf 990895282651873428) (lf 936862535504150670) (lf 139104933028083) (lf 138552827412566)) (node (lf 1941681) (lf 423386749323591750) (lf 8658067569) (lf 1941681)))) (node (node (node (lf 1543626759) (lf 1450033) (lf 123709622509769) (lf 3342661)) (node (lf 113810124955783) (lf 1548349) (lf 15101264080) (lf 131951865233436)) (node (lf 7896026205551422750854) (lf 14027399367) (lf 139104127639757) (lf 128655343566906)) (node (lf 18144022437905) (lf 114912858284177) (lf 576527280542384216) (lf 131956831289446))) (node (node (lf 7305658333200028598407) (lf 32439284424723) (lf 67626072694811) (lf 9663963152)) (node (lf 936845489248256140) (lf 4228309039) (lf 495453140528185382) (lf 133051511095326)) (node (lf 50029859676187) (lf 129206509478091) (lf 1974385) (lf 15704342595)) (node (lf 56628540203047) (lf 1728595) (lf 8255332443) (lf 56628540203047))) (node (node (lf 13624369291) (lf 279253416822489110) (lf 123709890928797) (lf 138548129792016)) (node (lf 7748434236364146507923) (lf 1728707) (lf 66528037642281) (lf 117659421818926)) (node (lf 837756402579759242) (lf 44535523139655) (lf 549502933931802674) (lf 131955220676686)) (node (lf 15772016811) (lf 14564368533) (lf 1056891) (lf 15772016811))) (node (node (lf 43433863536651) (lf 1531963) (lf 6376087631) (lf 131951596797976)) (node (lf 47830836371463) (lf 98531217785703672605851654) (lf 130307900334283) (lf 123157516910646)) (node (lf 18144022454287) (lf 1712209) (lf 138555110105330) (lf 15704342618)) (node (lf 1433647) (lf 14564384967) (lf 8657969249) (lf 1433647)))) (node (node (node (lf 4764917767) (lf 1450159) (lf 119311441666201) (lf 3342667)) (node (lf 7600770206283894702214) (lf 12685107357) (lf 106993846205060452603936802) (lf 95668115193886)) (node (lf 101715094462613) (lf 14564335817) (lf 16175177933) (lf 138550948364346)) (node (lf 53328528777241) (lf 132506252353741) (lf 16712114393) (lf 131957099724906))) (node (node (lf 1138699) (lf 133603213631667) (lf 4501428942383386017818) (lf 9664225296)) (node (lf 1812127763) (lf 12617973936) (lf 128108608643239) (lf 12214255651)) (node (lf 50029859659795) (lf 1679437) (lf 132507057856721) (lf 16241279043)) (node (lf 127005338427527) (lf 63228026183699) (lf 8255135803) (lf 127005338427527))) (node (node (lf 9731940491) (lf 12282290327) (lf 139103053717661) (lf 95667712540696)) (node (lf 116558434312338) (lf 1646787) (lf 136905372803273) (lf 126455514972206)) (node (lf 3394471143134332141580) (lf 4058707078566841499662) (lf 134706483716275) (lf 14362034262)) (node (lf 129204361715851) (lf 9003002018649834406036) (lf 1007727) (lf 129204361715851))) (node (node (lf 43433863667727) (lf 67623924949019) (lf 6375989279) (lf 86871887822876)) (node (lf 118207768879251) (lf 113812943986823) (lf 129758144512202) (lf 131953610063926)) (node (lf 3468267126628559273998) (lf 53331750412305) (lf 2040039) (lf 16912449626)) (node (lf 61026049777679) (lf 1777753) (lf 3326211) (lf 61026049777679))))) (node (node (node (node (lf 1138823) (lf 97318524510351) (lf 66526426882073) (lf 3309863)) (node (lf 96217938927759) (lf 4501284809600976371738) (lf 4722803383716721393696) (lf 13087506460)) (node (lf 100615985488019) (lf 7896134315035445444742) (lf 129207784521898) (lf 13087752250)) (node (lf 10671571094) (lf 53331750363153) (lf 1990839) (lf 136354475212896))) (node (node (lf 13355786375) (lf 132503030849681) (lf 136904298930329) (lf 3342697)) (node (lf 44533509398537) (lf 1548445) (lf 133056343859394) (lf 113260301500446)) (node (lf 828746454143238280) (lf 15638012041) (lf 7449960551) (lf 737347)) (node (lf 417827) (lf 132505178546321) (lf 136905641238745) (lf 136355548954736))) (node (node (lf 5033385995) (lf 3825639475) (lf 53332555816989) (lf 123154966773776)) (node (lf 10134659219) (lf 1597507) (lf 127008828350631) (lf 15435874339)) (node (lf 87421711769739) (lf 15906480331) (lf 132506990739632) (lf 16913031292)) (node (lf 1400875) (lf 5973385299) (lf 139104664395965) (lf 1400875))) (node (node (lf 1171471) (lf 31339772715033) (lf 1135030266232406172) (lf 113259898847256)) (node (lf 47830836387863) (lf 1745101) (lf 1925227) (lf 138550143057966)) (node (lf 121508719730837) (lf 114912858267791) (lf 68727597867123) (lf 131955757547606)) (node (lf 1941675) (lf 52232641470535) (lf 778303) (lf 1941675)))) (node (node (node (lf 1597579) (lf 96768768688270) (lf 123709622509781) (lf 3178821)) (node (lf 113810124955787) (lf 103366643826842) (lf 123709823844560) (lf 123155772080156)) (node (lf 118209782210711) (lf 5973286983) (lf 139104396091627) (lf 123157785346106)) (node (lf 18144022470681) (lf 114912858316945) (lf 1117025763931635894) (lf 16107044965))) (node (node (lf 11208417415) (lf 1466419) (lf 67626206978131) (lf 83572547584016)) (node (lf 792713258540826760) (lf 4228341815) (lf 1892455) (lf 126454441230366)) (node (lf 972878684850651272) (lf 50033081278475) (lf 7449927727) (lf 1597541)) (node (lf 30239724216359) (lf 8855446076609906966672) (lf 8389615707) (lf 138555109113976))) (node (node (lf 11476787339) (lf 279253966913945638) (lf 53332555702301) (lf 131951059927056)) (node (lf 12013723795) (lf 811075) (lf 66528037642343) (lf 11677491246)) (node (lf 102815008776339) (lf 15906611405) (lf 1990771) (lf 13825253454)) (node (lf 10994736881380117200906) (lf 14295916693) (lf 139104597278908) (lf 10994736881380117200906))) (node (node (lf 43433863553039) (lf 16711622839) (lf 6510338127) (lf 10201374744)) (node (lf 47830836371475) (lf 56630687948871) (lf 4501501009324950700074) (lf 113261912113206)) (node (lf 990895282651873420) (lf 114363102478478) (lf 139104664576213) (lf 15033172058)) (node (lf 1548429) (lf 423386749323591702) (lf 8658067553) (lf 1548429)))) (node (node (node (lf 2617368583) (lf 26941189333009) (lf 136904298930391) (lf 3162439)) (node (lf 113811198697607) (lf 68723570860085) (lf 123709823844560) (lf 133051376877596)) (node (lf 1253401) (lf 14564270279) (lf 16980484331) (lf 131953878499386)) (node (lf 53328528793625) (lf 132506252353743) (lf 576527280542384184) (lf 133056342933606))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 4501428942933745877066) (lf 95667175669776)) (node (lf 936845489248256136) (lf 4228309023) (lf 495452590436827174) (lf 136350046027806)) (node (lf 50029725442067) (lf 129206509461643) (lf 62129856946257) (lf 15705071722)) (node (lf 56628540137479) (lf 50033618231379) (lf 8255332411) (lf 56628540137479))) (node (node (lf 13624500363) (lf 101717107957911) (lf 139103322218701) (lf 85772107743256)) (node (lf 86321931657363) (lf 1859779) (lf 108807751488355205353373736) (lf 11677679662)) (node (lf 837755303000948874) (lf 44535523106831) (lf 549502383035138098) (lf 133054732320846)) (node (lf 15772115115) (lf 16443482325) (lf 1056879) (lf 15772115115))) (node (node (lf 25840603750407) (lf 33539064487979) (lf 6376087583) (lf 133051108442136)) (node (lf 47832447049751) (lf 98531217821732469624815622) (lf 130307900334251) (lf 12214640694)) (node (lf 17044242358287) (lf 53331750412365) (lf 136355885498580) (lf 16107044954)) (node (lf 26941189349415) (lf 14564384919) (lf 3162371) (lf 26941189349415)))) (node (node (node (lf 2582715319200744800263) (lf 11879702673) (lf 136904298930389) (lf 3342675)) (node (lf 7600842263877932630150) (lf 16980091067) (lf 106994141352965631956762658) (lf 100066161770526)) (node (lf 119307280507029) (lf 15638077641) (lf 7584211051) (lf 13825065027)) (node (lf 53328528777233) (lf 123709085556881) (lf 16712114361) (lf 133056611369066))) (node (node (lf 1812062219) (lf 133603213598867) (lf 1810525) (lf 13087408144)) (node (lf 3422740499) (lf 12617973936) (lf 15638257863) (lf 12482723875)) (node (lf 32437673615371) (lf 5436448843) (lf 132507057856689) (lf 16241942642)) (node (lf 100067236438150) (lf 102157552558725185994768402) (lf 2072701) (lf 100067236438150))) (node (node (lf 10537246859) (lf 828762948696850582) (lf 139103053652125) (lf 100065759117336)) (node (lf 116558702747794) (lf 1679555) (lf 136355549880550) (lf 128654538260526)) (node (lf 103914386186389) (lf 4058707078566841466894) (lf 16309313747) (lf 123159664394326)) (node (lf 1053944579064422538) (lf 1761367) (lf 1007711) (lf 1053944579064422538))) (node (node (lf 87420906365067) (lf 67623924883483) (lf 1843297) (lf 10469269532)) (node (lf 87421443301511) (lf 118210990497927) (lf 129758144512170) (lf 133053121708086)) (node (lf 3468267126078467915790) (lf 62127843434513) (lf 2040023) (lf 126458870415456)) (node (lf 4058562945784431853606) (lf 66526426882133) (lf 3350935) (lf 4058562945784431853606))))) (node (node (node (node (lf 1204359) (lf 97318524477583) (lf 66526963769429) (lf 3309867)) (node (lf 113810124972175) (lf 102816351084699) (lf 4722803383716721328160) (lf 113260167282716)) (node (lf 118208171532435) (lf 8486466154191170060422) (lf 1941613) (lf 113262180548666)) (node (lf 10671571086) (lf 62128917192721) (lf 1892567) (lf 138553498501216))) (node (node (lf 10134610055) (lf 1450129) (lf 9150593986187843240136) (lf 3162479)) (node (lf 97316511015049) (lf 2072765) (lf 133056612294850) (lf 117658348077086)) (node (lf 972861642219094152) (lf 1663051) (lf 7449960527) (lf 1597530)) (node (lf 811043) (lf 132506252353681) (lf 1121530463204868280) (lf 138554572243056))) (node (node (lf 9597722763) (lf 1499191) (lf 51133398294557) (lf 9664503824)) (node (lf 10403094675) (lf 581699) (lf 15503777959) (lf 16107044899)) (node (lf 102815008792731) (lf 14832771277) (lf 132506990543024) (lf 117661569302606)) (node (lf 32438747488267) (lf 7852433491) (lf 139104127525053) (lf 32438747488267))) (node (node (lf 17043571204107) (lf 66524279136297) (lf 1135028616360984732) (lf 117657945423896)) (node (lf 47830433718279) (lf 116561924391106) (lf 61030211084363) (lf 102266795671606)) (node (lf 846763051944411276) (lf 113813078204559) (lf 66528306159669) (lf 133055269191766)) (node (lf 1548465) (lf 52232641470487) (lf 576527829895462974) (lf 1548465)))) (node (node (node (lf 1597587) (lf 96768768655502) (lf 136903762043093) (lf 3195205)) (node (lf 113811198697611) (lf 103366643761306) (lf 15101296856) (lf 126454307012636)) (node (lf 6715326495144419672198) (lf 7047028807) (lf 132507057873101) (lf 12483076154)) (node (lf 18144022470673) (lf 123709085573321) (lf 2039929) (lf 16241279077))) (node (node (lf 13355901063) (lf 32439284441139) (lf 51133398278171) (lf 85771570872336)) (node (lf 936828446616682632) (lf 4228341807) (lf 495453140528414790) (lf 128653464518686)) (node (lf 1269787) (lf 58829979607051) (lf 7449731119) (lf 15435874371)) (node (lf 56628540153895) (lf 8855446076609906933904) (lf 8389615675) (lf 56628540153895))) (node (node (lf 13624270987) (lf 279253966913945622) (lf 68725987057693) (lf 133050571571216)) (node (lf 12013756563) (lf 1630403) (lf 66527500754985) (lf 13087653934)) (node (lf 102815008776331) (lf 14832738445) (lf 549502933931933778) (lf 126457662455886)) (node (lf 12550791339) (lf 14832836821) (lf 139104060407996) (lf 12550791339))) (node (node (lf 25840603750411) (lf 16711622809) (lf 6510338079) (lf 126454038577176)) (node (lf 47832446984211) (lf 47834057990151) (lf 4501501009324950503466) (lf 117659958689846)) (node (lf 990895282651824268) (lf 114363102445710) (lf 139104933028053) (lf 827482)) (node (lf 1941693) (lf 423386749323493398) (lf 8658034801) (lf 1941693)))) (node (node (node (lf 4764852231) (lf 62125695688745) (lf 123709622509721) (lf 3211591)) (node (lf 113811198828687) (lf 68723570860061) (lf 1859683) (lf 136349911810076)) (node (lf 31338296188951) (lf 15638012103) (lf 139104396091597) (lf 133053390143546)) (node (lf 53328528793617) (lf 123709085573265) (lf 576527280542253112) (lf 136354877866086))) (node (node (lf 109960827576454) (lf 63225610002451) (lf 4501428942933745877018) (lf 100065222246416)) (node (lf 936845489248239752) (lf 4228243487) (lf 15638257891) (lf 138549069316126)) (node (lf 50031738724379) (lf 927853687049044106) (lf 70926084186161) (lf 16107044931)) (node (lf 88859811084653856798556166) (lf 63228026216531) (lf 8255266907) (lf 88859811084653856798556166))) (node (node (lf 7453250302387237781643) (lf 12416639155) (lf 123709890863261) (lf 86871619387416)) (node (lf 117108257235091) (lf 630857) (lf 136905372803303) (lf 123156980039726)) (node (lf 837756402512576650) (lf 43435743043599) (lf 16443662563) (lf 136353267253326)) (node (lf 102816082649227) (lf 14832803989) (lf 1056863) (lf 102816082649227))) (node (node (lf 43432789794823) (lf 33539064422427) (lf 6376054863) (lf 136349643374616)) (node (lf 47832446984199) (lf 118211393167559) (lf 130307900137643) (lf 126456051843126)) (node (lf 3468267126628559306774) (lf 53331750412361) (lf 138554908754132) (lf 16241279066)) (node (lf 34637770743847) (lf 14430036119) (lf 3187075) (lf 34637770743847)))) (node (node (node (lf 9597689991) (lf 16174686383) (lf 123709622493337) (lf 3318163)) (node (lf 7600842271574581174410) (lf 12685107357) (lf 106994141370980030466244642) (lf 102265185058846)) (node (lf 101715094462601) (lf 14027399305) (lf 7584211047) (lf 13826023502)) (node (lf 53328528744465) (lf 132505178579089) (lf 16712016089) (lf 136355146301546))) (node (node (lf 2885804043) (lf 102266796662930) (lf 53332555817045) (lf 113259361976336)) (node (lf 5570224147) (lf 1540280) (lf 15638257831) (lf 1597475)) (node (lf 50029859659787) (lf 5167996941) (lf 132507057660081) (lf 16643981379)) (node (lf 126456052375686) (lf 102158438020455122562727954) (lf 4722929499901061333084) (lf 126456052375686))) (node (node (lf 10537279629) (lf 1515577) (lf 1135030266232471756) (lf 102264782405656)) (node (lf 1237015) (lf 1745091) (lf 131957033582792) (lf 131953073193006)) (node (lf 121506572230805) (lf 4058707078016750108686) (lf 16309313715) (lf 14362124374)) (node (lf 1450155) (lf 48934106587159) (lf 1007679) (lf 1450155))) (node (node (lf 87420906365063) (lf 4501284810151336230954) (lf 53332555800657) (lf 95667980976156)) (node (lf 100615985504407) (lf 127008023109831) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 87421577519247) (lf 62128917192781) (lf 2039991) (lf 128657893703776)) (node (lf 4058562945784431853582) (lf 53332287348809) (lf 3178789) (lf 4058562945784431853582))))) (node (node (node (node (lf 1597575) (lf 96218744414351) (lf 66526963769417) (lf 3309875)) (node (lf 113811198713999) (lf 846779546229620890) (lf 4722803383716452892704) (lf 117658213859356)) (node (lf 100615985488007) (lf 1646665) (lf 68727060930667) (lf 117660227125306)) (node (lf 10671538318) (lf 123709085573325) (lf 1892535) (lf 15435874405))) (node (node (lf 11208351879) (lf 1974449) (lf 9150562459341049888920) (lf 3187075)) (node (lf 114908697059465) (lf 16980091037) (lf 827491) (lf 10603937822)) (node (lf 972878684850667668) (lf 50033081294923) (lf 7449960495) (lf 15033172035)) (node (lf 1315106070263562274) (lf 8265082710607389065360) (lf 8389615731) (lf 136355683172466))) (node (node (lf 10403029131) (lf 31339772796967) (lf 68725718605853) (lf 126453501706256)) (node (lf 12013707411) (lf 614467) (lf 1044962122311188646) (lf 100067235512366)) (node (lf 102814874558611) (lf 15906513101) (lf 132506722107568) (lf 13825163342)) (node (lf 58827831894059) (lf 14564368595) (lf 139104597410012) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 66524279136281) (lf 6510338139) (lf 10201284632)) (node (lf 47832447000599) (lf 1630279) (lf 59930565173323) (lf 12214362166)) (node (lf 990878240020267148) (lf 114363102478534) (lf 68727329415253) (lf 136353804124246)) (node (lf 1450125) (lf 47834326425623) (lf 8658067577) (lf 1450125)))) (node (node (node (lf 106662426919046) (lf 96218677297294) (lf 119311441764505) (lf 3293509)) (node (lf 96217938911367) (lf 102816283967642) (lf 15101296848) (lf 128653330300956)) (node (lf 7896026202252887867526) (lf 5973352521) (lf 16175177963) (lf 126456320278586)) (node (lf 53328528793629) (lf 132505178595529) (lf 66528306077785) (lf 128658296356966))) (node (node (lf 13356032135) (lf 63225610018867) (lf 50033349713947) (lf 86871082516496)) (node (lf 7674638247921714299016) (lf 4228341791) (lf 495453140528414758) (lf 131951999451166)) (node (lf 32437673631771) (lf 99740291179273090748661770) (lf 110620845065368920025317422) (lf 15436636262)) (node (lf 30239724199943) (lf 8855446076609772716176) (lf 8255332459) (lf 30239724199943))) (node (node (lf 11476885643) (lf 279253966913847318) (lf 139103322218709) (lf 136349106503696)) (node (lf 14161240211) (lf 1663171) (lf 66528037642313) (lf 113261375242286)) (node (lf 837756402579759250) (lf 1695823) (lf 549502933931933746) (lf 128656685744206)) (node (lf 11745452171) (lf 16443449557) (lf 1139544861982818492) (lf 11745452171))) (node (node (lf 43432789794827) (lf 136351858475160) (lf 6376087639) (lf 128653061865496)) (node (lf 30238650327047) (lf 56630687883271) (lf 4501501008774590709802) (lf 12214550582)) (node (lf 1302559) (lf 113813011087502) (lf 1135043461982863572) (lf 15435874394)) (node (lf 1941645) (lf 423386199232135190) (lf 8658034785) (lf 1941645)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 136903762043081) (lf 3342663)) (node (lf 6420178585566483398790) (lf 1548475) (lf 63229100089443) (lf 138548935098396)) (node (lf 84122774184073) (lf 13490512009) (lf 16980517101) (lf 136351925076026)) (node (lf 18143888220177) (lf 132505178595473) (lf 576527279736946744) (lf 138553901154406))) (node (node (lf 109961364447366) (lf 92487031319405306755432466) (lf 4501428942933745811482) (lf 102264245534736)) (node (lf 1204243) (lf 12685090993) (lf 128108608643271) (lf 11677319203)) (node (lf 32437673615379) (lf 1053954476615417994) (lf 70926084153393) (lf 16107724912)) (node (lf 127005875364007) (lf 50033618214931) (lf 8255266875) (lf 127005875364007))) (node (node (lf 86321394720907) (lf 12416639143) (lf 139103322218653) (lf 10200834072)) (node (lf 117108525703317) (lf 11953940565911115726914) (lf 132506789404873) (lf 11677769774)) (node (lf 1286173) (lf 4058707078566841499718) (lf 16443662515) (lf 138552290541646)) (node (lf 129205167055019) (lf 16443416725) (lf 1056831) (lf 129205167055019))) (node (node (lf 43433863536647) (lf 32439015923739) (lf 6376054815) (lf 138548666662936)) (node (lf 87421443301523) (lf 127007486189767) (lf 129207851638955) (lf 128655075131446)) (node (lf 3468267126628559306766) (lf 62128917192783) (lf 2040051) (lf 16643981402)) (node (lf 61026049810471) (lf 972895731106496662) (lf 3293443) (lf 61026049810471)))) (node (node (node (lf 10134560903) (lf 11879702673) (lf 136904298930377) (lf 3309923)) (node (lf 7600842271574581174406) (lf 16980091067) (lf 133606435250403) (lf 10603749406)) (node (lf 119309428007061) (lf 15638143177) (lf 7584211023) (lf 14362001475)) (node (lf 319523) (lf 132506252353737) (lf 16712016057) (lf 138554169589866))) (node (node (lf 5033287691) (lf 133053390700723) (lf 53332555817037) (lf 117657408552976)) (node (lf 3422773267) (lf 1540272) (lf 128108608413863) (lf 14362001443)) (node (lf 50031738740763) (lf 14027432139) (lf 132506789224625) (lf 16644595832)) (node (lf 3825541159) (lf 1089987672217763986) (lf 4722929499901061201980) (lf 3825541159))) (node (node (lf 13758505101) (lf 31339772813337) (lf 1008927826794610844) (lf 10201096216)) (node (lf 30238247673875) (lf 1679561) (lf 136355080093896) (lf 133052584837166)) (node (lf 103914386186381) (lf 114912858300615) (lf 1099011914909499570) (lf 126458199326806)) (node (lf 1548459) (lf 52232775721031) (lf 909407) (lf 1548459))) (node (node (lf 96216999387271) (lf 4501284810151336230938) (lf 53332555800609) (lf 100066027552796)) (node (lf 118208171548823) (lf 118211393151111) (lf 129758144315562) (lf 138550679928886)) (node (lf 87421510402190) (lf 53331750395921) (lf 1990887) (lf 131956428636256)) (node (lf 4058562945784431820814) (lf 66526963769431) (lf 3309861) (lf 4058562945784431820814))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc28f846b06ad 0x147428f874c8f5b 0xb1416584ac8f5f 0x1ece18c82e48f63) (w 0x1ed61b7831106d5 0x1ede3c885210db1 0x1edc28e852b0db9 0x1ee603381fc8f6f)) (q (w 0x19b23ddc1b10965 0x4fc0ba47bd8812 0x1f061c5836a8f7f 0x1ef63ca87bd0ef5) (w 0xb923e1c13f0e15 0x132c2c847c58832 0x1dbc09f870e8f8f 0x1f2e28e85e48f93))) (q (q (w 0x1f3616782d309f1 0xdb43e7c33f0f65 0xe2c1c882e48fa3 0x1f4e0eb820e8723) (w 0x1a423eac1b103f5 0xdb23ebc7730886 0x3240c247d985ce 0x75c34e47db830e)) (q (w 0x3ec0c347dd8d32 0x1f8626485908fbf 0x1f8e1c2819d090d 0x1f962da85b70e11) (w 0x1f9e28d85230f21 0x1fa623384690eb1 0x1fae3ad846f0ed5 0x4fc0bb47e98fd2)))) (q (q (q (w 0x1f463e8836e8fdb 0x1fbe233846d0d4d 0x1fbc3b584730d51 0x1fc60e381fc8fdf) (w 0x1fce31f82fd0c8d 0x12c23fac23b001d 0x132c2cb47f78996 0x17223fdc5e70ff3)) (q (w 0x15023fec1df03c6 0xa6438c47ff8a16 0x200e211812a9003 0xb02402c4210921) (w 0xa9c40048078442 0x20261c984909003 0x60a405c0ff030d 0x1a64368880d81fe))) (q (q (w 0x204604a8184901f 0x492409c721001d 0x1baa40ac41501fe 0x3a40bc6c7012a) (w 0x206636386e90112 0x124240dc2a70d69 0x11bc353481d873e 0x2086155869c903f)) (q (w 0x208e38485ab0e31 0x1fa2412c725001d 0x11bc3b44827901a 0x1d0c00748298ef2) (w 0x20b6394800e9057 0xb02417c703001d 0x1842418c2bd03ca 0x20ce30082d70bf6))))) (q (q (q (q (w 0x114c227838d05c9 0xd9a41ac48d0922 0xe1c247483785fa 0x107417284531073) (w 0xb9241dc8350842 0xafa41ec453089e 0x21062e6883f83d2 0x103c3e24843854a)) (q (w 0x1f160db8208881f 0x211636980950e8d 0x211e23884750eb1 0x1c84424c83b0e89) (w 0x1d1a425c46f08e2 0x1d22426c8250116 0x3a427c82d0116 0x1c843a288518116))) (q (q (w 0x1d6a429c84f08d2 0x214c42ac46b08ea 0x6140c180f701fe 0x1d2404a86d490a7) (w 0x216612e824e90af 0x11a43a280950da1 0x240a7485b90ae 0xe1c172414f82a2)) (q (w 0x1a8c23b874482a3 0x11e423a86a490bb 0x11bc377485d90ba 0x119c3bc485f8dda) (w 0xd1c2e348618f0a 0x219617288638ae6 0x48a433c6e9001d 0x82a434c26901fa)))) (q (q (q (w 0x86415f486b839e 0x1bf2437c2a510db 0x21c637886ed07fe 0x612439c52103fd) (w 0x21de0a688758116 0x1bac43cc83b0dfd 0xa5c372487b8dd2 0x21fe04a820a90fb)) (q (w 0x1b9415882190d91 0x220e2d385be9103 0xafa442c60b05ad 0x220438c8887854a) (w 0x1fd40a686989113 0x222e36386cd0566 0x1a6c374814d0fe9 0x222e44582b50562))) (q (q (w 0x2236357851f0d45 0x17ee0d385fb0c01 0x60a300c0890309 0x22460a5888f81ee) (w 0x224e23b84690d51 0xa2a44ac1dd0511 0x224400748978536 0x1b3a44cc6e50dd2)) (q (w 0x209244dc08b0112 0x82244ec14d0296 0x2240c4489f83ae 0x52c00748a1829a) (w 0x2540c448a3829a 0x229e24f84fa914b 0x1ad2454c39f1079 0xed421a48ab8bce)))))) (q (q (q (q (q (w 0x200e1368802915b 0x22be3ab83930f49 0x1ba437f88a90df1 0x17ac2f387829153) (w 0x17b42f887829163 0x1bc42f786fc9167 0x1e1443786d4916b 0xdac1a0848e916f)) (q (w 0xafa45cc095070e 0x22f615288bb844e 0x22fe1ea816301b5 0xb92460c2cd0609) (w 0x123c1b382cf0682 0x1c442dc87709187 0x147439b47e58fca 0xe1c46148c58e5e))) (q (q (w 0x232606188be918f 0x232e0958129091a 0x233634c82af0d91 0x233415a82ad0d39) (w 0x3140ad80da919b 0x21a4465818307a2 0x232e13482bd01fa 0x1d6240fc81f0d49)) (q (w 0x207e40f847708e6 0x233e357851b0d59 0x1a8a468c1b7041d 0x1ab2469c6ab0a52) (w 0x179246ac6a30a4a 0x11cc3bb48d78b4e 0x1b3400748d98d66 0xf540ae80da91b7)))) (q (q (q (w 0x1c7400748dd818a 0x1d6c23686a491bf 0x125c356446d9126 0x75410548938d62) (w 0x238e15a81fe91c3 0x15142a1831b09bd 0x148c28e879891cb 0x1aac097868c91cf)) (q (w 0x17bc3d148e98e1e 0x151a459c8b30efe 0x1b72475c319063e 0x1b6a476c7990a4e) (w 0x23b647685210a36 0x23be36883ff0dc1 0x23c636a85270ef9 0x1a2c3c284470ed5))) (q (q (w 0xb8417183ae91e7 0x23de2b1859491eb 0xa0247cc30106d9 0x23f614a88fb838e) (w 0x1fa247fc4030b29 0x8cc13f490187b6 0x24162ed854e9207 0x1df43bd8907892e)) (q (w 0x24263c187850ac6 0xdb41b7833f066d 0x24362a1877e9217 0xa5c44ac895057d) (w 0x242411582330e16 0x1e042c486f10b0a 0x2406480875b0b02 0xfda484c00502a5))))) (q (q (q (q (w 0x1dba487c2cd05a2 0xfda488c6ef0362 0x10242ca4913881e 0x245e28385bc922b) (w 0x176c48cc2330a9d 0x2476115854e9237 0x11ac48fc4671099 0x24863f780911202)) (q (w 0x1c24491c14b0305 0x1dd42b184971236 0x119c3b886ef0ede 0x16042c285891202) (w 0x1fa43f78921020a 0x240423584670e8e 0x2496082800e9243 0x16043c949278212))) (q (q (w 0x15fc3b249298b0a 0x1fe2495c9290ebe 0x2454333492d8baa 0x16043ba85631016) (w 0x9742ea89210fd2 0x21843f7890108ce 0x240648084670eee 0x942490c2950b81)) (q (w 0x802497c1b10466 0x178c2ef8931838e 0xa2c0ef828e9267 0x24042bd87e8926b) (w 0x24445189349203 0x24e6238876a926f 0x189c2f9493b8e92 0x69c00085fd127b)))) (q (q (q (w 0x164a0e4c1c90bfb 0x844160493f8992 0x24042f185df03fe 0x158c359494180c6) (w 0x215e49c88569287 0x215c233846b1089 0x250449cc7ef10af 0x25040d889389283)) (q (w 0x15441f2824c9273 0x1faa1f2c5e30bb6 0x1fae49c877b0b0a 0x1c843a289370e0d) (w 0x24de234846b08da 0x1fa423385850edd 0x1bba3f5c9390fd6 0x119c3f589398b12))) (q (q (w 0x24dc0d489309283 0x125c2a7822b04b6 0x1d943af81030ac6 0x160c2c388130ece) (w 0x1bb404580910afa 0x1d843b4874510b6 0x11ac234894108da 0x24042f185df0bb6)) (q (w 0x12ca42dc7eb00c6 0xf8c12d89378352 0x176c2a7854d0456 0x24441681030bbe) (w 0x158c24b87490116 0x1dec42a846d0eb6 0x161c2c487830f02 0x1df4378857d0b06))))))) (q (q (q (q (q (q (w 0x24043f5885b0f0a 0x214c133866884b7 0xf4406d43e38f06 0x1fba236c1230252) (w 0x16143b347eb8306 0x15ec3af48538f2a 0x1ad2429c8530af2 0x15ec3b248559286)) (q (w 0x16043b3485b8aee 0x1dd242dc85b0f4e 0x1d92480c7e90b02 0x1bea4a0c6ed0b06) (w 0x25064a085890b02 0x1fa24a1c2951105 0x17cc00049399272 0xc4446045f38bea))) (q (q (w 0x245613389148beb 0xdb24a2c5070b81 0x158c2a84947805a 0x252e119827c9293) (w 0xdaa4a6c267049d 0xa022fac36f0bea 0x8324a7c20b0386 0x13ba4a8c20f03ba)) (q (w 0x71c3704953892e 0x11ac3a349558e2e 0x199a49dc93b08ce 0x25664058957922a) (w 0x158c2c486ef0baa 0x119c3ba857b0eee 0x158c482495b8b02 0x125c2bd8783120b)))) (q (q (q (w 0x1e042c2877b0efa 0x1fa4430895b0b02 0xbfc485495d84b6 0x20b2485c8a3029a) (w 0x424082836f00a6 0x242c0c4828f07ea 0x246c385895d0456 0x1dec3c084970ac6)) (q (w 0x1ca43be86f10f06 0x96c430893b12b6 0x16042c2857b0b12 0x6c4127425b8fd2) (w 0x96e12d87ee9217 0xb924adc2670b29 0x8cc141495d871e 0x8024afc5e30bb6))) (q (q (w 0xa542df49618362 0x258e2ed85d5089a 0x60c02580911249 0x119c49d8725030a) (w 0x257c09687e90fde 0x2444ac495f8386 0x1ddc2b185d5113a 0x255a4acc57b08ce)) (q (w 0x158c4ac8827904e 0x218449d87770e12 0x17544af87e90af6 0x119c49c87ef08ce) (w 0x24024abc4671202 0x2440c3495f88ce 0x1a240a0882512cb 0x158c4ac870912c6))))) (q (q (q (q (w 0x1c94493857b0eee 0x158c199882708ce 0x161425187770a06 0x24ec39289390af6) (w 0x257c2a587e910c2 0x175423387ef12ae 0xa3c385482784b6 0xdba430c22b0466)) (q (w 0x414493884f0666 0xd3c39483f50212 0x13c028850292af 0x23cc4a1868a92b3) (w 0x228c385882d0282 0x1fbc3c287290baa 0x1fbc4ab818692bf 0x1fa449d882704b6))) (q (q (w 0x1fac4ac895f0122 0x128c3c0856312ae 0x15ec2c285810f06 0x96c3f487ef1276) (w 0x96e41387850e52 0x1e042c488610de1 0xc6c1d347eb8b02 0x140a413c5430a8a)) (q (w 0xf92430c04b009a 0x6c40ff43e58ac6 0x257e28584fa92af 0x1b544b1c1b10495) (w 0x15842a749678bc6 0x8cc44b870892d3 0x249c0c1496b8456 0x1fa4167893b0666)))) (q (q (q (w 0x25be0eb820a92db 0x259c45182330e15 0x1bc40c380950122 0x1e042c2877b0b12) (w 0x25b402889270b02 0x24ec3f782cf0fd2 0x25c615282bc92cf 0x259e12d896704ba)) (q (w 0x99c06789130ccd 0xd9449c8777104a 0x15ec16783310122 0x1fbc4b680510fd2) (w 0x61c49d896708ce 0x1443f482cf124e 0x92a489c7ef12da 0x6c438489738466))) (q (q (w 0x24043b78845113a 0x16142f180911272 0x11ac49381871226 0x25b4028896708ce) (w 0x24ec3f782cf0fd2 0x244e28585c69203 0x259e378857d0f05 0x25b62be857b0dd9)) (q (w 0x128a4bac2330aa5 0x128a4bbc5790aee 0x144c27c497985a6 0x1fa42c2858112f2) (w 0x7f2480c25b1202 0x11ac38e497b842e 0x177c4b0497d8e52 0x15cc3fe497f8bc6)))))) (q (q (q (q (q (w 0x260e1e785729303 0x261613380e10499 0x3420780f907ed 0x2626119824c930f) (w 0x93a499c1b11265 0x794105498b81ba 0xac0de498d83be 0xfd40c3498f841e)) (q (w 0x15cc2e349918fde 0xb8c1a083431327 0x15ec480825b066e 0x24e24cac0510b02) (w 0x61249cc6f108ce 0x24ea4cac7ef132a 0x26564c8899506de 0x2654167836f12f9))) (q (q (w 0x8f42af497d9322 0x3dc00749918b06 0x25f43f4499581f6 0x265e26b854092fb) (w 0x26663bd84670edd 0x4140c1499b8b0a 0x267e3f787e9133b 0x119c4cf889d0e11)) (q (w 0x92a4cfc0050fde 0x1c2c45187eb07c6 0x15ec2f181b1133e 0x266c3f7800d000a) (w 0x1fa42c489390fd2 0x24448f884e87c7 0x25f43f7893b069e 0x119c3b843e387c6)))) (q (q (q (w 0x14142a047eb8efa 0x25f40318932909f 0x24044cc89390fd6 0xf8c3f485850b12) (w 0x1fae1e985cc87c7 0x24063fe81e31302 0x15ec12d83e303be 0x1fbc42b87e90b02)) (q (w 0x158c3ab425b92fa 0x1fa61c9848a87c7 0x1fbe048809511b5 0x2d242bc0910fbd) (w 0xa6c2e5491f8642 0x24e62b085929267 0xdaa49dc3cd05c9 0x137c2a0497d812a))) (q (q (w 0x102c20882e49303 0x266e2f1894c9333 0xb924cfc3930a89 0xc4c17249a1883e) (w 0x26962b1854c9347 0xfda4d3c9990921 0x14142de49a99332 0x26b62b185929357)) (q (w 0x15424d7c1b1095d 0x97412649b18466 0x26d626484b09367 0x12c24cdc1b11335) (w 0x76410749b78bbe 0x5461c681509373 0x26ee2f185df0fe1 0x26f61ca808506d1))))) (q (q (q (q (w 0xdba41fc1ed107d 0xe4c1b349bf812a 0x1ba40d8872e9383 0x18c0ff85890b0a) (w 0x270439b821706de 0x26f431d89bf11b6 0xb34392846f0e42 0x177c003800b001a)) (q (w 0x11bc40949bd8bc6 0x198400749c3904a 0x26f616789bc938b 0xb5c000893d0c15) (w 0x8b411885fc8c17 0x271e26589ae927b 0x16c4e4c2a302c9 0x1d54238877680b7))) (q (q (w 0xa6c14c84649397 0x271e2ef89c6939b 0x273e412847111bd 0xb924e8c26f0579) (w 0x1ec0c249d3873e 0x1bbc23886ea93ab 0x198c238866693af 0x12441a2848c93b3)) (q (w 0xb7c171842713b7 0x1d1c237874493bb 0x3240c349df908e 0x20ce41981a693c3) (w 0x1d824f1c1e50579 0xc6424648fb91f6 0xf3c2e349e5891e 0x1b3c23a86d093cf)))) (q (q (q (w 0x27ae0d8825093d3 0x27b6383846f0e11 0x27be3ac81350d0d 0x27c63af846f0edd) (w 0x27ce368846f0da5 0x27d6332846f0ccd 0x175428384470b81 0x11bc3b949f78bb6)) (q (w 0xb8c23149f98ec6 0xe14243446188c2 0x27ee2bb86e088c7 0x27f636380670c69) (w 0x1dca4ffc5cb0dc5 0x87c1054a018b72 0x11dc07181749407 0x130e26184a2940b))) (q (q (w 0x1792503c39b091d 0x128a504c4670bd6 0x22b2251c5810b0a 0xcac3054a0b8b72) (w 0x13542a34a0d864e 0x28461578174941f 0x4fc21b4a13827e 0xedc1d9860a942b)) (q (w 0x108420e82e4942f 0x268620d89a09433 0x10da4e9c39913a5 0x286e2da83290262) (w 0x28762a381e90a81 0x5d250fc06902ed 0x194a510c2af025e 0xda511c62b031a)))))))) (q (q (q (q (q (q (q (w 0x289605a80b1003a 0x289e2d58441086d 0x28a6028804906d5 0x1862515c52d0bc9) (w 0x419785f90c12 0x18663db85e4865f 0xfb2516c5ab0da5 0x1ec0bf4a2f81ce)) (q (w 0x28ce06e83ec9463 0x5e251ac4430cf9 0x142c3714a3780d2 0x28e62f685e70dba) (w 0x1b2251dc0f307d9 0x3cc0ba4a3d851e 0x11042414a3f8566 0x290e0c7867c9483))) (q (q (w 0xfb2522c2a70579 0x11042de4a4785d6 0x292e22684829493 0x1792526c2b30bc9) (w 0x294636c8a4f8a52 0x1b8c529c2a10cf9 0x27fc52ac4410886 0xaf24ffc43b0882)) (q (w 0x184416b4a578532 0x29662d685e48c23 0x1b1a521ca4302e9 0x1f1c36e4a5b8566) (w 0x297e26584ac94bb 0x2aa530c6dd0f6e 0x14145244a63823a 0x15ac37185ab0ac2)))) (q (q (q (w 0x298653086d894cb 0x1b8c533c4410901 0x29ae0ca848294d3 0x442534c50b14d1) (w 0x1b34065800f1136 0x29be0ca848694db 0x1574538c1e30a05 0xfac216848094e7)) (q (w 0x1a6407982b302f6 0xeba53ac37100c6 0x1b1c53a808514d2 0xb8c23d88ef0b06) (w 0xd9c1b8836f0da2 0x29a62bb86cd060a 0x1b2433e88010519 0x179409f81310b56))) (q (q (w 0x3cc159804902f6 0x1b1c0318699012e 0x29d62aa8a709003 0x196406a841d024d) (w 0x29de363825d04ce 0x196406a80350249 0x29dc2cb83f90806 0x29de133859681ab)) (q (w 0x3544ca86590806 0x13cc400808b001e 0x29cc3638a750abe 0x1b743db84cb0b06) (w 0x29a436a89c1072a 0xdbc1b385770dc2 0x160436889f3060a 0x35636986d90d9a))))) (q (q (q (q (w 0x297a400c5ab0bc9 0x4b45134a698a52 0x29d624a8a7094e7 0x123253cc6dd14d2) (w 0x298253dc3cf07a6 0x29fe5388a7d892a 0x15dc37082eb0a1e 0x35436785810da2)) (q (w 0x14a452640d58db2 0xaac2f24a8188e2 0x297652e86d89507 0x14a4542c2eb06ad) (w 0x2974543c3930d9e 0x299436a848b06e2 0x1b8436883250db2 0x16044f986d30aee))) (q (q (w 0x2a261e983cf0ac2 0x23bc545c48d0da9 0xf3c1e98a89151b 0x1eda544c5770b02) (w 0x1b2415588010a1e 0x2a3e36386cd0fea 0xbac51d81850d31 0x2564199804d0d9e)) (q (w 0x13c436c8a8f1523 0x160436885830d8e 0x2a4e14d86c8951f 0x2a5636385e50556) (w 0x2a4e54a85b91525 0x2a5628585cb0f6e 0x160c1e68a8f0dc6 0x27cc54786d2952f)))) (q (q (q (w 0x13c4544855f0b02 0x63c0c18698951f 0x10ec22c84830cfa 0x33406380cb07b2) (w 0x1b1c54886cd001e 0x157c2c086d10b06 0x1b5454b8a8f0dc6 0x16044f986d30db2)) (q (w 0x3542788a890abe 0x1fd40268184951f 0xaac34c86c91146 0x2a4636386cd0566) (w 0x2a5e2c1855f0bca 0x196407382670499 0x4d413f4a99883a 0x114433e8a9b852a))) (q (q (w 0x31c3648a9907b2 0x1b3c199800f0fea 0x1b342d58a970a52 0x160436886c70db2) (w 0x2a4411585770dc2 0x2a52063c5830abe 0x2a3c06386e3107a 0x27cc36986cd0b06)) (q (w 0x3542788a890b02 0xf660988698818f 0x1edc29488090d9d 0x20f42464a8f8db2) (w 0x2a3c40086e3152b 0xfe447786d51522 0x27cc544855f018e 0x160c06a84f10da6)))))) (q (q (q (q (q (w 0x31e2bb86cd0b02 0xd9a06ac3f91519 0x1202544c36b0052 0xb9c2564a8d86e2) (w 0x2a241d7808106de 0xbac5344a8f8996 0x29a636e8a8f0d9e 0x256a532ca650da5)) (q (w 0x29945454a8f8806 0x29a2532c3d3079e 0x29a636c87b714ea 0x29a253ac02d06dd) (w 0x1b442bb86e10a1e 0x29a617180c70b02 0xb9c30f849d14c1 0x204307836d0c3a))) (q (q (w 0xe141be863305ae 0x1adc36583710702 0x20636e84e30dae 0x12021bec9ff1321) (w 0x97416040818102 0xdf428780808703 0x23bc53484f1066a 0xb8c2a586cd0daa)) (q (w 0x1b8400280030782 0x1b4c0638a650aee 0xfaa040c58113e6 0x3cc2f2817b0862) (w 0x18c04886990566 0xb9c17586cf06de 0x1b1c36c87b714fe 0x15dc37086d10b06)))) (q (q (q (w 0x16044f986d3018e 0x10c61c98a8886fb 0x28f21bec50f06f9 0xacc0bd812d027e) (w 0xdbc03180910d32 0x132c25682e707c2 0x1b3c1758a7887c3 0x12542ae84f307c2)) (q (w 0x1b6436e87b714e2 0x1b4c06385830d8e 0x1604368837d13e6 0x1a621f0c5770dc2) (w 0x7409244f3949a 0x2a0434c80fb030e 0x1b3c2d5848d07aa 0xf8428584310dc6))) (q (q (w 0xdf41fc84030cb2 0x1b442c186c70db2 0x1b4c06385770dc2 0x1b1a1bec0810b02) (w 0x111c21b43e189e6 0x4b41f081450cfa 0x1b4c2d581ed051a 0x1b8c41e893287c3)) (q (w 0x1edc11e86cd07c2 0x2a0c36443e1800a 0x13ce53b86588863 0xf824c8c02d030d) (w 0x16044f985830a1e 0xc9427884f50abe 0x31c532808106fa 0x31e1fc848c8103))))) (q (q (q (q (w 0x27ea040c57f0101 0xc12040c0811472 0x1b1a182c3671512 0xdf646682b30472) (w 0x23bc1f0c3770901 0x1b524fdc5e90882 0x1b4c36789fb091e 0x16042bb89f3060a)) (q (w 0x1b741a3834b0686 0xb9428886e30a1a 0x2062bf86cd0102 0xfa24fdc13f0869) (w 0x119c21949ff85d6 0x28f62b087c69473 0x10ca526c4730bc9 0x23bc2414a65864a))) (q (q (w 0x27a406a89fe94d3 0xd2c1a383050d9e 0x1b4436c86cd0686 0x16ac2208a3881ab) (w 0x144c28186e3064a 0xf243698a8b03c6 0x1b3406a82e5078e 0x15fc040855b0762)) (q (w 0x299a040c5770b02 0x15a42e340d588ce 0x28e6070817493d3 0x1b8c36a883d13d1) (w 0x27a636685e90be2 0x29de1bb84690901 0x54453cc3310609 0x4b421b4a7f85ca)))) (q (q (q (w 0x183e30782d69503 0x2932541c4410da5 0xc12526c2b30b56 0x2a2e3678331151a) (w 0x2a3626585ed0b21 0x4fc0988a530d91 0x2a462f7848094a7 0x65454bc2290c65)) (q (w 0x28562dc8a149533 0x14a4256c2eb0959 0x16e409a8436953b 0x2a8653e84f8953f) (w 0x2602551c5ab0c31 0xdf434c4aa58726 0x2a9e15586c886fb 0xeba536c02514d9))) (q (q (w 0xc141b78aa9810a 0x13e402983349557 0x29f653e8aad89f6 0x171a52dca5b0d31) (w 0x1b542b58aaf889e 0x2ac62f385ef0dc6 0x10ec22085c70dc5 0x1b4c55aca911567)) (q (w 0x150a55bc98106e2 0x2a644724ab9844e 0xb8c3668a7c9577 0x1b8436c86cf05d6) (w 0x160436880810aee 0x2af62648ab894fb 0x2ab424a86cf153a 0x160436882e30d9a))))))) (q (q (q (q (q (q (w 0x29f604086d914fa 0x29363db8a4d0d8d 0x228c44888510309 0x100c32c88570862) (w 0x13ca218c5ab0d9a 0x214636688a310ae 0x614045899509e5 0x13ce36688510306)) (q (w 0x214624783cd0921 0x1b1c15584f30d91 0x17942bb86e10b06 0x16ac52686990862) (w 0x160436885830d8e 0x29f40408aaf0dc6 0x1b8436e84cb0f6e 0x1b4c55286d90aee))) (q (q (w 0x10c62bb808114fa 0x13ce36783771569 0x171c22c8a531485 0x3cc55186e30b92) (w 0x1b542c186c70566 0x2042c086d10862 0x8ec3f781849147 0x13e42af8053050a)) (q (w 0x29cc147428589f6 0xb9c555832509ee 0xa1424a855d14c2 0x1b1c36682ab0d92) (w 0x23bc36e84f30b06 0x16042bb86e105c6 0x1b5445186990102 0x1722142caa30862)))) (q (q (q (w 0x1edc14286e31526 0xa2a142c5830102 0xdc455a44f38532 0x1b8421886d511de) (w 0x2042bb89810b02 0x2a82142c6d3050a 0x1b3c17580c70682 0xcfc24740c78db2)) (q (w 0x298424a84f90682 0x1b6436782eb0863 0x26564e989809147 0x1b440408a7f1146) (w 0xb942bb86e10b02 0x2a2a451c6cd050a 0x1b443668ab314ee 0x23bc55b86d30dba))) (q (q (w 0xa1417288a30daa 0x1b842c080810d9a 0x31c3e342858aee 0x1b7453d82e514fe) (w 0x1b8436886d90d9a 0x27cc14285610aee 0x2a1a063c0810b02 0x1b64063898106e2)) (q (w 0x13e419285770da2 0x16044f982850aaa 0x2af42c840c78102 0x1b544778a3d0dba) (w 0x2041428561018e 0x27cc2bb86e10db2 0x265436a40c78b02 0x17b42f78ab10dba))))) (q (q (q (q (w 0x1b342bb86e1018e 0x13542a040c78102 0x31e2bf80c6850b 0x61a3e3c5e90bc9) (w 0x10d2451c1830092 0xa0436449958262 0x27a42f686e0947b 0x130e16684c293d3)) (q (w 0xefa181c2cd0605 0xb3c19a43bf85a2 0xcde1678336866b 0x1fba3e7c2cf0f9d) (w 0xb1417947ef8116 0x72e0d081ca85e7 0x8da269c4a909a5 0xb241de42378346))) (q (q (w 0xeee16483ba877b 0xbc20dac19f0369 0x69424d42f1858a 0x12660d284988937) (w 0x21f224ec1a50939 0x17bc48a487d84d2 0x284e2398a12922b 0x289a521c0891371)) (q (w 0x17c43f14a2788ce 0x222e11c888a8fc7 0x118a440c2691101 0x16b447e4a4d8be2) (w 0x28262d58a0891fb 0x2222197c2c7065d 0xaac128488984d2 0x2616159898494a7)))) (q (q (q (w 0x9320d0c1a10391 0x11a41f641c98566 0x28361638a0c94c3 0x287a539c5ab0865) (w 0x119c5204a1f88f2 0x285e1648a169483 0x10d253bc5f10901 0xb7c4634a7b88ce)) (q (w 0x29f62008a2e918f 0x2543c3ff1521 0x17e400045f78bee 0x69e2ff81a68003) (w 0x14ba16bc60d05ad 0x189c309452f8c4a 0x14be313852e8bf3 0x17da16bc62905ad))) (q (q (w 0x187430745f78c3a 0x630480008bff 0x126224dc2cb0935 0xb2c24e44998596) (w 0x126e253849a893b 0x127224cc4a70931 0xb4c250449d894e 0x183616989768c13)) (q (w 0x3a251c2d30945 0x1af4007460f85a6 0x1876161800e8c27 0x3a312c6a1001d) (w 0x1cec00746278e5e 0x25de39b800e8c53 0x3a545c683001d 0x1ccc0074a918e7e)))))) (q (q (q (q (q (w 0x2a7631d800e9527 0x23f251fc477147d 0x11cc50a48fd855a 0x29062f58a40942b) (w 0x282a51dc4771475 0x11d45434a0b88de 0xf241e3848c950f 0x2a8606386cd05ca)) (q (w 0x1272552c2e706cd 0x26042184aab8c3e 0x13e4367833f05d6 0x156c3688a7f0dc2) (w 0x2a8417185810aee 0x31c04086cd0db2 0xca454244318afe 0x148c2f24a858a46))) (q (q (w 0x10c44a286da9543 0x2ac654286ce955f 0x2abc36e8ab38726 0x10c436d85b506e2) (w 0x114433e82950922 0x2aca557c43b079a 0x137c2a34ab386e2 0x1b1a55ac98103d2)) (q (w 0x8f255bc2ab04d6 0x10ec247425384a6 0x2afe2da85e4957b 0x2b061b883871561) (w 0x9fa561c3290865 0x10ec2194ac5827e 0x17dc3034ac78652 0x2b2607383ea8c0f)))) (q (q (q (w 0x27a436e4acb8d8e 0x1b424f4c3470732 0x1b4c2c089f31562 0x2ac61b884310db6) (w 0x534445833714e9 0x2ac43f78187030a 0xb94218837d10a2 0x17941bec23b0d9a)) (q (w 0x1b8c2af8aaf0d92 0x128422783c907a6 0xb9436886d90a46 0x16d42c089f30d9a) (w 0x222e21886db0da6 0x29d614c814502d1 0x1b1c155837d0d91 0xf1c1e7855f0b06))) (q (q (w 0x10c425086d9091a 0x179444586cd05ca 0x16044f986d90a46 0x10c436d86d30b6a) (w 0x160455986d086fb 0xdf42f686dd10a2 0x1b6436d86d313e6 0x15dc37085810862)) (q (w 0x60a1bec6cd05ca 0x1a641fc8a811466 0x160c36382b313b6 0xca421d85b513e6) (w 0xbac21886db0da6 0xd141a083050d9e 0x160436886cd06fa 0x1b6429185e50db2))))) (q (q (q (q (w 0x1b4c2da858113e6 0x123a250c4310db6 0x4c451f488b9582 0x1b64250888a9467) (w 0x16044f9837d0da2 0x10c621886db0da6 0x1b74250c5151301 0x27a42f385ed0dc6)) (q (w 0x10c41be85770dc2 0x72607981c886fb 0x2afa218c12d0309 0x23b42f2488b8a4a) (w 0x2abe29285e493d3 0xd9c558c04d066d 0x7b42e54abf86da 0x1b3c23886d29583))) (q (q (w 0x2b3e15182be959b 0xdf2568c4471435 0x30c06c437d8afe 0x281a569c18302ce) (w 0x430d4ad588aa 0x2b662c186c695af 0x10e256dc2e9142d 0x4c45024add825a)) (q (w 0x2b8614d85cc95bf 0x123a571c0f302f1 0x10c421b4ae58726 0x13e4556832506c2) (w 0x10c41ec84368863 0x13e419286d30d9a 0x26a4493869887b3 0xd7c1ec89f308e6)))) (q (q (q (w 0x20fc27c8aad0666 0x25e4228867d0792 0x16c42de85070db6 0x10ec1be86df0da6) (w 0xb9422786e30dba 0x1b8c36f85630d9a 0xdf436682e5089e 0x10c6134865887b3)) (q (w 0x16c436689ab1559 0x25e436f86e10ac6 0x2aca493c6d30726 0x26a61c986cf08e2) (w 0x1b24540891d1269 0x1b442c486c70556 0x125c44583291352 0x16c421d89270db6))) (q (q (w 0x1b8c1be86df0ac6 0x1b3c23886d9089e 0x1b4c37083d90726 0x22b21ecc6cd05ca) (w 0x99c2c9491d8b62 0x1b3442882e4924f 0x12542a643d987b2 0xa2444882409503)) (q (w 0x1a62559c1dd04de 0xafc3648ab3132a 0x220c1488295057a 0x161c2d8867d0876) (w 0xf642c286d1076a 0x1b4c37086e30ac6 0x1b34172844f08a2 0x27ca4cac37d0dbe))))))))) (q (q (q (q (q (q (q (q (w 0x97415e4ab38b0a 0xf64559899495cf 0x2ab454286da87b3 0x265636986cd0d9e) (w 0x60c0c28a6d1269 0x4c409a86990d92 0x26541a78435025a 0xed42be85b1107e)) (q (w 0x1b7c369857b0da2 0x214421d867d06e2 0xb9422886d912f2 0x15e41ec837d0d9a) (w 0x15ec4f9493587b2 0x12b21ecc3d9126a 0x143c55644ad892e 0xe0249ac9a90db6))) (q (q (w 0x139c2de49958422 0x1b22273c4330a9a 0x4d421a49a9956e 0xc460836c94db) (w 0x1792559c337009a 0x38c1f54ab78b62 0xa842e54ae98806 0x2bb628f85e495d7)) (q (w 0x1232577c5850c31 0x158c52e4af187b2 0x2bd6013800e95e7 0x256c363858714b9) (w 0x210c3714a5d8ac6 0x2b2a52eca5d15ef 0x2b2e55b87b70b0e 0xfe437083d914b9)))) (q (q (q (w 0xb94578841d0cb2 0x29761be86df0d9a 0x2be617682e91419 0x161c57dc9ff0db1) (w 0xe4c367895b0d8e 0xca409a843895fb 0xa6c36d867d0d92 0x172c2858aff854e)) (q (w 0x1b3c2b186e30b8e 0xf64428839315fa 0x19641e783f90b62 0x102c36883b5083a) (w 0xdf436f86cd05ca 0x297652e86e115e2 0x1b6257ec50b1559 0x293e5278b018b0a))) (q (q (w 0x61a4ffc3b513fd 0x158c5464b0380fa 0xfb403187d8960b 0x2c1e24b84e88fb3) (w 0x1b72584c5af0bc9 0x16cc2f24b0b95da 0x297652e86d2961b 0x2974246840b13e5)) (q (w 0xf661ec86cd05ca 0x61a4a1c4471285 0x20ca52ec06301ba 0x29741f645098a12) (w 0xa5c15f483386b6 0x2bc2587c22714bb 0x1b3417283d90836 0x2bc61da854c87b3))))) (q (q (q (q (w 0x5e2588c5290db1 0x2b042e34b1381c6 0x150a58ac56d1583 0x2abc36d4b178a1e) (w 0x4c422384349633 0x2c764ed83d89637 0xaf258fc5b10865 0x1b1c14c8b2184d2)) (q (w 0x2c8e0b782b3119a 0x2c960c1811b02cd 0x5b40b580c501b1 0x2ca61348830964f) (w 0x2cae36482ab0d8e 0x1a6459581451649 0x2a0427c4b239646 0x2b0c36d4a818b62))) (q (q (w 0x1b441da8a819502 0xdf436f85630b62 0xd041a5843b0dc2 0x2c1436e4ac387b2) (w 0x2b0c2c286d91302 0xdf436f834b068a 0x2a02561c6e107b2 0xed4591867d088e)) (q (w 0x158c2d886d113ba 0xd241a3833f0dc2 0x16145794a81891e 0x2b0c24783991502) (w 0x1b841ec837d0dbe 0x21942474a8187f2 0x1b3454086e308a6 0x1b3c1ec82e306fa)))) (q (q (q (w 0x1502432cb1d0da6 0x1f862b1850d0fc2 0x1f842478ac70db5 0xf641da8b0b0732) (w 0x1b841be86df0b62 0x2a0452786d09503 0xdf436f83f90b62 0x218c2474a818d9e)) (q (w 0x219454086e308a6 0x1b4c1ec82e306fa 0xd0427c4863963a 0x2a06031835c90cb) (w 0x1454561c2a70b99 0x2b1e221867d0876 0x295621d8a550b99 0x61a1f0c3e10db9))) (q (q (w 0x3d41ba8a0d1502 0x20cc1db83b301ba 0x28ec34c83e907da 0x14a417586b70dae) (w 0x160436386d90da2 0x1b3c36f85830afe 0x2e400048338da6 0xca427684390082)) (q (w 0xbb421f86111477 0xfa41f5843305d2 0x1b6c1e085250652 0x141428a850b05ca) (w 0x1adc36586d70d9a 0x1734154867c9503 0x2a04591c43b0886 0x1b5436785b1076a)))))) (q (q (q (q (q (w 0x10cc1a884809503 0x54179435187d2 0x2c962d88aec85e7 0x2c1a595c5b1155d) (w 0x141428586db0652 0x161454086d0960f 0x14a428f86d90dba 0x1512540c6cf156e)) (q (w 0x18cc36d850b0452 0x12041b883791656 0x16c457686dd0dc6 0x2cb61da83509657) (w 0x1b544198a811655 0x20ce37186d30d9e 0xd641ab849705e5 0x142c36d832909d2))) (q (q (w 0x2c8c2828b250dba 0x142c59142f38b62 0x147c29286dd0db6 0x11f416b861505e6) (w 0x101c36586d7087e 0xb5e370840507fe 0xbce22c845b05c9 0xdc41bc8a970a89)) (q (w 0x11f62d88b06880b 0x1b3c55b85291601 0x23ba30ac8ef0da6 0x1854540c6df0b02) (w 0x2a5e2c086de8c2b 0x185636a86151065 0x279a202c4050901 0x11f45804833879a)))) (q (q (q (w 0x279e419899288fb 0x142c16f84a31559 0x11ec36686e30c2a 0xa4445d4b0191de) (w 0x2c042b18883160f 0x1b6c36e834f0dc2 0x2c8e2c289809603 0x2abe5768aaf1601)) (q (w 0x1016371850b0809 0x16442de84c9109d 0x12041b884050ac6 0x1b743708aaf1632) (w 0x8a415f440595da 0x110416b86e2909f 0x11f437142d7880a 0x1854170899288fb))) (q (q (w 0x1b8c23d834f0c2b 0x1b6a23ec54b08fa 0x1b2c282850b1476 0xba430886150d6e) (w 0xed41f583e905da 0x1b2c36b847d0da2 0x10ec2a5847b069e 0x1104371843d087e)) (q (w 0xb5c57686dd080a 0x1b6c2858ac285af 0x1b8c33e82d70a4a 0x101421d84410886) (w 0x2a0416bcaed0dba 0xc541888540880b 0x151418d854288fb 0x28ee11485468c2b))))) (q (q (q (q (w 0xd72540c2d7152d 0x28342f984370076 0x12741f684b3002e 0xdcc2ff88850c3e) (w 0xd441d983b70902 0x1b6400bc52905d6 0x138c04083070afe 0x1b7c35b86cb0dae)) (q (w 0x101454086d105ae 0xfb4008835c955f 0xdcc50b8b0185da 0x13b4240804106ea) (w 0x1b6c2928329086e 0x1adc36b8505155e 0x101454086d106a2 0x5c24f86d8955f))) (q (q (w 0x31c16f8307155a 0x1b2c36b86cd09c6 0xec436f834f0d6e 0xbac24d401786a2) (w 0xec020835d09de 0x221430f8b010be6 0x12041ba83730bfe 0x1b6c2928329086e)) (q (w 0xedc1d98aaf002e 0x1b5c54086d106a2 0x101416b86b70d96 0xd4624f84f8802f) (w 0xdce1f484290f59 0x1b7c24dc57f0db1 0x2bf21b9c37305d6 0x179429286db093e)))) (q (q (q (w 0xd3c36686d9158e 0x1b441b986dd0dbe 0x1b8c16b8405149e 0x1b6a2ffc0170882) (w 0x1eb6282850b09da 0x173452a82911479 0xdd450b803d0f5a 0x10b4580835706ba)) (q (w 0x14a417583e90852 0x1b441b986dd0bfe 0x10ec35b86d7149e 0x5c22086e3087e) (w 0x245a00bc40505ae 0x5c36942d78ac6 0xdce1bb8486802f 0x18521bac29b0519))) (q (q (w 0x1b7428585cd03ca 0x142c52a8a8706ee 0x10ac24044058da6 0x15fc36c82eb07d2) (w 0x31c20286dd06ee 0x16c436f85b90d92 0x16d436d85ab0dc6 0x15fc36f44058da6)) (q (w 0x5c36985b10857 0x17fc17586d88bff 0x1b8420283b107d2 0x101647786d1002e) (w 0x142c55685550b91 0xa841f0834f0d9a 0x31c16f82e108be 0x16e436488ef08f6))))))) (q (q (q (q (q (q (w 0x16ac37185b10dbe 0x5c36985b50db6 0x2ab22ffc4050876 0x1eb624f83510682) (w 0xd3c366850b15f6 0x16ac37185b10dbe 0xf8436985b50db6 0x23bc36885ff0762)) (q (w 0xf86202843b002e 0x1ffa202c241051d 0xf822ffc319063e 0x5c36985b1152e) (w 0x2c741fc87e0802f 0x1b541ec86e10732 0x274c24743e1802e 0x2c641f086de8fc3))) (q (q (w 0x2adc2c38b1087c3 0x108432c895b0d8e 0x158c369849107f2 0x1b541cf86e10dbe) (w 0xf8637183e1002e 0x196436c82eb145d 0x12441fc84210afe 0x1b1c1be839f0da2)) (q (w 0x5c36a83e10b06 0xf863718a2d1616 0x4aa48bc1d30a05 0x232615e81291192) (w 0x28b614b81d30519 0x28be3f0840b0919 0x28f643184111039 0x5c36a83e1069e)))) (q (q (q (w 0x1b7428f88d6949f 0x160437186df149e 0x12642a643e187c2 0x218e4f28862949f) (w 0x2832540c5ff1039 0xfac1f783fb05da 0x4cc34c818301ba 0x10d4219812d0262)) (q (w 0x1b8435b86d7076a 0x2bba099c5b1060e 0x16c409986d1147a 0x20f422b867d0da6) (w 0xd3c36688630876 0x1b7c00b86d507c2 0xfee28a89928267 0x60c36c80dd148d))) (q (q (w 0x286c09686990afe 0x1b6c2da8329086e 0x28f454083f90da2 0x19f421d834f103a) (w 0xdf44f286d308ae 0xf8400b86d50266 0x172236bcb0b0d6f 0xaf412e85131272)) (q (w 0x15fc36c84cb139a 0xdf44f282e105be 0x16d436486db0dba 0x1b4c37086d70b72) (w 0xf8400b86d50266 0xca41ac40178d6e 0xf862bc86d88267 0x13e235bc2290581))))) (q (q (q (q (w 0xddc24246d794e2 0x24e628684f890c7 0x103620b840d05c9 0x1eca20bc26d0581) (w 0x15023d9c3cd068a 0x144c5704a1b8a1a 0xa340668240947b 0x144c5614a478512)) (q (w 0x29442bc801694e3 0x294636f86d30b62 0x2a1e17082e307b1 0x286a54bc9d30ffd) (w 0x4fc5134a1b93a6 0x2abe28b85c8944f 0x2942561c2970575 0x2a9200bc0170aee))) (q (q (w 0x2140c24a51864a 0xfa45288432954b 0x23b426a86d894a3 0xb92563c6db0a46) (w 0xed41f44aef8a1a 0xd9c189830495f7 0x185c16a82f095fb 0x10c05c8001065e)) (q (w 0xfa421984350032 0x15b4172404387d6 0x10ce28985c885ab 0xb922b6c4011591) (w 0x66c2424617962a 0x16bc5504ac9870a 0x2c2e3db8ab69603 0x1834532850f09f1)))) (q (q (q (w 0xed42d885791616 0x2ada532c57b0da2 0x1b6453286db0a46 0x299636f86d30af2) (w 0xfac1f4801905e1 0x29461da8a5085e3 0x264e17285111325 0x1092021c3b50085)) (q (w 0x2c2e28585ff1066 0x294249cc3311271 0x16c40214b118b62 0x220e2b188828087) (w 0x1b4a58ac2250581 0x186630c8b198b62 0xa4415288830dc5 0x161430c86e11176))) (q (q (w 0x12ba30cc6df14ca 0x164a0d6c4cd035a 0x14cc2de44cd848e 0x1b4a299c5630902) (w 0x1b3c240837114a2 0x23bc36886df002e 0x186636a8a650c32 0x1862532c25d1629)) (q (w 0xaf230cc6df1632 0xd0449d4b1984d6 0x2a8e55186d29277 0xa6c58ec225057d) (w 0x2cae199836a964b 0x15023e0c3310f81 0x3dc32c4b2f8686 0xd9a598c19d0fde)))))) (q (q (q (q (q (w 0xe244ae4b338662 0x1b6c2d48aa092bb 0x29e616f8a789543 0x29ce369832514e5) (w 0x142c2ff883305c9 0x20dc558836c966b 0xb8c2124ab185fa 0x1440c24b3785be)) (q (w 0x284a59dc36f1673 0xbd455f4b3d81e6 0x2d060a0867c967f 0xa3a3ecc7d902f1) (w 0x29cc27c423b8476 0x31c04083b10ab6 0x15fc37186d91542 0x16042bb8a688103))) (q (q (w 0x60a063c6d50c32 0x8a434c86331662 0x2d021d8c6151576 0x1a6431987ef0336) (w 0x185455d83b10452 0x1f6c34c43b18a1e 0xccc2a388db1532 0xdb41b5831505f2)) (q (w 0x2041c780c70762 0x1b8c55180170d9e 0x1b5430c857f0aee 0x15fc36c86e31542) (w 0x29942cb40818c32 0x160447783850c66 0x15fc36c86dd0996 0x1b7453b85770dc2)))) (q (q (q (w 0x22f42bb858111de 0x20636a86190102 0x1eda063c50509f1 0x1b8c2d585e50afe) (w 0x156e11585528763 0x1b8a2c8c5630b21 0x186604086d51506 0xdb21fdc2e307f5)) (q (w 0xa8c45d42f985f2 0x29a61da83ea94cb 0x1864539c43b1085 0x5040c040818102) (w 0x1b4458986988303 0x2a1c0a88a508c33 0x1b3400b86cf0102 0xec436f4a778b56))) (q (q (w 0x1b443698a3b14ee 0xf644cc843b063e 0x124456a848f07f2 0x5c3678a8702a2) (w 0x28ee04086e30d9a 0x123a53bc0e314d1 0x2045438a9982a2 0x2a8636680170d9e)) (q (w 0x256a551c1030305 0x143c2a04abb8ac6 0x1b1c55d86df0762 0xec63f781411546) (w 0xfe437186d30c32 0x286432c86e1063e 0x18c55f89a11332 0xf64248831306da))))) (q (q (q (q (w 0x2a1c0a88aa108aa 0x1b3400b86cf0102 0x6441d886988c33 0x196455f836d0c32) (w 0x286418f83130dc2 0x54424883f91342 0x1b3400b86cf150e 0xf6451d86330dc6)) (q (w 0x20455086d308aa 0x1b844c08af28763 0x2a1c0a8841305fa 0x1b3400b86cf0102) (w 0x2944368461987f2 0xb7c463834b0c32 0x124424783f908ca 0x1b3c0408a8702a2))) (q (q (w 0x111c2d386cd002e 0xec433e86e30da6 0x544232848e8c33 0x1b3400b86cf150e) (w 0x1b7c1be82df0762 0x29fa1d8c0810c32 0x2a1c2d889e90af2 0x20400b86cf0d9a)) (q (w 0x1866040841f0826 0x2b2a3f7c83d1325 0xed4210865907f2 0x1fbc04084110da2) (w 0x2041d886cd150e 0x2afa30cc6df0c32 0x23b455b49938626 0x186636f86d30c32)))) (q (q (q (w 0x135453f8ac70bc9 0x268420985150a82 0x1b345438151083e 0x5c36780810762) (w 0xf6441e83fa93d3 0x27a404083b10d9a 0x2afa4f4c6df0b62 0x17fe16f83130bfe)) (q (w 0x2a1c0a8861913d2 0x1b3400b86cf0102 0x54424886d30762 0x1b3400b86cf150e) (w 0x99c56c46198102 0x108432c841f0dc2 0x1b64265859706fa 0x1b841fc86dd0afe))) (q (q (w 0x20430c837d083e 0x1b3454381510922 0x27a600b86cf0102 0x124416f8b351325) (w 0x54430c837d13d2 0x1b3400b86cf150e 0x150200bc0810762 0x145416a40818a2e)) (q (w 0x136415285cd0b96 0x89c2a242d58d9a 0x17c436e85170763 0xb9228ac5eb0dc6) (w 0xa941a285c907a6 0x1b3418d853905aa 0xb5428b8ab885ab 0x1b742f786e10a2a)))))))) (q (q (q (q (q (q (q (w 0xb562f586e30be2 0x27fc36845158daa 0x179c37083f90826 0x107c1be86df07c2) (w 0x1b4c24885e70dc2 0x5c37185150d9e 0x14e609a8a0a87c3 0x183436c89350da1)) (q (w 0xf841cc85790af6 0x17a42f386dd0dc2 0x145436986cd0dc6 0x107c41e43e1802e) (w 0x1b3430cc491091e 0x17b437083e10a2a 0x16642e34935802e 0x1b344d087b3068e))) (q (q (w 0x27a43668a9493d3 0x5c36e85ed0dc2 0x1b6c2898aac93d3 0x183436c86d1150a) (w 0x27a416f85790af6 0x17b4370893506e2 0x1b3c36986cd0dba 0x1b6e1f080170a2a)) (q (w 0x1b3418f883d091d 0x5c28a84910102 0x2bfa040c6db07c2 0x1b441da85cb166a) (w 0x5c2e883cf0816 0x274c22783990d9e 0xe7c1be86df0d9a 0x2044e9844f091a)))) (q (q (q (w 0x1b4c36683e10db6 0x2c7a040c0170a2a 0xd2c2a043e1876a 0x374126451585ca) (w 0xb5616a80168db7 0xd041a5828515f9 0x1b344d08413091e 0x1b741c985e70dc2)) (q (w 0x1b5404080170bd2 0x1b741c9849105aa 0x5c37180810bd2 0x20e249ac2d50daa) (w 0x20e620f89a1107a 0xb5436a80810d9a 0x2b9436e49e9926a 0x27a437080810bda))) (q (q (w 0x20f416a86d5002e 0x17b436e83930bfe 0x5c36689e90dc2 0x24d416a86d50102) (w 0x2043668935106a 0x268200bc2d50daa 0x7a42e44081870e 0x24d622685be85ab)) (q (w 0xafc11287e30c65 0x26a413682970cb2 0x1b5436e80171062 0x125425749e987f2) (w 0x29fe11286329477 0x10ec542c11f02d9 0xe143f184810cb2 0x1f8e11281e70c66))))) (q (q (q (q (w 0x1f8a550c5d711ed 0x5c15f83f90bae 0x5c2eb85968fc7 0x29fa55bc25d07f2) (w 0x19f422684830336 0x5c2eb82bf0fc6 0x175c44147e387f2 0x2aee04281869573)) (q (w 0x1b7c55b84cb0935 0xa8c33e844d1572 0x20c400b87e30522 0x1b8c36e89e90dc2) (w 0x10c4363449b8daa 0x29fa218c2b30326 0xafc24087e3870a 0x26a24f4c0170bae))) (q (q (w 0x7ac05849a9852e 0x18cc367808514ff 0x66c1b883770d32 0x19f424184810862) (w 0x175c4f482b70546 0x10c636e8a83002e 0x18cc1c2819d0909 0x175c13682250cb2)) (q (w 0xf2c06d49e9802e 0xa400e83f7024a 0x61c0a2814d11b6 0x1a6407f880f1122) (w 0x1b1c15582b30d92 0x10241ff865904d2 0x27a2407c6e111de 0x203c4d482bf1506)))) (q (q (q (w 0x20c436e80170862 0x10c624d86d50dc6 0x1baa24dc5ab0ddd 0x76427f480f8a5a) (w 0x26a60a0886691df 0x205a4f4c1c303f9 0xa3a541c51f0a42 0x10245204ab783ae)) (q (w 0x127e24f8502958f 0x1baa565c21f0419 0x11043774ad986da 0x133c268850895cb) (w 0x13460a189a8899f 0x14262008469090d 0x25124d4c5ad0dc9 0x4ec00049458b52))) (q (q (w 0x11441724af3826e 0x113c2e64aff88aa 0x147c5418ad8963f 0x26ae2b189aa95b3) (w 0x23aa598c3790c69 0x1b1c28f86f90442 0x8843634b418a5a 0x147c37c852d1687)) (q (w 0x2d1628f86f90a8e 0x1f442528205098d 0x148c36386f50afe 0x1ffc37b88eb0a4e) (w 0xc4c18f82e10dd2 0x2d1e5a086eb0632 0x18d45a4c1951499 0x2b64043869b1697)))))) (q (q (q (q (q (w 0x177c1fc86e90fa2 0x2d04375831905c2 0x2d1c37c85210d8e 0x2b961898ae50dfe) (w 0x81601382050375 0x21c34d8a6b0c69 0x151a535c7d1102e 0x146c26386f9040a)) (q (w 0x2d1e37486f7094a 0x1bec3768a510ddd 0xfe437a857f0b0a 0x1bac18c85df0bb2) (w 0x29aa5a6cae51682 0x177c2e983f90dd2 0x2d04375831305c2 0x2d3429586c715ca))) (q (q (w 0x1bd42958b4294d7 0x150410284f1098e 0x81637583670a8e 0x2b962bf8a770df5) (w 0x147454186f50d36 0x177c37782050df2 0x196c37687d1157e 0x29ac37884210822)) (q (w 0xc4c18c8b410dd6 0x1ba416f82e1063e 0x15fc5a3420587f2 0xdb437b85230dea) (w 0x29ae37b85250dd6 0x13542c28b37157d 0x1be429186f514d6 0x1bdc29286eb0a36)))) (q (q (q (w 0x81442888c294d7 0x29ac37b85250dd6 0x2cde0f6854494d7 0x2d0e1148b41857e) (w 0x244a5a3c1950c6a 0x13542d1897910ca 0x168e3ff850b166a 0x1baa432c59d0a81)) (q (w 0x1bb42208b2d14a2 0x14344d0840d0de2 0x1ba42d186ff10ca 0x177c2ec85d307f2) (w 0x2922206c6fb14d6 0x168e2b185d90ba6 0xf342d1848f0de1 0x143428582e50dfe))) (q (q (w 0x29ac10286e90a0a 0xfe42c845a38df6 0x150426486fb0ba6 0x164620686fd0b46) (w 0xfec41e8b231615 0x168c2c886ff166a 0x814374840d0dfa 0x12f4104440d94d6)) (q (w 0x103620686ee8b23 0x8142bb850f1301 0x10342bf8a6b081a 0x147c59986ea881b) (w 0x1bfc538867e8b47 0x1bbc1e684410886 0x28645a486f09493 0x1bb41da8ae90cb6))))) (q (q (q (q (w 0x18d42bc85850dfa 0xdb456c80870d36 0x177c1fc85a30dde 0x15fc37d85210d8e) (w 0x147437a851f0dd6 0x1ba4535840d0df2 0x168e03f820c881b 0x29462ef85d314cd)) (q (w 0xe6437886ef06e2 0xfe4206851f0df2 0x1bfc2bc83fa94d7 0x1ba43d9857f14d6) (w 0x147c37c85290dea 0xfe453343fb881a 0x1bfc1b885df0ba6 0xf3c28f86f91226))) (q (q (w 0x1ecc10283fb05ca 0x201a533c6e9081a 0x158c2ca880784ba 0x1bd42e9857f0df6) (w 0x1b1c28f86f90a52 0x1bc420d86fd0a5a 0x244c37f86ef14ce 0x1be420687b307f2)) (q (w 0xfec17283cf0a3e 0x82a1fdc6e9040a 0x75c1464a678446 0x167425e84de94d7) (w 0x83410584f50a86 0x81404a89bf0442 0x1bb2538c3fb0dd6 0x1bfc2c284410086)))) (q (q (q (w 0x177c35c86e71226 0x1bd42bf86fb09c6 0xfe453886c70a56 0xf3c1c986f10f66) (w 0x10341c482e50dde 0xfec37586e9040a 0xfe452484808087 0x10341b885df0ba6)) (q (w 0x1be454187d11493 0xfec37586e90086 0x6141da8adc94e3 0x29c437889990dda) (w 0xc942bf86ef0df6 0x1bd43e8836f05c6 0x10c37c851d1506 0x1bac2ef85d90dd2))) (q (q (w 0x2b9437a404387f6 0x107428e86ed0cb6 0xe4c0a886f90816 0x1ba420685df07f2) (w 0x10c34d83fb0dd6 0x1f4452486f08fa3 0xe2c5a586f89493 0xfe437482e50712)) (q (w 0x1bac20682050bbe 0x2924021869b07f6 0x1b92021c7d10de2 0x10c37743fb9426) (w 0x1f4610e820a8087 0x177c2e983f914dd 0x18d41c986f106e2 0x103428d86f9072e))))))) (q (q (q (q (q (w 0x10c37b85250dd6 0x26fc59c83369493 0x1b1c524869b102e 0x146c37c83890a4e) (w 0x10c37b85250dd6 0x2341b74043881a 0x292657d86fa881b 0x83a537c1bd041d)) (q (w 0x2bec3774a71898a 0x15fc5244ad98df6 0x292617385df07f2 0x10c17383f915f5) (w 0x260256ec6ed0bbe 0x24e41c4850d0c1a 0x2b9637a851d0df2 0xb9c56cc35115b1))) (q (q (w 0x1092574c2fd0dda 0x2ba41a58579091e 0xbf419882e30bbe 0x10c1fc820515ca) (w 0x2ba41a38ad895d3 0xcc457282fd0dda 0xb9c10285df07f2 0x13d41074ad98086)) (q (w 0x1bec56e86ee95cb 0x10a56ec04307e2 0xdc45a34ae987e2 0x177c2e98a510906) (w 0x2cd437f83f90882 0x15fc37a851d0df2 0x2b6437486ef15ba 0xd940178ae494a3)))) (q (q (q (w 0xe4c18289811182 0x1be402189a11332 0x1bd429586c70a3a 0x81456c8add0afe) (w 0x26444604ad98dd2 0x294434d8ae9102e 0x1bd42958ad90de2 0x10c1028add0afe)) (q (w 0x173437f4991869e 0xbf452486ec94a3 0x264437b85230dea 0x1bd24c8c6ef0086) (w 0x286c4d04a498af2 0x88c1064a1b8836 0x1bac2948a4895b3 0x8842a34a499322))) (q (q (w 0x26445a286ea95bb 0x174c1c0859495cb 0xfe42bf86fb0ac6 0x292437e85290dea) (w 0xf341e789130dfe 0x149437b86e905ca 0x81457283a70446 0x1be429686c708f6)) (q (w 0x12ec4c886eb0a3e 0x1bac29486f50086 0x14342a243a79322 0x149437b851f0df2) (w 0x1be429686c70442 0x12dc27c49138a3e 0x244c19f82210a86 0x1b1c1d3850d0086))))) (q (q (q (q (w 0x1bd428f86f90a5a 0x1bac29286f70a52 0x8842a143a79322 0x1be429686c70976) (w 0x1bac29486f50a3e 0x832489c0431322 0xc0c014802f0442 0x1bc4489850d1332)) (q (w 0x1bdc37c86c7074e 0x1bac292851f0a5a 0x1ba410280431322 0x8160a281848087) (w 0xcda181c09506d9 0xc0c1b783a7867e 0x264604a81869227 0x29260a6814b10cd))) (q (q (w 0x140c27d83430669 0x224028818895cb 0xfce1f9818695d3 0x2b3a585c395091d) (w 0xd044d14b2d844a 0x21c24d1c36b06da 0x1bf259cc5790b0a 0x2d16204840112da)) (q (w 0xc54182857b09bd 0x13140de44bb8976 0x2d41918a24898b 0xa3406682888647) (w 0x205c0418b30968f 0x7ac0b44b318d8e 0x4d447e416782ce 0x1be41bd86349693)))) (q (q (q (w 0x2d3619484369697 0x2d3e098847302ed 0x19e24bdc1c312f5 0x6a40ff4b518336) (w 0x2d560e184ee96a7 0x2d5e0658025001d 0x23925acc1c709dd 0x178c1264b5b843a)) (q (w 0x2d7e084882c96bb 0x25425b0c0cb001d 0xe9c1b64b63837a 0x2d960ea8404874f) (w 0x26fa48ac5631229 0x2cea5b3c2cd059e 0x71c3be4b3b8116 0x2dae084818696d3))) (q (q (w 0x27125b4cb690e15 0x1dd25b6c665020a 0x85c31b4b6f9206 0x2dce1a283ae96e3) (w 0x17f25bac21103f5 0x12c2253c2cb094e 0x89c5614b778362 0x2dee24b84ae96f3)) (q (w 0x9f22bac5c30ae9 0x40c4094b7d838e 0x240874b7f820e 0x6c43bd4b818006) (w 0x2e1622881509707 0x3ec4124b878922 0xb8981ee 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(11,95663820357678),(33,119309226336310),(45,86321998758027),(64,9187491977934554128578),(99,129207784521837),(106,4722929486155488100432),(153,33249408066022474269712398),(167,102265185861787),(168,1013426478418354370),(179,120956816408724),(192,716158662482223246),(208,2170465435547780508135207559380998),(211,1819509228529057826),(214,4464607518428148195369),(218,10847144907794660253702),(228,391843957598208031),(229,1342130966965346314),(258,102815008792718),(283,11289920815357093109778),(285,1094477525197996179),(297,837771247530205330),(301,1835103),(322,1121528814205984976),(362,139104597016753),(363,316950433490470860305430569052),(376,807167736690852362737047683144),(377,1139532215182966941),(380,936862535436583047),(385,936862535235526815),(386,69521130771167260737863874),(401,8597119583838369095820),(407,262466865186225991416331452422),(410,113263389532298),(411,128656552321162),(424,1094504467595583690),(441,38689795628729638756933664),(442,139100771664026),(446,1094498417932353582),(448,1441849),(456,954878033860771985),(467,8634008583232654786698),(472,16175169744),(477,12470404365078758055954),(478,12470512453668838203410),(479,133055135768722),(492,8301953677456122576942),(496,4243174525901812195402),(497,9298086821201158496334),(498,309521584070567438007627341874),(505,119311441322126),(509,56221765636780341953028118),(514,8929066404872709161106),(518,932356186829086859),(519,977399330331181209),(523,16711549081),(533,127005270884398),(536,9298240000217162956846),(537,139104597401788),(560,138553499295900),(561,38689795628729638756548625),(566,6789104464789691842696),(574,132506990485703),(588,194620672491619),(589,100063947743286),(590,194621209395299),(591,1094503917571096746),(592,76473708761179823231574216),(593,1859799),(595,29922832677008415867879430),(598,34760676079559146520371279),(605,8597119600884155211970),(609,133056142303399),(610,109413622145158),(614,38690090862208706373115943),(615,20771641885508748347590385332159676450),(616,6715331001493094449206),(617,13282196226605859799080),(627,21270183535851543102898591488895836242),(633,102816283861146),(644,4722803379867624931353),(650,72846340916443688849703106),(663,117572168528153037779877934),(665,174245343525708220499559552772610842132568),(668,4243165518152532975645),(685,806211411226935378),(694,3579091736498885025817),(698,1103514964445528253),(712,1049465718582927530),(721,792729752825897095),(761,14351864145614343323654),(762,8486466158039661658246),(763,14942159955973048975366),(764,3187015),(765,1842027226665910306),(766,247607957051741242705001398278),(767,9335137988118201360585),(768,96217939001483),(771,11326598117525976858630),(772,15705358563),(773,2028448957264014187361744988487686),(774,2040035),(775,124804368777350),(776,15052993570294320398402),(777,80273610948643),(778,132506990485680),(779,9335174018564219273410),(780,1139547610023592130),(782,80273610948675),(786,711649014735487006),(787,1035908187906162790),(788,1089951383434608754),(859,16174743697),(875,15772434634),(877,680077632351952946),(982,73450951463264434129584322),(983,126457662546031),(984,60480119693379),(985,121510599205058),(986,113813011112078),(987,131956831797359),(988,33247747651866065744683025),(989,4058747620858488348719),(990,9150621011629736509529),(991,28413114347620815381717014),(992,1058459725644046478),(993,8264979067335235330075),(994,1040432131049119914),(995,4612235519711716819006),(996,1035930175721955355),(997,4722915984153504366654),(998,15839617219),(999,119311240405195),(1000,132502896590990),(1001,1058448728514674830),(1002,33249260347934903160397866),(1003,1080949679992873053),(1004,4219253733148815375362849581031446),(1005,10671513742),(1006,8670739917045080899614),(1007,87421443227783),(1008,1085491220020101314),(1009,6530931090557260931118),(1010,15704998011),(1011,131956831281259),(1012,1085491220020134095),(1013,1139545411738575036),(1014,28413114347620815381717006),(1015,626472622208501127404930531522),(1016,33249407921889691860066318),(1017,7637848342013284106256),(1018,8965991420966902775942),(1019,4464621033075656671270),(1020,4722911480553876947000),(1021,4612231016111619637304),(1022,16980541611),(1023,1139543212648366288),(1024,4722929493302515032126),(1025,1121520012542247048),(1026,123709018415257),(1027,16174669881),(1028,132506252411087),(1029,118208171548814),(1030,118208171557017),(1031,927841586245976111),(1032,113811198828698),(1033,963850593868234838),(1034,8302003194510626160776),(1035,6715330993791345016878),(1036,55011991514685236757053486),(1037,851267201528725534),(1038,132506252411081),(1039,14362591327),(1040,837756396337815582),(1041,138550948356154),(1042,80273610948698),(1043,72846488503903778604712080),(1044,138552827412575),(1045,1134987379708313724),(1046,1008886590141939808),(1047,837749804301860922),(1048,184),(1049,139104060383445),(1050,1139534415280070850),(1051,1040449725382910154),(1052,9335174021313870815426),(1053,1139534414675984537),(1054,1139534415615557826),(1055,237),(1056,16980345020),(1057,2072796),(1058,716150961873731630),(1059,14362075215),(1060,76472860089335447751934030),(1061,9335065928871204085851),(1062,5866722219609308217422),(1063,16174776465),(1064,15101239504),(1065,8053899350),(1066,9298275992726473170974),(1067,113810125037703),(1068,833200019615301654),(1069,8053997654),(1070,117661569892447),(1071,117659958763574),(1072,129207784038539),(1073,38689795628729639025369120),(1074,1121528814205870288),(1075,819735405792378934),(1076,824246153252077704),(1077,96768768458891),(1078,1540271),(1079,2072751),(1080,9150593984536427307062),(1081,4169243410226689130510),(1082,113810125045899),(1083,113812004135051),(1084,68009715179167800368267318),(1085,8301854572422441320502),(1086,851282044666724406),(1087,932341891634380959),(1088,6863022058668063973434),(1089,4722929499351238279228),(1090,14315123807345938333762),(1091,2072752),(1092,6863022045471978283066),(1093,4722848419712927916094),(1094,1080977170870689822),(1095,87421510426771),(1096,102815008759955),(1097,8929278060856559296542),(1098,12617998514),(1099,139100771729562),(1100,55011991546207685369610294),(1101,716150965162065966),(1102,842260551895662682),(1103,1058448728581857446),(1104,842269348257251467),(1105,10671538315),(1106,932341340804694166),(1107,1094504467595583658),(1108,68010231755555856700014646),(1109,1134993976173994014),(1110,36876480672772091640733722),(1111,9298172437973059895374),(1112,136354475286653),(1113,136355549806721),(1114,1117015865105063990),(1115,123153624596526),(1116,1013423729370587295),(1117,1974460),(1118,2072817),(1119,121508719665298),(1120,1035945575462789254),(1121,8301989710653403234502),(1122,131956831969391),(1123,1013426478284120262),(1124,995414277253963912),(1125,1013410532143865992),(1126,102266259619903),(1127,1080992564033478686),(1128,1040432130981970062),(1129,1035941174596984862),(1130,1053955573106466846),(1131,4722929496052367867966),(1132,136350046027871),(1133,783706608773414958),(1134,14832328853),(1135,927821796849270862),(1136,842269899086741643),(1137,4058499894839288782862),(1138,1117025214578606256),(1139,131957099716711),(1140,8486340030308973068315),(1141,132505715417264),(1142,131957100232815),(1143,1062978718233125003),(1144,1053965469784858720),(1145,1135030261869445213),(1146,1080987070167130256),(1147,4722929499351238246456),(1148,1040445877024571527),(1149,4746613722466715639444347703123994),(1150,4612167936026263920666),(1151,4722911482202070384665),(1152,1139547061408465067),(1153,36876480528639309231087642),(1154,4612231017210795778098),(1155,4280162597888548659250),(1156,837755303000883335),(1157,3800308533151081553942),(1158,8707908161061572706400),(1159,118761685803158),(1160,1035927975893524519),(1161,70729798291311266632941706),(1162,4612231017210728341529),(1163,129207784521915),(1164,4501528034770401321015),(1165,4280162592940209168439),(1166,4243174525901812195354),(1167,8006823787225169404044),(1168,38690238463185095320100893),(1169,102815008735379),(1170,7932973737444126048390),(1171,4722911482203211227161),(1172,14429339750),(1173,7651246166),(1174,4464621029226829250616),(1175,34760417622455389121798166),(1176,33249407921889691792883726),(1177,139104597278907),(1178,38690238463189493702164509),(1179,752161617823416390),(1180,1085496717980852429),(1181,995414828285231298),(1182,2028404386284037923460473700827142),(1183,1049409090042626104),(1184,7651115062),(1185,38690238436167345779466269),(1186,4722929494952654897212),(1187,936862532081139847),(1188,4612235524110098776114),(1189,36876480528639309231087658),(1190,4464391319253728567318),(1191,435807789572486786967824457754),(1192,11745411214),(1193,36876480744837932821069866),(1194,9150422825756194070571),(1195,33249260347934903160397838),(1196,129207784136843),(1197,4722911482202137485337),(1198,1085484072456282306),(1199,1139543212648317098),(1200,33249260347934903093248014),(1201,3800308533151081578543),(1202,113810125013127),(1203,123153356161078),(1204,1103448986633388082),(1205,9334746118867607019571),(1206,16710811702),(1207,1058448728581857422),(1208,2072760),(1209,4243030392569445408806),(1210,4501523521823851372599),(1211,1080944184179867760),(1212,16242229475),(1213,51685748248116102602825742),(1214,936862535503962271),(1215,3800457151388492054542),(1216,9150670557827942711496),(1217,136355885498585),(1218,544965794837291033),(1219,7933045819780329840787),(1220,4243030392569445408790),(1221,680077632351952934),(1222,12685009038),(1223,8486322025257252348046),(1224,113811198828694),(1225,8634053621978312048841),(1226,466993),(1227,1085497268072218825),(1228,1013429227600052418),(1229,36573806500493921026777110),(1230,118208171557011),(1231,1085497267669557424),(1232,1121520016837673154),(1233,66801158375513735952875662),(1234,4612235524110098907218),(1235,1013428127618662594),(1236,837769594638655542),(1237,71633577741666679998275676),(1238,4722929499351238377528),(1239,4058752127208773836847),(1240,4501528034769327579191),(1241,833200019615399958),(1242,1049399193229639718),(1243,468430992471277606),(1244,1058442130840731787),(1245,3948031106177258872846),(1246,1013423728699367519),(1247,932356186829086879),(1248,1085491219147604166),(1249,963850593868234847),(1250,684627416971264024),(1251,36574175471427834958241839),(1252,86321998758028),(1253,136353267253343),(1254,995412079573180603),(1255,927821796849270879),(1256,136352059801752),(1257,1085491219483205826),(1258,87421510361227),(1259,113261912252470),(1260,113259898986520),(1261,15101264077),(1262,1117016417008984216),(1263,14362984543),(1264,87421577486478),(1265,1507505),(1266,15101296841),(1267,9335169527061367455961),(1268,6309281903255759478798),(1269,3800308532600990195734),(1270,117660227199034),(1271,963856087936098331),(1272,126458199326815),(1273,117659421892654),(1274,117657945497624),(1275,37783101309055213106593821),(1276,131955757547615),(1277,36875705900513246224801823),(1278,6715398548333900587023),(1279,34760417766588171598618703),(1280,131949650640955),(1281,96218677125262),(1282,3210012709596625584153),(1283,123709823754385),(1284,563010433071145022),(1285,4243165518152532975642),(1286,2028466290842674116885172300431366),(1287,1121528813870252208),(1288,3468253615829677195286),(1289,409860003831472150),(1290,414381198463688735),(1291,2028466291749516060052333485178886),(1292,1013429226861772953),(1293,75264524660127665011499202),(1294,16175136976),(1295,2914864804417272758289),(1296,3468253615829677219862),(1297,5756068777307792465944),(1298,7674746351355872551052),(1299,4612122917623988445215),(1300,114363102093451),(1301,4722915973706533027887),(1302,15772115098),(1303,1085491220020125890),(1304,716157013214765195),(1305,3357699264821437128733),(1306,6420169552525349576750),(1307,28412671625748202878320657),(1308,28412044404924499362005017),(1309,1022377595532795942),(1310,139103993299131),(1311,391843406298734618),(1312,563003285842886688),(1313,1058442130840871051),(1314,16980050077),(1315,1089974476467519658),(1316,6899902026121131114550),(1317,38690238350587407785787421),(1318,4169401061505165950993),(1319,106994436563929452900040786),(1320,8707854098075237711926),(1321,265742617940377622),(1322,626468993401625645455355109422),(1323,12550865053),(1324,4722929493302514794555),(1325,819750800296763438),(1326,1532080),(1327,4464621033075656900678),(1328,436897548205604886),(1329,55919313100224310939861132),(1330,1974429),(1331,1085463728873414798),(1332,4243174525351855054870),(1333,1058449279075868826),(1334,36875705900513246224801821),(1335,8486322025257252274310),(1336,1040440927074992270),(1337,2072669),(1338,990894733030301844),(1339,34760085711682396609568793),(1340,71032878368518053767520450),(1341,4501442453732627988506),(1342,3579091736498079719449),(1343,936852638154236046),(1344,1139543212648308937),(1345,6715330993793694294070),(1346,66498926812511039862808716),(1347,1013427025824710702),(1348,114363102478471),(1349,702641815480746012),(1350,544999334170386520),(1351,4722911482202070376473),(1352,1116972981198831736),(1353,1053922586415644778),(1354,1139534415280013506),(1355,76473450479742294186164418),(1356,1013430876666192066),(1357,37783433278372801751171101),(1358,657604719695413264),(1359,3468402267055859392541),(1360,4612231017210124427320),(1361,100615985512595),(1362,113810125045905),(1363,837765192430837806),(1364,594278926414552331282430550159),(1365,222109000089699),(1366,8707921672961980465346),(1367,139104597450940),(1368,8634116676221453066444),(1369,579425459516329135913662243016),(1370,1117025214175772872),(1371,1058448728716075162),(1372,4612231017210392862780),(1373,113810125013137),(1374,15101198429),(1375,1053956675907190982),(1376,16980541660),(1377,12550865072),(1378,36875595084923771172569119),(1379,4612231007314720849945),(1380,38689795628729639024959505),(1381,96218408689806),(1382,113261375381550),(1383,1441949),(1384,37782879889577333607358493),(1385,66498742214450520209424524),(1386,123708816728209),(1387,12507189738243388162054),(1388,1085463728604979342),(1389,16617195862012035674647215093927985158),(1390,132506722107567),(1391,27506272408942410350174233),(1392,139104060407995),(1393,28412966773666026682048526),(1394,1058470171071824010),(1395,1540153),(1396,914326942295179403),(1397,1139544860908806301),(1398,4722915984152900263998),(1399,8892398125846535667906),(1400,4501528034770401583191),(1401,123615100291544634567647238),(1402,873790146729861258),(1403,120957957013550),(1404,2028466291749552967052931537059858),(1405,4243174525351855054918),(1406,69521241478653850850771138),(1407,1013431425616593053),(1408,4722884455657577889854),(1409,87421241925767),(1410,4612231017211802476632),(1411,1974333),(1412,4722884457307113766974),(1413,123709823770769),(1414,4722884457306241089595),(1415,1974459),(1416,515045622497057777319638925399),(1417,28412966773653382231171086),(1418,1507473),(1419,132506923630768),(1420,16711647415),(1421,37783433291899545095233565),(1422,1540241),(1423,1139540463198052540),(1424,12617965721),(1425,9150670557826936078536),(1426,16980074641),(1427,8117522258917835604108),(1428,1499289),(1429,1058460275534053515),(1430,1286289),(1431,1085495067505434827),(1432,55011991501149145550733358),(1433,1058460275534569670),(1434,9335137998014409965762),(1435,132505111339184),(1436,1040454671439437878),(1437,113812742332555),(1438,3357699267022003896351),(1439,8634044614779057307849),(1440,16174940336),(1441,16174940305),(1442,819708464468508697),(1443,103366643761299),(1444,4612167953619255418909),(1445,8855256889683039871030),(1446,36876185524866912287842330),(1447,3357586662186302021646),(1448,5829873742162616893457),(1449,6161707950666083065870),(1450,6309335972843526832202),(1451,873796744135172234),(1452,36876296263881447094837295),(1453,1117025214578606255),(1454,427872754617171990),(1455,67707778714526292569571424),(1456,873796744135131270),(1457,1035927981598556294),(1458,73146911988719982226849931),(1459,113812541137055),(1460,8634085135073625366571),(1461,118208171458695),(1462,48060409819999336426815512),(1463,599199854572315488674929631258),(1464,6862837375892594237487),(1465,8855446083207178027152),(1466,6530642832140206948390),(1467,4058752127206894788655),(1468,16174768312),(1469,4243246591743059877926),(1470,36876185380734129878220847),(1471,7896030709700805869654),(1472,963870386017198219),(1473,8486511133003174240295),(1474,8302030243599805333661),(1475,8302030247448096030877),(1476,716156463526002778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577934,get4 s2577934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb401680c91385 0x207c4ef8187030a 0x2536073894c9717 0x268a5c6c09111f1) (w 0xe54585849110a2 0x2e4612d8b8f810a 0x96c41cc8391069 0x15fc47b87749727)) (q (w 0x2e5e4968b9593e2 0x207c08381031385 0x1de43fd89f89733 0xafc0f682a511ca) (w 0x27e25cdc77713e2 0x100c5cd8227125a 0x27c412e826913ea 0x11bc418857d0eee))) (q (q (w 0x1dd42b187789737 0x2e6e2c38b9a973b 0x96c41d8b9304dd 0x2e5c4fc4b9f93be) (w 0xfe42d083930eee 0x96c2ea848d091e 0x1dd25d0c9df04ba 0x24b44f8857f05ae)) (q (w 0x12ea5d1c5db0baa 0xc7c17288c30682 0x1ddc5d189f9143a 0xfe42d087b3079a) (w 0x277c392825d04b6 0x1dc43bc8ba10876 0x215c2bb826e8977 0x2d1c14488250482)))) (q (q (q (w 0xa544f682bf03ba 0x141c34485c10522 0xe4c0a889f908a2 0x2e8421d84bb0922) (w 0x17543b88b9f0ef2 0x277c392825b0bb6 0xf7c49644bb903e 0xf7e0d884cb136e)) (q (w 0x8bc2c984cf0b79 0x15fc3ba83e50ac6 0x176c2ea83df13e2 0x11bc39186c10eda) (w 0x6c44c58186845f 0x15e436b89f106c2 0xf0411787770c1a 0x178c1c9815113f2))) (q (q (w 0x207c4ef872504b6 0x8be21d846f0ef2 0xf0623785d5172d 0x27c21f2c5d511ed) (w 0xf943ba857f12ae 0xfe423785df0bc6 0x15144758aee87cb 0xf044fc83e50422)) (q (w 0x16844d1877700c6 0x8bc248885107f2 0x277c392825d04b6 0x2e52117c46f0ef2) (w 0xe4c3bb89f907be 0x123424783f90b42 0x96c2ea8779045e 0x11bc4ef885f04ba))))) (q (q (q (q (w 0xa6c4c489ec845f 0x54424483cf0b96 0x1c944ef825b0bc6 0xf7e0738b5c8783) (w 0x8cc4b5814b13d9 0x2e2c5c6884d07be 0x27c42bf87750782 0x39c59a89f9125a)) (q (w 0x27d44ee83f90eee 0x8bc41d88351726 0x96c5cd885f0976 0x1c944ef8847103e) (w 0x8be418825d08de 0x96c2468081091d 0xdbc1c688c08783 0xccc1efc25b06d6))) (q (q (w 0xc5446043e58006 0x1442c383de8977 0xc0c381851702 0x277c117808b0226) (w 0x15fc5b743df903e 0xa5447e877107ca 0x4b444e885f13da 0x178c0c3818501fa)) (q (w 0x20ec3bc80030bb6 0x96c392881f0116 0x11bc1ef866713be 0x50c0c243df845e) (w 0x22c1ef868907cb 0x11bc4ef881f045e 0x13c53888c0845f 0x61c5c480fb1676)))) (q (q (q (w 0x27cc4238845030a 0xe34237881f045e 0x23021efc9df04b6 0x2cec0278b8111a2) (w 0x133e0c281870006 0xb410781d11225 0xf7c26788250056 0x27cc0c381850192)) (q (w 0x211c40f822f108a 0x277c12d838d08de 0x28a4016882487bf 0x61406483df06da) (w 0x211c2378845030e 0x8be4ef822f103e 0x140a1efc4d90a81 0x2962267c4fb0686))) (q (q (w 0x1e431745a18bd2 0x19c31e484580d6 0xd6a422c8450d46 0x17c41b9484d85d6) (w 0xad4158869a86e7 0x262e03c817892d7 0xfaa4d1cb830de1 0x5140c149b781e6)) (q (w 0x1a8c097868493db 0x4bc34849f18e0a 0x13ea577c7130d5e 0x87c3264b5d8a1e) (w 0xabc43e886c96df 0xaac4174b838566 0x3ec04781869713 0x2e265c488669717)))))) (q (q (q (q (q (w 0x2e4e38482ab0ddd 0x2a9a410c8210d35 0xab43634aa78562 0x2a9e1348aa710fa) (w 0x2e562f185dd086d 0x1bec5cbc5631285 0x8242eb81bd0afe 0x21f437e867f0dfe)) (q (w 0x2e2c15282a304da 0xa5c553826903be 0x220c38a487d857e 0x111c10481bd0afe) (w 0xaac44487170d02 0x20845c98b8b10fa 0xa8c0ef8aa71706 0x9b413485d7052e))) (q (q (w 0x2bd243ec2bf0522 0x222610582090092 0x2a9e15982af0dc9 0xaac15682190d8d) (w 0x21f25c1c26915eb 0x25ac52d4b9b8432 0x74210812492d7 0x2a1c0c3837d01b6)) (q (w 0x295456440db81f6 0x90406d86d50862 0x1b4c46d867d0512 0x175c146814d028a) (w 0x22ec36e896b0bc6 0x7a411286331122 0x294206dc96b03ba 0x1bda319c43b088e)))) (q (q (q (w 0x2e54192832909fe 0x18cc4b286eb0562 0x2924377867f01f6 0x7a4146812d028a) (w 0x25ac06d82b103ba 0xadc5c188811736 0xa3206dc26910fa 0x2a9c4104633829a)) (q (w 0xa345a388889043 0x22061da855090fb 0x15ca46dc3c9077d 0x1734528c5c907a6) (w 0x296e12a828894ab 0xa7c2898a511479 0x29461208288947b 0x15ca5c1c29f148d))) (q (q (w 0x144c27d47eb8fd6 0x26341464b9b83a2 0x1fac2b84b9f839a 0xde41c287508ae3) (w 0x110422186968fd7 0x5340a5882c9743 0x143c4724ba38e16 0x19f40cc8658974b)) (q (w 0x178c2ee8434974f 0x2eae4e985469753 0x2e225d6c37b06b5 0x1a025c4c08f0112) (w 0x150a5d7c70b0886 0x36c1374bb18a16 0x2ed62c4857b1767 0x82c104808f0379))))) (q (q (q (q (w 0x2ee6027898e976f 0x5b25ddc1411339 0x2ef622a848f0692 0x1bba4cec14b1339) (w 0x1bc25dfc6d30562 0x1de25e0c6d50562 0x2e865d08689089a 0x2a821f1c3e30ea5)) (q (w 0xfe42ca4aa18812 0x614025828c8b2b 0x77415f4bc3829a 0x12344ed8464978b) (w 0x2f265d38482978f 0x2f2e37682b10da1 0xa1a5d4c3b51751 0xa2a143c18516ae))) (q (q (w 0x2f1a5abc18516ae 0x10c4543837d083e 0x178c2eb826f161e 0x15a416a4bcd81b6) (w 0x2f3415f826f179f 0x90444a4bcd81b6 0x2d5c0648145179a 0x1b3406d8bb51702)) (q (w 0x2f462b485c8912b 0x3245e9c5770481 0x9bc0ee82870512 0x225415886e9057e) (w 0xa1e5da80db1702 0x17841138bad0df1 0x294244ac2eb0bc6 0x225437a857f03ba)))) (q (q (q (w 0x25ac0a58bb51796 0x18c03e86eb0c6a 0xa1c15f818712ca 0x225614b896b1492) (w 0xa1e0c18297050d 0x2f2244ac96b112a 0x19642f185d70802 0x5145da8bcb01b6)) (q (w 0x29464b588950562 0xb7c4f289cd1799 0x175c543814506fa 0xdf64b588950562) (w 0x2f2c1be8ba90dbd 0x2efc158812d176a 0xdf65288bc1112a 0xdf421d844715ed))) (q (q (w 0x25ac0a28bbf0cfa 0x25aa1bec8950562 0x2d5a143c37d050e 0xbb456d437d9786) (w 0x25ae14b82bc912b 0xc9c50b4287850e 0x36c41843278656 0x294610c82c0942f)) (q (w 0x226256dca490309 0x297244ccadb0112 0xa1e1438adb8432 0x61a57bc2990571) (w 0x16642134b578056 0x12344f285c71066 0xb7c17084648b33 0x23ce5d088f28b8f))))))) (q (q (q (q (q (q (w 0x8325d4c5c713c9 0xe841724bad8372 0xac1064bbf8736 0x20f422f4bc9804a) (w 0x117e1e982f3068a 0xeae1d582df0759 0xeb635a85ab0d4d 0x25e25e6c6a1107a)) (q (w 0x117c2e645598ab2 0x13542a1445f8b92 0x2f5e238813297ab 0x29b25ecc0630415) (w 0x142c2e44a6d8b72 0x2f761da8a6c97b7 0xb925efc5b50d4d 0x110435343a38746))) (q (q (w 0x1a742d686b497c3 0x1e142f787aa97c7 0x100c32e48b19162 0x100c3684be58e2e) (w 0x19642be85890dc2 0x21343aa4be78d8e 0x18c04a83710f2a 0x1acc0c384910b0e)) (q (w 0x100420187830dfa 0xdc41ad4be987f2 0x19a4331849105d6 0xffc03180950cda) (w 0x196c33a81870b0e 0xabc1fc8be90caa 0x2fa615682ab17ce 0x2fae32d85890cc9)))) (q (q (q (w 0xca43b0883f1559 0x4b43a28759172a 0x1c840c38183012a 0x2542556c43b0b12) (w 0x9645bf8b958112 0x1d6c4ed848d155a 0x1a943b389790812 0x2ab61fc85890b0e)) (q (w 0x2ab43768bb51061 0x2ab64a0854b17d6 0x2fb637e84030cb5 0x41c12c8b951521) (w 0x100c3598be90206 0x2ab45f685e30bc2 0xaac15782ad17ce 0x9645ca89c497df))) (q (q (w 0x19545f48103020e 0x17845568bed17de 0xaac5f382af0bc6 0xac4a84259855a) (w 0x6145c080c9001e 0x15f4374857b030e 0x18c4268816955b 0x1bc42488371155a)) (q (w 0x1bd432d8821168a 0x9642bc857d12da 0x178413883f917ce 0x96615582ad0bc6) (w 0x19a2270c31b09c1 0x1e0a426c3ff0806 0x213642686750802 0x2ab63ad84090cc9))))) (q (q (q (q (w 0x2d1617082e30751 0x21364268aad0ecd 0x1e7a556c44314d9 0x10043374b958652) (w 0x10043c04be78efa 0xa9415d4be98ce6 0x8240db88e497df 0x9625f8c1df03da)) (q (w 0xc7401a4259942e 0x1acc1ff86a4942f 0x20725f9c57d0b12 0x1ac25fac2df1432) (w 0xcdc3da4bf78afe 0x62c51c4bf985be 0x2fee13682bc9473 0x2d82470c08911c1))) (q (q (w 0xa2e145828d03aa 0xd25fec26d14ad 0x102c0a84bff862e 0x9fa601c48f1803) (w 0x301e14a8c05825e 0x3026308806d0001 0x219a3f8c5270fe1 0x1292605c0f701f6)) (q (w 0xf6c11744a585a6 0x15d61e98574845f 0x236a553c287154d 0x26f412d48db819e) (w 0x42e0858b7e937b 0x2ce2262c02f0989 0xb3c49d4b398b0e 0x2dfe07e8c0a9277)))) (q (q (q (w 0xf7a425c84b04b5 0x179c44143df871e 0x25162f489449107 0x29a24dbc477136d) (w 0x3ec5814c0b88de 0x2e265c48820981b 0x2c6a607c1d10fa1 0x16ac54d4b1b88e6)) (q (w 0x2b462388ad09537 0x27fa3f6c4730fd9 0x62c56f49ff88e2 0x17fe18c85fe95bf) (w 0x2b8a218c25b0861 0x11ac1b94ae388ee 0x129e0d284a686e7 0x231a431c5f110c5))) (q (q (w 0x11a453e48c785c6 0x2476237891c94fb 0xb5a591c57b1645 0x179c2f24c118b5e) (w 0x30562f485bc9827 0x10e2576c5f115d9 0x119c2424c1788de 0x24d62f589349833)) (q (w 0x2c4a53bc47314ed 0x146c3e3447788ee 0x306e23a83e89627 0x14ca60ec5ef090d) (w 0x119c24145338bbe 0x274001809e983f 0x13ec0298334813b 0x16ac58d409f89f2)))))) (q (q (q (q (q (w 0x11a6234856c9637 0x2bea157c2af0fd9 0xacc571456d88de 0x218e23588628fdb) (w 0x2d92571c5ed1821 0x169c6094afb8012 0x11ae2358aec96cb 0x244a445c4711115)) (q (w 0x16a45894913812a 0xf8623783e095db 0x2c42299c5d30a65 0x15744bc446f88de) (w 0x63c34b455d8982 0x147452f4b118f0a 0x2c4e15182bc94bf 0x83406d802b021d))) (q (q (w 0x3241608bb50582 0x30464108187030a 0x9c415686c715ea 0xecc5064c218556) (w 0x3741f58b930767 0xba437986b904b2 0xd645c480b705da 0x17842f1806306b6)) (q (w 0x2ed43768c11102e 0x9c44108af50582 0x2e4e15582ad0d8e 0x28341d9844514d9) (w 0x60c0a0867f0dde 0xba417680b71726 0x2e24376835b06b2 0x30445da8063102e)))) (q (q (q (w 0x178c2f08af50582 0x1bcc35c82ad0d8e 0xba615582711042 0x2d2a1d9c0031211) (w 0x6f2484c21f0442 0x1be257ac02f097e 0x242431a837b1682 0xdc461088170106)) (q (w 0x9c441086c705d2 0x2d02155c2ab055a 0x165c37042e986e2 0x24262eb825d04d6) (w 0x137a5a5c1e30411 0x220a5c4c1b70afa 0x188424e4b93852a 0x36c5d384869823))) (q (q (w 0x9642f185d70582 0xba636a82ad05d2 0x2e225d3c2eb1835 0x7b410485430c2a) (w 0x2e2615f82ab03be 0x2cdc4ee839f07b1 0xafc06d8bb504d6 0xaac15685d70582)) (q (w 0x2e2456782e91712 0x50455142e9855a 0x244c5fc88c0873f 0x2e262be82aa966f) (w 0xaaa5fcc04f1111 0x175c3fc4c1b8b0e 0x77c15f47f984b2 0x123a611c2091843))))) (q (q (q (q (w 0x2241f24c259276 0x308c12b82c0984f 0x158c49a42578556 0xea42454935852a) (w 0x30a617082e30792 0x1b72615c0fd0305 0x95c37082e90ff2 0x10c23fcc2ad1712)) (q (w 0x95c15685bb05d2 0x10ec55c842a85d3 0xa444ee83d913ca 0xb0415f80db176a) (w 0x175c3fc86d905d2 0xab45c482570dc2 0xba444386e285d3 0x95e1c082ad04ae))) (q (q (w 0x1722174c1dd114d 0x9644844381856e 0x95a215c2ad0556 0x2af423747f9844e) (w 0x2a1c4ff86cf02a2 0x1b4c36682590bae 0x162436885830dbe 0xab460d86d90556)) (q (w 0x10ac5228a3488df 0x9642f185d70902 0x1b5421887e3055a 0x15f437084cb08de) (w 0x1b6412b82ab0da6 0xab43fc86dd1836 0xaae21d888284b3 0x1d22156c083030d)))) (q (q (q (w 0x305a215c64306f6 0x234312446f876a 0x115c2e546cf8126 0x1f8e2c386aa8da7) (w 0x95e12c821904ad 0x96600183330be9 0x1e043b58c0b0eb5 0x1d942b187688ff3)) (q (w 0x27fe587869c9213 0x7441044a3584ae 0x2a9c1358bf09573 0x28d411082c1057e) (w 0x15141b084f8946b 0x2e262238882957b 0x233651a8b0f1199 0x28d628b8571155d))) (q (q (w 0x2472557c4551331 0x125c2a9491d888e 0x1e942b187a0976b 0x306e571878e982f) (w 0x30b634a84470eed 0x30be34984470ee9 0x30c637d85630df9 0x1bb2619c0e71815)) (q (w 0x2d1c5e94bed97da 0xb341b34bd38512 0xb3c48b4afd95fa 0x175c564491785a6) (w 0x8e41444ac98bc6 0x30d642684828473 0x17842ee889309d5 0x172435a86ad0a0e)))))))) (q (q (q (q (q (q (q (w 0x77c0e981e30ae2 0x160c35588cd0d5e 0x70c12b869d0b0e 0x95c143869c8bbb) (w 0x177414b82889127 0x1a74449857d04aa 0x8e451e425584ae 0x302a11cc29703a6)) (q (w 0x15f444945dd8806 0x95c14c869c919b 0x1ad45c486a6986f 0x1ac414888cd0d66) (w 0x30dc33c88930b06 0x224e12b869d053e 0xaf2466c1e914a9 0x13ea12ac89304aa))) (q (q (w 0x85c317489383d2 0x30e62c186b0986f 0x2a3261dca410d4d 0x2c143574c3d8806) (w 0x310644186b2987f 0x1972621c51d0d55 0x13fa622c257050e 0x19744dd866f13d2)) (q (w 0x2714315899d042e 0x18c04580850ce2 0x178c544836b1302 0x25f432c88370bbe) (w 0x24ec1a584730caa 0x27644fa84111332 0x163424486610cce 0x27a62c289f49377)))) (q (q (q (w 0x27d2623c2911105 0x124412d4c498af6 0x96c33a89bb1897 0x160433949bb9892) (w 0x3122626c8831893 0xaf412e85930ac6 0x132c2ea8c4d0522 0x27d433b857b0cea)) (q (w 0xe341c9883d0ce2 0x19844f4866d1376 0x26ee4ec825b0876 0x27a61ed810916d9) (w 0x2db63a681b10dd5 0x26ba624c2570501 0x1e3a4d7c527092e 0x1b22626c52b0a4e))) (q (q (w 0x1a22627c01704ae 0x5dc1578c51825e 0x315612b87f098a7 0x13b25bec25716f9) (w 0x315e2db81c70a4e 0x1b9262cc5b70501 0x240a62dc2570562 0x4fc62849038b66)) (q (w 0x145c1c0854298a3 0xe064b8859f0b36 0x25ca62ec29b0511 0x172262fc2b10362) (w 0x1ac3a94c618536 0x16cc2d7871098c7 0x3cc070866498cb 0x1b940e386f698cf))))) (q (q (q (q (w 0x2a2c0cd8a9c98d3 0x66c0cc862a98d7 0x25ce12b897298db 0x31be09a813f0cf1) (w 0x31c623884730d45 0x1bb2639c1310d01 0x31d6633865b01c6 0x4ce37b81330dd5)) (q (w 0x31de0c881930c85 0x1e5263cc5ef0bc9 0x151a63dc6fd0362 0x3cc3724c7d872e) (w 0x31fe2c085830e0e 0x93a2d0c2570b41 0xf42fe4c8181e6 0x9fa01ec1ff03f6))) (q (q (w 0x6c44a64c8384ae 0x321e0128182990b 0x2e4644c23104a1 0x4040074c8b84ae) (w 0x1e44714c8d81f2 0xed44d84c8f8a5a 0x324615a82549363 0x1ffa649c2570bc9)) (q (w 0xd22b7c56f12ba 0x1e3a053c31d014e 0x7fc3f886f70362 0x14b4293874e8fe3) (w 0x11543908a188fff 0xafa64ac4150d0e 0xa1c3824c97843e 0xf3c2134c9984ae)))) (q (q (q (w 0x299e0418a669937 0x3276175852906b5 0xbe60a8809105f1 0x327e09f806702ed) (w 0x1a92650c063055d 0x50c4094ca380ce 0xdf40c14ca5830a 0x1682653c14506fb)) (q (w 0x149c2f24ca984b6 0x99413085fa9957 0x32be0a38812995b 0x223a658c3251429) (w 0x242448c4cb38282 0x24663b485ad0eca 0x1d6265ac0830309 0x16ac3ac4cb7827e))) (q (q (w 0x32ee28d85a09973 0x275265ec2910571 0x78c5ea4cbf8286 0x330e2d68c929983) (w 0x289e1928a270eb1 0x2b1612b8ac50eb1 0xe542484cc58b5a 0x12342288bbe998f)) (q (w 0x2864665c4911993 0x2b143524ccd95aa 0x333e09688a4958b 0x253a0c0c0f70301) (w 0x16b412b813f1942 0x1d8c3ac82210e0e 0x1a942a5892b0a3a 0x328611082be929f)))))) (q (q (q (q (q (w 0x152c495851d0ec6 0x216a4a7c94f0522 0x152c2d682571826 0x6a41044cd1903e) (w 0x1c1c4a78cd099a7 0x33464c682be929f 0x95c5678c050d0d 0x16b45624c058b5a)) (q (w 0x335e10c8ace99ab 0x8cc66a82950d0e 0x335638387650dda 0x97412581df19a5) (w 0x335266cc2bf0582 0x2b443ac494f929e 0x6f43a288a70ec2 0x3344104808700fe))) (q (q (w 0x2b3c0f681df0d0e 0x1a1c0c6863f057e 0x1a944a78219159e 0x253e0e18c4880ff) (w 0xa443528c050e0d 0x1fc3b28233057e 0x1fe38386ed0432 0x294a568c57f0ebd)) (q (w 0x320a602c1a901ba 0xa546414cd593de 0x8cc12b8cd899b7 0x2eda66cc7070eca) (w 0x1fc15f81df0afe 0x1bb410c8cd90432 0x33661c38a1880ff 0x301e2d68257180d)))) (q (q (q (w 0x123266ec0cd0305 0x16e43ac4cdf9432 0x9e01381bc99c3 0x1d7a669c1c319a5) (w 0x16cc6494ce38a3a 0x8cc2d98ac499cb 0x2eaa673c6ed0eca 0x106c24644d989b2)) (q (w 0xf440b64bab8fc2 0x240e12b890299d3 0x1234247841d177d 0x16cc1198cd499d7) (w 0x1ed45b9836a99ab 0x1fc15287688f6b 0x28e203fc219057e 0x2dce0978a3984ae))) (q (q (w 0x28e63328a390dd9 0x33b62d985770ec9 0x1792677c5790ebd 0x14ac4294cf18a56) (w 0x134a679c58d0da2 0xc3625784b3061a 0x134e1188c8b1905 0x2e431081c50001)) (q (w 0x240c24c827d035e 0x246411989731312 0x95c35f871f0eca 0xb9205cc7690b5a) (w 0x15144758c8b8696 0x33de191854899eb 0x92a67cc1b110a5 0x252c4954cfb84ae))))) (q (q (q (q (w 0x1c1c2d686ed04ae 0x1fc368852b0ed2 0x1da4513849e9297 0x289c4b98764944f) (w 0x1bb44a581c303ee 0x149c3b0875b0e0e 0x1fc368852b0ebe 0x2b462958ad099fb)) (q (w 0x289c48c4cff8da2 0x70c65686210932 0x1afc3ae8cfd1296 0x1d6c35287070dda) (w 0x14ac3af85270ec2 0x252e3b3807f0da2 0x2462513c07f19fd 0x1d742fd86210932))) (q (q (w 0xa4c29585270d7e 0x6ac1254cfd8ed2 0x1d941198cfd19ff 0x1bb43838257144e) (w 0x252c3b3807f0da2 0x252e4a5829115ce 0x8cc67ec25704f9 0x31f61148c7c9a03)) (q (w 0x1b442958cef1295 0x99467f494b80fe 0x1d6c2f58a5884cb 0x1c1c12b825b0ed2) (w 0x9240bd494b9296 0x135c50e42498402 0x12442478c95084e 0xe4c295875f10a2)))) (q (q (q (w 0x14843b1852d0e8a 0x4bc4814a1d8da2 0x287467fc29514b3 0x33cc3b286a50ed2) (w 0x1bb4295875f0afe 0x16b46244a1d8da2 0x1fc50e8cc29a07 0x1c1c3b487670bce)) (q (w 0x330a682c81f1296 0x1bb2661c81f0bce 0x2b544d042498492 0x19c3a2863f198e) (w 0xa54343824900f2 0x95c39082830502 0x207c3528cb70b5a 0x188c24e830c8493))) (q (q (w 0x84c67785fb0c42 0x152c35f875d03fe 0x6ac49e42138b1a 0x1512186c1c5035e) (w 0x18fc1d286238a1e 0xc340ff82110426 0x8b42f285e90ec6 0x95c35f875d0e3e)) (q (w 0x71c3b085ad0dda 0x2fec63a4213998a 0x84c1488cc582f6 0x9243528cb704ae) (w 0x1da44a58a1d1a0a 0x84e03f86d10e0e 0x18fc3e089a1198d 0x18c03c80670e8a))))))) (q (q (q (q (q (q (w 0x207c10947c18e42 0x9240e387610f82 0x1a943b486d11a0a 0x1c1c03f894b143a) (w 0x92666187688427 0x16b412b8cb70505 0x1bb411986a50ed2 0x9d46624cc38eca)) (q (w 0x16b412b8ac50522 0x1d9411986a50ed2 0x9243b387c10dda 0x287466181c70ec2) (w 0x84c40f86d10d4a 0x84e03f87071296 0x96c2d68ad10bc9 0x92612b875b0bd6))) (q (q (w 0x60c3af80dd13d5 0x92436842758afe 0x9263b4870700fe 0x1f0615e825d12e5) (w 0x29943b185210b41 0x1d94481825b13de 0x1d8c2908ca89297 0x252c14a868714ca)) (q (w 0x1b4437687070492 0x2582124c76900fe 0x15fc13a875f04ee 0x18c0968ad104ae) (w 0x93a13ac12d030a 0x18c06e81ff132a 0x20024a5c1850306 0x2b443b487670bce)))) (q (q (q (w 0x1c1c12b807f0da2 0x2e943b149958eb2 0x27424f5c211042e 0x54c40982a301f6) (w 0x61c0c287db04b2 0x1c1c12b81ff00c6 0x27ac376875f0362 0x1fc36882130c7e)) (q (w 0x2b4439089df1722 0x1b44109857f132a 0x30440d6499580fe 0x6b6118893d0002) (w 0x61c16080dd10b1 0x8040fd80630422 0x9d44ca88fa90b3 0x1c1c2d686ed04ae))) (q (q (w 0x1da403f86d10426 0x7ec139824a84eb 0x95c2bf875f0362 0x1bb457386d115a2) (w 0x9d414882bf0422 0x124213ac07f0e0e 0x11540a888fb9342 0xf061e0899588a2)) (q (w 0x11544d049eb93be 0x9d250ec48f0922 0x4b44a542758aee 0x14ac12b894b9906) (w 0x1d941198ac58362 0xaac2474ad18dda 0x14b43b187450726 0x252c3b487650a42))))) (q (q (q (q (w 0x1d9411985ad04ae 0x30425342ab8ed2 0x24642a881c504c2 0x2df4641827d0172) (w 0x1d9411985ad04ae 0x6ac0d789090ed2 0x1bb42d68ad10556 0x1f0205cc7670ed2)) (q (w 0x1262155c7650522 0x16b412b89191956 0x277a253c7690bce 0x1240a088130122) (w 0x129c36d8183030e 0xaac0d585fb0c42 0xa4c573868718be 0x1d9c05c8291052a))) (q (q (w 0x1da412b86bf0eba 0x2e637687650466 0x8cc3b485ad1589 0x1b4413a86ed0eca) (w 0x214c03f82130e0e 0x1b4413a80b90b1a 0x1fc10982490e0e 0x1c844f587c68527)) (q (w 0xa543438a650ec6 0x9d405c8cf30526 0x1da42d682130492 0x1fc368870704ae) (w 0x84e5d887628173 0x116417984d70add 0x1d1428585cd0b92 0x149c29687630ec2)))) (q (q (q (w 0x1a92124c7210a42 0x4b406e817302fe 0x9745f7427580c6 0x8041088275049e) (w 0x95c140827583f6 0x84a140c1b10a56 0x12c410884c90996 0x14ac008801903fe)) (q (w 0x7fc1088bb08033 0x132426580150ec6 0x188424e84af0966 0x6b400c824f195a) (w 0x1c7c3b08281038a 0x14ac12b86bf0eba 0x9d462c40158362 0x17f20d6c257038e))) (q (q (w 0x9440e282610032 0x1c7c13e82650496 0x6c412b86bf0eba 0x5611980148033) (w 0x134c0d687610032 0x92200cc52b0362 0x1d9466a81ad854e 0x1b4437687070afe)) (q (w 0x153a109c0b900fe 0x187c0d384990aca 0x1d7c10985e48493 0x1bb438382570032) (w 0x96c05c807f0da2 0x33843ad87670bde 0x324c38342138e0e 0x1fc368852104b6)))))) (q (q (q (q (q (w 0x84c1c087630be2 0x17da130c75b0172 0x982132c07300da 0x84e383821319da) (w 0x98612b8c790ecd 0xe043b185f10bc9 0x1c1c12b852b04c2 0x96c05c807f0da2)) (q (w 0x142c52a42758eb6 0x149c2bf87630ec2 0x2e403f86d10a42 0x1d7c13082130522) (w 0x1c1c12d875b04ea 0x9862b585ca8427 0x3384109827519dd 0x142c2a242138e0e))) (q (q (w 0x9f61d2848e84eb 0x24aa140cc750d49 0x1bb411986ed0032 0xaae1e68cf48527) (w 0x8543528265034d 0x1c7c10081fb10b2 0x126612b86bf0eba 0x1a9403c884918e9)) (q (w 0x1c84100824f10b2 0xfe424544a78dda 0x134e11387628963 0x129c2a8c1b11255) (w 0x8cc149827304ae 0xb02149c7670dda 0x129e12e825716ea 0x71c2bf80150ebd)))) (q (q (q (w 0x91c1198765094e 0x22ec24c8762802b 0x91c00a829104e6 0x8c43b28a270526) (w 0x1bb43838233045a 0x84c05c807f0da2 0x643af40158ece 0x92a00cc6ed0afe)) (q (w 0x152c37682570aa2 0x1c1c00c829115ce 0x1d9c05c807f0da2 0x28e43434019802a) (w 0x1d140d6883b196e 0x177c295852d0ebe 0x261433241ad8e42 0x1a94390885d1076))) (q (q (w 0x172424a89688463 0x71c3b0850b12be 0xa4412b82830386 0x324c2f6876319ce) (w 0x1a940d68cb70462 0x6b63b287670dda 0x2a0441d883d0b31 0x1d8c3b087450a16)) (q (w 0x1c8429085270a5a 0x91e67d86ec8463 0x20ec3a288470bc9 0x8c611882570e42) (w 0x17da125c3930a8d 0x714126824901be 0x1d7438f8cfd038e 0x1d9c37682570d7e))))) (q (q (q (q (w 0x274206fc6650eca 0x6ac11880df0522 0x1bb412381b1035e 0x1b6c0c140df8da2) (w 0x95c13f8257025a 0x2c1c36881ad0dda 0x1d9c06f85ed0ec6 0x27bc1488c8281bf)) (q (w 0x37c12e8a4515ce 0x1fc38380150032 0x15dc00ac2130172 0x163467c89728033) (w 0x240a06fc7650dda 0xaf44f781ab8522 0x1d9406f825d148a 0x1bb438380150032))) (q (q (w 0x338405c807f0da2 0x7a427f40158e0e 0xe741d1401983ba 0x2e62958b0c80ff) (w 0x37e0b683d70ae5 0x1f2a0d6c063030d 0x14441d441af84ae 0x13419a42138a16)) (q (w 0x91e4d0848c8463 0x20f2124c48f0736 0x93630c82490742 0x9ce22889d31439) (w 0x327a13fc3a11009 0xa9458e429384ae 0x1f9c473878e8737 0x1e6c2928752873b)))) (q (q (q (w 0x16a42d587708747 0x12662d3877487af 0x1dda11bc607046d 0x302a253c7ab0882) (w 0x23cc241455181ba 0x1ac451f86fa8acb 0xb1416483ee8ad7 0x68c05f82368adf)) (q (w 0x8de0498bac817f 0x1666357857f1885 0xed42fdc3f9136d 0x12662d584988bfb) (w 0x181e2d485a70f35 0x234a35fc2eb0f75 0x16c43bc46db8afe 0x24c107475d8f52))) (q (q (w 0x149428d87508f83 0x18f41bb864a8fcf 0x12643ae47eb8fd6 0x14b4295874c8ebb) (w 0x21262268ac8908f 0x1dfa429c3ff0eed 0x39c32a48598bd2 0x1e6a42ec3db18ea)) (q (w 0x255a473c5b10b6a 0x1cc60449198a56 0x2d3c1dc83c30676 0x120c1878435086e) (w 0x16c40988443090a 0x10d6173856c8773 0x120c0ba842d07d5 0x14b42908750885b))))))))) (q (q (q (q (q (q (q (q (w 0x255e58486b09297 0x1dca4b4c4411831 0x19024c2c7a50882 0x1ad24dbc6510882) (w 0x4c43b949eb97c2 0x112430849ef8d22 0xbac5bb44498896 0x18462ec88808897)) (q (w 0x1de2440cbf70d55 0x3cc3774a278b5a 0xcec21b4a398eb2 0x1dd219dc43f090a) (w 0x239e47387710b5e 0x2902562c149195d 0x74c27d4ac987fe 0xc002815495a3))) (q (q (w 0x2dd609f86e482ab 0x1e72513c5b9144d 0xaa45e8495592aa 0xfe460542a98a26) (w 0x5240a3882c96ef 0x2eb62dc876a9723 0x1bda5f0c0fb11bd 0x141c60a4bef9116)) (q (w 0x1de42da879e9813 0xf5409243d787ae 0x343134c11879a 0x16ac3b94c158016) (w 0x50c5184c198f4a 0x310e2dc86a69463 0x1dc262cc1ed0a85 0x10e263cc79f0882)))) (q (q (q (w 0x4f62da813d065a 0x1e6a196c18f0d01 0x327e63287150b6e 0x32a63b285af0ec1) (w 0x1e7a655c2a51469 0xe043ce4cad8b5e 0x1a72657c79f0f32 0x18b265bc6ad0b6e)) (q (w 0x1aba661c18f032a 0x16b43884c37986e 0x33560ca8636998b 0x33862db85a90e31) (w 0x339e2f885eb0f49 0x1e62588cb110d69 0x18ba676c713038e 0x1a725a8ccc316a2))) (q (q (w 0x1c4a661c70500f2 0x85c31e4b7196e2 0x316c6274cef8ea2 0x16cc3584c5b850e) (w 0x33d65a7870899e7 0x208a67cc6810d3a 0x33d43404823944e 0x310e621869c944f)) (q (w 0x33d62d985ad0f51 0x33d438c85a70e29 0x33ee2d5864099eb 0x1942682c5ab0edd) (w 0x32e43b44cfb99f6 0x341e0c6868a9973 0x25da519ca330d1d 0x126c37f4d098a42))))) (q (q (q (q (w 0x343614b8b1c9a17 0xa4a687c18d169d 0x16e438a4293832a 0x16cc3ba4d118b62) (w 0x1972689cd110e12 0x1b9268ac6670b72 0x10b268bc6ef0b72 0x194a216c40101c6)) (q (w 0x19e268cc193031e 0x346e68c86550332 0x2d3268ec2eb0f21 0x67431f4b4d8b6a) (w 0x6743164d1f8cca 0x2612636cc6d0ca6 0x261624189b7149a 0x30d2690c8f31105))) (q (q (w 0x67432a4c3591e6 0x64c3154d23832a 0x19b2691cd230c5e 0x6643424d258802) (w 0x110433b4d278cc6 0x26de4db819d0cce 0x11ec42687eb0902 0x19c40cc86909a53)) (q (w 0x34b60a2828c9a57 0x1da43b389090b7d 0x5ac1ea80d88b7f 0x89415c4d2f82ca) (w 0x33166708cc49a63 0x1d5a23bc06708ed 0x34ce07181931316 0x1f6624383710fb1)))) (q (q (q (w 0x34d63828a130e8d 0x38c0c98c910fb1 0x38c648898b1a6a 0x262c69a4d378326) (w 0x34de2008d369a6b 0x1d1a69cca130e21 0x64c6998a411316 0x1ea2699c0e30802)) (q (w 0x34ca303c607195a 0x10040c98c910fb2 0xe0465547d981c6 0xdd40f18ae0995b) (w 0x5d4241812d0876 0x64c6488d370fb2 0x1e7a3ecc0e30802 0x34c2662cce1198a))) (q (q (w 0x324469a4ce18546 0x1c6409f87789a67 0x190409f86369a6b 0x34de0bc817500ce) (w 0x34ee3a983790c99 0x2a3269ec4bf0a8d 0x21343b1875f1212 0x71c3cf49098ece)) (q (w 0x169c6784d3f8e32 0x161c4a087690ebe 0x1f6464882450b12 0x1e7465d87a29a83) (w 0x1d7a65dc7170f56 0x16244a087070172 0x161c3ec8c91048a 0x350e0e38c488173)))))) (q (q (q (q (q (w 0x35041c085831955 0x330c09f87469957 0xa942194cc380f2 0x1c142dc87468867) (w 0x280650087129a8b 0xa9428985710865 0x2ebe5d787088ae3 0x15f451e8ca90bc9)) (q (w 0x161c3db8c910b12 0x32ac05c858303e2 0x1ac205cc7d91a82 0x14ac34e8583161a) (w 0x2e42c386ab1922 0x30ec52b8d1a8fb3 0x1ad43ec811317e6 0x2d9461c4a3d8172))) (q (q (w 0x1acc2c386ab0a56 0x324435a8a3d04d6 0xa6c15e4a3d8172 0x2fce3ec8a3d161b) (w 0x1ab4293858312ad 0x28f45f9826b0472 0x2e664880b90fb2 0xae2149c2930ccd)) (q (w 0x32442f247d98546 0x1a3449a879492af 0x14ac38787970f26 0x160c5898cf512ae) (w 0x1a3249ac57d0b0e 0xa4c3154a3d980e 0xa4e32e8655165a 0x18ae05c893504d2)))) (q (q (q (w 0xa542c188830ce5 0x19d43158653089a 0x9a4135865d0cee 0xa4a315c0b9126a) (w 0x18ac1538b210172 0x19cc1dc86668527 0x195c3358c910b06 0x194c32a8d190cbe)) (q (w 0x1a22149c0b90526 0xa4a1dcca211426 0x235c33942939652 0x14ac33b8c910b06) (w 0x18ae05c85870cda 0x18ac1348b790525 0x195c3db89568caf 0x224a32bc1f10b0e))) (q (q (w 0x181c335cac303a6 0x18ac13482930cae 0x18ae2c3858312f2 0xa4a32bc2971a61) (w 0x19ca46bc62b161a 0x149c64885831612 0xa4c13582390cde 0x2e446b82690c56)) (q (w 0x31b423d8c348173 0x19c420087628473 0x18b41c286908527 0x18ae5f387608803) (w 0x235e3f58d29090d 0x100249ac14310e9 0x1e92200c4871496 0x2134200865108c6))))) (q (q (q (q (w 0x118e636847b0803 0x220a525c1071605 0x20ac5458a91089a 0x20ac54582950c52) (w 0x11ac6934b0d905e 0xafa5bcc4831a56 0xda5f3c22718b2 0xde05580b1063a)) (q (w 0x20bc415825716c9 0x1c5a5f9c6291522 0x197438c87151542 0x9ac11c4aa184ae) (w 0x2fca11cc83104d2 0xa8c6974bf39a12 0x2fcc0a18185008a 0x299411c4bf3873e))) (q (q (w 0x41c4b288d68473 0x213411c846317e6 0x9a405c847b0b12 0x41e2c1883104d6) (w 0x161c11cc1ed11c9 0x9ac427822911af 0x2fca61cc1071062 0x2145bc4bf39496)) (q (w 0x33d4081818711e6 0x41c61c8bf31542 0x11ec426825d0172 0x160c418826b04d2) (w 0x11c11280369543 0x2c3461dc07b030a 0x30e45f98a4b1542 0x9ac2c180b9020e)))) (q (q (q (w 0x41e2c4883104d2 0x18a40858a691049 0x1932081c10301ba 0x740534aa198c6) (w 0x1b3e04a86ce814f 0x21724f4c0ff13d1 0x95c141485d848a 0x2a6e12b8a9a8507)) (q (w 0x2ab223ac4751939 0x11cc09e4aad88ce 0x29e616d8a78827b 0x1afa586c2d917e9) (w 0x16b449046bf8a52 0x2fce1e38c289243 0x314a4d8c5b11361 0x16dc5be4bf584ae))) (q (q (w 0x136617084d896fb 0x2462186c1a30619 0x14a422549198562 0x30a629681fc8897) (w 0x164a3f8c2570fe1 0x68c49e4c398bce 0x262e23c898a927b 0x942233c46714d1)) (q (w 0x16bc5da4a698562 0xbe617082f8976b 0x1f1a629c52312a5 0x178c62d47c78b4e) (w 0x318e1598c8098b7 0x2d324c4c2571311 0xb6426c4b4d88e2 0x14ce2ec853289b3))))))) (q (q (q (q (q (q (w 0x262a3f8cc4d0fe1 0x16bc629498b856a 0xd2c1a2854898a7 0x327658781069903) (w 0x19ae2c389790cd5 0x1e8c3b18c1711fd 0x3f42004ca98ce2 0x1002655c47b0306)) (q (w 0x2612200c47b193a 0xffc4094985993a 0xfe4094801d1522 0x100407e8187130a) (w 0x2e4655814d0296 0xa32200cc9d020e 0x51414c82b903ba 0x31ac00e846c930b))) (q (q (w 0x22440c18187029a 0x26142008c6d01fa 0x10062be81070172 0x1ec07e884d0205) (w 0x292c23d81850306 0x20ac16b86288207 0x52c5488a9312ee 0x292c3038103029a)) (q (w 0x15f423d898511e6 0x327408380b90802 0x40e2c181070cd6 0x34bc16bc1e7057d) (w 0x9a40a28299073e 0x9a41358c9d08c6 0x2e605c81070206 0x162405c8d0d020d)))) (q (q (q (w 0x40e14d88cc8173 0x293432084430c59 0x40a083c4830fae 0x2e414d82bf1632) (w 0x10064b880b88207 0x7a40f380df0b9d 0x10ec08382a7057e 0x11ec426839b0906)) (q (w 0x18dc0ce865c81bf 0x23b464f8c93020f 0x100413480df0736 0x15c408180b903e2) (w 0x15f405c88bd0172 0x37e10b8c548173 0x2e62c485830171 0x139a081c5070ef9))) (q (q (w 0x29dc3b944018b4e 0x193423b867288c7 0x2474346446d8d62 0x139e474876f0f2e) (w 0x161c32384770cd9 0x173e648852b0fc6 0x1ad432884770ced 0x32442e789570b4e)) (q (w 0x1d7a236cc9108da 0x169c2f2852b0b0e 0x324423687690eca 0x11de12e88fe88db) (w 0x213433480e30ff1 0x18dc2dc864081c7 0x13ac0fa84ae8b9f 0x85c47141f5892e))))) (q (q (q (q (w 0x85c324460780ce 0x1792335c1c719da 0x14842d3850703ea 0x1f8e65f882c83eb) (w 0x2ca433484771061 0x1d6c3c087850ac6 0x7d223bc0b90f06 0x19b433781f58996)) (q (w 0x1fe665488f70806 0xa5c15f81dd14b5 0x214421348e39062 0x1d8247fc49111ef) (w 0x1da43af876303ea 0x7d43fc8cba83eb 0x32ec594883104ba 0x324c38c41f591c6))) (q (q (w 0x1edc67a81f50ff3 0x224a0fac1f111c6 0x77c27d491d83ba 0x255e41f891d057e) (w 0x7d248ec91d057d 0x1c1a0fac97912ae 0x324c38a495797ca 0x33d40f887b703ea)) (q (w 0xa545c441f591c6 0xa8c5c4868691c7 0x26163b487670eb2 0xb020fac58703e9) (w 0x9a44658187014a 0x4d434b40a581fa 0x1c2422386809497 0x2f7438b4b899926)))) (q (q (q (w 0xd25eec777185a 0x232c0c3801d014a 0x7d2052c0fd161a 0x12404d4c2d9176) (w 0x2e265c48882993b 0x2f7634a8bdd0f55 0x1d1c1f189430d09 0x28ac3a94c9f8e0a)) (q (w 0x28ae5d488ff0726 0x29945ee8b890ff1 0x1d523fcc29119ea 0x23fc1c988af193e) (w 0x23da457c5311752 0x299445748eb91d6 0xa444c287f90a5a 0x95c5328a2a8ff3))) (q (q (w 0x33d405287f90e2a 0x30b423b81f5161e 0x1144674848c88ef 0x19040c886668ff3) (w 0x64431648af8d4e 0x1e04690878491ef 0x288c32a49858f06 0x1ad40c586969447)) (q (w 0x1abc0c586909457 0x327e50c84909713 0xa8c33c819708d9 0x32a623b86550c5e) (w 0x23de511818b11ed 0x11b6654847708da 0x1234654c41d0fc1 0x1d6c07186a89957)))))) (q (q (q (q (q (w 0x8a4475849081c7 0x299423648eb874a 0x2e461680e311d6 0x15f459481f508ee) (w 0x61c64e81828173 0x7d646682be81c7 0x11b624689830b95 0x20f441a81511325)) (q (w 0x7d405c4477889e 0x2e62be80b9054a 0x172e248899311fd 0x172a466c37b08e9) (w 0x1ac46645cb93ba 0x264e2b7871e91d7 0x247e248891f1449 0x1dea05cc5830171))) (q (q (w 0x1e143c0877f160a 0x1c1c1ff870a944b 0xffc67187629653 0x159667a85e50aca) (w 0x1dac3858b970d15 0x15962b287850f02 0x1ebc3c885290ea1 0x75c48b887c8f5f)) (q (w 0x32761ff8c0a985b 0x196461ec5631879 0x1b8437186d10db2 0x19da36cc6df0dba) (w 0x30f438746e18ac6 0x1c1c38c87150e26 0x2f9458246e38cba 0x1c6438a87130e1e)))) (q (q (q (w 0x1c5a61ec2570e0e 0x139c3af46e38dc6 0x139e67a87cb0f26 0x194c3398b930ced) (w 0x1b8c12b84e69977 0x18dc424868089cf 0x95c38c87130e16 0x1e6c29187928dc7)) (q (w 0x1dec29487489093 0x2e456d843099c7 0x2894636856495b7 0x341c35445658dc6) (w 0x30d2371cb510c86 0x159451280831a36 0x2f743d34565909a 0x1f14484898d0aca))) (q (q (w 0xafc160826903be 0x10c456d8cd70432 0x2e436c44318172 0x10ec57145658432) (w 0x15962c385648db3 0x15962b2826913c5 0x285c09547c594ba 0x118c357412b8922)) (q (w 0x1e843b18671012a 0x17943d7851d131a 0x2f942018cba88c7 0x123421d8cf50b7e) (w 0x30f467a846307f2 0x25427344638522 0x1e445b287af131a 0x30f423187970f26))))) (q (q (q (q (w 0x1e540d7871688c7 0x10c415184630f46 0x2e43e28c4f19ea 0x15941608269057e) (w 0x2fc462741af8b0e 0x6bc1138b0f057e 0xffc3b441af8172 0x148c34744318f0a)) (q (w 0x160c0d744638d1a 0x139e5c48670835f 0x1c122b2c18b0d15 0x110429945bf86e6) (w 0x1f162b1854e8a67 0x2426339818b0d25 0x6ba50bc5250e99 0xa6c0fa41af8b12))) (q (q (w 0x1dba0fac583035e 0x18ba512c70f0b72 0x23dc5118679032e 0x313c2c480b88c5f) (w 0x147438740b983ea 0x33cc34e41f58e26 0x1c2c2d9878091ef 0x1d8c1ff877e9447)) (q (w 0x2ca438b4adb8f46 0x6bc43780b89653 0x16fe2df870a8173 0x2e2638585b70ef9) (w 0x1a9a5eec1a912a1 0x31525f2cc6f18a2 0x1ac6144bf180d6 0x115c153846c986b)))) (q (q (q (w 0x115c1538840987b 0x82c0f080369083 0x32ee5b3800e83c3 0x2a2a653c2a1194d) (w 0x1d1a674c14b028a 0x2092679c7050f7e 0x1dda683c82f0b72 0x2a42684c7170b72)) (q (w 0xb9268cc14b029a 0x77c51a44a18942 0xd0c4c04a3592be 0x348655f836705be) (w 0x2d6a694ca410e31 0x77c4af4d2f8a1e 0x1c3c29487049a63 0x285e50b878e9a83))) (q (q (w 0x285c29185290e9d 0x1aac29186ac942f 0x14402485f49a8f 0x352e1b083349a93) (w 0x254a062c0c50249 0x11e43a34953864a 0x254223ccc710d4e 0x5445444c718126)) (q (w 0x25926a6c00704b6 0xc40f89df1732 0x1dbc23986aa9733 0x1de423986b49a9f) (w 0x1dbc238874c9aa3 0x1dcc23887509aa7 0xf8c2388b9c9aab 0x2e662c48b98973b)))))))) (q (q (q (q (q (q (q (w 0x355e31284731049 0x35663b984730d5d 0x356e33384730ca9 0x1ac2435c21910d5) (w 0x1dd261fc6ab187e 0x353c5828c3f08e6 0x11cc3564b059ab2 0x11cc3584c3f8ee2)) (q (w 0x162440f4d5d8eea 0xb3416783669abf 0x2c0068d569ac3 0x2e646a481849aaf) (w 0x11da6a4cd5f0116 0x212c4ee88430ae2 0x96c11787210eb2 0x212c47188289097))) (q (q (w 0x5040a586870e0e 0x204c3b287590306 0x8bc3b3810b1732 0x357c2c18d490afa) (w 0x16244ef410b8b12 0x1044250410b8216 0xe4c20984a18816 0x348417a8ab48e0f)) (q (w 0x212e247825a85eb 0x2ad6147822b120d 0x2e6638284710e11 0x35263bc84710ead) (w 0x279a595c08b1655 0x12342098999068e 0x177c2f181fa9abf 0x42e2c3810a9ac7)))) (q (q (q (w 0x2622496c3f91259 0x11cc3774d6584ba 0x356a239c10b0d36 0x1fa41fc841512b6) (w 0x11e440f825b0baa 0x357446c856308e6 0x16142588b0492b7 0x236440f825b12b6)) (q (w 0x12bc26689068963 0x16146a784cb092e 0x30fc25883931ab2 0x207c12d85df0baa) (w 0x23642b1847308f2 0xcc44cc44cd9aba 0x12c46a84907859e 0x26646a68d568963))) (q (q (w 0x207c12d840b120e 0x13341c3848d08f2 0x11e412d84b11aa2 0x355a258c81f0af6) (w 0x266441a44cd800e 0x1334258838712b7 0x11e412d884b103e 0xa0642e82808963)) (q (w 0x12c62588581103d 0x217664689271375 0x2ac2493c5631811 0xe4c17a88370682) (w 0x11e440f84b104b6 0x1b6636c84b085eb 0x354441e8453167d 0x207c258825b0db2))))) (q (q (q (q (w 0x1b6661f84cd08f2 0xe1c23b89271aa1 0x30fc17a8d590db2 0x12c421d825b0bb6) (w 0x357446c84cd08f2 0x24e44cc880885eb 0x128c266847904b6 0x24ec2484477903e)) (q (w 0x176e258825b0dae 0x176c36cc4110921 0x207c17a84a304b6 0xd7c42e83f68bb7) (w 0x354436b85630666 0x12240a888350792 0x11dc6ac84cb0bb6 0x128c2c28d4f05ea))) (q (q (w 0x12c412d85d51aba 0x13342398479103e 0x15ec40f858111b2 0x1ac06f42f5903e) (w 0x2c00689ce81bf 0x424581435f800e 0x11de08589d688e7 0x11e63a784710ee1)) (q (w 0x2c8c6a987fb1aa9 0x26646a4834b0b0a 0x272c1af8267107a 0x105442589bb08ee) (w 0x11de625825b07f2 0x277a258c8db0305 0x26f417a447788ee 0x21441f888c2899b)))) (q (q (q (w 0x176e23b825b0922 0xbfc40fc10907ed 0x22c409484b85ea 0x24ec17a836b1512) (w 0x96c47f848f1122 0x54625847705ea 0x11de2ed822f0216 0xefc4e782fb103d)) (q (w 0x277c20882e105ea 0x11c43ba42fb84b6 0x1b644ef44718ea6 0x96a2edc25b08ee) (w 0xdf236cc4770db2 0x2cac4e1814b139a 0x544f282f90b96 0x42c12d88050db2))) (q (q (w 0xb8416f82d905ea 0xbe62ed822f08ee 0x2b605681e70165 0x1bdc33f88fd0dc9) (w 0x1316262895088ef 0x1c8449d85790609 0x107c209822f13be 0xbe412d8491091e)) (q (w 0x176e30082f485f3 0xbd440580a71029 0xfda36cc2f904b6 0xbd408481870052) (w 0x6140258ab4902b 0x267440a89cf029a 0x2e741e4891b1732 0xd7c17a883d05ca)))))) (q (q (q (q (q (w 0x96c244810b13ae 0x125c4e582f9068a 0x354c23c858108e2 0xfda238c9df0b0a) (w 0x96c24482f50962 0x2ee42ed447985f2 0x12c617a810b0112 0x3fc566899b13b1)) (q (w 0x37408282fb0962 0x354c238831108f2 0xbd44e585810b0a 0xbe408589d713be) (w 0x123217dc9df0af6 0x24b46aa4471882a 0x96c1338a2f091a 0x42c4eb835f13be))) (q (q (w 0x11c412d44b19396 0x41408489ce88e3 0x27622edc9df05ea 0x16146a984710962) (w 0x277c2bd82fb13be 0xbe4600825a85f7 0x2056246825a8963 0x123434383d114e9)) (q (w 0x207e571843b088e 0x21760a5814d12ed 0xe1c4cc8aff0919 0x236617c825b071a) (w 0x30544338497138d 0x1cfc36687330e76 0x1c005800d16ce 0x61404589768d9b)))) (q (q (q (w 0x246c389885d133a 0x20d41e48c171096 0x5444cc8497102a 0x1e8c3cc87910e6e) (w 0xe1c08587a10df2 0x96c17a82f90726 0x24a460d87969237 0x20542c2843b1236)) (q (w 0x18a2493c5810962 0x1c54148899d1786 0x1ea4283892113ee 0xbd42ea86930eea) (w 0x248604a8b628a0f 0x1bfa496c2f50216 0x141c24b89c715c6 0x99c4d645078216))) (q (q (w 0x141c37b879b0f3e 0x246c08589270996 0xf5436c89bb11b2 0xf24425892d150e) (w 0x205421d81510baa 0xbec2c285810962 0xdf2283c2f904b6 0x358c14889551a32)) (q (w 0x193c3d58217128a 0x2a1c2838c7b0f3a 0x5441e4884b125a 0x175425888150876) (w 0xbd417c83950216 0x16042c2891b04b6 0x42c36644b185f6 0x256c258450785ea))))) (q (q (q (q (w 0x16042c2891b0a0e 0xbe412d82fb070e 0xbd440f892a8963 0x42c00a87590ece) (w 0x5441c989f90ec2 0x8bc390825b05f6 0x141e258882905f2 0xaf44f9825d12c5)) (q (w 0x157c148822b10da 0x10ec1e483d3128a 0xf4e085885f0bc6 0x28643fd826713e9) (w 0x18241e9848d07f2 0x20a428384ab0b16 0x42c42f8767070e 0x5441c989f90ec2))) (q (q (w 0x12c4390825b05f6 0x20d21e9c2f9045e 0xf4c41e8ac1079e 0x8bc258872102a2) (w 0xbe412d82fb071a 0x12c60ea8a6e87a7 0x96a283c57b07a5 0x43c0c343c18782)) (q (w 0x7745e9455f8fb6 0x111c4a28291057e 0xe4c4fc87610eb2 0x42c00a82f904b6) (w 0xf4c39083c10d0e 0xf06283822f05f6 0xf043b4883d0c2d 0xe341e985070e42)))) (q (q (q (w 0x96c11782fb070e 0x9bc16042fb85f2 0xf4e39b82e48783 0x277a283c1df176d) (w 0x128c04f46098b02 0xd1417d89df107e 0x165440a461785f2 0x272c1338609173a)) (q (w 0x275c4ec86170baa 0x104c24645958216 0x185c12d89df0b2a 0x256443081848b2b) (w 0xccc49281868c2f 0xf2436b884b06c2 0xbd4266848d02a2 0xd8617c825b05f6))) (q (q (w 0xbec1b089070dad 0x16541b0c4a304b6 0x42c1178015099b 0x1b6643b82f48d9b) (w 0x2540e1897f07b1 0x1f6c0a5823b00c6 0x96c1c683870baa 0xf6211dc2f505f2)) (q (w 0xac12787d30362 0x270c048896501ba 0xe1c2f185d50476 0x42c37686d9071a) (w 0x152c17a82fb1256 0x99c17c825b045e 0x160433286ed10b6 0x1b342ca810b0a96))))))) (q (q (q (q (q (q (w 0x4244b2423b845e 0xa3c4bd83d88ff7 0x6145b08063012a 0x1754409814b0306) (w 0xe341c385df0bc6 0x18fc4fc86d905ea 0xe4c3668917072a 0xbe417d859504b6)) (q (w 0xa221ecc22f099a 0x13dc482822b188e 0x131a2eac2fb092a 0x1a1c22385d509c2) (w 0x2594102836f0056 0x1d9c1ec80910602 0x42c11d87650b16 0x133417a88290eb2))) (q (q (w 0x96c1c986cd045e 0x2b4211dc2f90b2a 0x1b3411d860d107e 0xcd436b423b85f6) (w 0x60c02484a313b6 0x96c20a82fb030e 0x8ec4ef82f501fe 0x160446d847087b3)) (q (w 0x202c0c1836307ee 0x8ec17c841501fe 0xd8e1ec825b05ea 0x1c8444886d9001d) (w 0x42c42b8363002a 0x8bc1ec82f50476 0xd8e285809e8477 0x8ec12d8d5f05f1)))) (q (q (q (w 0x11e430b85da87b3 0xf6441e84a30622 0xbe417a825b0c12 0xd7c4ef82fb0476) (w 0x205217dc36105eb 0xbe41c68721107a 0xbec11d825b05ea 0xf3c499435f845e)) (q (w 0x540a8883d06be 0x42c11782fb0e42 0x96c17a838d0476 0x8be2f2810b85f2) (w 0x1bfc37b88fd0cfd 0x17b42f387a48477 0xbd6525877884b7 0xbe63f3851f0f31))) (q (q (w 0x1c3a17dcb4b0a89 0xee21afc6e51232 0x17a43d143618216 0x1a432043b98bce) (w 0x33cc08587bf02f2 0x42c4fd43cf8216 0x19a463b86a887b3 0x42c54f44719a46)) (q (w 0x133608585a088f3 0x2bfa241c10b0905 0x384509458b903a 0xb7c170845c8b2b) (w 0x1dc4292874688bb 0xd141a589808b43 0x1f9c17c874e8bab 0x177e1d084908bb7))))) (q (q (q (q (w 0x24622f1c10b1925 0x32fc54945e5842e 0x94e06582528c13 0xc8e1a2834d0645) (w 0x1212306c25b0f55 0x40c3bf44858216 0x1d1c1bb87728207 0x1b6603589188d9b)) (q (w 0x1efe3a485250ef9 0x4920bac10b02e9 0x18523f3c0d301f2 0xddc35748158a16) (w 0x16e41ec481f8d46 0x20a60858a1087b3 0x212e3aa85ed0ea1 0x217e3ce85ed0f31))) (q (q (w 0x21863bb85ed0ee5 0x236635985ed0d5d 0x71c4aa85ef0ef9 0x24160858271189e) (w 0x241e3ca85ed0f21 0x245e2f6837b0c9d 0x20f248dcc9708e1 0xee430649258822)) (q (w 0x1a1458d86a28773 0x191c0d886348c1b 0x168e0dc85a2924f 0x20320bbc10b02ed) (w 0x40c3c2492d828a 0x24ce0ca8cfa8207 0x1e1236ccb710db1 0x18da42ccce710b2)))) (q (q (q (w 0x1e40bb494580d2 0x25ee5f786ee92c7 0x1d524bfca1f0c69 0x14943ce43e387c6) (w 0x14943cf499b8eaa 0x42c0bc49ad8eae 0xfa608583e882f3 0x5ea243c10b090d)) (q (w 0x42c21b417b8216 0x12060858480886f 0xfba1f6c10b07d9 0x42c1f543ef8216) (w 0x10e6085843887d7 0xd6a1acc10b06b1 0x42c1ab435b8216 0xd76085835c86af))) (q (q (w 0x2d924ddc10b1499 0x42c51049bd8216 0x271e0858c129387 0x5a4e5c10b19c9) (w 0x42c17840178216 0x273e0858a6c85e3 0x2c024ebc10b15d9 0x42c60e49d98216)) (q (w 0x27ce0858b0893bf 0x2fd2099c10b0265 0x42c62749f58216 0x2006085880093ef) (w 0x1f1a4fcc10b16e5 0x42c19d47c78216 0x15be085856e8677 0x10b24fdc10b146d)))))) (q (q (q (q (q (w 0x42c3e5442d8216 0x22b608588ac8f97 0x34da508c10b19e1 0x42c6994a218216) (w 0x292e0858b78946f 0x10024c9c10b1325 0x42c05c44018216 0x42e08581ae8173)) (q (w 0x8ba0d7c12d0871 0xe043d44a4d8a46 0x29b62f885eb0f42 0x151418283431565) (w 0x107c40443438726 0x2a2649d8808950f 0xe4c4d0859d165d 0x2a7c54487e8953f))) (q (q (w 0x15ec2bc8a87060a 0x10da543c3930e76 0xd2c4324a89864a 0x1cec248848f1342) (w 0x1e4c23a885a90cb 0x2a1c3a9858d0af2 0x334242dc86506e2 0x18c03580170442)) (q (w 0x21941d2864d10b6 0x216e54387530bae 0xa0663a82810d35 0x11e2432c1b114a5) (w 0x39c1f64a87888e 0x2ac617383ec953f 0x2a1a534c1b114d1 0xbac1ae4ab38652)))) (q (q (q (w 0x143c00c8544956b 0x216e2bb885a8033 0x16924fac9f5144d 0x289e24885750a7e) (w 0x2a7a560c0270415 0xbac1f64acd85d6 0x2b06560820895c7 0x1d5c3a383b50c19)) (q (w 0x284c639460d8e8a 0x19c0bc4aed82ea 0x2c0e651863e9603 0x167c52381e30a85) (w 0x2c264fd8750960b 0x1dd2591c2e706b5 0x6440bc4b2b8882 0x4240828628965f))) (q (q (w 0x5d259fc3e5030e 0xaac2484b4b825a 0x19c0ca817896c7 0x2dce1b8848696cb) (w 0x18a2595cb2b0f51 0x30345bcc1830282 0x1ec3144a319462 0x1484117407d80fa)) (q (w 0x2e76296822e9733 0x12062f783ff0901 0x84448c85790f25 0x2ee624087a7082e) (w 0x10ec0b582a71655 0x3fc37d87651772 0x1b7c69d867301fa 0x2240458045033a))))) (w 0xf940a1864d00c6 0xfd997e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(10,117660227911766),(11,11677450286),(12,132506923434186),(19,126456052375695),(27,6493938540813246103686),(30,1226677109833341251551105139550357513406922758),(33,119309226336310),(45,86321998758027),(62,8928940284290255675506),(63,1085484072456175761),(64,9187491977934554128578),(78,927837191354318991),(79,1062978719843991756),(82,1085491217536639129),(83,14026924169),(86,114358941237384),(92,16644497536),(95,282270278373146871828672757766),(98,7969691581907475783816),(99,129207784521837),(106,4722929486155488100432),(109,12416393279),(111,4169446089253156413457),(113,7600842272124739649670),(126,599211039608411493673112182817),(129,9298240005718076661856),(131,6862873421734660751393),(133,138555109597312),(149,68010047175509187612508294),(153,579418204780378410877723262990),(158,481935193410887691),(167,102265185861787),(168,1013426478418354370),(170,102265185853575),(179,120956816408724),(186,279240771163602966),(187,279240771163602958),(188,279240771163570190),(189,279240221072211982),(192,716158662683549838),(208,2170465435547780508135207559380998),(211,1819509228529057826),(213,851243555451494426),(214,10671538191),(215,698125018559299658),(218,10847144907794660253702),(228,391843957598208031),(229,1342130966965346314),(240,6494042127453167665286),(250,1080990366889271354),(258,102815008792718),(265,76473302905777058850865296),(279,70376932360254),(280,113263389532303),(283,1040445325188653191),(284,1117025214175617200),(285,623992508675596551167242788890),(291,1121520017038999746),(292,1121520017038917777),(293,1085495068646301872),(294,1139547610023477393),(297,102266997989527),(298,10603716638),(299,516155),(300,8671005660219421343883),(301,138554572284025),(304,1139544311153205436),(306,122406174417886809864421391),(313,9187564039927443767453),(314,1139543212648169648),(318,132506252443793),(319,123708548259985),(320,963870386419859479),(321,549471593488007194),(322,1121528814205984976),(323,12550848575),(325,58639839069350577686372486),(329,8855401009271242760281),(340,1139547611231772829),(341,8892326058356624605360),(342,96217938968721),(343,409860003831472142),(362,139104597016753),(363,1540237),(372,1094504467595583665),(376,98531217830747915955060808),(377,1139532215182966941),(378,1134992876326314011),(380,1080992567254704207),(381,1085481871218172070),(385,936862535235526815),(386,69521130771167260737863874),(390,247607957310063223079140941863),(401,8597178146578054185105),(403,2028466291749516073564784185065478),(406,6862891410292029530143),(407,262466865186225991416331452422),(410,113263389532298),(411,128656552321162),(413,38690127670121315522838554),(417,4888640139939974756698420328022192),(424,1094504467595583690),(427,495439944778072134),(428,495439944778072078),(429,495439944778039310),(430,495439394686681102),(431,69520097636323618739052558),(432,702593979610554390),(433,9335137998015013961932),(441,508960090113040416),(442,139100771664026),(446,873801694353547418),(448,16980582641),(456,954878033860771985),(461,2072721),(462,131957100691567),(463,100615985537171),(465,1089999766509469807),(467,8634008583232654786698),(469,1080987069898670224),(470,138549069307934),(472,16175169744),(473,102265051635847),(476,138555110064257),(477,12470404365078758055954),(478,12470512453668838203410),(479,133055135768722),(480,136351657099416),(487,510087516549130302358051610646),(489,1080980472493310064),(491,16913350779),(492,414381199000559647),(495,1121528814205788361),(496,517964540790104138),(497,9298276038911934242894),(498,87421711663243),(500,48384350765126),(501,48384350765078),(502,48384350666774),(503,47834259308566),(505,119311441322126),(509,56221765636780341953028118),(512,316950433269082905423695798354),(514,8929066404872709161106),(518,932356186829086859),(519,977399330331181209),(523,16711549081),(533,8265069165717538734161),(534,316941969865882273801390252057),(536,9298167937122211668057),(537,16980541675),(538,896279553872953431),(539,549489738181591066),(540,549489187821797402),(548,123314123386407213708361757),(549,3837386685927263756335),(558,138553499295945),(559,9335115465721481019580),(560,138553499295900),(561,1053968767111782428),(563,4243188036150737166358),(564,436896998114123801),(565,549501283456376894),(566,9335169527060629258428),(567,4501523517975896342554),(568,1008893188151312417),(569,118208171483271),(570,463918595744325646),(571,579412160151487522004661559322),(572,414381198463688733),(574,132506990485703),(576,544988887400505424),(577,576514084792107040),(578,576514084792041504),(579,576514084523606048),(588,16241369211),(589,100063947743286),(590,194621209395299),(591,1094503917571096746),(592,5132063720829625313359546310852802),(593,1859799),(594,16242262243),(595,1135043453593067613),(598,34760676079559146520371279),(600,69520134529876093897367686),(605,1049465171377447046),(609,133056142303399),(610,109413622210702),(614,68727060938811),(615,129207784546474),(616,6715331001493094449206),(617,117659623358550),(620,1121528813467541680),(624,136355549880529),(627,8855148809893817745441),(633,102816283861146),(643,8486353554303337488543),(644,4722803379867624931353),(650,72846340916443688849703106),(663,117572168528153037779877934),(665,309521584070648515997811302488),(668,4243165518152532975645),(680,680106771759169623),(684,134705611301043),(685,806211411226935378),(686,15235178663),(687,7896026206101245640838),(690,8264843959342521901081),(693,73146727413159314472566810),(694,517963990832963654),(695,5839020054),(696,139104865894635),(698,134706416558269),(709,8892344074954694213789),(712,1049465718582927530),(714,3357573164031870754841),(716,1094506661450473502),(720,128656685785178),(721,1040428282691068039),(735,67707446794709261122748448),(739,138553297805468),(741,74962034905761082764812440),(743,102264246067216),(746,9150670554528803823816),(749,131957100494959),(750,4464630029828476837910),(751,123709555286161),(753,70376932360251),(754,4169428061659701846030),(761,14351864145614343323654),(762,8486466158039661658246),(763,14942159955973048975366),(764,3187015),(765,977328953398583327),(766,8006404891980710993951),(767,1139543211440201929),(768,96217939001483),(771,4169459582458443063313),(772,70728027219216661935603818),(773,2028448957264014187361744988487686),(774,76170222770013580821422158),(775,124804368777350),(776,4280162600086766542898),(777,80273610948643),(778,132506990485680),(779,129207784169611),(780,1139547610023592130),(782,80273610948675),(785,132506923434160),(786,711649014735487006),(787,1035908187906162790),(788,1089951383434608754),(789,8634085150470546735193),(791,711654513233231905),(793,846779545692659851),(811,12550865041),(821,594281947880267333963476230187),(859,16174743697),(863,3800470679781707800623),(870,1080977166776877137),(871,932341339932188702),(873,1139544861244358813),(875,15772434634),(876,4868238862096144954431697330757649),(877,1094487969752801310),(880,9297843626821280489496),(881,1008893188419747873),(899,626470506145549903640726724802),(942,16913416315),(982,73450951463264434129584322),(983,131956832059503),(984,60480119693379),(985,121510599205058),(986,72543814313632103021019278),(987,131956831797359),(988,33247747651866065744683025),(989,4058747620858488348719),(990,9150621011629736509529),(991,1053965471932342368),(992,932341341542989959),(993,8264979067335235330075),(994,4612235524110098907186),(995,563013182924111934),(996,1035930175721955355),(997,576527830096863294),(998,15839617219),(999,119311240405195),(1000,132502896590990),(1001,1058448728514674830),(1002,33249260347934903160397866),(1003,1080949679992873053),(1004,12349472925),(1005,10671513742),(1006,8670739917045080899614),(1007,87421443227783),(1008,1085491220020101314),(1009,67705712670180088998838368),(1010,15704998011),(1011,7969961800084342595720),(1012,1085491220020134095),(1013,1080977169931051089),(1014,391843406298734606),(1015,626472622208501127404930531522),(1016,70730646769417284110114830),(1017,7637848342013284106256),(1018,8965991420966902775942),(1019,4464621033075656671270),(1020,1013427026764472460),(1021,118211392823431),(1022,16980541611),(1023,128656685785135),(1024,576529479162880062),(1025,1121520012542247048),(1026,123709018415257),(1027,16174669881),(1028,132506252411087),(1029,118208171548814),(1030,118208171557017),(1031,927841586245976111),(1032,113811198828698),(1033,963850593868234838),(1034,1139543212648112304),(1035,6715330993791345016878),(1036,55011991514685236757053486),(1037,851267201528725534),(1038,132506252411081),(1039,8855364983771751915550),(1040,102266796490815),(1041,16912957563),(1042,80273610948698),(1043,72846488503903778604712080),(1044,265729972281491478),(1045,1134987379708313724),(1046,1008886590141939808),(1047,837749804301860922),(1048,184),(1049,139104060383445),(1050,1139534415280070850),(1051,1040449725382910154),(1052,1139547610023583938),(1053,1139534414675984537),(1054,1139534415615557826),(1055,237),(1056,16980385949),(1057,2072796),(1058,927828394320977935),(1059,126457662529583),(1060,1089999768120082543),(1061,1117024662808698958),(1062,1117015867252736089),(1063,16174776465),(1064,15101239504),(1065,1116946039942357079),(1066,9298275992726473170974),(1067,113810125037703),(1068,138554573062273),(1069,1121528813466951794),(1070,8855279415932480438384),(1071,1117024664687747178),(1072,136355549028442),(1073,508960090381475872),(1074,3800295021802108084246),(1075,819735405792378934),(1076,824246153252077704),(1077,11745214603),(1078,1540271),(1079,2072751),(1080,9150593984536427307062),(1081,4169243410226689130510),(1082,113810125045899),(1083,113812004135051),(1084,68009715179167800368267318),(1085,8301854572422441320502),(1086,7158183480145401471146),(1087,932341891634380959),(1088,86869069840414),(1089,563016481593065532),(1090,14315123807345938333762),(1091,2072752),(1092,7158129430352400441490),(1093,576519582283063358),(1094,1080977170870689822),(1095,87421510426771),(1096,102815008759955),(1097,129207784317098),(1098,2028466291749516073565333873770506),(1099,139100771729562),(1100,463044587274601270700449153078),(1101,716150965162065966),(1102,842260551895662682),(1103,1058448728581857446),(1104,842269348257251467),(1105,10671538315),(1106,932341340804694166),(1107,1094504467595583658),(1108,68010231755555856700014646),(1109,1134993976173994014),(1110,4501523518525920698394),(1111,711652313672663073),(1112,138555109933185),(1113,136355549806721),(1114,1117015865105063990),(1115,123153624596526),(1116,1013423729370587295),(1117,1974460),(1118,2072817),(1119,121508719665298),(1120,1035945575462789254),(1121,8301989710653403234502),(1122,131956831969391),(1123,123708951339206),(1124,995414277253963912),(1125,1013410532143865992),(1126,4169428079254035374094),(1127,1080992564033478686),(1128,1040432130981970062),(1129,1035941174596984862),(1130,1053955573106466846),(1131,1117025211424104624),(1132,1117024659587473438),(1133,133055739748507),(1134,14832328853),(1135,927821796849270862),(1136,842269899086880907),(1137,4612231017210325721117),(1138,1117025214578606256),(1139,16242262139),(1140,8486340030308973068315),(1141,4169428079254035619857),(1142,131957100232815),(1143,1062978718233125003),(1144,1053965469784858720),(1145,138553498763357),(1146,1080987070167130256),(1147,1089973375009251358),(1148,1040445877024571527),(1149,1121520016233693378),(1150,4612167936026263920666),(1151,9150598488137800417432),(1152,1139547061408465067),(1153,517946946456313882),(1154,74962034901235487602073643),(1155,1117024664419311718),(1156,8928926776787827171359),(1157,3800308533151081553942),(1158,8707908161061572706400),(1159,118761685803158),(1160,1035927975893524519),(1161,8634008580482332352650),(1162,4612231017210728341529),(1163,9150233649832362909775),(1164,463901001410535438),(1165,8264988117969696653345),(1166,15772434620),(1167,8301971678659016269964),(1168,8486434619096562917510),(1169,102815008735379),(1170,9335065932723790733506),(1171,8486322008206566809616),(1172,14429339750),(1173,7651246166),(1174,968376734893449369),(1175,34760417622455389121798166),(1176,33249407921889691792883726),(1177,9297807599122430304287),(1178,113810125070475),(1179,752161617823416390),(1180,1085496717980852429),(1181,121510599155912),(1182,247607957310063223078670909446),(1183,1049409090042626104),(1184,7651115062),(1185,38690238436167345779466269),(1186,6862837357200896417807),(1187,936862532081139847),(1188,4612235524110098776114),(1189,131955220668463),(1190,4464503913093844484121),(1191,770182610516664346),(1192,11745411214),(1193,61357486868970853215559722),(1194,9150639005139001606187),(1195,9150548933144977547322),(1196,129207784136843),(1197,9335065929424584671426),(1198,1085484072456282306),(1199,1139543212648317098),(1200,33249260347934903093248014),(1201,2914864812663677116442),(1202,113810125013127),(1203,123153356161078),(1204,4722929486155488034848),(1205,1532088),(1206,16710811702),(1207,1058448728581857422),(1208,2072760),(1209,517946396499173414),(1210,4501523521823851372599),(1211,1080944184179867760),(1212,16242229475),(1213,8633895952002297872438),(1214,936862535503962271),(1215,450653698544249363225538453530),(1216,9150670557827942711496),(1217,136355885498585),(1218,76171477310776463539830844),(1219,7933045819780329840787),(1220,517946396499173398),(1221,355810211233259542),(1222,12685009038),(1223,8486322025257252348046),(1224,113811198828694),(1225,14361845782),(1226,9187491980133443059869),(1227,1085497268072218825),(1228,1013429227600052418),(1229,1117021364273741935),(1230,118210050646163),(1231,1085497267669557424),(1232,1121520016837673154),(1233,8486511180284925698087),(1234,4612235524110098907218),(1235,1013428127618662594),(1236,837769594638655542),(1237,71633577741666679998275676),(1238,1135035762783256687),(1239,4243233079294842822703),(1240,4280162589091381600311),(1241,833200019615399958),(1242,1049399193229639718),(1243,9297843639464321851425),(1244,1058442130840731787),(1245,508960090112655377),(1246,563016481593212990),(1247,932356186829086879),(1248,1085491219147604166),(1249,265729972281516054),(1250,684627416971264024),(1251,563017031751680062),(1252,86321998758028),(1253,70376462598203),(1254,995412079573180603),(1255,414381199000559645),(1256,136352059801752),(1257,1085491219483205826),(1258,87421510361227),(1259,68727060914238),(1260,576523981403512894),(1261,15101264077),(1262,1117016417008984216),(1263,544988887132012576),(1264,87421577486478),(1265,1507505),(1266,15101296841),(1267,9335169527061367455961),(1268,968361341193633816),(1269,1134993974026280990),(1270,102815008792726),(1271,1080949679992332315),(1272,7600896314770914394139),(1273,576523981604872254),(1274,6862891391048831197198),(1275,12483674158),(1276,265742616665235481),(1277,2914864804417272725521),(1278,6715398548333900587023),(1279,132501754822686),(1280,131953878589552),(1281,96218677125262),(1282,3210012709596625584153),(1283,123709823754385),(1284,563010433071145022),(1285,4243165518152532975642),(1286,2028466290842674116885172300431366),(1287,1121528813870252208),(1288,576527829425438767),(1289,409860003831472150),(1290,414381198463688735),(1291,128658297176175),(1292,1013429226861772953),(1293,75264524660127665011499202),(1294,1121520016233611421),(1295,2914864804417272758289),(1296,56220363553622502542663702),(1297,1089994267609227360),(1298,126456320450662),(1299,5050919227134362721644771410378929),(1300,114363102093451),(1301,9297870667660967288857),(1302,15772115098),(1303,1085491220020125890),(1304,73145878858449768911347826),(1305,579403090403642558215566393375),(1306,9335169527061703123170),(1307,62266542610543404246097942),(1308,963870381855465495),(1309,1022377595532795942),(1310,69518990574998207399870495),(1311,391843406298734618),(1312,563003285842886688),(1313,1058442130840871051),(1314,16980050077),(1315,1089974476467519658),(1316,6899902026121131114550),(1317,39881018436209064592321521976013946942),(1318,576527829694210110),(1319,106994436563929452900040786),(1320,1507503),(1321,265742617940377622),(1322,1139547061408858300),(1323,12550865053),(1324,4243021385370123362333),(1325,846779546699489450),(1326,1532080),(1327,544997684231815238),(1328,436897548205604886),(1329,55919313100224310939861132),(1330,1974429),(1331,1085463728873529489),(1332,463901001544753174),(1333,1058449279075868826),(1334,1121529356780191841),(1335,8486322025257252274310),(1336,1040440927074992270),(1337,2072669),(1338,990894733030301844),(1339,4243161012903637934105),(1340,8671005660219488985293),(1341,4501442453732627988506),(1342,436896997308817433),(1343,936852638154236046),(1344,1139543212648308937),(1345,6715330993793694294070),(1346,66498926812511039862808716),(1347,562999986166915101),(1348,914297800740266010),(1349,702641815480746012),(1350,544999334170386520),(1351,4722911482202070376473),(1352,1116972981198831736),(1353,1053922586415644778),(1354,1139534415280013506),(1355,76473450479742294186164418),(1356,1013430876666192066),(1357,562999985160208413),(1358,657604719695413264),(1359,396364600662482969),(1360,8929151952371149299727),(1361,100615985512595),(1362,113810125045905),(1363,12214329375),(1364,594278926414552331282430550159),(1365,222109000089699),(1366,436899197137412125),(1367,8302030247998388715677),(1368,109407313256470),(1369,4612167953620597694493),(1370,4058747614811778531342),(1371,1058448728716075162),(1372,129204428857510),(1373,113810125013137),(1374,72846488553454369823391887),(1375,1053956675907190982),(1376,1035927981665935530),(1377,12550865072),(1378,7896048723000072126550),(1379,4612231007314720849945),(1380,4612231007314721300512),(1381,96218408689806),(1382,3800425643785434095641),(1383,1441949),(1384,129758144512187),(1385,66498742214450520209424524),(1386,123708816728209),(1387,12507189738243388162054),(1388,1085463728604979342),(1389,9150666047630171045977),(1390,132506722107567),(1391,3357699268669660700697),(1392,139104060407995),(1393,463919145969901590),(1394,1058470171071824010),(1395,1540153),(1396,914326942295179403),(1397,1139544860908806301),(1398,56220806406092907102855190),(1399,8855274911783164182555),(1400,4501528034770401583191),(1401,123615100291544634567647238),(1402,128106460790951),(1403,102816686669981),(1404,2028466291749552967052931537059858),(1405,8929066404873044705419),(1406,8486479672687237652682),(1407,1013431425616593053),(1408,2287607951916737413137),(1409,7895918111459421577231),(1410,616567288468383485039536947376),(1411,1974333),(1412,594273482669042598636180127761),(1413,123709823770769),(1414,132506252288153),(1415,1974459),(1416,9298167906338033598497),(1417,1507485),(1418,1507473),(1419,132506923630768),(1420,16711647415),(1421,562999986703556637),(1422,1540241),(1423,1139540463198052540),(1424,12617965721),(1425,896276804355612686),(1426,16980074641),(1427,8117522258917835604108),(1428,9150593984536695742522),(1430,1286289),(1431,2287535890473804767246),(1432,55011991501149145550733358),(1433,1058460275534569670),(1434,9335137998014409965762),(1435,4746653364357731243776642494054534),(1436,127008626122806),(1437,113812742332555),(1438,3357699267022003896351),(1439,8929192493017019302002),(1440,16174940336),(1441,16174940305),(1442,1080981022584717456),(1443,103366643761299),(1444,4612167953619255418909),(1445,698092029250625558),(1446,481935743771074586),(1447,3357586662186302021646),(1448,711654512695975969),(1449,6161707950666083065870),(1450,6309335972843526832202),(1451,91819892392071),(1452,36876296263881447094837295),(1453,1117025214578606255),(1454,132506923581610),(1455,67707778714526292569571424),(1456,873796744135131270),(1457,8892344074954157342896),(1458,3578947599317153792017),(1459,113812541137055),(1460,8634085135073625366571),(1461,118208171458695),(1462,8486430115490425069607),(1463,1089968428347703312),(1464,8855274904080005603375),(1465,941322697374892064),(1466,6863008500583537827867),(1467,977344347165614102),(1468,73145878858448118838509682),(1469,4243246591743059877926),(1470,481918149437308975),(1471,716156463526002742),(1472,963870386017198219),(1473,1139543759182545066),(1474,8302030243599805333661),(1475,8302030247448096030877),(1476,1053965470590263392),(1477,96217938993287),(1478,1040445877024710791),(1479,1013423728632258705),(1480,8264983604474263158880),(1481,4612231017210392829981),(1482,9298212923638247186507),(1483,38690238458685343916318749),(1484,576527830096527407),(1485,139103993348271),(1486,576527827814826031),(1487,102816082509966),(1488,138548934877277),(1489,8264857502583775559738),(1490,1117025214511497392),(1491,463919145969926223),(1492,138553566240924),(1493,1121528813467697346),(1494,123153557487675),(1495,1008908581582118970),(1496,1139543212648366256),(1497,136351858475071),(1498,517972787932577842),(1499,8486322025807343861919),(1501,118208171581587),(1502,1013422628717961364),(1503,1013426478418247825),(1504,1008906383766847551),(1505,103366643671179),(1506,1540267),(1507,1135030815652741276),(1508,96768768532615),(1509,963870387493060671),(1510,8302030238648714092574),(1511,1139547611231387825),(1512,1139547611231781052),(1513,1121499673859113130),(1514,1121528814205984944),(1515,4058765631409378418702),(1516,96768768688143),(1517,1139544862318485692),(1518,11745214503),(1519,86869673861150),(1520,62265546463902608049389646),(1521,1135009371282956318),(1522,86871888060443),(1523,1974504),(1524,8929233021562488823895),(1525,83568655515672),(1526,9150548930945954291766),(1528,3947959048583220944913),(1529,8855450582408893153424),(1531,127004197142558),(1532,7158129430351393734795),(1533,16711647385),(1534,136901748301977),(1535,109411071762566),(1537,8302025744398761451714),(1538,752184154858643506),(1539,562982392370028573),(1540,4612235521361185693788),(1541,517963990832963606),(1542,87421443252359),(1543,132506923163790),(1544,995412625906122888),(1547,9298249016208954138736),(1548,138554572234864),(1551,4722803382617142657056),(1552,1441963),(1553,11812593830),(1554,1013429227130282184),(1555,96217939026059),(1556,2914864813214439653390),(1557,100615985512601),(1558,1058449279075877039),(1559,1089956880120168541),(1560,9150675031733708955702),(1561,4243161012903638130713),(1562,2914864813214439653393),(1563,8855148803289835233310),(1564,563016481660272696),(1565,716155913367543942),(1566,1139547061408768157),(1568,74959230550247482564509726),(1569,102265185591326),(1570,100065759191064),(1572,549472143847800858),(1574,128658296397871),(1576,85765866643483),(1577,517972787932512298),(1578,481917598943272974),(1579,486447588594638895),(1580,132506721951920),(1581,12215238719),(1582,139100771729578),(1583,4243215040154167599151),(1584,139104597409979),(1585,391843957598109727),(1586,128655343706227),(1587,963853886832238615),(1588,8633913996085943459883),(1589,47153494062834282639663137),(1590,702645114417979425),(1591,711654509138894875),(1592,113811198886023),(1596,1135035756072149085),(1597,9150620988537844391975),(1598,132506722099345),(1599,1094476967924981783),(1600,1085495068377850032),(1601,549472143847866394),(1602,36573806464468972835561497),(1603,87421510344839),(1604,2287662007757119340563),(1605,1067474621950394562),(1607,355810761995763743),(1608,10603716655),(1610,8302030247994227081244),(1611,12617900177),(1612,113261912113215),(1613,9150688561780017922200),(1614,4464630033127280664598),(1615,1013424279059447961),(1616,16174776495),(1618,64683398121143515860746326),(1619,1139517370903290013),(1620,8892344074405005508761),(1621,1085491220019953817),(1622,16980525297),(1623,1053910490579599466),(1624,914281307998478367),(1625,87421711753363),(1626,96217939001489),(1627,1053944577990287390),(1628,138552827404374),(1629,7637740263871517638790),(1630,12349472829),(1631,87421711687819),(1632,1121528813869990059),(1633,62266542610543404178956303),(1634,138554170097787),(1635,123709555335313),(1636,8302007725600795762833),(1637,1013428676434567313),(1638,1013416579323601041),(1639,932341340804661275),(1640,11812593806),(1641,96768767647783),(1642,6862837367096501084191),(1643,1433757),(1644,8302012229201295851673),(1645,4612235490020875804698),(1646,98416962224275),(1647,1013430876129214617),(1648,12349317265),(1649,1035951073422860384),(1652,6899798441129537486876),(1653,1013430875457790097),(1654,8855491099955487432747),(1655,8855364976073895190575),(1658,138554706968699),(1659,72846488431829688402452620),(1660,56220880485803179464982542),(1661,138548129783824),(1662,549472143847866410),(1663,4612203964823819771933),(1664,4501523500931586908202),(1665,562982942729912346),(1666,126452226809958),(1667,837749804301860987),(1668,136351925100664),(1669,138550679920694),(1670,1532049),(1671,3357586661636411891726),(1672,133053390217307),(1673,16241868923),(1674,102264782938136),(1675,102266796204086),(1677,711654513232846881),(1678,8855473044873370263623),(1679,7895891089862395871265),(1680,74962293200719307437891782),(1682,8486186877131357364311),(1683,7600761203479598972961),(1684,76169189261416255499747360),(1685,8855139800492855271457),(1686,846779545692659869),(1687,1117025214511497391),(1688,1139543212648317117),(1690,1135009369000501275),(1692,70729023113682817101586454),(1693,8929151952371149709393),(1694,8892371089404491858087),(1695,9298212957725321977899),(1696,1035941176476033082),(1697,4501487472134567878682),(1698,113262180917326),(1699,1053968767246000158),(1701,941364485930737802),(1712,13960339651),(1714,833229156942012438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae07d80f70c51 0x1932595c39b0f51 0x5ac339819d165a 0x298c35b40fd81fa) (w 0x12043d34a638452 0x1206058841706e2 0x95c5dcc5f11731 0x87c5dc86de97df)) (q (w 0x95c53187a10902 0x11c68884430e2a 0x1d940c28775029a 0x193407f816b00f6) (w 0x1a4c0cc819b0ce6 0x47416040fd81fa 0x12063268b6f0156 0x1e825b7c11919c1))) (q (q (w 0x1f625dcc22917de 0x1b7c5dc80ab023a 0x52438a8d130902 0x193433980570092) (w 0x17411280aa80af 0x15c3148025003e 0x15e349864d0192 0x272202ec05d0d25)) (q (w 0x15c349805d16de 0x6540c786730c9a 0x15e07e86b10326 0x63c3268b2d0d25) (w 0x60c358805d832a 0x1ecc05a40fd80ae 0x18c0bd4481824a 0xfe42f580d48fb3)))) (q (q (q (w 0x35652281290f52 0x9b43d385ef045d 0x1d4c69d852d01aa 0x24400e82570dbe) (w 0x1c543ba8d13011e 0x5040a28a310c52 0x8ba06ac1870092 0x8941cd84171162)) (q (w 0x95c36f852d08f6 0x1d4c0a587151a26 0x1934156808500fa 0x61c06a86930336) (w 0x15c07e805d0d62 0x50403e818680bb 0x1ac432686930306 0x19cc0c9819d0332))) (q (q (w 0x8ba02bc05700ba 0x1f6290805d8bda 0x35615a807902f5 0x5ea07ec2ab091d) (w 0x1743d04129825a 0x1c52518c75d0f4e 0x2e44e882990bc6 0x115c298825b0eba)) (q (w 0x123c39d8a1d0f4e 0x1d4a5b7c0570f02 0x148428f80170606 0x2bfc1898b6f0bc2) (w 0x15c3c0873b091e 0x2cb432681910d62 0x335c00b4b6f8ce6 0x24a25dcc5e10a42))))) (q (q (q (q (w 0x17b405c86fb1232 0x2cfc20980630f4e 0x64435880570f02 0x335c36f82170ce6) (w 0x8ba494cb2d0c9a 0x17b41e88a751a26 0x64435887a7084e 0xc6439d87b30ce6)) (q (w 0x2cb43268bb916de 0xa8c5de4b3f9252 0xd24569814101b2 0x15c3c089a10836) (w 0x1ecc33981910d62 0x2cb4326873b16de 0x95c53a871481b3 0x3642138b3f07a2))) (q (q (w 0x2dbc3d983191252 0x19340c886b10e76 0x1e8206cc673165a 0x8ba06cc0d914ca) (w 0x1ea42f483d18eba 0x147c02b878108ae 0x15f405c49298ea6 0x95c38a828714eb)) (q (w 0xe343d085e91252 0x115c57f858b0f52 0x1cec06c848d0922 0x1c5206cc0570f02) (w 0x8bc494c257050e 0x1d4c28f857d15a7 0x2e45694b3f8932 0x1d4c28f8499167e)))) (q (q (q (w 0x1a4c0cb864d1656 0x1ea224cc67301b2 0x17b42f487a7049a 0x2b4e02b87810e76) (w 0x1cec5698b8f0931 0x242435880570f02 0x36434981970c9a 0x17142a444998ce6)) (q (w 0x213c0f5891e9213 0x12643d08229074a 0x36434981970c9a 0x36602b87810ce6) (w 0x320c624830d03fd 0x1e343a98aa10a5a 0xd2c1d8430d8e72 0x1cec248848f1432))) (q (q (w 0x126606c80570f02 0x4ae09380fb0255 0x93a39cc0890fa1 0x1b7c1868c4903e6) (w 0x7ce06e816b0e72 0x7cc0c380a70249 0xafc14a813503be 0x97458782270e2a)) (q (w 0x29437d89290256 0x1d743d4818d0d62 0x113c1ea86930eea 0x193420e848d15fe) (w 0x12641d289d30726 0x15c3c0873b161a 0x1743d3412b81b2 0x36c09587a104da)))))) (q (q (q (q (q (w 0x1d4c28f805d81b2 0x3120f9c12b0f42 0x215c1c386291432 0x36439d80a703e6) (w 0x1e040c381830092 0xa9414b8cf500ae 0x5c4be8752818b 0x24ec02e85210a3e)) (q (w 0x1e042488805091e 0x36c09587a100ae 0xa9467a80c501b2 0x2374092405d852e) (w 0x11b451840c5891a 0x1cec05380c50f66 0x3640c1826d01b6 0x148402b8781030e))) (q (q (w 0x4ac3d082190dbe 0x123c41e83d083e7 0x1b7c29081f3100a 0x1cec02e82bf0432) (w 0x17b406d80570f02 0x1e8406c826d0f4e 0x226c435405d8256 0x7ce290851f002e)) (q (w 0x8bc3ae857111cd 0x17b402e816b03e6 0x36406d826d0f4e 0x176418812b0f42) (w 0x1a4a0f9c13f0ee9 0x8945de864d031a 0x1e0439d8a19056e 0xc3606c811f00ae)))) (q (q (q (w 0x634326848119d5 0xafc0f582a30d26 0x1cec08f8121061a 0x17435880570f02) (w 0x152090c0d91062 0x29c01986291962 0x1dd40a7812501a2 0x19345df83d50792)) (q (w 0x1c5411f8693031a 0xa5c0f581df0546 0x34621d86b10e76 0x6343498c3d07a1) (w 0x89436f864d0a42 0x124406882bf0432 0x1e9c2f68121091a 0x20c406d826904da))) (q (q (w 0x1e8406c80570f02 0x15e02e86b10256 0x19c349812902c9 0x79c36f864d031a) (w 0x1ac415b8219044a 0x46406d80dd00ba 0x2aa068c0d900ae 0x4bc0c6864d0fb2)) (q (w 0x7ac15187150d26 0x47406882bf052e 0x17435880d901b6 0x15e418805701ba) (w 0x1d4c02ec51f045d 0x3660048bf881a3 0x42a090cb2307ed 0xcfc6a541298afa))))) (q (q (q (q (w 0x53e2c287648257 0x29b43d3426987fe 0x18c1ae430d8bde 0x1f04046800e87a3) (w 0x11b61da83ee87ab 0x29ba1d3c3a706dd 0x16c4117448183ae 0x7940f580b48933)) (q (w 0x16c6194846e816b 0xa0a19ac3410669 0x7bc0574739825a 0xb941428a78815f) (w 0x1c4a142c3df12ba 0x83c00b43df8466 0x1f6622b848c8f1b 0xd62435c5df1529))) (q (q (w 0xf8244dc32900d6 0x207454a43e18652 0x29b63e687329463 0x1c82256c5d30959) (w 0x19c0bb4a958af6 0xd7e3f8835e9543 0xd861b08aed0e11 0x1f3628587cd08bd)) (q (w 0x13e627c833f013d 0x1d5a3f8cd050f2d 0x7445014ad38bd2 0x5ec1aa83ee95db) (w 0xe5c2a243558872 0x1d9c2f3810a9647 0x8a43b482c104d6 0x42e68680150736)))) (q (q (q (w 0x9ae1d28b6304f9 0x1da42f4896d0171 0x1d8c00a839b048a 0x1d7a085cd0d0216) (w 0x6046524b2b9232 0x66c34381950d4a 0x42c3ad8d1f0c7e 0x2dbe14c828c967f)) (q (w 0x1240258c2b002a 0x1a946598b3f1026 0x18fc0cd8687032a 0x2cfe085875b1a3e) (w 0x54434815b1641 0x60c0c38145003a 0x1a1c3528b3f01f6 0x1d6c0cd8d1f032a))) (q (q (w 0x523adc10b0c7e 0x60c00e81451196 0x21a63ad80fb030e 0x5414c8a8514ad) (w 0xd243b185ed0172 0x32543b3848f0fc2 0x1c84211841d1432 0x20020abc1570eb6)) (q (w 0x1d643b483b91296 0x115c1138bfb071a 0x124424682a315fe 0x2b3c3688c9102ae) (w 0x1d6c390886919ae 0xd265ce874482af 0x16ac3b4845315c1 0x89c3b185ed0692))))))) (q (q (q (q (q (q (w 0x1d9c0628a1903d2 0x1d6c39082bf17f6 0x1d6414b8015050e 0x1b4400e88cb002a) (w 0x215c5c581870306 0x1a1c0c686a501f6 0x1d6c085863f02ae 0x5146438204818b)) (q (w 0x2e42f684d282af 0x81615f8b190ece 0x6443528157002a 0x31433281970d0e) (w 0x1a1c151810b0c7e 0x18fc0628665032e 0xee409440c58216 0x1a9433280a50afa))) (q (q (w 0xa94343818d032e 0x1d6c085863f0546 0x34b435240a5840a 0x7740cb81910d0e) (w 0x42c31f826d0cca 0xafc15e80a5002a 0x224431988128253 0xa320abc015018a)) (q (w 0x1a940c68687158a 0x18fc4e881dd02ae 0x29400a80c50216 0x5414b8129057e) (w 0x2bfc65540a5814a 0x86443e40c5961a 0x8ba085c1cd052e 0x17a411741298b52)))) (q (q (q (w 0x215c5a6874482af 0x4b40a687591026 0xd264b58014840b 0x9fe675827f1079) (w 0x5e2269cd0d0029 0x5bc5818bcb014a 0x240452346338da2 0x19942bf8b2a8ccb)) (q (w 0x85c319828104da 0x1bb4269863f1606 0x5414d83490da2 0xcd428044d382de) (w 0x3ec4b285590ec2 0x204c62e8c61040a 0x15fc0ee81e90876 0x210c4488bc306fa))) (q (q (w 0x1c841368665057e 0x1a9400a829b0692 0xa6c4e8420589a6 0x291a102c205002a) (w 0x7741a4c1e917a2 0x5414d8205057e 0x8ba1beccb9040b 0x17a436885211796)) (q (w 0x8161be82050ed2 0x8121bec1b90f81 0x81600a87210216 0x52269c527045d) (w 0x561028763161e 0x10da102c5a909a5 0x1f52269c5c109ca 0x52c04c44e58a56))))) (q (q (q (q (w 0x140610580d91112 0x1bda2acc8ab0d65 0x1bec37786eb0b62 0x173445483b08b63) (w 0x17b437c85e70dfe 0x1bfa1d8c8b50dfa 0x17b437c85e70a2e 0x11f441e45c18dfa)) (q (w 0xa942e083b088fb 0xec637e85e70dfe 0x170612b82870dc9 0x2dc2319c34106cd) (w 0x7fe0ff82010cd6 0x2f41e1803f0c15 0x4419d89cf142a 0xc3c097817502ee))) (q (q (w 0x1bf201fc4850906 0x2d8205ec6f50af2 0xc3e3e98ab70056 0x1bfa19dcc0b0ddd) (w 0x17ac1d886f90702 0x18fe4cc87e88c17 0x4240828afb10cd 0x15fc4c7466b8b02)) (q (w 0x2cda368c1d515f6 0x254a376c0950afe 0x70c37a85f50a46 0x1bb437d85af051e) (w 0xc3c37b866b16c2 0x292445280950da2 0x2fb419d428f8dd2 0x1bb437d828f0af2)))) (q (q (q (w 0x1b4400a830f16fe 0x292445280dd0cd6 0x1382147c0950dd2 0xc3e2bc84c70a7e) (w 0x61c19dc2191791 0x29ba2fac09509c3 0xdb2335c09514e2 0x1312376c095098a)) (q (w 0x2cec19b44c5812a 0x1bb4262836f067e 0x6bc4084337812a 0xc943778d17076a) (w 0x16141b786fb002a 0x254537866b0afe 0x27820d7c5f5051e 0x6bc0ec8867012a))) (q (q (w 0x2540c285f5066e 0x25642d88014835f 0x263c260857f0b0a 0x4b40278d17041e) (w 0x219c0d78185030e 0x1b44450428f8fb6 0x1f6c433828f1492 0x111c5a6428f8676)) (q (w 0xa3e1478186866f 0x250a262c5c1045d 0x15fc2bc86fb1862 0x123424886f51152) (w 0x13140218a830a52 0x1b9433f81af0dd6 0x219c0a58d170dde 0x1316147808f0112)))))) (q (q (q (q (q (w 0xec415f85790a0d 0x17d6294822e8a0f 0x123c4f2821313cd 0x16c44e7843b091a) (w 0x84e37786fb076a 0x131610c85070989 0x84e09a85b90425 0x1bec1098b970dfd)) (q (w 0x1bac57186f50afe 0x37437783b10dfa 0x2adc4bd42138306 0xec45f682130dca) (w 0x20c33f81af0dd6 0x2dfc3748b610b82 0x13140c18105002a 0xa3c047808910ce))) (q (q (w 0xec61948c528427 0xfe4248837106b5 0x1bd429482eb07da 0x41400a82130af2) (w 0x6bc375818301ba 0x23c044886700c6 0x84e66b84c5051e 0xfbc2ee82eb0179)) (q (w 0x6bc375865b076a 0xa3e2f8860a817b 0xed42688aad0cfd 0x18045bf8182898b) (w 0x84c3788b8b098a 0x23c26245078dde 0x2f406e81870306 0x84c37886ef0a0e)))) (q (q (q (w 0x37405e86ee898b 0x1b945248183017b 0x2f40c34507898a 0x226205ec507011e) (w 0x131437280bd1716 0x60c0828818817b 0x272c37244c5830a 0xa3c0f884c51492)) (q (w 0x1bd429482130de2 0x1bac05e80150b0a 0x23c5b544c5835e 0x2f400a84c50a0f) (w 0x15dc43883ec817b 0x1bd417582130b02 0x6bc37586fb0afe 0x26d2262c0bd1282))) (q (q (w 0x88c10685470352 0xde41bb86350df2 0x1bc40f883711662 0x1bd417585290426) (w 0x6bc37586fb0afe 0xab20d7c0bd1282 0x16c6262822381ba 0x61c33f808f09a1)) (q (w 0x18d4243819b0306 0x131406e81af0b62 0x1bec2c0857710e2 0x84c378828f017a) (w 0xdfc1c18884817b 0xdb4189893a835f 0x28741dc421386d6 0xa3e247873708ae))))) (q (q (q (q (w 0x1cdc20989250771 0x1d421bfc48f0922 0x15e43c88afd159a 0xfe43b1857d0df2) (w 0xd04211867106fe 0x123c24887371342 0xa9416a82be8707 0x13162c184911306)) (q (w 0x1e422d8c86f0771 0x282c3d0857f1216 0x274414d8713026a 0x99c07385b10dba) (w 0x286433884c50df2 0xe0c3d183b908a6 0xa3c21d86910ee6 0xdfc3b1848f0922))) (q (q (w 0x1dfc2eb83710e6e 0xdfe1488c48851f 0x8ba1c1c5d714e9 0x4c421b44c5919e) (w 0x12de25b84fc886f 0x1bec35880570fd9 0x1dcc09f87128b63 0x145c11388e48bbb)) (q (w 0x15fc2bb88b11166 0x146c2c8890c8a2f 0x1b52305c77d11e2 0x259c560823316fa) (w 0x1b7612b89f28da3 0x1bb64588cad1165 0x1df436a8bc10409 0x146c10e877e840b)))) (q (q (q (w 0x1e123a2c77d11e2 0x8ac4b38a550f8a 0x291c14482450afa 0x1bb44e547598a96) (w 0x7a40ee87590e16 0x1d6e3a2854b03ca 0x15e44b384e50ef5 0x1c2c0e3875b0b1a)) (q (w 0x794108877d0eb2 0x8ba3acc1dd03d2 0x1d143ac87810a2e 0x175c53a8bc08eb3) (w 0x1d6c3a2822e8eb7 0x15e424b877a8e8b 0x1d1428b86ed0f02 0x1d6c36a877d0eb2))) (q (q (w 0xa242ab85c88dab 0x1c2c3c087850aaf 0x16be2db85af0b52 0x7742d782190da9) (w 0x16be3be81e503d2 0xafa2cfc59f0575 0x182c36e46d58b5e 0x29343bd460b8efa)) (q (w 0x16bc3be86ed0c16 0x77c0f682570a96 0x15e4368460b8daa 0x77c305858d0afa) (w 0x16bc3be86d50522 0x78c2e488588c17 0x2b0c5e98b050b36 0x2762368c57d052e)))))))) (q (q (q (q (q (q (q (w 0x1b760e686d58eb6 0x1b4436e8ac10da9 0x152c2be85790ef6 0x1b563ad822e8da3) (w 0x182c38586d10dda 0x1dec291854b0b5e 0xa7c4c246dd8efa 0x1b7443e8291053a)) (q (w 0x1c2c368854b0e52 0xa7e3be85af0c16 0xa7c2c38297148d 0xa7e305870b0a96) (w 0x29543c285870409 0x40c27542058a96 0x8143bd88e5092e 0x78c0e68a5511e2))) (q (q (w 0x1bb414f81c303be 0x152c305870b0da2 0x1b52081c5af0efa 0x178c38542058a46) (w 0x16bc1028ac1039a 0x1dec29185830a2e 0x1df408187810afe 0x40c2da876a8207)) (q (w 0x100c54f41038efa 0xa7e14d8664840b 0x13ae38585090cb9 0xa1228bc0670bc9) (w 0xffc24142858a1a 0x179629385e28b5f 0x140a0a7c0f3029d 0x1e9a305c33303b2)))) (q (q (q (w 0x17a42f387a110b6 0x1b46540883c8ccb 0xa32159c2b304a9 0x51415086d5978a) (w 0x1bb622b848e8dbb 0x1d163e984c112f1 0x1f323acc14f0f25 0x1da613a875b902a)) (q (w 0x344c14d8a5b148d 0x84415f47c58eba 0x4ae026812a8f9b 0x107620e84210fdd) (w 0x1f1447381d31a25 0x1d74689829b057a 0x1f163d982aa8ebb 0x5e23eac2f51891))) (q (q (w 0x142c5364815856a 0x21f63ae822e90d3 0x19b244cc7b7045d 0x2286355877b0326) (w 0x22ae33b85a70ce5 0x91e57f8ad5048d 0x1dfa236c2eb08d9 0x1aa245acc0b0526)) (q (w 0x10ac3bf48cb93d6 0x16401b442b8fd6 0x75c27d40378006 0x1c3c2d6879680b3) (w 0x24061da8bb48fd7 0x255448285ef0e15 0x24366b0871c920b 0x1ba437581511439))))) (q (q (q (q (w 0x5bc159817a9287 0x3c027866a92a7 0x20440c380c9005a 0x26fc04a8b67048a) (w 0x914143496784aa 0x20bc015896492d7 0x20424bdc2570666 0x244a4c1c09513c2)) (q (w 0x95c4bd882f005e 0x8641058053041a 0x259c4b58983012a 0x259e1228c9904aa) (w 0xac44b382870d91 0x316a364c257048a 0x17024b3c5d714ea 0x20421c1c6c90706))) (q (q (w 0x1b265b3821f01b2 0x175c53a8aa70705 0xb34167836e8707 0x26161cd83b892f7) (w 0x172a4d0cad30ea1 0x1cfc41d844f02a2 0x15c442183b91166 0xee42c185ed0b12)) (q (w 0x218421a8abe936b 0x210c227845302a2 0x20ec33884030ae2 0x1e8c39b87630f42) (w 0xee42c48583136a 0x15f453a884b1166 0x199633287a8886b 0x202424782270555)))) (q (q (q (w 0x29d44588393121a 0x29d2155c4350afa 0x22f415549b59162 0x17fc41e42ab886a) (w 0x17fe1c98835091e 0x10d24ecc393121a 0x179c3aa4435917a 0x10d43ab857d0172)) (q (w 0x22cc53a42ab8556 0x27861c1822e886b 0x31724f5c3ff0f39 0x20aa4f9c29b178a) (w 0xbe2526ca930b52 0x53467442f9869e 0x296e0e98b5c94af 0x139206cc00b01b1))) (q (q (w 0x14743fb44e58562 0x29c62f780b88fef 0x7f253ac57d17a5 0xad45104a83856a) (w 0x28de0b78a369443 0x17524b0c52b12c1 0xad458045d585be 0x1076211841c856b)) (q (w 0x2e7a216c1930859 0x96c1174a85829a 0x2a7e158822e84b7 0xdaa01fc257007d) (w 0x13f21b5c395010a 0x16345384ac38972 0x25262d3894894e3 0x2582562c5ed0f95)))))) (q (q (q (q (q (w 0x22454249618562 0x78610d81e0950b 0x239a10dc7e5153d 0x21fc00b4a9f8aee) (w 0x1cc42db8700959b 0x1c942da873295a7 0x2bee5ef86ac95c3 0x26d2541c0671505)) (q (w 0xee221ac435117a 0x245c14748bb9176 0x193c2f6864a851f 0x146628c8544922f) (w 0x26d63bb85e70ef1 0x2c0632885e70c9d 0x213a581c8bd122d 0x26141d2822914fe))) (q (q (w 0x1f4400b4a7f886a 0x2c0445d806b03be 0x29fc2eb82ab117a 0x21bc00b47d180c6) (w 0x245c1dc806b1177 0xaac2eb8a7f0fa2 0x86466847d180c6 0x1f463e880b894ff)) (q (w 0x2c060f581ed19ed 0x1c62582c2271681 0xafa58cc7170bce 0x1a5246bc22711ae) (w 0x26d409a82f50bce 0x1acc1da8948936b 0x63434449498d4e 0xafc2b982d49643)))) (q (q (q (w 0xb5642182a5089e 0x2cae34a85ed0d21 0x2cc638985ed0e2d 0x241c2c484750ecd) (w 0x11ec4c2828f0b0e 0x235c15587d1086a 0x1d9e05c85ed0172 0x1d9c2c484750ec5)) (q (w 0xa3c3e88587120e 0xaac21a847b130a 0x2e62be88d70172 0x1a42155c06b0c95) (w 0xf3a21ac6970bd2 0x16b438543cf84ae 0x159433447678f0a 0x7742a245659a36))) (q (q (w 0x133e267850d09f2 0x1c123e8c5ab0dfd 0x235e3518747027e 0x198a4c2c1d11581) (w 0x2e543bc4b378b2a 0x2d06070898a967f 0xd8a01fc443007d 0x2e44104363899e)) (q (w 0x1bac59b8704899f 0x1f9a410c6a30e8e 0x11043ab4b37881e 0x1abc03c875096fb) (w 0x6c43e88910971f 0x2df43a347d18fe2 0x2e562c0875c96fb 0x25821eac3d5041d))))) (q (q (q (q (w 0x30946634b9780c6 0xdae5d4839506d6 0x122e4c084110915 0x1ea25cfc19d090d) (w 0x34743a84bb5985e 0x6a40d8878c977b 0x1c0c2d9873a8f1b 0x26a64d486fe9783)) (q (w 0xf361e687b30a29 0x197228ac0b90029 0x1c0a5e1c6770b5a 0x1d725e5c7430b5a) (w 0x2f4e6848bd18aee 0x91a5efc0b913a1 0x3102123ca1d0742 0x33225f7c6b10876))) (q (q (w 0x2b5656a89a71332 0x15625fac2331535 0x16640ab4bf990b6 0x95426245998d5e) (w 0x1ad435785e9179a 0x1a72262c6a1107a 0x1262600c3b5139e 0xa4414487dd0a42)) (q (w 0x1a742f482551106 0x1f7411589488fbb 0x1acc47185850d4a 0x19e4353843b0af2) (w 0x1ad42bf86b115fe 0x1abc26286a1107a 0x15fc2bc8bee898b 0x1f76350883d0d6a)))) (q (q (q (w 0x1f7249fc93f0a8d 0x1f2a262c4c5160e 0x2c3c35747cb84aa 0x2f34471869d0f96) (w 0x2bfc33c86b50d4e 0x156435984c50d56 0x156635886a1107a 0x954357851d02ad)) (q (w 0x1a8441e86b5179a 0x27fa0abc4c50d56 0x15ec35283b5139e 0x2bfc33c86a70876) (w 0x55c2ac86b10d42 0x1566469822e82af 0x15623e5c57702ad 0x20f45fc8bcd04aa))) (q (q (w 0x13140ab854b0d42 0x214464589808ab3 0x131435085590726 0x1ad40ab85990f96) (w 0x1a8412a883d179a 0x1566462883c898b 0x1edc04382130bbd 0x16663d78559071a)) (q (w 0x20d221bc4370d55 0xc4e3d785590626 0x1a443b98b4f0d5d 0xc4e16683128f97) (w 0x1f7618982cd0bfd 0x1f7450b850b08f9 0x1b42189c2cd0626 0x285c271850b14da))))))) (q (q (q (q (q (q (w 0x1dbc21b868c88fb 0xd3c4ec44378bb2 0x14743e5447d88fa 0x178422b843b086e) (w 0xd9c19287b70606 0x15641c6836d00c6 0x10de23e87af0626 0xc0c21b883b0c5d)) (q (w 0x1edc2ac8599071a 0xc4c23e87af118a 0x160416a431388ae 0xc6c29f84dc886f) (w 0x137600183a688fb 0x1566389851b0e21 0x7940f4859b0b91 0x15cc2e445999062))) (q (q (w 0x149434745738b02 0x1b460348d0e8b93 0x4c60988c6f0d01 0x1f2e22b86831079) (w 0x2c0a3eec7031079 0x4c438448c58736 0x16644e8413198a2 0x166605c82a5057e)) (q (w 0x1baa2e4c5c90d09 0x25260ba80f312fe 0x25fe05c82a713a1 0xa1a4eccb750ddd) (w 0x95c1b049ff8172 0xbbc0d984b294db 0xb3c28141b38ba6 0x2582581c1d705a6)))) (q (q (q (w 0x3222583c1c500e2 0xfc45994b7581da 0x6fc25743f19332 0xb8c14241c18382) (w 0x98622c8260850b 0x2f3638884970e1d 0x83c537802f09b9 0x128c28144dd812a)) (q (w 0x2af4101801697df 0x18c0e184f512c2 0x2fe657f848e957b 0x11d20e5c6050395) (w 0x1fd455b460586e2 0x6c429584b29827 0xf661da83d8982b 0x1842206c3330819))) (q (q (w 0x2e7a60dc5630466 0x4fc21c4b9f86f2 0x277e1ff89de983b 0x20221e3c3c70249) (w 0x136e26d84df063e 0x1aba612c3ff07d1 0x1ac2615c64b00ce 0x28443c94c2f82ea)) (q (w 0x29de1fc8a769423 0x34824a3c025128d 0xf2c1e34c3192ba 0xf2e5d6870a878f) (w 0x2eb633385ab0ced 0x32ba199c33311dd 0x12c2477c5ef0bd6 0x29f2258c003011a))))) (q (q (q (q (w 0x16143464a7d85ce 0x306c3444c3d8a3a 0x161c3464c1b8d0e 0x1a0460d867f0a3a) (w 0x224c2ae83d49837 0x75c1448c2d168e 0x15760f684fa87ab 0x1a242b185a715e1)) (q (w 0x75c1ea855d092a 0x1a3c61e86871836 0x147c28d867d0d0a 0x1a5434187c70a42) (w 0x123c66c848c87ab 0x27a40ce8a9c8cfb 0xa0a343c1050212 0xcc400c47c78386))) (q (q (w 0x1ec01b40198712 0x187c2b38a4e806f 0xcac19485f7141a 0xe26692877a8657) (w 0x3622b3c5791651 0x15e4560461f8432 0x86415f81df13d3 0x52506c9670172)) (q (w 0x29444b34a4f8af6 0x259e05c8a0d1766 0x1bc4334894d0f05 0x25a62f58968941b) (w 0x101605c80090809 0x2bc63ba8bb51699 0x265c1b384f1098d 0x30b226bc4d705ee)))) (q (q (q (w 0x13c60eb855d1126 0x18a22aec73b0215 0x22431449978296 0x2e44944b47811e) (w 0x2ece05c86fa9253 0x2e412080cb1245 0x306e494822e9247 0x24643ac4c2d8eba)) (q (w 0xad23acc92902f2 0x1d6437d42b581c2 0x1d6610b80670172 0x15c3ac8b0f0f41) (w 0x248c35886df0c9a 0x239c476825a8eb3 0xe6c5878a2d0f4e 0x96e32b892904da))) (q (q (w 0x38449489b30cad 0x96c05c86fb0ce6 0x1ac411580cd0eb2 0x90605c82411246) (w 0x1e84494875d1731 0x27cc3d4425b8dbe 0x1e84120825b0bd2 0x1e0441c87a88483)) (q (w 0x17b418685e90f4e 0x2c3c120425b8e76 0x199439d85fe8483 0x279a32bc30d0f02) (w 0x315c23c85050876 0xca439d86931462 0x195c3a9885b0eea 0xc343c0866514ca)))))) (q (q (q (q (q (w 0xa9458f46578e2a 0x28d44bc84b5152e 0x195c3cd87598a16 0x199436f873b10b6) (w 0x906120830d0f02 0xa9432bcbfb0b31 0x9043d085ed0f4e 0x90618687810cca)) (q (w 0x2c12491c29115cd 0x1e843a989b38726 0x8bc36f85210a5a 0x279e120875d1252) (w 0x117a4f9c9291739 0x12d42a0838f054a 0x1e4c1c08a350a16 0x1484295879b0f42))) (q (q (w 0x306c36f873b0a4e 0xe3e3a982410eba 0x117e20b826d13c5 0x29045f483ff0f4e) (w 0x1dd41c787a90f02 0x28421c7c05713ce 0x1d743b289290b0a 0x27cc12086df071e)) (q (w 0x90636f875d0482 0x20221c7c5210999 0x2d8c24740fd81fa 0x15060b58b78896b) (w 0x1b7e3ae830d1835 0x21f24f1c86f0481 0xc3a43ec7530a3e 0xdf447c836f09ee)))) (q (q (q (w 0x24c11b83010372 0x9a613484868603 0x9045c58c270a81 0x1e8456c864c861f) (w 0x9043a98373173e 0x2dcc4a3437d861a 0xac3b28be906fa 0x15c120808f0212)) (q (w 0x5ac339830d08f6 0xdc4173830286fb 0x15c120848707da 0x1d945f4830d01ba) (w 0x5ac1be8629020a 0x32d432644f788f6 0x2fa427b8753173e 0x18a40a581050eca))) (q (q (w 0x9040b5867306fa 0x9021bec30d08f6 0x10121bec37d150a 0x2d2c202c24103aa) (w 0x1ac406e80571252 0x1614088437d86fa 0x13de120884911a2 0x904145c2970515)) (q (w 0xdf431480c90e76 0x131c29f87a08a83 0xe8c424851b128e 0xac016879b094a) (w 0x150411782411792 0xb6473830d1252 0x129601580250fa5 0x18a45b080c9156d))))) (q (q (q (q (w 0xdf401684a50a7f 0x14fa016c2410e76 0xdf612084a50e76 0x1d144ac4405880a) (w 0x9041be84050092 0x4b40a68c2e86fb 0x101606e80571252 0xe8c046818509ed)) (q (w 0x9040ea800906fa 0xdd433244a5880a 0x75420284a51836 0x239c01687810482) (w 0x324145402d86fa 0x90439d802d0c52 0xb419d8240805b 0x17b4494887c805b))) (q (q (w 0x19943c041d58f4e 0xcee117828b861a 0xdb21bec1cd0481 0x4d43ba44059a7a) (w 0x2540bb86b0894b 0x13de120892900c6 0x21b229fc2130921 0x15061208d030522)) (q (w 0x53e494814f02e9 0x2b02326ccd70481 0x9a2332c2bf03be 0x13dc106840506e2) (w 0x9a612083a31092 0x1bec181814f0d61 0xe8c42481b7097e 0x90413a854705f6)))) (q (q (q (w 0xe4c134878085f7 0x1d6c1c087a70746 0x3124110829105f6 0x9a62a087a90482) (w 0x1d741bf8ca10481 0xc0e10c824085f7 0x1e843c9851d1859 0xbec3d0825b05f6)) (q (w 0xedc075835484b7 0x10160f9871486ab 0x70c0eb85410e29 0x18c2d844bf8482) (w 0x904105887f0b63 0x83457a836c8e8b 0x26fc26185028eb7 0x146c11087a08987))) (q (q (w 0x88412047658f36 0x96c11b862890fb 0x7640e1812d0282 0x90443f81d70e2a) (w 0x234618182411022 0x12942a089e30f51 0x75c38a88d10d26 0xc0c120887f0386)) (q (w 0x234625282fa8a83 0xb447089971149 0x1d6c2a348f98482 0xbec09688108eb7) (w 0x8dc3d088f90e2a 0x15043cd88490a36 0x1b7c120887f0386 0x12f45d845418606))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c5638774897b 0x13563d4805709aa 0x824468c1c311a1 0x193434983030482) (w 0x15043a9851f0f42 0x13545f3464d8dbe 0x19cc181864d097a 0x1e4c28f87a10746)) (q (w 0x150436f87530a52 0x23c280818289ab 0xb44b781d70106 0x15041d184d50e2a) (w 0xc0c36f82410e76 0xb6016818289ab 0x83401783a70745 0x22245a3862903ae))) (q (q (w 0x1cec470802d0296 0xb618186df0482 0x21fc3d081c304d1 0x9043cd83a30a36) (w 0x1b7c2ec830d00ae 0xbe01687150606 0xc0c06c816b1321 0x1212280c4d50482)) (q (w 0x70c10484bd176a 0x14a43d0879304d2 0x14043a98d3b0a3e 0x3640b582ad005e) (w 0xc3402b8241025a 0xc3c18186df0bb2 0x9a6016871509aa 0x904105888f168d)))) (q (q (q (w 0x1d4c28f87a111a2 0xc3c34983030dbe 0x9a4016871509aa 0x22940ec816a861b) (w 0xc0c120830d10fe 0xba0b5c26909aa 0xb438a816b094a 0xb626a830f0d26)) (q (w 0x70c38a81f305f5 0x1e8401686b106fa 0xbe36f879b0a36 0x8240db87451255) (w 0xe8c4248523005e 0xbe36f82410f36 0x5e4031896f0809 0x24ac37d80f3147e))) (q (q (w 0x15c12089290b0e 0x12ac017802d0d62 0x1dd409f825a82d7 0x90410581b78386) (w 0x14a43a9802d0d62 0x7ce36f816b0f26 0x9e44f802712dd 0x140a12dcabd1581)) (q (w 0x1c540f9825b036e 0x90449486fb004e 0x1d4c4bc802d0d62 0x1e4c28e87a10a52) (w 0xbe01786df02d6 0xbc2be8a710f4d 0x161c0a786fa805f 0x53e01686b100ae))))) (q (q (q (q (w 0x1e4a0b5c87d005d 0x5ac3d0851d029e 0x29ac202414f8dbe 0xb4358824103ca) (w 0x1d940a7812d005e 0xb601782410dbe 0x15aa017c4ab1255 0xcc44be86b1027e)) (q (w 0x15c120873b02a2 0xb43c0877505c6 0x1e9c2f680b901a2 0xbc3ae87151252) (w 0x53e1458c2c81a3 0x2b0a068c57901a1 0x7543d0416b8256 0x7ce53f8240836f))) (q (q (w 0x4fc358809503a9 0x7cc09584ff097e 0x1ea42bc87150f42 0x1e041208491107e) (w 0x2944120412b805a 0x4ac50c857904de 0x1e0439d87a101a2 0x3463ba80b9005a)) (q (w 0x4b409f88110d61 0x157c2b5412b8482 0x1cec41d83db00ae 0xb43c08587005e) (w 0xc04095805709ee 0x6dc06887150482 0x90202bc7750af2 0x151202bc0570aba)))) (q (q (q (w 0x2634104854302d6 0x90411081d10a1e 0x8c427e40d180ae 0x151425c83990726) (w 0x34415f412b8a86 0x5ae2bc875881a3 0x15c120822101a1 0x3463e2858a80af)) (q (w 0x2bc20dbcc230481 0x93c06e8183025a 0xa8c437887f0ea6 0x9740db81a903be) (w 0x90449482bf0582 0x2e437d80570f36 0xb0412e8c6280af 0xbc02b86b10352))) (q (q (w 0x8320dbc0b90df6 0xbc05c81b70b62 0xbe181824100ae 0x239c49489e30675) (w 0x6de2e28bc480af 0xbc4bc8b9b0481 0x12ea02bc057029e 0x143427a8367134e)) (q (w 0x92c2a280931582 0x90439d82210eb6 0x1d4c1c98849048a 0x1e8401687810a52) (w 0xbc3c980570a3a 0xbe29d8ac0805b 0x2a32016c02d1765 0xfc202bc7ef0dc2)))))) (q (q (q (q (q (w 0x2782049c6630cc2 0x19c42f6866f0a46 0x19d433086630e0e 0x53e5ca866d0826) (w 0x53c33b85a9138d 0x19b433785230706 0x53e2c284130cea 0x53a0eac5810059)) (q (w 0x198433181510126 0x15c01640938816 0xfe42c086750cc2 0x104c336840b0822) (w 0x1754286848a80af 0x104c02b867113a6 0x161420586611332 0x95c4ff865c80af))) (q (q (w 0x24c292822f029f 0x19d433885ed0127 0x19bc2c088e70826 0x161425041f380ae) (w 0x102c0f989d30826 0x16a404941f38cc2 0x19dc2f380570cde 0x15e209867503e6)) (q (w 0x19b433785230251 0x53c33b86750bce 0x1604455822e8127 0x53c33a86770bce) (w 0xb44d580588253 0x1fa42c084a30876 0x14ac29480170cc6 0x24c0a781290bb2)))) (q (q (q (w 0x19d42f3866d00ae 0x15c40440938cee 0x4a42fa86628253 0x95c33a86770bce) (w 0x24c32e8bc30cda 0x198451885850af6 0x8cc016409380ae 0x4a61ed858117d6)) (q (w 0x25e4278807d0cb1 0x158c604866f0b0a 0x19dc338802d1156 0x10ec0a780930b02) (w 0x166402b8675091a 0x272c01640578af6 0x1614336851d0b02 0x19c42f680570cba))) (q (q (w 0x24e2bd86750126 0x8cc4b98cd319f9 0x7ce2bf802c829f 0x8c621e843f1109) (w 0x32fc2398bbb1389 0x92e2bb802c8483 0x17c433a83810ce1 0x179212dc6770bde)) (q (w 0x19d433786590bde 0x128c2bd8959131e 0x61c05c86690b0a 0x6140a6865d009e) (w 0x17ac12d426980f6 0x53468a826884b7 0x11cc4e2807b030a 0x19c4290865884d3))))) (q (q (q (q (w 0x320a145c84f192e 0x4d442782910252 0x292c1fc81208253 0x14b4094867106ee) (w 0x21406786590cc6 0x61c0c180630106 0x2674082865d1a2a 0x194c68d844304d2)) (q (w 0x19a412d80b9188a 0x302c33341218cce 0x18d403486ea8253 0x1be42f886f084b7) (w 0x29542cd87fc84d3 0x2e0c0ee82bb03c6 0x155a17dc29b0172 0xa6c15f8bc503d2))) (q (q (w 0x6543c142fb85f6 0x291a181c6b30c9e 0xa6c2bb80b9178a 0x1dcc2f8876a861b) (w 0xc3414d8bde861f 0xcc64d18a0c861b 0x1be20e4c25d0391 0x2da219dc67101ce)) (q (w 0x24141c08ced0be2 0x17c4477437d93ee 0xb0451382bc8747 0x108c136885b0a96) (w 0x108c24683a30efa 0x521f8c3a30efa 0x6c42bd8a5301ce 0xfc42bc866f0f1e)))) (q (q (q (w 0x2e437b885b0466 0xfc63cc83a30efa 0x10165188925145d 0xfe42028c330029) (w 0xe8c3be87331462 0x10fe3b880b90dee 0x39c2bf890b0f1d 0x10fc0168405002a)) (q (w 0x2e437b85d704ce 0x10fe1d1877d0e66 0x2c34518883d1951 0x179c69f843f0cde) (w 0x7c438883f112aa 0x1e641d1877d0e66 0x1e7a1d1c799161e 0x117c1d185e90b32))) (q (q (w 0xe8e1d1853110be 0xdf438585eb1a7d 0xdf61d181c703e2 0x115c67c818b0d01) (w 0x226c31b443f8d3a 0x174c2478371074a 0x1c0c38485ff0e0a 0x2e04012809a8917)) (q (w 0x9605c8183030a 0xecc07180c9021d 0x242204dc0b9004a 0x10fa064c84f0452) (w 0x32431b809b00d6 0x122450c831f0cba 0x122c2298457107a 0x17fc2028a310e0a))))))) (q (q (q (q (q (q (w 0x1c0c0f885d71662 0x52064c3a3038e 0x15dc2bd802d07c2 0x1c22087c43b0e12) (w 0x92431b806b17ae 0x18643828371021e 0x174c38180c91072 0xbec1d181c70172)) (q (w 0x1d0c2f3873e8193 0xf4c2f48742821f 0x268424783870102 0x1242124c41b083e) (w 0xb042ba85a508fa 0x2e452743d3857a 0xa5c53a43e18772 0x192a21fc3b9083f))) (q (q (w 0x1be223ec6510bd2 0x122e05c86ff0bd2 0x32458781c3087d 0x8d40d981a08943) (w 0x93c128825f04c6 0x1c0438685d701ce 0x18120d0c1b1038e 0x18dc382849300d6)) (q (w 0x108c35b880907a6 0x152c0d0865d04da 0x71c3878b1910b6 0x216c2bc8bcd149e) (w 0x34fc58c85e90e26 0x2e406484a118d2 0xafa064c3a3038e 0x2164459829b0692)))) (q (q (q (w 0x2e4064837d161e 0x17a439b40c98386 0x17a435741a18e86 0x38402b41b38d6a) (w 0x17b437e40578502 0x1e5a11ac0b90df2 0x1bfa12fc77b0bd6 0x98e05c86f10bd6)) (q (w 0xd2637f85e70df9 0x24a1bec5e90ced 0x174c3dc43a381c2 0x337411e43d38bae) (w 0x107c129c0b904a6 0x11f41e981b303ba 0x8441dc82bd044a 0x8fa1e9c2270192))) (q (q (w 0x231220fc0b9179e 0x174c20f88d90f72 0x89c10880c90bae 0x107e1e982fb07a6) (w 0x107c15e82fb04a5 0x2192129c2bf07a6 0x2cc400a890701e6 0x15fc0c188d9046a)) (q (w 0x32c06685770b02 0x2e414d823d047e 0xa5c11f40cd8456 0xee405c8577047b) (w 0x17a43c840cd819a 0x33412943d38f2e 0x8fe2bb823e819b 0x2e442d854b0479))))) (q (q (q (q (w 0x2c62066c0cd04a6 0x3242e8829719fa 0x33412982910456 0x8f605c8348819b) (w 0x33612982a50199 0xd2638585ef0e2d 0x107e38585eb0e31 0x22cc42c829b047d)) (q (w 0x33f41a4423f8172 0x8ac2e8829b0702 0x33f420f43498522 0xa5c148822b0ba2) (w 0x94c066823f0692 0x15dc45840cd8192 0x8fe680802c8457 0xa4406485d10456))) (q (q (w 0x8ae14b841f04c6 0x167a129c5d11a01 0xd2611588b1044e 0x78c62f8a47083d) (w 0x89c15d854304ba 0x15e42bb825f005a 0x98c05c822b0692 0x105c11c41e39162)) (q (w 0x2e4137422b8956 0x2acc4cf86ea8473 0xa8c0f6867f0dde 0x216c1f882530dfe) (w 0x14c406480b90472 0x1c1211cc29103c6 0x132400a8343095a 0x2e462c84d90af6)))) (q (q (q (w 0x216c38187110956 0x8ac0f182391632 0x1bd2115c2970582 0x216c2bc870f1a02) (w 0xa4406480b90ba2 0x78e0f1822b052e 0x312207ec39301f9 0xa8c58c85d1136a)) (q (w 0xa44064829703c6 0x11d400a41e3857e 0x78e11381e28457 0xb3416789c10e39) (w 0xd0e2e98b7a8473 0x137c17083151861 0x78e45e81e28693 0x13b21f8c4c918f9))) (q (q (w 0x1c2a249c5d30ba2 0x1e62250c7130be2 0x1dca252c79f0bd2 0x12941948b3f0bd2) (w 0xcec073837c895b 0x21821bec48b0172 0x17445988c49026a 0x1a8441c44b98192)) (q (w 0x18ec41c44bb8366 0x211425d806708fa 0x11f403381b28977 0x12fe68084a0897b) (w 0x85c41c8bf10dd5 0x1be4372824d0c6a 0x2e437482690dee 0x135632b829b03c6)))))) (q (q (q (q (q (w 0x123421184130135 0x26c13685a489b3 0x20f42bd84890636 0xa9c14d84d90b86) (w 0x315218dc8390c32 0x1ab461b869d0976 0xa6c0f181f10636 0x324129431b8cae)) (q (w 0x15dc01684d50522 0x2dc454144898cae 0x78c06485d30c6e 0x122624486570536) (w 0x122418d82530e05 0x135414d82910192 0x12fc32b8577005a 0x3242e88577005a))) (q (q (w 0x195c14d829103c6 0x15dc11f425389aa 0x78c06485d10942 0x135432b829b0522) (w 0x139429b8342847f 0x1cdc399872f0362 0x135412681e30192 0x92c2bc823f04a6)) (q (w 0x2cac17d84b8847f 0x78c11f88b31082 0xa443e684e484a7 0x3242bf890704a6) (w 0xb411f81e3046a 0xe5429f8b0a846b 0x152c16a88b284a7 0x8d60f1823f046a)))) (q (q (q (w 0x1e9457788fd0e25 0x27e438c423f82de 0x10d411f85e90cee 0x105c15f82a3052e) (w 0x8d4252848b0772 0x3cc1f0423f83c6 0x11f425e818d102a 0x78c11a848b044a)) (q (w 0xad216ac23f02de 0x117c33842b58322 0x8d424583b9056a 0x91c23e431b83c6) (w 0x21640d083b90636 0x8d40f182d5086a 0xad422f867685ab 0xb542f4822508fa))) (q (q (w 0x8d424583b9047e 0x30d44d0423f83c6 0x8440f387f902a2 0x175c1518a1d057e) (w 0x21640d083b90192 0x30a215ac1e3046a 0xb5606485d70422 0xb5415f82970135)) (q (w 0x104c040824900d6 0x6840f8848d091e 0x28442c823f0366 0x8d41dc826d056a) (w 0x2d243b9409b83c6 0x9263ea87188143 0x12942f480a10e25 0x78c11a82b5086a))))) (q (q (q (q (w 0x3242e882490143 0x8d415a82970522 0x54505824a8493 0x15ec38c82f50ef2) (w 0x26c21d80b90142 0x8d40f182b50772 0x3341248bc50512 0x54c0c2409b9062)) (q (w 0x2a1c3b940a18fb6 0x124c29a87a50e26 0x12b405080631852 0xdc48f83951342) (w 0x894686826d03d6 0x3242eb8831163a 0x11f41238435094a 0x8fc0d981a10136))) (q (q (w 0x8d40f188590772 0x1c4c2f48718806f 0xb4c36b80368137 0x15e41e940a1859e) (w 0x122c1198a530362 0x10fa064c24b06fa 0x32404d803703a6 0x26e05c857b002a)) (q (w 0x186441c851309f1 0x15e4050857712f2 0x27a04dc09b006e 0x25e440489db0a1e) (w 0x32642d854b0af2 0x26c064859d1435 0x1cda04dc0a1006e 0x1cfc08785ed10d2)))) (q (q (q (w 0x1eb401640a189c6 0x336114826a8193 0x43e11382a50ed1 0x26c05c826f1061) (w 0x6866b282c08137 0x520d9c8870771 0x241c05c8475086e 0x212c147891700d6)) (q (w 0x26c1dc827f1076 0x74e23d80370142 0x6cc0f482e90ae1 0x6ce01b83b903a6) (w 0x20f451888330fc1 0x28404d850b161a 0x26a0e9c0370366 0xdc05081b31956))) (q (q (w 0xb40d582be83c7 0xe4c57f87ad136a 0x78c11385450c2a 0x2c6401b823d0142) (w 0x143c0e981b3161e 0x2f9a050c1b3006e 0x28458681d389be 0x49a050c09b0366)) (q (w 0xd4002801f117e 0x124446480a9063a 0x108c5fd8417091a 0x7e04d80a104da) (w 0x2c5a04dc2291645 0x77c5ae40a1844e 0x28ec11380370576 0x6c405084c90ba6)))))))) (q (q (q (q (q (q (q (w 0x143c1138bd504be 0x7c1c08263006e 0x49e2e98a3a8153 0x15dc20f89730059) (w 0x2a412e812714b6 0x2f54264825f0362 0x98c113850f0142 0x28600f80370702)) (q (w 0x15a401689b1061d 0xdc13484330ac2 0xbec25080b9002a 0x28400f88590af6) (w 0x8cc0798a528143 0xdc08788b08153 0x7e00f80a11166 0x302a01bc3a318cd))) (q (q (w 0xfec37740a18502 0x175c00f88ba821f 0x6ce2aa802c824f 0xee411081ed057d) (w 0x175c00f8017024e 0x2f9c2c88b5a83c7 0x88415f81e303be 0x7c00b81270772)) (q (w 0x2e44f441278bae 0x49c2eb801f002e 0x175c00f80170432 0x7a093c1df003f) (w 0x2f1200fc127178a 0x7c117412783be 0x1eac2d5877683c7 0x7ae00f888a83d3)))) (q (q (q (w 0x8be00f851f1001 0x134a11ac01f1001 0x2adc00b423d803e 0x5bc66b8564847f) (w 0x97e10f84168493 0x172131c4750fe1 0x794593405d803e 0x238c34741e583ce)) (q (w 0x4e609c835484d3 0x2ae2135caf906b1 0x7c2f1421d843a 0xa3e2c08a468513) (w 0x2db2158c2b103c5 0x1d4215ac92700d6 0x229c01642ab8556 0xb5600f89ca8577))) (q (q (w 0x1bc2174c5ab0ead 0xbd637586f908d6 0xc3e00f894b1395 0xb218dc5830059) (w 0x152c1df43438fea 0xd6600f848686ab 0x165a1bec01f0905 0x7c2c943a3803e)) (q (w 0xefe00f85bc8773 0x25e21e9c01f0909 0x7c54743e18a96 0xd461a8802c87f7) (w 0x307a20bc54b0fdd 0x152c46d441f803e 0x10d62a58c168867 0xb221bcc7f0059))))) (q (q (q (q (w 0x1b6c016443f893e 0x10b600f842c88fb 0x33d2241c54b0ae1 0x7c20044858a96) (w 0x121e2a58a228803 0x86a244c54b11ed 0xaa4016421b803e 0xf8e2a583e28553)) (q (w 0x291a245c01f0931 0x152c14f44938a96 0x126600f84ea853f 0xfa24fc01f0a11) (w 0x7c2d7403f803e 0x12962a5875c8943 0x1072256c54b11cd 0x7c49f441d8a96))) (q (q (w 0x12ee00f85e48973 0x2f020abc54b02ad 0x98401644bd8a96 0x12fe00f8b9884c3) (w 0xb200fc01f1131 0x152c261402d9826 0x5ae2a5816a8987 0xd52269c8f306f9)) (q (w 0x2c0c08544d597e6 0x7360e6837489b3 0x78a1bac7af03c5 0x176c0f144df895a) (w 0x254143899d149a 0x2e428381850112 0x7360e68b0f09b2 0xa1e05c8bc50925)))) (q (q (q (w 0x4b419b882b0536 0x1364549889d14ae 0x141c0a68cbb11be 0x7360ea81cd0296) (w 0x285a14dc57b0f39 0x158c1dc44d98b0a 0x2240ec8a6e8773 0xdc41e941d98006)) (q (w 0x1c14292871089d7 0x13d625281e289db 0x1daa27bc38303c5 0x4fc14144fd90a6) (w 0x178429380168a03 0x1bdc28d86f88a13 0x14d61ce81e28a27 0x1c4438789af0dc9))) (q (q (w 0x14ee23987e28a6f 0x1ab22a0c5bf0e25 0x78a2a1c68f031e 0x10cc0ea454b91da) (w 0x122c377443387ee 0x155e02185558b82 0x78a0bec17d0425 0x110c1be455d8086)) (q (w 0x15ae1bc83588ad3 0x78a226c44d1725 0x15d602185718b82 0x1bc22bbcb2d0c69) (w 0xbcc41e867f0332 0xa9c58e457f8dd2 0x6740cc86350cfe 0xbec68b81e28b03)))))) (q (q (q (q (q (w 0x65c31a85df0086 0x160437884570cfe 0x15fe2e0865b0afe 0x1bf22c0c1f30de9) (w 0x21bc5fd86c700fa 0x2c3468b86f9054a 0x18d40cd86f1107a 0x170437482fb0736)) (q (w 0x1f437c45838afe 0x22f42cbc6c70b27 0x9b44378d170dfa 0x65434d8a450dba) (w 0x115c378857f0b82 0x19fc2bb85830cfe 0x78a2bfc8430b06 0x276c02185839a16))) (q (q (w 0x1bfa2ccc57f0b82 0x17042bf859b846a 0x15144a586c68b3b 0x2c40f68083010a) (w 0x17e112805f163a 0x63c34d86ef0b3a 0x1664378819b0c6a 0x17437c459d8cfe)) (q (w 0xe2c03f86eb0b3f 0x18d437785ab0b3a 0xb8c2cc86f10336 0x15fc37f85c10dd2) (w 0x2b34375407f8cfe 0x1b1a1c5c51f0a42 0x1be45338397101e 0xafc0ef81e30716)))) (q (q (q (w 0x1bbc2d585c1044a 0xbd22ccc57f0dfe 0x7b408e85451576 0x170416082bf016a) (w 0x15fc37f86ef0b56 0x1ba467582250b32 0x170411a86ee816b 0x10c2bf82358dfe)) (q (w 0x664378848d05eb 0x2d633f80b50cb6 0x66c32d8cdf0de1 0x1ba405a8635032e) (w 0x18d203fc07f0cfe 0x63432d86f119d6 0x1fc34d818b031e 0x118203fc67f0dd2))) (q (q (w 0x167a05ac07f0afe 0x170464f8461874a 0x1bfc37486ef0b56 0x78a2a2c6eb0afe) (w 0x16ac2a2834500be 0x1bfc2e086ef06d6 0x17e05a807f0afe 0x155c0ea824b13b9)) (q (w 0x17e02f80b513b6 0x11942d5846110a1 0x15fc37f85c10dde 0x1bac02f80b500fe) (w 0x17e05a857f06d6 0xc7401a80a70fbd 0x108c13684911192 0x1f603e86c686d7))))) (q (q (q (q (w 0x170411382190b2d 0x96424581f288c3 0x1be41d4823b0716 0x13c096857f0b82) (w 0x8ee377814d0dca 0x122c37b843f1749 0x2024375852d066e 0x118410586c70476)) (q (w 0x170437487b3068a 0x4b41b5880b0dfa 0x14402786ff0936 0x61c5bf85c70dde) (w 0x17c31a81970cb6 0x1fc2bf80b5030a 0x32437b423b8cfe 0x1bac57183370dea))) (q (q (w 0x5f41a583f90aae 0x1bbc11d8c9f0922 0x61400a80dd025a 0x1bfc374880b030e) (w 0x18d40cb865b0afe 0x19fc03f80b500be 0xfac44a83ec8193 0x22407186eb01ba)) (q (w 0x1bcc00180390116 0x233437c40398d72 0x1bdc1a886f50baa 0xd2c1a0843b169a) (w 0x11dc1a883048113 0x1bac40b88571492 0x2dfc0c1812d0112 0x105437780150072)))) (q (q (q (w 0xd041a583f90aae 0x327c24888050672 0xdac2bf86ff0dd2 0x17c31a81970cb6) (w 0x18c33f807f016a 0x14b40f140398192 0x3ec04588190dd6 0x2f1c6088b7f01ee)) (q (w 0x15fc37f85c10b56 0xe43d980c9014e 0x18d40cb865b0dd2 0x19fc03f80b500be) (w 0x8bc37740398dde 0xe541d286eb0df2 0x18d42bf86ff0b82 0x19fc05a8491031a))) (q (q (w 0x16ac2ae80390d36 0x17042bf86ff0dde 0x1baa02fcb2d0073 0xb5c0b6405d80ba) (w 0x1baa03fc0390546 0x2261c686ef045e 0x16ac37e8cd700f9 0xea418e86ef1006)) (q (w 0x1bfc2e086f90756 0xd1402f80390afe 0x1f601c8a6500fe 0xeba053ca650071) (w 0x29c1a2857f08ba 0xe4374807d170a 0x327a03ec07f00be 0x21d443340a788aa))))))) (q (q (w 0x272205ac85709a2 0x1a6c0a183e5008a 0x1f405386f1032a 0x18d4374803900fe) (w 0x75421240c980be 0x494608826d0aae 0x61c00e845d0246 0x32cc0648b7f10ce)) (w 0x29c37881950d36 0x15fc374807f00fa 0x1f602f86350072 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(10,14362787926),(11,11677450286),(12,132506923425997),(15,1080990366084055102),(18,64685132191654785854931088),(19,8671005645374336925871),(22,581890458266250536891381235826),(23,72846525437937515333279914),(27,1013393482733314071),(28,100066027552801),(30,1226677109833341251551105139550357513406922758),(31,20272755416868205347821407340079603741),(33,119309226336310),(43,557129541675814602756499693591),(44,1062978719843836079),(45,86321998758027),(46,7600878280578309799990),(47,100065289355297),(62,819739254753509409),(64,9187491977934554128578),(68,557136191468906829569466023990),(73,123709487775768),(77,132506990534801),(78,927837191354318991),(79,1062978719843991756),(80,529893348768790960947879149655),(82,14362001441),(83,8302030243049176801433),(84,4243142982560062423071),(86,114358941237384),(87,8744693536427575722120),(90,62568626496058552751374390),(92,183),(94,100067303481398),(95,282270278373146871828672757766),(98,1085491218274820249),(99,129207784521837),(102,132506252230801),(104,8892344074953217671325),(106,355810211166109718),(108,96768768565387),(109,12416393279),(111,4169446089253156413457),(126,1085491219147538608),(129,15705309280),(131,6862873421734660751393),(133,13020651695),(135,6863008480241096318998),(144,67707778701016043375304728),(147,171),(148,5608328160749201588246),(149,4888645093211510583189242364878991),(152,837756402578743323),(153,579418204780378410877723262990),(156,36875595197524207418466323),(158,481935193410887691),(167,435807788834585497722472038455),(168,1013426478418354370),(170,102265185853575),(171,8302030238648714027038),(179,120956816408724),(181,76473450479741744430202995),(186,279240771163602966),(187,279240771163602958),(188,279240771163570190),(189,279240221072211982),(192,716158662683549838),(208,792696760295677974),(211,1819509228529057826),(213,851243555451494426),(214,10671538191),(215,117269494288329120636485649),(217,16443531378),(218,10847144907794660253702),(219,139104127525035),(224,495452590436720681),(228,833213763510747167),(229,1819512527466618890),(230,118210050777247),(233,136355616964808),(234,1761394),(236,8671005642625087955083),(240,788213507405496454),(241,8188182590),(242,990908478133608600),(244,138555109105784),(245,58829979639870),(249,1892466),(250,1080990366889271354),(255,4868357717035150229519525099126798),(258,544983388365709337),(265,995414828620832910),(269,1053944574768504879),(270,132506923163814),(273,96217938927639),(277,7896026175310087708686),(280,117269494288334069109948482),(282,138550679814198),(283,1040445325188653191),(284,132506252238926),(286,309521886154502435021900972058),(287,8670811985640677687342),(288,7932816110357723619352),(291,1121520015293784209),(292,1008902533999239199),(293,2039922),(294,1139547610023477393),(297,123708950847630),(298,10603716638),(299,516155),(300,8671005660219421343883),(301,7600878292668978028559),(303,136900942962833),(304,1139527816330846322),(305,76170812691986132691968014),(306,122406174417886809864421391),(308,579403091104753956401936293947),(309,149740858641074936261827836387675535982606),(313,9187564039927443767453),(314,1139543212648169648),(318,132506252443793),(319,1139534413803233425),(320,963870386419859479),(321,549471593488007194),(322,75264524660117768198791362),(323,12617998451),(324,8188182587),(325,846760302561058840),(327,968377286528516266),(329,8855401009271242760281),(333,128657289838698),(335,1139547057717428339),(340,1139547610694262898),(341,8855364976076176875535),(342,96217938968721),(343,409860003831472142),(344,67077591719983),(345,10603716663),(346,69520835506133846053937167),(349,1062978720179241074),(362,7718420539),(372,1135020364050161742),(376,98531217830747915955060808),(377,1139532215182966941),(378,119309225869345),(380,131957099716687),(381,2072763),(384,1058472919918043271),(385,9150593953747551846433),(390,16980074648),(391,1080977167984582703),(393,1139537164663234671),(397,1499250),(401,8597178146578054185105),(403,2028466291749516073564784185065478),(405,93547250021594135638197555553514640814945486057390086),(406,6862891410292029530143),(407,262466865186225991416331452422),(408,5030607101830246737927361733836847),(409,1062978718568669323),(410,121509860958346),(411,4612167953620597448730),(413,8855256894083166822423),(417,7158178972145177116786),(420,74962293200720958181728450),(424,1062978720179503218),(426,116562393710707),(427,495439944778072134),(428,53332220182560),(429,495439944778039310),(430,495439394686681102),(431,70730646787499302584705038),(432,6862891391048831197206),(433,1139543212648317134),(437,9187491980130221498512),(441,508960090113040416),(442,1080990368231538750),(446,53332488683552),(447,851247403742085146),(448,16980582641),(449,639039),(452,8486511163792654278743),(455,68727060521007),(456,954878033860771985),(461,2072721),(462,131957100691567),(463,100615985537171),(465,66527433523256),(467,1053956125546889354),(470,138549069307934),(472,4243233078744281899050),(473,102265051635847),(476,563016481593163832),(477,12470404365078758055954),(478,12470512453668838203410),(479,563017031416119388),(480,136351657099416),(483,959382729375531144),(485,123157785567328),(486,8892375600152152965314),(487,62266542547499606532677654),(488,644075225155715142),(489,53332488618016),(490,74959156763271189135605788),(491,16913350779),(492,4243165518152532975647),(495,8855274888140710928435),(496,15436898419),(497,9298276019114752237646),(498,87421711663243),(500,48384350765126),(501,48384350765078),(502,48384350666774),(503,47834259308566),(504,132505043869801),(505,119311441322126),(509,544999332425162777),(512,37783212025555049519997010),(514,1139543211977138370),(518,1058459725174530187),(519,977399330331181209),(523,626472621950201667229092167795),(526,76473229073769164979773555),(527,436899747497443360),(533,1080987069696835665),(534,3579078225698660540441),(536,9298167937122211668057),(537,8154433776309922652310),(538,9298239943588489093232),(539,837732206746263575),(540,549489187821797402),(543,1058472919582457970),(548,123314123386407213708361757),(549,3837386685927263756335),(550,4612231017210728374301),(558,138553499295945),(559,2039961),(561,1053968767111782428),(563,4243188036150737166358),(564,436896998114123801),(565,549501283456376894),(566,4243215057748434214934),(567,4501523517975896342554),(568,1008893188151312417),(569,118208171483271),(570,463918595744325646),(572,414381198463688733),(574,927828392308236318),(576,71032878246906568029356166),(577,139104865837171),(578,138550948356211),(579,1008908579367706720),(580,837756400364838942),(581,63229301317694),(585,846779546498056307),(588,67706708771809631222054944),(589,100063947743286),(590,194621209395299),(591,436896997979717657),(592,544988887400505376),(593,1859799),(594,1007731),(595,1135043453593067613),(598,15704481907),(600,8486434621845811880075),(602,1085491219214647472),(603,71335294376443485124878506),(604,8892267489015641309240),(605,67077390426159),(606,107214866964595),(607,67077793103919),(609,581894387828566615445524963443),(610,1013431425616298014),(614,68727060938811),(615,12483543103),(617,9298167905234562252832),(618,72543851162083700652507251),(619,72846451641941928290361510),(620,128657290543215),(621,1117020816129401039),(622,70730646882074903283318943),(623,128650578870334),(624,96217938903175),(626,463901001410535466),(627,8855148809893817745441),(629,114905475416096),(630,1053955574985515066),(632,129207784399023),(633,102816283861146),(634,7718420542),(635,8188182606),(636,1062978719844016334),(638,1117015858930720855),(640,4501415413990170116127),(643,118209245339783),(644,11677851755),(649,1080992565644091446),(650,1753174),(651,4169428061659701960721),(652,132505111470256),(663,117572168528153037779877934),(665,309521584070648515997811302488),(666,1080992568865407038),(667,579425458483194323611368767535),(668,4243165518152532975645),(669,67707778714529591104512096),(671,1013431426153570446),(672,72543814246066556087255072),(673,8633787881006215995425),(677,1080992565107310654),(680,680106771759169623),(682,100063276548150),(683,119309226369078),(684,1080992565912526906),(685,806211411226935378),(687,7896026206101245640838),(690,8264852999535111446559),(691,8523404686030570987578),(692,436899197539844125),(693,436897547668422673),(694,517963990832963654),(695,5839020054),(696,100063746310198),(697,9335169523761423220924),(698,119309226426422),(699,100066094661648),(703,139100435169313),(704,100063209373750),(705,1135007169037975606),(709,8892344074954694213789),(712,1049465718582927530),(713,72542264341226259913031727),(714,3357573164031870754841),(717,9297978728761042386998),(720,128656685785178),(721,1040428282691068039),(736,12214329398),(739,138553297805468),(740,1053955572972249116),(741,74962034905761082764812440),(743,102264246067216),(746,1117025214175879373),(749,131957100494959),(750,1080966172666748955),(751,123709555286161),(761,14351864145614343323654),(763,14942159955973048975366),(764,3187015),(765,977328953398583327),(766,8006404891980710993951),(767,1139543211977072834),(768,96217939001483),(771,4169459582458443063313),(772,70728027219216661935603818),(773,1058470171138973835),(774,76170222770013580821422158),(775,124804368777350),(776,4280162600086766542898),(777,80273610948643),(779,129207784169611),(780,1139547610023592130),(782,80273610948675),(783,11745321099),(785,132506923434160),(786,711649014735487006),(787,1035908187906162790),(789,8634085150470546735193),(791,711654513233231905),(793,995409880751382726),(799,72846082657524706488975554),(818,126456052449455),(821,62569253788949747051257990),(830,1013430876330541209),(835,64985629549024475609833505),(859,16174743697),(863,3800470679781707800623),(868,932341340804620427),(870,1080977166776877137),(871,932341339932188702),(872,3357663239872641736721),(873,1139544861244358813),(874,12617998490),(875,15772434634),(876,4868238862096144954431697330757649),(881,1008893188419747873),(886,139103322112157),(924,698125016411553834),(941,72845455409661261185933454),(947,1135030263882932320),(948,1139543212648005808),(966,6272532552837344190503),(983,131956832059503),(984,60480119693379),(985,121510599205058),(986,72543814313632103021019278),(987,131956831797359),(989,4058747620858488348719),(990,9150621011629736509529),(991,1053965471932342368),(992,932341341542989959),(993,8264979067335235330075),(995,770182610449481754),(996,1035930175721955355),(997,1139534415615557660),(999,119311240405195),(1000,9298194941127722131495),(1001,1058448728514674830),(1003,1080949679992873053),(1004,139103322177693),(1006,9335065932722649645114),(1010,15704998011),(1011,7969961800084342595720),(1013,1135033562417815654),(1014,391843406298734606),(1016,138553901146214),(1017,7637848342013284106256),(1019,544997684231585830),(1021,118211392823431),(1023,128656685785135),(1027,16174669881),(1028,132506252411087),(1029,118208171548814),(1030,118208171557017),(1032,113811198828698),(1033,963850593868234838),(1037,851267201528725534),(1038,132506252411081),(1039,8855364983771751915550),(1040,62266542718690826251780128),(1041,16912957563),(1042,80273610948698),(1043,72846488503903778604712080),(1044,265729972281491478),(1045,1134987379708313724),(1046,1008886590141939808),(1047,837749804301860922),(1048,184),(1050,1139534415280070850),(1051,1040449725382910154),(1052,1139547610023583938),(1053,1139534414675984537),(1054,1139534415615557826),(1055,237),(1056,16980385949),(1057,2072796),(1058,927828394320977935),(1059,126457662529583),(1062,1117015867252736089),(1063,16174776465),(1064,15101239504),(1066,9298275992726473170974),(1067,113810125037703),(1070,8855279415932480438384),(1073,508960090381475872),(1075,819735405792378934),(1077,1139534415279964305),(1078,1540271),(1079,2072751),(1080,9150593984536427307062),(1081,4169243410226689130510),(1083,113812004135051),(1084,68009715179167800368267318),(1085,8301854572422441320502),(1087,932341891634380959),(1088,86869069840414),(1089,563016481593065532),(1094,1080977170870689822),(1095,87421510426771),(1096,102815008759955),(1097,129207784317098),(1099,139100771729562),(1104,8486511167094544711713),(1105,10671538315),(1108,68010231755555856700014646),(1110,4501523518525920698394),(1111,711652313672663073),(1114,4868332966697140429667099573149718),(1115,123153624596526),(1116,1013423729370587295),(1118,2072817),(1120,1035945575462789254),(1121,8301989710653403234502),(1123,123708951339206),(1124,995414277253963912),(1125,1135030262003638302),(1126,4169428079254035374094),(1127,1080992564033478686),(1129,1035941174596984862),(1130,1053955573106466846),(1131,927843788423544859),(1134,14832328853),(1135,927821796849270862),(1137,4612231017210325721117),(1138,1117025214578606256),(1140,8486340030308973068315),(1141,4169428079254035619857),(1142,131957100232815),(1144,1053965469784858720),(1145,138553498763357),(1146,1080987070167130256),(1149,1121520016233693378),(1151,9150598488137800417432),(1152,4243233078744281964594),(1153,517946946456313882),(1158,13960241230),(1159,118761685803158),(1160,1035927975893524519),(1161,8634008580482332352650),(1162,4612231017210728341529),(1164,463901001410535438),(1165,8264988117969696653345),(1166,15772434620),(1168,8486434619096562917510),(1169,499769),(1171,8486322008206566809616),(1173,7651246166),(1174,968376734893449369),(1175,34760417622455389121798166),(1176,33249407921889691792883726),(1177,9297807599122430304287),(1178,113810125070475),(1179,752161617823416390),(1180,1085496717980852429),(1181,121510599155912),(1182,247607957310063223078670909446),(1184,7651115062),(1185,75263934260707022521090102),(1186,6862837357200896417807),(1187,114363102060679),(1188,510086307623423279368828608538),(1189,131955220668463),(1190,4464503913093844484121),(1191,770182610516664346),(1192,11745411214),(1193,247715023680618510),(1195,9150548933144977547322),(1197,9335065929424584671426),(1198,1085484072456282306),(1199,1139543212648317098),(1200,463901001343385614),(1201,2914864812663677116442),(1202,113810125013127),(1203,63),(1204,563003285842821152),(1205,12549873719),(1206,16710811702),(1208,2072760),(1209,517946396499173414),(1210,4501523521823851372599),(1211,1080944184179867760),(1213,13893132430),(1215,139104865198232),(1216,9150670557827942711496),(1217,113811198828691),(1218,1058472368484516015),(1219,7933045819780329840787),(1220,517946396499173398),(1221,355810211233259542),(1222,12685009038),(1223,8486322025257252348046),(1225,14361845782),(1226,9187491980133443059869),(1228,1013429227600052418),(1229,1117021364273741935),(1230,118210050646163),(1233,8486511180284925698087),(1234,4612235524110098907218),(1235,1013428127618662594),(1236,1135009372893569078),(1238,1135035762783256687),(1240,4280162589091381600311),(1241,16175079631),(1243,9297843639464321851425),(1244,1058442130840731787),(1245,508960090112655377),(1246,563016481593212990),(1247,932356186829086879),(1249,265729972281516054),(1254,995412079573180603),(1255,414381199000559645),(1256,136352059801752),(1257,1085491219483205826),(1258,87421510361227),(1259,68727060914238),(1260,837769589873172507),(1263,544988887064903712),(1266,15101296841),(1269,9150638961153368858711),(1270,102815008792726),(1271,1080949679992332315),(1272,7600896314770914394139),(1274,6862891391048831197198),(1275,12483674158),(1277,2914864804417272725521),(1278,6715398548333900587023),(1280,131953878589552),(1281,96218677125262),(1282,3210012709596625584153),(1283,123709823754385),(1284,563010433071145022),(1285,4243165518152532975642),(1287,1121528813870252208),(1289,409860003831472150),(1290,414381198463688735),(1291,128658297176175),(1292,1013429226861772953),(1294,1121520016233611421),(1295,2914864804417272758289),(1296,6862837339606965542934),(1298,126456320450662),(1300,114363102093451),(1301,9297870667660967288857),(1303,1085491220020125890),(1304,1139543211977146562),(1305,579403090403642558215566393375),(1307,7600896253739697168406),(1308,963870381855465495),(1310,69518990574998207399870495),(1311,391843406298734618),(1312,563003285842886688),(1313,1058442130840871051),(1314,16980050077),(1320,1507503),(1324,4243021385370123362333),(1326,1532080),(1327,544997684231815238),(1328,436897548205604886),(1329,8892019777293851410572),(1330,1974429),(1332,463901001544753174),(1333,1058449279075868826),(1334,6862891389399563755542),(1335,8486322025257252274310),(1337,2072669),(1339,8006404891980710797337),(1340,8671005660219488985293),(1341,4501442453732627988506),(1342,896269657999597593),(1343,1433742),(1344,1139543212648308937),(1348,914297800740266010),(1349,702641815480746012),(1352,1116972981198831736),(1353,1053922586415644778),(1354,16711704662),(1355,76473450479742294186164418),(1356,1013430876666192066),(1357,562999985160208413),(1358,657604719695413264),(1359,16712024187),(1360,2287607951916737445905),(1361,100615985512595),(1362,113810125045905),(1363,12214329375),(1364,594278926414552331282430550159),(1365,222109000089699),(1366,436899197137412125),(1367,8302030247998388715677),(1368,109407313256470),(1370,4058747614811778531342),(1371,1058448728716075162),(1373,113810125013137),(1375,1053956675907190982),(1376,1035927981665935530),(1378,549505682576826430),(1379,4612231007314720849945),(1380,4612231007314721300512),(1381,96218408689806),(1383,1441949),(1384,129758144512187),(1385,128655343706179),(1386,1013428126678753425),(1387,12507189738243388162054),(1389,9150666047630171045977),(1390,132506722107567),(1391,3357699268669660700697),(1392,15705071739),(1393,463919145969901590),(1394,1058470171071824010),(1396,914326942295179403),(1397,1139544860908806301),(1398,129204361502862),(1401,123615100291544634567647238),(1403,102816686669981),(1405,128653464657950),(1406,8486479672687237652682),(1407,1013431425616593053),(1408,8892267496166158172305),(1409,129205704024239),(1411,3800385095994014294027),(1412,594273482669042598636180127761),(1413,123709823770769),(1414,132506252288153),(1415,1974459),(1416,9298167906338033598497),(1417,1507485),(1418,1507473),(1421,562999986703556637),(1422,1540241),(1424,702611022107893777),(1425,1085497266461343889),(1426,16980074641),(1428,9150593984536695742522),(1430,1286289),(1431,2287535890473804767246),(1433,1058460275534569670),(1434,9335137998014409965762),(1435,64987289949653041279033480),(1436,127008626122806),(1437,113812742332555),(1438,3357699267022003896351),(1440,2914833287466285522969),(1441,16174940305),(1442,1080981022584717456),(1447,3357586662186302021646),(1448,711654512695975969),(1449,6161707950666083065870),(1450,6309335972843526832202),(1451,91819892392071),(1452,36876296263881447094837295),(1455,67707778714526292569571424),(1458,3578947599317153792017),(1459,113812541137055),(1461,118208171458695),(1462,8486430115490425069607),(1463,102815746990234),(1464,8855274904080005603375),(1466,3210012724441643270163),(1467,977344347165614102),(1470,1135020362305347662),(1471,716156463526002742),(1472,963870386017198219),(1475,8302030247448096030877),(1476,1053965470590263392),(1477,96217938993287),(1478,1040445877024710791),(1479,8855364983772758269967),(1480,8264983604474263158880),(1481,4612231017210392829981),(1482,1761403),(1483,644071375254183978),(1488,138548934877277),(1489,8264857502583775559738),(1490,1117025214511497392),(1491,463919145969926223),(1492,138553566240924),(1493,1121528813467697346),(1494,138548666654744),(1495,1008908581582118970),(1499,8486322025807343861919),(1500,10537017455),(1501,118208171581587),(1502,8855473096552094556231),(1503,1013426478418247825),(1506,1540267),(1507,1135030815652741276),(1508,96768768532615),(1509,138551552852091),(1510,8634112156672665083962),(1512,2039931),(1513,12483256440),(1516,96768768688143),(1517,1139544862318485692),(1518,11745214503),(1519,16644538520),(1520,62265546463902608049389646),(1521,1135009371282956318),(1522,86871888060443),(1523,1974504),(1526,9150548930945954291766),(1527,129207046324394),(1530,4612203982416274448413),(1531,127004197142558),(1532,1013424278791012509),(1534,136901748301977),(1535,109411071762566),(1536,460561451427201758267407843357),(1537,8302025744398761451714),(1538,752184154858643506),(1539,562982392370028573),(1540,4612235521361185693788),(1541,517963990832963606),(1542,87421443252359),(1543,132506923163790),(1544,995412625906122888),(1546,463924642386993199),(1548,138554572234864),(1550,4501415426636164587551),(1552,1441963),(1554,544988887064920134),(1555,96217939026059),(1557,8855148803294063091727),(1564,563016481660272696),(1565,716155913367543942),(1569,102265185591326),(1570,100065759191064),(1572,549472143847800858),(1574,128658296397871),(1581,12215238719),(1586,128655343706227),(1589,47153494062834282639663137),(1590,702645114417979425),(1592,113811198886023),(1596,1135035756072149085),(1597,9150620988537844391975),(1598,132506722099345),(1600,1085495068377850032),(1601,549472143847866394),(1602,36573806464468972835561497),(1607,355810761995763743),(1611,12617900177),(1613,9150688561780017922200),(1614,4464630033127280664598),(1615,1013424279059447961),(1619,1139517370903290013),(1625,87421711753363),(1626,96217939001489),(1627,1053944577990287390),(1629,7637740263871517638790),(1630,12349472829),(1632,1121528813869990059),(1633,62266542610543404178956303),(1634,138554170097787),(1635,123709555335313),(1637,1013428676434567313),(1638,1013416579323601041),(1639,932341340804661275),(1642,6862837367096501084191),(1643,1433757),(1645,4612235490020875804698),(1648,12349317265),(1649,1035951073422860384),(1653,1013430875457790097),(1655,8855364976073895190575),(1661,138548129783824),(1662,549472143847866410),(1663,4612203964823819771933),(1667,837749804301860987),(1670,1532049),(1674,102264782938136),(1675,102266796204086),(1677,711654513232846881),(1683,7600761203479598972961),(1684,76169189261416255499747360),(1685,8855139800492855271457),(1687,1117025214511497391),(1688,1139543212648317117),(1690,1135009369000501275),(1692,70729023113682817101586454),(1696,1035941176476033082),(1697,4501487472134567878682),(1698,113262180917326),(1699,1053968767246000158),(1712,13960339651),(1714,833229156942012438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577934 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b411385930df9 0x1b1c2e082bd057e 0x56c06988671716 0x1bfc0c1849b00fa) (w 0x1fe01c8b7f0afe 0x12343788a090ddd 0x45c08d81191192 0x50c363852d0306)) (q (w 0x1bfc2e0807f184e 0x1bac03e80390afe 0x15409f8a8880ff 0xa342d5809d0dca) (w 0x5745e286ef19ae 0x123421d816302c2 0x1bc403e857f0dfe 0xe403f869b032a))) (q (q (w 0x160202ac05f0c6a 0x155c20a8015119a 0x31437c825b00aa 0x1fc34d81950de2) (w 0x1ba401c805f0c6a 0x2d4c01840558dd6 0x335c363809d042e 0xaf4188831d0232)) (q (w 0x1234248816315fe 0x1be428f825b0b82 0x1a6c0ca86f1018a 0x18d437586e900fe) (w 0x34c02a886700be 0x2c4a018c03900fa 0xe403e8031023e 0x35c3748a988063)))) (q (q (q (w 0x29c018803900fa 0x1f406b86e902a2 0x1a6a02ac0310072 0x1543788195016a) (w 0x18d403e80d30062 0x2fe2018c03900be 0x22457f40558dd2 0x1704374848d0922)) (q (w 0xbd401c857f0dfe 0x1f62c5848c80bf 0x1be203fc0390dd2 0x17e17a807f00be) (w 0x15da03fc9a90ae1 0x17c3788039033a 0x160a018c0310cb6 0x1ecc02185c115d6))) (q (q (w 0x91c66683191936 0xe63748ccb15aa 0x1be402184cd0dfd 0xa9c130405f8dca) (w 0xe945df803900be 0xe63748ccb0aae 0xc434d82811425 0x1bfc2d5857480bf)) (q (w 0xe424786ef08ae 0xe9a01cc6e91996 0xfb40f982e70962 0x302c0bc806313fa) (w 0x2261a783830062 0x27f4096829d14d5 0x224018817902ea 0x1a6c140805f0dca))))) (q (q (q (q (w 0x541a783830072 0x329c2cd405f97da 0x2261a783830dd2 0x22468b834f09ed) (w 0x123202fc6ef00be 0xe344d340899806 0x2260448aff08aa 0x2e1a02fc6e900be)) (q (w 0x123204ec0430dd2 0x17e02f809d0086 0x155c17181d5084d 0xdc44cc822a813b) (w 0x1ba44f2848f013a 0x27637a805f0dd6 0x2e9c031832706b9 0x37414080e5030e))) (q (q (w 0xc1c00a82eb15c6 0x1ae43798aff155e 0x10c1fc865b0dd2 0x7cc37a809d0dde) (w 0x27602f86eb0aae 0x1a436380bd0d35 0x17c375809d00d6 0xa0204ec0390c6a)) (q (w 0x2d60bc80a783aa 0x1bbc28f85ab0ae1 0x274c37c87d90dfe 0x2bfc1c686eb08a2) (w 0x32624886e9091a 0x2e2c613818110cd 0x34e031806b0d8e 0x233437a83510265)))) (q (q (q (w 0xd1c37580d30dde 0x5433e8371067e 0x105422a80550df2 0x27450c8421018a) (w 0x1ba406480430aae 0x92c02ac0390c6a 0x1bd447586c6813b 0x15e405e89430df2)) (q (w 0x1234228827312da 0x18d402a809d0aae 0x123202ac6e90072 0x147427a409d970e) (w 0x1bd42e086f90193 0x35e29481e281a7 0x155c374807d01a5 0xa044fd407d8b0a))) (q (q (w 0xc437480c500fa 0x1be401c86350b82 0x1a6c2aa86eb0a3e 0x1ba404e407d80aa) (w 0x92c03ec07d0aae 0x2874040809c81a7 0x38e2108afe8103 0x17c072c67d013a)) (q (w 0x45e069805f8dd2 0xc4157803904b5 0x45c37280550d36 0xd1c2e641178dde) (w 0x28642cd82a10dda 0x1bbc2e0848d0086 0x31208bc1170dd2 0x17c02e411b8dd2)))))) (q (q (q (q (q (w 0x16ac08d86f901a6 0x170408b84570dfe 0x96c05a405d8dde 0x1a6c018805f016b) (w 0x1f401c80550b82 0x265405a40d380ba 0x170434d80310dd2 0x250a05ac07d00aa)) (q (w 0x104c20d828113f6 0xc406980b5091a 0x18d402a85c10d36 0xf4a01cc05d0072) (w 0x110c2e44055975e 0x23c40f1405d8b42 0x34e01a8c10816b 0x2cda08bc2210ed1))) (q (q (w 0x65454e411b801a 0xacc0f1411f905a 0x22f446780b90afe 0x12fc357413395f6) (w 0x2b1415486b282b7 0x15fc15982fb1886 0x1abc5fb86ab0172 0x58666b869882bb)) (q (w 0x58425282b302b5 0x15fc45e813302ba 0x148414441338172 0xa9c48d801702bb) (w 0x22f4243870b0efe 0x1a020b0c16f08ae 0x4a20b1c68907b2 0x177c1fc81630316)))) (q (q (q (w 0x2e42bf80370c5e 0x5bc17d80a50aca 0x20f40c586608253 0x159421d81290f96) (w 0x2efc4d3412982de 0x4a4049818b0d06 0x18bc2b2844f08a6 0x12fc338412982de)) (q (w 0x5c17d81610326 0x2e41538aa71236 0x4a422b88bd094a 0x122c333412982de) (w 0x32ea0b0c0b9188a 0x260c59d81638602 0x5c337866305ee 0x148428d851f0cda))) (q (q (w 0x311433881610a3a 0x198417288bd0172 0xe044e841618caa 0x1dca0bec0b9054e) (w 0x41c385422b916a 0xaf412e8989020f 0x8ac2908017192e 0x39c17d82a70bc2)) (q (w 0x8ae05280b90afe 0x95c62d8c97020d 0x5f411584f50172 0x116c0b082a705f6) (w 0x586094845708b2 0x2dac0c386871059 0xa9c2bd8bde82fb 0x4145af416182c2))))) (q (q (q (q (w 0x252c54b87fe820b 0x8be04180ac8457 0x2144fb822b0915 0x8bc05682fb18b6) (w 0x21ac5df831f0642 0x8ee22780b9107a 0x91e2528c5b03c5 0x91c65a81cd02a5)) (q (w 0x1f72123c00d0016 0x10ec05282fb0a72 0x91e05c824684b7 0x96c12385850625) (w 0x58411d82d90d06 0x21411584f48477 0x2b417d8c5b13ee 0x2efc18f8321045e))) (q (q (w 0x8ec392883d10d6 0x199a056c44f0172 0x8ae3208689032e 0x29417d85390c6d) (w 0x95c562422f832e 0x193c14f86370477 0x16142bd864b0c8e 0x65c31d822f080a)) (q (w 0x8ac25280b90876 0x8ec340422f82c2 0x1a443468695053e 0x2e420285850af6) (w 0x8bc0b08683094a 0x99c2bc86948477 0x95c0f183131312 0x29417d80e70d02)))) (q (q (q (w 0x2e42bf822f0476 0x8be0b080ad094a 0xbec1da89cf0cb9 0x8bc0498653014a) (w 0x58421d80ad0456 0x29417d8c00815b 0x18bc33c83a1134e 0x2b40ab86a10d4e)) (q (w 0x584094843b08a6 0x4a668d86a8815b 0x2e4622828b03c5 0x19a40cb868a845f) (w 0x2b41cd8c6d0c86 0x66c31b40ad82c2 0x23b426f41618d02 0x36c45e886f0906))) (q (q (w 0x36e056897104da 0x8ee344818f0ed5 0xbc20aec5b302b9 0x147c3894247876a) (w 0x1d5c564875484b7 0xa362b183fa8517 0x1a4214ec51f0df1 0x78214fc713155a)) (q (w 0x129c3c142a18b46 0xb5e28d81e28553 0xa82172c0b90925 0x22b2150c21f0106) (w 0x14740f142f1825a 0xbde09f890285eb 0xc1648189231311 0x1eaa183c299057d))))))) (q (q (q (q (q (q (w 0x14743b743198862 0x2444303431f8ee6 0x1892190c6410ee6 0x2d943bd4327823e) (w 0x46415e43398c8e 0xf240a8433f82ca 0xb46168867d0922 0x29ba1a0c2990da9)) (q (w 0xc05c8585039e 0xa8c19f408d811a 0x1161b78049008a 0x9441198cd50e15) (w 0xce451080310362 0x1a6c497869c839f 0x1120e7c1cf0d56 0xc088810d07ea))) (q (q (w 0x2cb40e740458172 0x22406e8b6f03aa 0x5c02980510016 0x1141a78383011a) (w 0x2e400181110b0a 0x16c08c8830808b 0x14e05c8003021a 0x52426784f503a9)) (q (w 0x2e4001811100a6 0x5c10c820a8007 0x52426780031296 0x1140298049009e) (w 0x89c28c400394ca 0x7ec15a81fc808b 0x31e420f4053908e 0x25743df81e280b7)))) (q (q (q (w 0xb8c12b8729008a 0x2e2411080b4808b 0x350a046c70b04ae 0x2d2086c291025a) (w 0x11441340b584ae 0x26340f680950106 0x2e2438580b5057e 0x33040de4045811a)) (q (w 0x2b5c1de408d8172 0x2b8c1f783c30182 0x5d401d807505d6 0x9ac1ad407582f2) (w 0x5c2958880816b 0x3cc4c940c184aa 0x269208cc71f0223 0x1d040a4c2c90596))) (q (q (w 0x7cc25682fb039f 0x15e439e41fd89c6 0x14245ac41fd83fa 0x2b4c16582c713ee) (w 0x1c9a12ac70109c6 0x2341c9873d184a 0x25443f820d0eb6 0x23611082c9058a)) (q (w 0x23434f80f30add 0x161438f408d848a 0x2361108237011a 0x13bc0e18bd906b9) (w 0x23438d8525046f 0x7f456982550442 0x138c16582c7058a 0xb145698236811b))))) (q (q (q (q (w 0x149427182cb058e 0x8de08c869e83fb 0x25d20a4c5a70291 0x95616482cb094a) (w 0x9ae16482c71839 0xb0c1ff816b0e4d 0x1cf416482c507d2 0x7cc2c2871f0af2)) (q (w 0x1d02046c08d0e62 0x15e439e808d0292 0x2984393408d83e6 0x251c32f83930806) (w 0x61c30e80dd10ae 0x1cf404a82c51306 0x23412281d90496 0x9ae2dc826a82d7))) (q (q (w 0x1c7c0b581110d3d 0xb1c1e881868223 0x264c06e82c50a52 0x44438d81190d3e) (w 0x4460ea808d0e5a 0x9ac21c8ccf0d3d 0x9ae12a811082d7 0xf8402c802f15b9)) (q (w 0x1c040eb808d0222 0x1c02017c24504d6 0x14f4013425584aa 0x5aa013c3e100b2) (w 0x95202cc2c9058e 0x914088802f004e 0x30543654027811a 0x1cb416582c5004e)))) (q (q (q (w 0x1eec3654027811a 0x88458781fc805f 0x78a088c0270e62 0x4441c18b0f15a6) (w 0x1cb401387310a46 0x1cc4291802f011a 0xb14046872d004e 0x297c39e40278596)) (q (w 0x1cd429082b0805f 0x23636584a5004e 0xb1452f41118496 0x5ae01387350596) (w 0x1cf40b581f30e59 0x78a046c08d0222 0x1f0401641118b72 0x12cc21c81a9025a))) (q (q (w 0xb2c16182c7058a 0x162016c1d70592 0xb142dc83ef01ba 0x2d5426e40598592) (w 0xb2c163802d0e62 0x1c8c02c87010962 0x1cb428e81d50e3e 0x23412280270e6a)) (q (w 0x1cc449b87d2805b 0x164380802d0b6a 0x147416582c50e46 0x1c7c01387350e5a) (w 0xb6046809503aa 0x8da017cbd1005d 0x1cd2016c1d5005a 0xd3c1c180270192)))))) (q (q (q (q (q (w 0x1a7a016c72d005a 0x23408c89930446 0x1cb428e828880b3 0x1c0401780270e6a) (w 0x1cd439682cb058a 0xbd4396402f804e 0xacc5ca80270e6a 0xbe017808d039a)) (q (w 0xd5c1bd80590c71 0x1cb428e82c7058a 0xb438d80270e6a 0xbec3a0402d805e) (w 0x7cc2d987010b4e 0x25ac380402f805a 0x10e4391405984ae 0xb241638ab7025a))) (q (q (w 0x32416b87308193 0xbc02c80270e6a 0xb24165855b011a 0xb40f98255005e) (w 0xb2416283e8804f 0x9c18d86e6805b 0xffc2be873c805f 0xb601386e7005a)) (q (w 0x1b9c01685890e3d 0x1c7a016c727004e 0x163c39a83e9080a 0x5243a087b114be) (w 0xb2c16182c50a9a 0x166017802d0592 0x14a438d82c30bfd 0xb4396851d0e6a)))) (q (q (q (w 0x164017873d039e 0x1b9c2c3873d0e5a 0x9c373857d004e 0x13e2013c02f094a) (w 0x214057402d82a2 0x16146718288805f 0x266202cc1d5094a 0x2b54328408d940e)) (q (w 0x28ac0c981910f0a 0x7a057c7430d6a 0x259c0f540c983e2 0x35e4b380d68233) (w 0x285c0a4c96703c5 0x73e1c4875e82d7 0x75e3cb8a3d0d55 0xa3a0f5c9df0d65))) (q (q (w 0x7f605c8299178a 0x522111c33d065d 0x2b6c1be42378a56 0x95e4b3854a84ab) (w 0x259c17c852d047d 0x9ae21a87a2847f 0xdd2147c39d0291 0x99c4c442b192ce)) (q (w 0xad60f987b68567 0x1eba14fc3b5053d 0x122c3db82c39306 0x259c3b9831b0b0e) (w 0xd5c2148ba6858b 0x1d443c887af177a 0x176c20e81f2858f 0x1d8c16381ad016a))))) (q (q (q (q (w 0x123c1fc841506e2 0x1dfc41d8751091a 0x111c3eb84450f4a 0x1b1405b800d0876) (w 0x1a4407b87730f16 0x1dca05ac88f0282 0x16143b140b7915a 0x4b43d781f3016e)) (q (w 0x223c002885d1402 0x217450081e3016a 0x2de4b3888f000a 0x259c0d6ca0103c5) (w 0x1edc5fa81f2858f 0x1e943898773058e 0x3405b89831076 0x504348800510ba))) (q (q (w 0xb1616286f9111e 0x1a440cd8abb0c95 0x25400f42c78efe 0x217450089671016) (w 0x1d8c4478585000a 0x1dfc12582548593 0xb1c16483db053e 0x1442e80f70ee6)) (q (w 0x1dfc05a888f0282 0x7cc3d740b5858a 0xa7e2c287ae84ab 0xb0a05ac0b5016d) (w 0x1be205bc2b503e6 0x2d4338839f08d2 0x1dcc05b8763076a 0x345bb809c8587)))) (q (q (q (w 0x504551833b0ee6 0x59a162c0b7016a 0x1d8c14687a508ae 0x15e43d142c78ce2) (w 0x1ebc0c180c3058e 0x50455186f9058a 0x2dc3b182c30efe 0x4d418242c3816a)) (q (w 0x15e43db41358df2 0xa343a887a31306 0xc3406587a5047e 0x4d438986f90306) (w 0xb0c34880b90676 0x2d433880b70ec6 0x39c09a40cb8ee6 0x2e437c4135848a))) (q (q (w 0x32c42e8713026a 0x143b182c30d22 0x2dc05a86710ee6 0x1eda05bc29f016b) (w 0x2d405b89830b0a 0x2d40888772816b 0x259c64240b792ce 0x225c60c81e28197)) (q (w 0x2dc389814b016a 0x13d41a1411192ce 0x2400680050222 0x259c05b8713016a) (w 0x51c1a184f2816f 0x6b4004800d000a 0x12041ce411192ce 0x2c2a09ac1f30f6e)))))))) (q (q (q (q (q (q (q (w 0x192c66583950426 0x1dcc33885950322 0x4d43898255001a 0x1abc00282450222) (w 0x1ecc29f4135816e 0x3409a867d013a 0x19f209ac11104aa 0xdc59740e381c6)) (q (w 0x192c04e80e30ce2 0xad409a8063010e 0x1abc006811104aa 0x1be2071c967016e) (w 0x3332071c0e30636 0x17ec3574111801a 0xed405c86f9016e 0x1d8c09ac77301c6))) (q (q (w 0x51c1a0414b882a 0x38c21d8a0a828f 0x51c2ee87130ee6 0x52c24680b70d5e) (w 0xb7c18e89a6828f 0x51c3b187e7006a 0x3400281110296 0x123c1c38b08800b)) (q (w 0x259c0c88999155e 0x44404e8b088223 0x2e437c8037001a 0x14338864b0322) (w 0x2764b380b70d5e 0xa343d189951611 0xdc00684570f4a 0x192c0c880b90df2)))) (q (q (q (w 0x2dc35780050ce2 0x259c071809d0ec6 0x44453b848c8223 0x38c3b9809d0ec6) (w 0x2dc35780050ce2 0x3409a8cca800b 0x2b543b1409d800a 0x160068005013a)) (q (w 0x1abc00289ef02e9 0x1d8a04ec967016e 0x38e1fc84151816 0x4463578b8f12a5) (w 0x29743d188e30e25 0x44400b821f04be 0x9fc3d280e3198e 0x274273818d0c96))) (q (q (w 0x27bc3488773001a 0x259c05b86af000a 0xcd425186d6813b 0x1e64006800919d6) (w 0x3413f87a5066e 0x144f786910ee6 0x2740798763006e 0x38e3a880b70d5e)) (q (w 0x1d4407186d10c95 0x1abc00286910ee6 0x20ec071c967016e 0x1abc04e800d006e) (w 0x30ac5a74111816e 0x1abc325818d002e 0x13c429a413592ce 0x1dcc3d28bf50e26))))) (q (q (q (q (w 0x4444b383e1094a 0x143488773026a 0x27407987630b0a 0x38c66380b70d5e) (w 0x3cc01b8763082a 0x1605b86af013a 0x2764d38453091d 0x7ea071c96702e9)) (q (w 0x259c100411192ce 0x51e4b38178826b 0x5ea0a5c96702ed 0x259c127417592ce) (w 0x5e64b3825082ef 0x26f20bdc9671409 0x259c23541ad92ce 0x7ee01385f683c7))) (q (q (w 0x17ca000c0270001 0x259c50f4201804e 0x8fe4b38ade8427 0x2bca00bc967002d) (w 0x259c4eb424f804e 0x9564b3894c84a3 0xf64b380270079 0x24f212fc02704c9)) (q (w 0x9c2244265804e 0x2fe01380be853f 0x10b2161c96713f5 0x259c56242c592ce) (w 0xb264b38872858f 0x122a165c96706c1 0x259c0ff42d792ce 0xb7e4b38aa083ff)))) (q (q (q (w 0xfa0d7c027035d 0x259c4a4403f804e 0xbd64b38b7485c7 0x1e32182c96713e9) (w 0x259c25f430d92ce 0x7e4b3801e865f 0xcaa19ac96707a9 0x259c4b1432b804e)) (q (w 0x8c60138230866f 0x4e2198c9670661 0x259c0ad413992ce 0x14e4b3805282b7) (w 0x24c219cc96709e9 0x259c03a433b92ce 0x259c0644027804e 0xfe2dc803e80eb))) (q (q (w 0x4c2064c16f0ac9 0x24001413182de 0x2606481288007 0x15a064c5230291) (w 0x2e42af405782de 0x9ce1398baa8253 0xfa19ec57b0ae5 0x2e41e0403f831e)) (q (w 0xd0e13883ce867f 0x18da1a2c4ad0291 0x319416f86490976 0x32dc144434b802e) (w 0x2f440a443518d3a 0xd6e1b987a486af 0x5221aec8230291 0x211c0a44361911a)))))) (q (q (q (q (q (w 0xe0e469814886eb 0x27c21c3c7ff0291 0x13e21c4c8e90a52 0x14521c5c3930a7a) (w 0xe8651f839f8b0a 0x19b21d3c1450681 0x7921d5c647033a 0x2e4137838111ea)) (q (w 0x2b4125897e83cb 0xa9c52282bf03ca 0x211a0f2c47b18da 0x8841e043af83e6) (w 0x20c04a863c877b 0x24d45ab8cba8783 0xf0e1e0863d1306 0x147c1e7ca650c95))) (q (q (w 0x6740898c6d0786 0x29940e882f88787 0xbe61e180830416 0x87c17c82a10d19) (w 0xf0c0cc81130a52 0x2aec0158cba8543 0x349c4c186c905f3 0x24d417c43d18226)) (q (w 0x57c42742f99306 0xac3d780ab02fe 0x87c04181b90042 0xf4404181e105f2) (w 0x8608983c30542 0x2542055c0831595 0x5fe010819d0782 0x147c324821d0c95)))) (q (q (q (w 0x84055817f0a4a 0x232c4414021833a 0xa44153881b0d66 0x2234469884f0af2) (w 0x11ec106808708fa 0xa8c427417f843e 0x6e40f042a1911a 0x78615080870226)) (q (w 0x1abc17cc3970c45 0x7844508d470a3a 0x2410f817f0542 0x44c23d802108e2) (w 0x99c25c40218326 0x9d450788550d66 0x2e41cb82290062 0x1ab435186af1142))) (q (q (w 0x142408980c108e2 0x5c29585210a5a 0x2e4089826e8183 0x7ca0bfc6b70af2) (w 0x1dcc00a82931816 0x2aec4bb80dd0212 0x5fc3a880b7126a 0x5c290852d0226)) (q (w 0x57c058417f8172 0x213c0428aa5072e 0x5fc3db874d0452 0x21600b852b0a5a) (w 0xe5c1148b01109d 0x44c0428d271a56 0x30400b85210a5a 0x21623d81930042))))) (q (q (q (q (w 0x148404283cf18d9 0x44c0ce8021002e 0x21653286708043 0x25da058c5210042) (w 0x24d40588cb314ca 0x41a058c0170a42 0x4b40a289b71416 0x199c0f2801503e6)) (q (w 0x251c084866d030a 0x2c442b809112ca 0x8423d80170a56 0xac63840b18172) (w 0x2544c181871976 0x2c649a80b10057 0x216331851f0109 0x14b41f28be1030d))) (q (q (w 0x21466b8181002e 0x237c28f8976810b 0x5c532894a8183 0x1aba058c0b119ae) (w 0x5a084c64b032a 0x2ee4084411399ae 0x1902058c0b114ca 0x57e32882bb11c6)) (q (w 0x142429283c114fd 0x18b4327815f0c92 0xafc0ef81ed117a 0x21fc342415f844e) (w 0xaea0bfc5090a4a 0x1a5c0bf868f0772 0x23940af819b0d2a 0x13240b081ed03be)))) (q (q (q (w 0x89c5f38b0f057e 0x31b412e826d117a 0xb020afc0b116a2 0x10fa0afc15f044e) (w 0x14402789b90986 0x1464c1881118d6 0x192431e83c110ae 0x146c28f80170c8e)) (q (w 0x31b432585210a3a 0x5fe0af80b116a2 0x1a1442b809500a1 0x147c00b868d0d1e) (w 0x1a44290851d0a36 0x31b40af817f0336 0x58a028c0b116a2 0x62435040b19306))) (q (q (w 0x5e439c80dd01e6 0x3c11981c30352 0x7cc00784bd12a2 0x30e20afc82f10ce) (w 0x58e4158563100e 0x20920bfc0c10291 0x12f40bf86cf0a02 0x58a0bfc82f0466)) (q (w 0x132439f817f117a 0x57c10384c70af2 0x3c166860f0386 0x1b5c0ed415f848a) (w 0x58c0af839e82c7 0x57e00782cf0c1e 0x3c0af85870dd1 0x8e439b415f83e6))))))) (q (q (q (q (q (q (w 0x5fe17d815e82c7 0x60628d852502c5 0x1cfc0c4c0f31939 0x16142bc81f31026) (w 0x161c433800f105a 0x27345e24193904a 0xb7460583f9091a 0x2094079815f05b6)) (q (w 0x161c43385851026 0x64e0f98193001e 0x111c545855113d9 0x6761fc85851026) (w 0x10041df80c70e65 0x674063c5ab059e 0x15e439f85630c1e 0x6762c28813076a))) (q (q (w 0x674246843b018d 0x15e439f85630c1e 0x16144098825076a 0x1104063419d9056) (w 0xed42b1819d105a 0x16142bc88130e7e 0x1a8441588250c1e 0x57c00781f30326)) (q (w 0x2b840a440c782fe 0x5c295833882bf 0x64e063862702ff 0x3c00b852b02bd) (w 0xfba0afc0c70c4e 0x7ec41280ed076e 0x2aac309807100ee 0x75440982eb0d7e)))) (q (q (q (w 0xc6c433815f09c6 0x31c31380170326 0x64c18d886712c2 0x70c0638627002e) (w 0x70c5cb897a80e3 0x189c0c9831b10ce 0x1c438e8017018e 0xa445e24071801e)) (q (w 0x16e409f81c31892 0x3c5b386250e4a 0x80c52e882f00e2 0x1c4007871d12f6) (w 0x2c0c08c8a9280ef 0x57e144882e81db 0x64e6838b0315c1 0x189c03b852902bd))) (q (q (w 0x1c40078193018e 0x3c412807701da 0x14a455a407180e2 0xf8c28f826a80ef) (w 0x3b61ef86f8818f 0x57e3a3851f0ee5 0x19720c9c32d0d39 0x676148829905ee)) (q (w 0x840edc33903a9 0x25cc08a81788043 0x67411741158466 0x346c32a81d5094a) (w 0x199c05c803108e2 0x31b20cec47b0042 0xce2090c47b0242 0x84090824100a2))))) (q (q (q (q (w 0x19a2010c1d5033a 0x2eec29d41218126 0x4144b2882c833b 0x1dfa0f0cbbb126a) (w 0x1c2c3be804501be 0x268c08a81d481bf 0x5f404780170b0a 0x5140a1870b105a)) (q (w 0x2eec09080b90062 0x37a08ac021033a 0x12c0ce864317de 0x309c00b8185009a) (w 0x1d2408a8183020a 0x12c5b7802103c2 0x4540c18185020a 0x2754416404b8042))) (q (q (w 0x11cc138899d1746 0x190c2398c3a809b 0x484025868b032e 0x2aec02c40df8042) (w 0x13438580df020a 0x12c34581970c86 0x1c62025c0210242 0x89419f404d835a)) (q (w 0x252c0a440598af6 0x18dc0cb868081bf 0x4562e78148820b 0x269a0bec585108d) (w 0x1a341c982fd1666 0x1a0c34286910d1e 0x58c044817c833b 0x269a0bec52d0a42)))) (q (q (q (w 0x192c3f98393118e 0x5f40ce81970c7a 0x1484284852b02c6 0x5f60f883db0a5a) (w 0xf3449d883709b5 0x202451784110826 0x65c348419d8726 0x71413241e18c96)) (q (w 0x76a0f2cc831892 0x12c010812102fa 0x65c34b405980b2 0xe4c486417d8ca2) (w 0x193a0edc34f033a 0x1cfa103c695032e 0x5aa112c3db152a 0x16140ea8bef0b66))) (q (q (w 0x340038071059e 0x2d9c0e687030016 0xcd2117c059002e 0xcfc11081e11726) (w 0x2b40be857b040e 0x73466b810503aa 0x840908059002e 0x2b6025848d0876)) (q (w 0x8ac120c8e30669 0xef40be81e103aa 0x81c0e68105013a 0x48405c8cd70826) (w 0x5c11780ad0042 0x2b204ec04b00b2 0x176c0a4410587e6 0x752115c7e5040f)))))) (q (q (q (q (q (w 0x104c208840b082e 0x1a3a0e6c1cd0456 0x94427f8649032e 0x7340be833f0406) (w 0x1f3c1a381e1020a 0x266445c809d0732 0x335c056840b0826 0x5c02580210242)) (q (w 0x82a025c22f00b2 0x325c10f808303be 0x12e02c80170096 0x16610f857b067d) (w 0x27635081910c75 0x12c02c8cd70c5d 0x41613786b6815b 0x5da0bec5850ef5))) (q (q (w 0x268c0bc41979346 0x148435b877e839b 0xae415387670292 0x2b400b802115ee) (w 0x5f6295817c83c3 0x2e419c81f3032d 0x3840f0825d02fa 0x48405c80310d52)) (q (w 0x2b400b804b0042 0x14b4290816281c3 0x38456a81d50672 0xce2070c0ad002e) (w 0x1cdc0cbc1d50a42 0x65c3bf41e195aa 0x84070822903c2 0x281a070c0ad002e)))) (q (q (q (w 0x1a842088999098a 0x177c0ab81d483c3 0x5a0abc1e1091a 0x12320cbc0ad032e) (w 0xc8c640408d811a 0x139c11483a5134e 0x62c341808d032e 0x484070800902ae)) (q (w 0x31ea004c04b0042 0xa4414c81ff1106 0x15ec41f8bdf013e 0xf8440e8847015e) (w 0x1154557858508ae 0x2e421d81d515fe 0x48404e8089108a 0x24238862f0042))) (q (q (w 0x23602580ad002e 0x210405785ab115d 0x2240468a2f01be 0x243178471013a) (w 0x48402580ad002e 0xc3431340098042 0xc0bb809900e2 0x9741fb80dd0202)) (q (w 0xc743f388c909aa 0x2bfc0ea85850622 0x12342488089018a 0x299439b4021882a) (w 0x16ac5f787331812 0x1c940ea80710ac6 0x3416782250e86 0x115c01080070016))))) (q (q (q (q (w 0x8620a848d0876 0x12e34b83350d21 0xf8441f8ad1051d 0x190432888e30c6e) (w 0x1614025818d0c9e 0x36c2e384c50af6 0x240108415091a 0x74a010c0b90062)) (q (w 0x842bd8b0d0b0a 0x860ea84a50012 0xe942c28cc70561 0x10540ea84a50922) (w 0x860048021011b 0x2c440c9844d03a9 0x9b4359839b1a1a 0x19e401086a90012))) (q (q (w 0x5e204ccb15165a 0x2964385409d8352 0x4c4481409f8d16 0x264148809f0326) (w 0x8414b80b90062 0x2660ea8b1d165a 0x2c006811f0d41 0xc193409f800e)) (q (w 0x264371800901f2 0xa8c37140038042 0x26466b86e2815b 0x79c18340af8042) (w 0x2ffc4c340df82aa 0xc9c06780610236 0x5a40b6804701be 0x8404c86e30012)))) (q (q (q (w 0x524028817c80c3 0xa9c41180af002e 0x26437180610532 0x7bc19e40618042) (w 0xc5c153843302ca 0xd4170841908ba 0x8404c86e30012 0x25a01ac00300c2)) (q (w 0xafa04bc7b51452 0x2be0108099015a 0x1c2c00b815d03a9 0x5945c8877f0432) (w 0x27c092840f069a 0x89c05686e300c2 0x240018035015e 0x1d5a067c0210132))) (q (q (w 0x75425281ad03c6 0x1444368109012e 0x5940578227019e 0x24ec18182f3069a) (w 0x2b420c840f0f66 0xd4091812504da 0x27c37180090006 0xe03080210132)) (q (w 0x79c0b281fd02a9 0x8404c86e30546 0x1b8c15182bf0006 0x522001c0210132) (w 0x2994371403580a2 0x25e010809900c3 0x1e1432881950d69 0x16ec49983ac815f))))))))) (q (q (q (q (q (q (q (q (w 0x33e04c80510292 0x33c251891d0205 0x2b60108099015a 0x33e1a088dd1085) (w 0x16143bd85170c85 0x26405c80310d52 0x22dc01080970efe 0x45204bc021015a)) (q (w 0x25c02880cf032a 0x26405680af0dc6 0x1b8c09980030042 0x8404c80ad015e) (w 0x75406d88428007 0x5c29581ac8043 0x2a4403882b70412 0x86400b409784da))) (q (q (w 0xafc10889190133 0x18c4158627012e 0x25e05c81bd0062 0x864449835f002d) (w 0x2e415f8bc50422 0x5c3db821a815b 0x77c10488e509f6 0x267405682b703da)) (q (w 0x161425181bd012e 0x2034405804900c6 0x840ea883104da 0x2405c80310006) (w 0xd7c1088ace8043 0x2e4496812715ca 0x2594406804900c6 0x202c047801701fe)))) (q (q (q (w 0xa1a024c4a30b0a 0x203402483b3052e 0x2400181d50042 0x261e383548007) (w 0x25da010c21106bd 0x246400b4005800a 0x4b40d5404980c6 0x1f9417d83d6812f)) (q (w 0x60c07b8608815b 0x50c0a08a92815f 0xd2057cc0d015e 0x95a067c0ad165a) (w 0x1e640f1874f0d92 0x150c0cd8649015a 0x11c53180cf0d1e 0x150c03d8185030e))) (q (q (w 0x664337819b0c92 0x5a023c0cf0d1e 0x3dc55d82ad070e 0x2b460680471526) (w 0x66c32481990cde 0x11e067868f0a86 0x2c8c55d811d005d 0x1ffc11486b7072e)) (q (w 0x54a017c01711da 0xab452e80d901ee 0xbe0178cb5043e 0x1dc4221804707a5) (w 0xf5c59287e480f7 0xbe057802f0292 0xe143cc88bd18f1 0x1924023835906fa))))) (q (q (q (q (w 0x15ac3a740af805e 0x5c42b8920819f 0x1d8206ccc4d142e 0x3642c2857913d6) (w 0x1f940a480b9015e 0x241fb40af84e2 0x5345498029003a 0x202c07f880d03aa)) (q (w 0x117c3ce83ff0ec2 0x1a3a004c3f91122 0x1c440c1814500f6 0x1d3c1bc80fb015e) (w 0x76017864910ae 0x22445498877019d 0x2bc3888009003a 0x260178649008e))) (q (q (w 0x1e7c5878cff0e21 0x2435680b90dee 0x5c45e8cd70d1e 0xd142c28c4d073a) (w 0xa611b8016803b 0x16a00ec01d03a9 0xbe3b8804705f6 0xffc3ce8bfd1465)) (q (w 0x743b08047005e 0x2435680b90dee 0x3cc0238d390ee2 0x2e437b801d0ec2) (w 0x263b880090d5a 0x5e200ecab106d9 0x2f740bc40138026 0x522017c14700c6)))) (q (q (q (w 0x1741be407b815a 0x1e6403d834f14ca 0x2ba202ec04706e6 0x29f448989bf1702) (w 0x1743a782c50d5a 0x19bc05c86f70ec2 0xd2202ec7710012 0x8841c085470956)) (q (w 0xe140d787990a5e 0x10f41538c970c92 0x7c4399878918f2 0xdf41b8874f0ee2) (w 0x11c1ac807b008e 0x2bc2b4868e815f 0x1ea057c771008e 0x174057834f09b2))) (q (q (w 0x19bc204829a80bb 0x11ec02e80090c56 0x5242bc8c4c80bb 0x17602e8017153e) (w 0x1024023897f00b5 0x24337805d0f3a 0x1dc202dc7710d1e 0x1e7420480470ad2)) (q (w 0x24337805b00ba 0x16e08580168013 0x52202ec43b07b1 0x2f940bd407b8fca) (w 0x2e401c869b0dca 0x33e0318146815f 0x1c2c06cc4670e11 0x91c2fc823081b7)))))) (q (q (q (q (q (w 0xdf41ac856d0612 0x38610c898481bf 0x3de3bd8a410edd 0x802070c0b901c1) (w 0x180a07cc231027a 0x1daa07dc1b503f6 0x3cc06d40ff8f86 0x1c245948d2881b7)) (q (w 0x42624481488203 0x3416780710a05 0x4560fa81488217 0x1d3208dc5230ded) (w 0xcac237411d83c6 0x2c6c09c867b0262 0x150208fc4a5076a 0x147437a41219652))) (q (q (w 0xfc33f41238df2 0x1bcc35c86f10dca 0x145407180f31472 0x48c0a441258262) (w 0x218c25087548247 0x4e640f81ea8267 0x188206bc5ad01ad 0x1d1a09ec49d0002)) (q (w 0xfc377414385d2 0x1bcc35c86e50cfe 0xce40f9403f8de2 0x3cc0ea8514828b) (w 0x29020aac0e3029b 0x2afa0abc70b1652 0x18c0ba415d8c66 0x5a62c28b2882cb)))) (q (q (q (w 0x14520b6c13f0741 0xf8c4d8417d93be 0x65e25d80168317 0xa7a0ccc4850291) (w 0xa7437541ab880e 0x128409987a2835f 0x6d613b81788267 0x145208dc11b0de9)) (q (w 0x75451c41bd882a 0x786564851483a7 0xb9c1f3816506d9 0x7ae512814883cf) (w 0xbac03b842f07dd 0x1bac4ec821280ef 0x25a438c41ed8c6a 0x7743b441ef8e12))) (q (q (w 0x2b520eecd3112be 0x7f62ca83430e4a 0x3ee0df819f01f5 0x67e1ac8a410d99) (w 0x2e220dfccd70cf5 0x3ec0bc41ff8012 0x3ee1198989026e 0x345a100c2a3192d)) (q (w 0x5e2101c1490172 0x84e3f6820983f2 0x4c51f813b01f5 0x147c3bf40138fda) (w 0x96c38240fb8e92 0x290424186fe8433 0x2e428988710dde 0x6243d1421b88f6))))) (q (q (q (q (w 0x3cc00941898ee6 0x86c0c485210466 0x51425585850a2a 0x11ec06d85148027) (w 0x1c6206dc0b90dca 0x161406d41898a66 0x7cc23d801302d2 0x110445e86fe8027)) (q (w 0x1bbc4ec83b514f6 0x4c206dc5150172 0x3cc414821b99ae 0x8cc0798212845f) (w 0x4c06d822f002e 0x84e28a81450bb2 0x3cc109816901b1 0x5142ec851501b6))) (q (q (w 0x1de2009c01308f6 0x3663bb8667122a 0x4e0f985850025 0x36e14181f702f1) (w 0x84e1c980c50b95 0x19fc32d88e310f1 0x161402f8515015e 0x1b9437e86f10dde)) (q (w 0x199a02fc0b90dd2 0x270c34480e50566 0x1dac057c72501e6 0xe7c117cb3d0eee) (w 0x8c60b7801300be 0x1b4a122c0e50595 0x4c42b08719054e 0x19740bd83fb051a)))) (q (q (q (w 0x161428a80f3048a 0x8c438187170e16 0x7cc0b7801300be 0x6bc0b6815e80bf) (w 0x8640a2805f0172 0x1a2a0bdc05f028a 0x1daa118c78511c6 0x4c05c86f102da)) (q (w 0x238c51886fe8027 0x2e403e867f0dd2 0x2e402186fd0dde 0x4e009817b028a) (w 0x5c0a38063181d 0x3cc59e8a370b42 0x4c0bd805f028a 0x335c1654013873e))) (q (q (w 0xe7c05c86e501e6 0x4c382852d002e 0x15e40f9805f028a 0x10e56d8c0a8027) (w 0x19f432581910ce1 0xf6421d80431616 0x148438987370ee6 0x2e401880f30672)) (q (w 0x5c0098003014a 0x8240ba404386ae 0x3b42ee805f81e6 0xc05280430a42) (w 0x5c05c80130062 0x2940e48a508087 0x2e401882330006 0x1c2c437818880fb))))))) (q (q (q (q (q (q (w 0x1c5c38481690e26 0x10c009833900fa 0x2944136824880fb 0x10c009807d02d3) (w 0x5b6043825280fb 0x20ec072818d0095 0x5bc39288af0c82 0xc2fe80a482f7)) (q (w 0x17424641898062 0xc052805d8312 0x39434041c98172 0x18dc0c8818d0cba) (w 0x7240bd41918e06 0x1f4021816d0322 0x1c9404040438026 0x10a03ec131027e))) (q (q (w 0x5ee18780438af2 0x1c4c38584a503c5 0x5ee021817b0e0a 0xb5438b886f0099) (w 0x5ec00b801302d2 0x282c23f8c0a809b 0x3cc09f8003014a 0xc05280b90062)) (q (w 0x13410c80fb02be 0xea2026c0430026 0x57a0b4c48f13ca 0x2e400180a500ba) (w 0x4c021804d05aa 0x63466b8680809b 0x13410c833880bb 0x11c47840438086)))) (q (q (q (w 0xdfc15c40478a12 0x2624054825d03ee 0x16cc00180a501e6 0xbe2026c0b90062) (w 0xb54023817b8452 0x17a0c6c0130086 0xc052805101fe 0xb5405c80310466)) (q (w 0x13202fc0170026 0x17c114818d11ae 0xb540b780170a5a 0x2942026c0130086) (w 0xc4079804d1aca 0x4c00180a50172 0x3cc6058708809b 0x159c05280b90062))) (q (q (w 0x1360098003009a 0x14b400b82210341 0x301c072868880bf 0x8a46058779115e) (w 0x20242ff80fd07f2 0xc05280f302de 0x3fe05c80310466 0x16cc05481f70505)) (q (w 0x2bfc30640a98466 0x62440e848d1462 0x17c11c80ff0e8e 0xc4079816f05aa) (w 0x4c00180a50172 0x47a02fc04d0086 0x1c1457f871905da 0x202440e848d1462))))) (q (q (q (q (w 0x302c1f783f90616 0x2e401880f30956 0x1c241da870d0e06 0x29402f8043009a) (w 0x3f2009c0130006 0x10e38181910452 0x32f2026c5b703fd 0x4c0f9405f84ba)) (q (w 0x47e1fc8cc68027 0x1bd2004c0090ef9 0x85413240c98192 0x134009828e8313) (w 0x153c1e283ba831b 0xa4415e41a18aa6 0x4c070818c83c7 0x7fe009801f03ef))) (q (q (w 0x82613b818909c9 0x4fc0e9c0b903a5 0x5e40398208842b 0x24443b68215028e) (w 0x4fc09d87c90bba 0x4f2104c0130172 0x244409a413d834a 0x29a4512413582e6)) (q (w 0x9e413d8135034b 0x16cc0a641358b72 0x2e409a80e303fe 0x4c0fb87b7002e) (w 0x2e40ff8d1703fe 0x6c40da8960826b 0xc05280f302e2 0x312402f8176836b)))) (q (q (q (w 0x82c10681c30352 0x7dc0d2801680bf 0xc05280f30026 0x9e409a80b90062) (w 0x4c07041a583fe 0x2e4009832083ef 0x16e40fb80170bb2 0x1dba106c18d03fe)) (q (w 0xe4400e42158026 0x8ec27e82a704c2 0x1e46a2897b1046 0x3cc106817500c6) (w 0x2e40188003014a 0x7dc00b81a517a2 0x4d40ff85b30b72 0x335c474401d831a))) (q (q (w 0x93c30d81a1092e 0x5bc07980ef037e 0x4fc09782330026 0xbe119802f026e) (w 0x6ac1e941358012 0x43ca846306b2 0x1942bd8cd706e2 0x1e1c36186470eb6)) (q (w 0x18c1448523142e 0x3a407785150296 0x2409a882901e6 0x4c05c801d0442) (w 0x2400980b90192 0x19610d81548003 0x2e40ea8cd70249 0xe5c3ad40018002)))))) (q (q (q (q (q (w 0x52c0318289142e 0x4c05c8221005e 0xbe00980b90192 0x3261cb80870eb5) (w 0x19410080b9007d 0x2400e8001005e 0xe22000c009032e 0xbe009816f19ae)) (q (w 0x201fc2a7022d 0x1f1c105406583ee 0x884119814b00c6 0x49629587c8822f) (w 0x29940eb4135802e 0x8cc0b782890a56 0x741f081dd002e 0x52e009800100ca))) (q (q (w 0x244432083f1095d 0x19c09e87c911ae 0x5bc05c814700e6 0x4944c584e30026) (w 0x5c09f813b026e 0x1940a5814d0026 0x534071801d0002 0x2e44ec81258296)) (q (w 0xb7c0bd8634826f 0x49409b83370dd6 0x2e40008065002e 0x4d40a44001803a) (w 0x4bc3458cd700cb 0x1bc2092c0010026 0x7400080b9022e 0x9746704117824a)))) (q (q (q (w 0xb7c4b9868b0c86 0x268c3c28c83052a 0x49408b801703ba 0x741f082330206) (w 0x4c00080b90de2 0x2e40aa86f0822f 0x608b81250002 0x52415f82a308c5)) (q (w 0x65c009801d0442 0x32401741178012 0x2e4110814900a2 0xbc09a82d4805f) (w 0x7dc08b402f8026 0xa22064c001031e 0xbc06480170152 0xc400180a5003a))) (q (q (w 0x1992017c0010172 0x65c00980b90442 0x192054c01d0012 0x19600980a901c2) (w 0x70415c829103c9 0xbd40bb813d04ba 0x1d343a58b6d0452 0x2302064c0b9108a)) (q (w 0xdb405983150066 0x191c114839718fa 0x69a019c0031142 0x704257825f0952) (w 0x5dc09e81a3045a 0xcc0d882f502f2 0x1e4039806d0192 0x3cc0b7895300c6))))) (q (q (q (q (w 0x2e40188003014a 0x14ac0b2803280f3 0x5c0328079108e 0xbc05484e301c2) (w 0x74009816f032a 0xc400180a501e6 0x1e2017c0b90002 0x7344a9823300ce)) (q (w 0x19407080170a56 0xbc3bd810309c6 0xc052803101e6 0x7400980b90002) (w 0x208c01f81308003 0xbe000801d009a 0x16cc01781d301c5 0x345a017c0010b72))) (q (q (w 0x4c05c8a2514d2 0x16cc13c81d3002e 0x16cc0e940338b72 0x3546a2403f8b72) (w 0xcc01f80e280cb 0x2017c001005e 0x4c69740338796 0x74000804d17a2)) (q (w 0x9e45348214807f 0x29407980010b72 0x2e401780310006 0x19203cc03f002e) (w 0xc400180a501e6 0xfc00b80b9005e 0x26a01fc0790002 0xfc41185cf0a16)))) (q (q (q (w 0x134019802f032a 0x2fa000c01d0002 0xb1c38b401d8486 0x5e400e8176805f) (w 0x7601d81b100e6 0xce00080130229 0x258402081fb0395 0xcdc07480ef02e6)) (q (w 0x335c182403b802e 0x1c3c0a4852b002e 0x15201fc0010026 0xfc031875b06e2) (w 0x3504110870b19ae 0x1c3c0a4852b002e 0x405c80330026 0x64c66b80288067))) (q (q (w 0x4c387816f0066 0x1294019c0010e16 0xcc0fb80ac807f 0x401f84368083) (w 0x38c00e8146807f 0x1c3c00b84a5003b 0x1b940208033007e 0xce00980010172)) (q (w 0x64c0ca8b2d0c6d 0x40b7870b0066 0xce17f80d28003 0x2f1c16883f71752) (w 0x39433e808d082a 0x3cc01b85151076 0x1b94381800101ba 0x204017403f8172)))))))) (q (q (q (q (q (q (w 0x1c0c000803f0596 0xea017c0130e1e 0x1c3c35d84e303ee 0xee05c86e50026) (w 0x262c020c0e1002d 0x4c01787050076 0x255c13383a2805f 0x754411883b0cba)) (q (w 0x1c5c26580b90dca 0xbc252870f17a2 0x438180130e26 0x197413f882280ab) (w 0x6c46478b4116e2 0x15438281f7002e 0x1c3c3728713005e 0x400980b90e06))) (q (q (w 0x54401983f6805f 0x1234168890f071a 0x14540b684150922 0x37400080f3006e) (w 0x4c05c81230067 0x4c4392808880ab 0x38c03cc001027e 0x8ba046c02f00aa)) (q (w 0x38a04dc00108f6 0x23428a809b00fa 0x43c02a802f0002 0xba02ac0b900aa) (w 0x4c02a87b70512 0xbc10480e280ab 0x2360fb801700aa 0x564008806d0445)))) (q (q (q (w 0xa5415784790176 0x19f443d843b19b6 0x19fc35c86e9069e 0x276405380b90072) (w 0x5bc05c814d0dde 0x15401784e30002 0xb2a008c1f7002e 0x2e4008808d0072)) (q (w 0xb5401740118002 0x15600980110f5e 0x1bc37e813d14bd 0x3c407582af0496) (w 0x1bac0ea851505d6 0x53437a86f90dde 0xbc27180b900aa 0x33f2037c0130022))) (q (q (w 0x6a410781c303c6 0x8cc4c4817904ba 0x1452046c14700c6 0x1c943608ad5004e) (w 0xd0c09887c911ae 0x4c0b780e31426 0x1bc02a80278002 0xb2a008c02f0022)) (q (w 0x16e40e988231082 0x401780110b66 0x8e404482ca8023 0xbe01f8001069e) (w 0x17fc38b828d1a69 0xd3c11c81310102 0x38c05c86e50002 0x327c32e802f0a2a))))) (q (q (q (q (w 0xd3c11c83931272 0x4c1f080110002 0x253c560402f807e 0x5c37f8221052a) (w 0x19fc0a4852b0626 0x1e4044863f0dea 0x2e40b78281006e 0xe4c64f802f0026)) (q (w 0x4008834f0472 0x1ddc0578514807f 0x4fc4ec807d00f2 0x38a02ac0010172) (w 0x24e40178055007e 0xbe008801307c2 0xef410880490a7d 0x2e404084b5091e))) (q (q (w 0xfe1a782390726 0x2e409889d90f92 0x29c07180010026 0xbc00c8393193e) (w 0x4008834f0472 0x1452017c0b902de 0x11b4062863700b2 0x262c00b82cb0586)) (q (w 0x1c3c38287090076 0x4401780130002 0x12441c58ba48077 0x12601b84150af6) (w 0x12401d80c514d9 0x4c000801107c2 0x24c0fe82ca80ab 0xf84000804900aa)))) (q (q (q (w 0xec008802f0026 0x51c66180168093 0x1454079808d01c6 0xec017816f0092) (w 0x1bac06b86fe8093 0x2e401d80490dea 0xbc00983e106c6 0x2c085403b8022)) (q (w 0xf8401d8049800e 0x34413e403b8026 0xb0c00b86370442 0x1c140a6801d0596) (w 0x15600980010e1e 0x4402a814d004d 0xb8a013c03b005e 0x440ea8515019a))) (q (q (w 0xbc00089d90076 0x122013c0b9004e 0x9e013802f85a6 0x9c00888bd1045) (w 0x64408f8c0a8023 0x9e00180a50e12 0x9c0a481c9063d 0x29407980010026)) (q (w 0x2e400880310006 0x1c12013c0130562 0xee387870908da 0x4400080ff0085) (w 0x15642380408093 0x9c02480598292 0x95438b40278026 0x327c47d81b10cba)))))) (q (q (q (q (w 0x5b41ca801714f2 0x294000870f0322 0x2e400880030062 0x39459040498026) (w 0x1be0b788af0c82 0x28540f381b50edd 0x10ec19283ed07d6 0x331c5858afd07f2)) (q (w 0xc05280f3072a 0xf203cc0b90062 0x4f412181890382 0x249c17a817702f2) (w 0x30ac32386450c62 0x254c036807300ce 0x5c03c806f027e 0x3cc271816f01c2))) (q (q (w 0xc05c8031014a 0x1b607087b6807b 0x440138049007a 0x22ba013c0130002) (w 0x8a421d8325142a 0x10c2478afd193e 0xe4c00c880901fa 0x4009816f004e)) (q (w 0xac200cc0110006 0x18da013c0190026 0x6d4384403d80ba 0x254c3e488d700ee) (w 0x3340fb8017108a 0x40b78019004e 0xc05280f30026 0xbc05c80110062)))) (q (q (q (w 0x345441d80648033 0x7dc00b81b104aa 0x208c5e988410262 0x3cc0008013144a) (w 0x440188003014a 0x341a008c0190172 0x44003800b001a 0x1f9414740118032)) (q (w 0xdc07981bc8033 0x534019834a804f 0x1ea019c01101c6 0x44009839d0022) (w 0x31405c81048087 0x224109404984e6 0xd0c4a2405d84e6 0x1960b78821028e))) (w 0x5c43e4807711ad 0x1be00180a502de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033909279),(1,1761313),(2,72543850833281343355224119),(4,15705309290),(8,15772106783),(9,15503671327),(10,14362787926),(11,1425454),(12,131957100691642),(14,282281460936991815748733362198),(15,131956831797370),(16,70730646787499311241748494),(18,64685132191654785854931088),(19,1013429216861216791),(20,11677941863),(21,113811198828682),(22,71335294344914989869572290),(23,1925315),(24,12214255649),(25,62568774002401064803098650),(26,79173025275937),(27,1013393482733314071),(28,123707273224246),(29,69520835524132304329326614),(30,6862977004523472822303),(31,72846082598946021804138551),(32,15772467246),(33,16107651103),(34,8892384608998594437216),(35,1053965469784858657),(36,1085491218274820241),(37,9298276037809067155484),(38,1053965470590263355),(40,79172287078433),(41,69520835506133846121111594),(42,129208052990063),(43,68008977255345157205909527),(44,129208052990074),(45,13020651566),(46,8892384609549759824029),(47,435807789572486785318221201430),(48,1085490666102980641),(50,510087517951488222655685058582),(54,131957167800431),(55,569514684613583720986160881686),(56,94018043199622),(58,131956831371311),(61,15704997998),(63,1135009372893462582),(66,7600774717030280323096),(68,1013428127551471773),(75,851265549442179127),(76,1450030),(78,91812912316438),(79,1008913529519079457),(80,529893348768790960947879149655),(82,14362001441),(85,96218408804497),(86,1917051),(88,8671010159968610672778),(90,1080951331609247855),(91,131952066846832),(92,183),(94,100067303481398),(96,8855364977177434046575),(98,1085491218274820249),(99,76171477301759366063349871),(101,4464575984431777832985),(102,132506252230801),(103,78617229123606),(105,66801010747487710352638086),(106,355810211166109718),(108,76171476905392569733300279),(109,302090919454090619203161899030),(111,2332729674414680884921992781348896),(112,15772467375),(113,17594266632214),(114,1013423728632242329),(118,8855274924974552252467),(123,8486511148949247295520),(124,145657470359732989718342727961833950560262),(125,1080987069696565344),(126,1085491219147538608),(128,623996741465752983161218220064),(129,15705309280),(131,8264979098125117898785),(132,837756399827927070),(134,6973567384881843363887),(136,495422350444281894),(137,1286190),(140,7181393999),(141,1053968768856612918),(142,8486430082507425497185),(144,614090803299830722704764780576),(145,1080990366620926006),(147,171),(148,963857741633405062),(149,4888645093211510583189242364878991),(152,102265050619931),(153,74962256181057245143556128),(156,614090802635495674542060470302),(158,4206335084793312657414),(161,138552290533454),(162,1892462),(163,17594266599438),(164,999534),(167,435807788834585497722472038455),(171,614085967227491237387712282656),(173,1080950780175179806),(174,1053963822799904966),(175,131955220668506),(176,6862891436133170233377),(177,123708145270862),(179,120956816408724),(180,8855450586256848289936),(181,128658297176186),(188,30239925518358),(189,132506923425937),(190,963836847220981792),(191,11677884519),(192,123708145262699),(197,5111781300643629366616813065429047),(204,138550948290670),(206,1085491219684516034),(207,8855364965629810114592),(214,68727597850734),(215,1080977172481302582),(217,16443531378),(219,139104127525035),(231,8486511197880870289497),(234,1761394),(236,8671005642625087955083),(237,132506252402895),(240,7895769480028073189408),(244,138555109105784),(245,126456320344166),(246,62266542718683123093340191),(247,9297996736011988058144),(249,1892466),(250,1080990366889271354),(257,12483149878),(258,544983388365709337),(259,131957100494970),(268,1080977172749738042),(270,132506923163814),(274,14430003320),(277,131957100495034),(280,623989485401659227563595882555),(282,138550679814198),(283,8188125231),(286,309521886154502435021900972058),(287,409875396927135769),(288,614065412204744604099581534267),(293,2039922),(294,1139547610023477393),(298,544983387358937113),(300,8671005660219421343883),(305,76170812691986132691968014),(308,579403091104753956401936293947),(313,1121528813467484317),(314,1139543212648169648),(319,1139534413803233425),(320,963870386419859479),(322,75264524660117768198791362),(324,8188182587),(325,623996740801143223123798769696),(326,4612231017210057252889),(329,8855401009271242760281),(340,1135043460572577885),(341,8855364976076176875535),(346,131953073209455),(355,67078330392679),(356,508933149326360590),(362,7718420539),(363,7718420571),(369,62266394973562410019053594),(370,103366643761267),(376,5719040165232593559639),(378,391845606865551379),(381,2072763),(384,1058472919918043271),(396,9298276029016866521177),(407,8188207151),(408,614087780985137541250898649135),(409,1062978718568669323),(412,942190),(413,4058765613814977445902),(418,15704416366),(424,1053944577990180894),(427,2039918),(428,53332220182560),(429,76171181631376704605380640),(430,16912957550),(432,1080977170870779934),(433,1139543212648317134),(437,9187491980130221498512),(442,126457662619695),(448,16980582641),(449,1035941174597074974),(455,68727060521007),(461,2072721),(462,131957100691567),(467,12550660253),(469,8486186900221437157409),(470,138549069307934),(471,113257348980783),(472,4243233078744281899050),(473,102265051635847),(485,123157785567328),(486,8892375600152152965314),(489,53332488618016),(496,15436898419),(498,87421711663243),(509,544999332425162777),(518,1058459725174530187),(527,436899747497443360),(533,1080987069696835665),(538,9298239943588489093232),(549,3837386685927263756335),(550,4612231017210728374301),(563,4243188036150737166358),(570,463918595744325646),(574,927828392308236318),(577,139104865837171),(580,837756400364838942),(588,67706708771809631222054944),(591,436896997979717657),(592,544988887400505376),(594,1007731),(598,15704481907),(603,71335294376443485124878506),(605,67077390426159),(610,1013431425616298014),(617,9298167905234562252832),(619,72846451641941928290361510),(622,70730646882074903283318943),(624,96217938903175),(629,114905475416096),(630,1053955574985515066),(636,1062978719844016334),(643,118209245339783),(644,11677851755),(650,1753174),(667,579425458483194323611368767535),(671,1013431426153570446),(680,680106771759169623),(682,100063276548150),(683,119309226369078),(684,1080992565912526906),(712,1049465718582927530),(720,128656685785178),(743,102264246067216),(746,1117025214175879373),(749,131957100494959),(767,1139543211977072834),(768,96217939001483),(773,1058470171138973835),(776,4280162600086766542898),(779,129207784169611),(780,1139547610023592130),(783,11745321099),(787,1035908187906162790),(791,711654513233231905),(821,62569253788949747051257990),(863,3800470679781707800623),(876,4868238862096144954431697330757649),(983,131956832059503),(987,131956831797359),(989,4058747620858488348719),(990,9150621011629736509529),(1000,9298194941127722131495),(1010,15704998011),(1013,1135033562417815654),(1016,138553901146214),(1019,544997684231585830),(1021,118211392823431),(1023,128656685785135),(1028,132506252411087),(1032,113811198828698),(1038,132506252411081),(1041,16912957563),(1042,80273610948698),(1045,1134987379708313724),(1046,1008886590141939808),(1047,837749804301860922),(1050,1139534415280070850),(1052,1139547610023583938),(1053,1139534414675984537),(1055,237),(1056,16980385949),(1058,927828394320977935),(1059,126457662529583),(1062,1117015867252736089),(1064,15101239504),(1066,9298275992726473170974),(1067,113810125037703),(1079,2072751),(1080,9150593984536427307062),(1083,113812004135051),(1094,1080977170870689822),(1096,102815008759955),(1105,10671538315),(1108,68010231755555856700014646),(1111,711652313672663073),(1116,1013423729370587295),(1118,2072817),(1121,8301989710653403234502),(1127,1080992564033478686),(1129,1035941174596984862),(1130,1053955573106466846),(1137,4612231017210325721117),(1141,4169428079254035619857),(1142,131957100232815),(1145,138553498763357),(1149,1121520016233693378),(1151,9150598488137800417432),(1152,4243233078744281964594),(1159,118761685803158),(1160,1035927975893524519),(1164,463901001410535438),(1173,7651246166),(1178,113810125070475),(1181,121510599155912),(1184,7651115062),(1187,114363102060679),(1189,131955220668463),(1192,11745411214),(1193,247715023680618510),(1197,9335065929424584671426),(1202,113810125013127),(1209,517946396499173414),(1211,1080944184179867760),(1213,13893132430),(1215,139104865198232),(1216,9150670557827942711496),(1217,113811198828691),(1223,8486322025257252348046),(1229,1117021364273741935),(1236,1135009372893569078),(1238,1135035762783256687),(1241,16175079631),(1245,508960090112655377),(1263,544988887064903712),(1280,131953878589552),(1281,96218677125262),(1291,128658297176175),(1292,1013429226861772953),(1298,126456320450662),(1300,114363102093451),(1304,1139543211977146562),(1311,391843406298734618),(1312,563003285842886688),(1313,1058442130840871051),(1320,1507503),(1330,1974429),(1337,2072669),(1340,8671005660219488985293),(1343,1433742),(1344,1139543212648308937),(1352,1116972981198831736),(1357,562999985160208413),(1364,594278926414552331282430550159),(1366,436899197137412125),(1373,113810125013137),(1379,4612231007314720849945),(1380,4612231007314721300512),(1389,9150666047630171045977),(1392,15705071739),(1394,1058470171071824010),(1398,129204361502862),(1406,8486479672687237652682),(1411,3800385095994014294027),(1414,132506252288153),(1415,1974459),(1434,9335137998014409965762),(1436,127008626122806),(1437,113812742332555),(1441,16174940305),(1442,1080981022584717456),(1459,113812541137055),(1470,1135020362305347662),(1477,96217938993287),(1478,1040445877024710791),(1481,4612231017210392829981),(1488,138548934877277),(1492,138553566240924),(1493,1121528813467697346),(1494,138548666654744),(1499,8486322025807343861919),(1501,118208171581587),(1502,8855473096552094556231),(1506,1540267),(1507,1135030815652741276),(1508,96768768532615),(1509,138551552852091),(1510,8634112156672665083962),(1512,2039931),(1513,12483256440),(1517,1139544862318485692),(1519,16644538520),(1521,1135009371282956318),(1522,86871888060443),(1523,1974504),(1531,127004197142558),(1538,752184154858643506),(1543,132506923163790),(1544,995412625906122888),(1548,138554572234864),(1552,1441963),(1555,96217939026059),(1569,102265185591326),(1590,702645114417979425),(1611,12617900177),(1625,87421711753363),(1629,7637740263871517638790),(1634,138554170097787),(1635,123709555335313),(1655,8855364976073895190575),(1661,138548129783824),(1670,1532049),(1674,102264782938136),(1675,102266796204086),(1698,113262180917326),(1699,1053968767246000158),(1712,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577934 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5c110805f0079 0x254c031803d908a 0x17403288af00de 0xe406280370092) (w 0x443f2801302de 0x12602180010172 0x17e02180cd0001 0x57429f836515f9)) (q (w 0xe4c0ed8809091e 0x34c01183f680cb 0x28c45e383c91822 0xdc28a848d103a) (w 0x38c17180dd004e 0x19402481310172 0x4c00880010086 0x2e402f81ed00be))) (q (q (w 0x44000804300ca 0x33401e40238026 0xc4079895300c6 0x1940118003014a) (w 0x443f2801302de 0x4c402180010172 0x9c06740118092 0x4e1ca8cc706d2)) (q (w 0xca011c13f0e49 0x1ba416782cd0026 0x4438180230172 0x18c4bd40138002) (w 0xc05280f312a6 0x8c05c86e90026 0x1452009c0110e06 0x28fc06e8027121e)))) (q (q (q (w 0x9e381802301c6 0x1a400b8a030c75 0x1c006807101aa 0x1c72019c0630016) (w 0x3cc4a980330026 0x8c0138003014a 0x400887030dd2 0x21c53f40018172)) (q (w 0x4e0438aec8023 0x60a008c011002d 0x97406e82bd012e 0x8e119897302f2) (w 0x20b2013c1f301c1 0xce42b89351966 0x204426e804f0055 0x61408682be806f))) (q (q (w 0xcec08880630422 0x76465d403d838e 0x26ec2e740439306 0x75428a83ff0736) (w 0x1265e983cb094a 0x208c02488bd1401 0xac28480088093 0x974148814e80bf)) (q (w 0x5a034c2c1057e 0x1abc290806f90de 0x102039c8bd0002 0x78203bc6ab0a56) (w 0x1e600086a70b0a 0x1dc03c85790d65 0x52403980010d6a 0x1ce00086a90092))))) (q (q (q (q (w 0x22f4221823d0d69 0xa441518be50cf2 0x233c2848221057e 0x1240a480730012) (w 0x435386a90d3a 0x263c1538bc480e7 0x2544c1818702a6 0xf843db860b1022)) (q (w 0x19ac20640778172 0x20440588301009e 0x1dc2bc8482809f 0x7cc01387b680f3) (w 0x1cc024814900f2 0x187c3004027917a 0x9c004805f0a12 0x9e03980490292))) (q (q (w 0x1edc04a84e10085 0x20fc19940798172 0x1f64c183011976 0xbf43fd8b3b12ed) (w 0x215c49a89768103 0x107c54d82930d22 0x1dcc07684410102 0x2d43bf87a50e26)) (q (w 0x2e403e80170a42 0x20603c81f300f2 0x10c1108bc9030d 0x189a043c0b9012a) (w 0x1a32046c9351776 0x24e3b7870f1536 0x189a046c7fb0119 0x73c42b80979966)))) (q (q (q (w 0x24c49a808d083e 0x1dec220870f0466 0x12843ca408d8ede 0x1104046824b1256) (w 0x14ac3cb877b0ede 0x2060408087002e 0x59a046c09514fd 0x20ac0a081830186)) (q (w 0x107c21d8ba1126a 0x16142bc87790632 0x2a4456488248127 0x37423380d88137) (w 0x5046598183109a 0x26e28a89350136 0x1c243bb844d0d11 0x2a6c5648694814f))) (q (q (w 0x26c05381570466 0x1cc2c280930a2a 0x1a2c01986688127 0x1e143c188e3051a) (w 0x15e4049870b0ed6 0x2040f985850a2a 0x1240a48073004e 0x126411980da8067)) (q (w 0x3740c28371025a 0x259404889470a2a 0x5c01987fb10ae 0x52404081f3011a) (w 0xce01380730092 0x180451488f309d5 0x2402f8509126a 0x52401380330206)))))) (q (q (q (q (q (w 0x48a013c0730092 0x37a019c0b91a2e 0x2e437886f31672 0x161428a81f30956) (w 0xcc05c86ef069e 0x37c2bc88708093 0x1bcc1a785850a2a 0x17e25580b90de2)) (q (w 0x1ce05c817f0de9 0xdc437f822704e9 0x1bf443889df1482 0x1cc0ea89410496) (w 0x434d86f1010e 0x12605c80490dde 0x345c024811b0291 0x1bba024c0270172))) (q (q (w 0x9c05c804900be 0x422013c04903e6 0x244401140498002 0xb5c02fc0b90e12) (w 0x9c02a833880e7 0xa9c6598bde80ab 0x2dc28f8aad0d0a 0x127c0424081876a)) (q (w 0x2ac0c2842b02a6 0x5c06081b9011e 0x130452140859296 0x5c04080850c2e) (w 0x4e419c815f1296 0x15e409085150002 0x3ec0a440818b0a 0x152040c4a50102)))) (q (q (q (w 0x238c3aa40858b0a 0x2eec28f804b0eae 0x67c1ad408f816e 0x4cc5be82a907fe) (w 0x15404080850a2a 0x24e02a8579004e 0x1e140d685790f05 0x9c040809301f6)) (q (w 0x22f40cc408180aa 0x26e30b8ae48127 0x1a2053c28b0e8d 0x1a629680170442) (w 0x21428a8101014e 0x22f425280270126 0x14b408940858102 0x1e0c47181ad0d16))) (q (q (w 0x1c2c3b587490f0a 0x20445e8579010a 0x81a02ac055004e 0x20602a84ad004e) (w 0x21605c8221176d 0x1141e98a7303dd 0xd4c01085488127 0x1eec264809306e2)) (q (w 0x141404280170a6e 0xca41d884e90386 0x12b400480b90e12 0x1c3c3828a170092) (w 0x30840424021979a 0x2a600b80938442 0x2402480210976 0x1682010c4ad142e))))) (q (q (q (q (w 0x22f434289ad11c6 0x13b4292899b14ca 0x9c0108579068a 0x8604080550012) (w 0x11f4024cc430291 0x15601080270002 0x28041bb81d502f9 0x9c01081491a8a)) (q (w 0x5241e5814917a6 0x6cc1528bda8103 0x125404d40ab86c6 0x26e00b81270d7e) (w 0x1e5c3ca8ac90edd 0x2be05380930136 0x1dec3a480930135 0x75428a80ab015e))) (q (q (w 0x9c04081f30496 0x10202ac0550042 0x9c02a81f3075e 0x9c11540558042) (w 0x6c401e408180aa 0x402286a8807b 0x52429280a6808b 0x331400481d50a2a)) (q (w 0x285a022c045117a 0x331402281490af2 0x9c02a8081117a 0x2e405e40218042) (w 0x9c0d78202808b 0x5a02ac0b90042 0x5242968081817a 0x2e4000869b0dd6)))) (q (q (q (w 0x9c02a88bd1352 0x25ea010c0b90042 0xb6c16c8d611552 0x1562c287bc804f) (w 0x52204dc2eb0409 0x15442640a79a8e 0x1aac62182c680ab 0x2ae00086b30d5e)) (q (w 0x2ac19c80770f5d 0x2042057c1d500ef 0x2f4a058c0430766 0x5240d88d1504aa) (w 0x2c400b81eb0a2a 0x2e401788411076 0x1ba059c0af0156 0x28046a285cf11d6))) (q (q (w 0x2cc28a827f0292 0x1c4572406f815e 0xb4c003800b001a 0x2d403781ea816b) (w 0x2f4a05bc0210166 0x5246a28d150136 0x2dc0f5809b8a2a 0x2be01080af0166)) (q (w 0x1ebc3db88410161 0x8405580b9015e 0xb5c12540af8032 0x1aac28e80b18d4e) (w 0x20e205bc0010d5e 0xdac24640bb805e 0x144401640bd8846 0x2b92016cb4502d2))))))) (q (q (q (q (q (q (w 0x2e40ec84f9036e 0x2fc0398016817f 0x2ec3d783e1005a 0x92c05b824d0c32) (w 0x2c2016c0bb016a 0x2c6000802d073a 0xa2432e80e70075 0x92c12680bd0a2a)) (q (w 0x2f4405888390af6 0x145201dc02d073a 0x89439982331202 0xec381872f0e4a) (w 0x2bc2c6802d0496 0x714029402d8042 0x12bc1778cef027a 0xbd426587f70896))) (q (q (w 0x6a01dc7af0362 0x246409e80a301ea 0x192c58386bf08ea 0xbd43a88bbd0556) (w 0x23ac327401b8362 0x6e00d803b0eaa 0xb441180e1003d 0xb610f8016803f)) (q (w 0x18da00cc01f0031 0x4a200fc7050db2 0x260201dc1850766 0x28c45408b350732) (w 0x22f400c40538a16 0x286401f84648147 0x2024428848f14f2 0x8401fc393033a)))) (q (q (q (w 0x405186ab0032 0x28c0008be30706 0x208c0498028815f 0x211c3f581488053) (w 0x26cc04980170052 0x28c00c8021015e 0x2be032816a8053 0x6401080290fca)) (q (w 0xf428187328053 0x1c42948085002e 0x1c0c3978bcb02c6 0x2c00682cf0d42) (w 0x28c01482d3000e 0x6429880210002 0x2eac5d484c4800f 0x2e000838104e6))) (q (q (w 0x361c9828511f5 0x3401282f100bd 0x10ec1b5857b0a2a 0x2eac066824b002e) (w 0x2bc5e8800b0126 0x28428a400b97a2 0x20ec41a858507f2 0xd840008bf70172)) (q (w 0x45fb84890d4e 0x19541fd8514801b 0x90444680e50112 0x1ad442a86a7035a) (w 0x1acc357869d001a 0x12006c00117ee 0x22c0488017065e 0x20ec4bf803b009e))))) (q (q (q (q (w 0x16140f984a50172 0x19c4072804a800b 0x1dcc3d283fb11c6 0x148438987a3086a) (w 0x1403e80170672 0x160f985850a2a 0x6ea00cc48303e5 0x74400b402583e2)) (q (w 0xf611080168053 0x5a025c1f10f6d 0x25400b405f8106 0x20e0f888ec80e3) (w 0x5a042c951002d 0x164400b40899486 0x24e5b380168123 0x5a04acb8b002d))) (q (q (w 0x325c00b40a19792 0x2be60780168147 0x5a058ca7f002d 0x53c00b40b7984e) (w 0x2fe10e8016817b 0xad2061c507002d 0x22e400b40c583e2 0x11602280168193)) (q (w 0x11a046c08d002d 0xac00b404783e2 0x10e02180168057 0x5a01bc037002d) (w 0x4c00b40cd94a2 0x21e04380168027 0x5a027c04f002d 0xc052401780fa)))) (q (q (q (w 0x234c009805080fb 0x8402486ab0a56 0x182009c0010d52 0x13405340118022) (w 0x4e000869d0026 0x10c0c380990141 0x10e00980b900e2 0x5846598935105d)) (q (w 0x215c0a488230736 0x1c5c0d882550cba 0x12c03e870b0e1e 0x12600980210086) (w 0x215c6598935001d 0x13604582588097 0x1a22030c0750085 0x9540cd8d150096))) (q (q (w 0x16e41cd81b10c82 0x2f4c4118a250796 0x8403e804900c2 0x9e0218013004e) (w 0x2e400f80230035 0x8403e839b0362 0x289408e401b8026 0x10400d877b0f22)) (q (w 0x1ebc1ae802709c6 0x7e45e801b804e 0x21a011c3971685 0x4c00d8823046e) (w 0x25c3464027803e 0x191c1d5819b10ae 0x13401180270ef6 0x6c00980210006)))))) (q (q (q (q (q (w 0x6e00f882300b2 0x52200fc0730081 0x6c5e8802300f2 0x7c12540278026) (w 0x1dea00fc0130036 0x9c00f852b00a2 0x1041ba80410042 0x1ea00dc01b17a2)) (q (w 0x4c05c8037142e 0x149c03d40138036 0x2600d80090026 0xb405182910179) (w 0x33412e814900a2 0x84000869d0d52 0x2c2009c00903e6 0x2dc417401b80be))) (q (q (w 0x41c0b080951966 0x13c07d401f8e16 0x6c02880b9117a 0x1a2a013c0210012) (w 0x1e143b588e30226 0x5240288783004e 0x2400d801f03e6 0xd2009c0210026)) (q (w 0x15e4009401b8036 0x240f984a50012 0x233c00888d48027 0x2b401081490002) (w 0x2b4081801b0026 0x56a008c0210026 0x2fdc2448011117a 0x1a8a009c0010012)))) (q (q (q (w 0xb54296805102f6 0x4c35a838f0d5e 0x1aa434e80110042 0x4e000800917ee) (w 0x4009804706a1 0x22009c0110042 0x154455d401b828a 0x1dcc3bf8adb00a2)) (q (w 0x8403e80031296 0x1484009800903e6 0x142009c0110036 0x7e38587050046) (w 0x8e011818b0e8d 0x1443c182310ed5 0x22f400f8a650046 0x1f400d852d0026))) (q (q (w 0x240f980110042 0x82004c0090af2 0x2600480b90062 0x2ca008c3e50075) (w 0x2ec01785ff028a 0x4e03d835d0012 0x6e00480530155 0x26a006c00d0011)) (q (w 0x240a48a2500de 0xd7400380030026 0xc029835c8007 0xe1ab81450012) (w 0x1ec00180130169 0x1e2bc800a8007 0x147435585790019 0x2e00180010d5e))))) (q (q (q (q (w 0x156410c8521002d 0x2c00181f50e26 0x4e00c8076801b 0xac4ad883b0021) (w 0x20c2ed80c900e2 0x2400580030026 0x4e036839c8023 0x4c0f985790021)) (q (w 0x301404440118006 0x23c06180c11146 0x5e0af894b0466 0x57c00b86110029) (w 0x2405c8005018e 0x44001800b0026 0x272002c00d0466 0x1c40c3808501ba))) (q (q (w 0x8cc00280830bb6 0x16001800b001a 0x12005c1f30025 0xc009800b0af2) (w 0x1aaa005c8bd000b 0x2400088d3007e 0x1952006c0050006 0x123c1fd84c5161a)) (q (w 0x2e42c28393002a 0x4600280090002 0x176400880690d45 0x434e80050006) (w 0x1acc0058855001a 0xf407e400b8002 0x435688d50a4e 0x3600280030012)))) (q (q (q (w 0x11f4355801b007d 0x4006800b17ee 0x2e00280030012 0x2405489b3108d) (w 0x3600580050006 0x24ec461850d096d 0x20245868a19079a 0x461c98851091e)) (q (w 0x9400884d711fd 0xe4c0468b8d024e 0x4600480b90b0a 0x2fc014850f0255) (w 0x4e004803d015e 0x1d1c4718a650d09 0x14b438287550eae 0x3445e80110026))) (q (q (w 0x4600580050006 0x1e7a009c065142d 0x1dc4388879d04d2 0x2342ff852700ba) (w 0xc002800b0022 0x77c048400b8012 0x1ffc01e82bf17ce 0xc00880130016)) (q (w 0x32005c009000a 0x14003800b03e6 0xbc39940058012 0xc0028181000f) (w 0x1601980038012 0x20429588bd00fd 0x1bd4000869b000a 0x1552002c0b90006)))))))) (q (q (q (q (q (w 0x2e40f980450a42 0xc34d80050df2 0x22a2000c0b90002 0x10ec00085311726) (w 0x7cc2ab848d0922 0x2401c867f0dca 0xc05c86fd000a 0x1192000c0050af2)) (q (w 0xe4c24788510baa 0x160c087328007 0x2004c2710001 0xa64000400b85f6) (w 0x4614b8000801b 0x2009c8910001 0x34340004017961e 0x6e1d380008033))) (q (q (w 0x200fc05b0001 0x21dc000402180ae 0x617280008047 0x7a004c0090039) (w 0x2f14000401d86ea 0x4612580018022 0x7ca012c00103a9 0x2b1c37740278002)) (q (w 0x1e0c065877a8053 0x243f8402b8cd2 0x7a2016c001003e 0x543f88bad0196) (w 0x9c005802c8067 0xeb401280b90502 0x15407b402d8016 0x400f80090f2e)))) (q (q (q (w 0xa0401380110016 0x95201ac0250172 0x1e540a4814703f2 0x9c008801f0cda) (w 0x75400a8021005a 0xb605c8001006a 0xb40008009003d 0x2605c80350042)) (q (w 0x1acc06581d50d49 0x7c00486550d56 0x2601380110002 0x19fc4a0823f0ddd) (w 0x1bfc01486f10072 0x2434d865b0dfa 0x2e4000800b0022 0x9400580328013))) (q (q (w 0x4405c801f004e 0x9c269802a8043 0x940058015109a 0x6c05c801f0022) (w 0x9c00e40258012 0x740018074803b 0x9c005801b003e 0x8401280038022)) (q (w 0x2c11a40098012 0x2437a852b0172 0x2601380b9003e 0x7600480190c5d) (w 0x2f7a012c0c50291 0x36008801d001a 0x7c198801918d9 0x24006801b00fa))))) (q (q (q (q (w 0x4600880270172 0xc400880210005 0xe00680b90012 0xb22004c023001d) (w 0x7c67d87d1042e 0x1ac131400d8172 0x32007c01f19f6 0xeb467d8c1900ce)) (q (w 0x9c00c800b003e 0x9400f400d802e 0x36000800d002e 0x540f9837b001d) (w 0x2c60c8cfb0172 0x3e000801903aa 0x50c004c8570011 0x2c0068013001e))) (q (q (w 0xebc0a480170006 0x4c0048001003e 0xb34000c003001a 0x2616780008007) (w 0x2005c6bd0001 0x464399400d8e56 0x460178000801f 0x3e392871d001e)) (q (w 0x4e000801115c1 0x1a007c00f0001 0x4c0a480010a4e 0x4049800e800f) (w 0xdbc0074007800e 0xd9a00ac0090006 0xe004800f0006 0x2600386a10001)))) (q (q (w 0x3e00887330001 0xa00ac0630029 0x374487400386e2 0x1ca41ac814707f2) (w 0x540048001013e 0x5e00c80070006 0x3c407583dd01f1 0xf4c0a383fd0e4a)) (q (w 0x1c8404f872906b2 0x3c004800b002e 0xc00a8001001a 0x2001c019000e) (w 0x5240018011000a 0x26 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h80 h86 h95 h96 h109 h123 h128 h184
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577934 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1155 u151 151),Z2230,Z3496⟩,⟨Z333,(R Z1471 u157 157),(R Z2456 u176 176),Z3945⟩,⟨Z547,Z1791,(R Z2751 u125 125),Z4051⟩,⟨(R (R Z772 u80 80) u111 111),Z2028,(R u127 (R u123 Z3056 123) 127),Z4138⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1217 96),Z2267,Z3774⟩,⟨Z353,Z1536,(R (R Z2537 u81 81) u114 114),Z3968⟩,⟨Z611,(R u98 Z1840 98),(R u63 Z2815 63),Z4082⟩,⟨(R u18 (R u1 Z836 1) 18),Z2055,(R u123 Z3107 123),Z4162⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1285 u81 81) u90 90),Z2332,(R Z3908 u109 109)⟩,⟨(R u1 Z424 1),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u123 Z2635 123),(R Z3997 u109 109)⟩,⟨Z645,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z4101⟩,⟨(R u18 Z985 18),Z2117,(R Z3201 u190 190),(R u18 Z985 18)⟩⟩,⟨⟨(R u86 Z293 86),Z1398,(R Z2378 u109 109),Z3927⟩,⟨Z518,(R u98 Z1736 98),(R (R Z2699 u84 84) u114 114),Z4032⟩,⟨Z715,Z1988,Z2965,Z4119⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2179,(R u63 Z3245 63),(R u86 (R u82 Z1108 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1177 u95 95) u119 119),Z2242,Z3613⟩,⟨Z340,(R (R Z1495 u95 95) u125 125),Z2472,(R Z3951 u109 109)⟩,⟨Z556,(R u34 Z1800 34),Z2767,(R Z4055 u109 109)⟩,⟨(R (R Z776 u95 95) u111 111),Z2040,(R u127 (R u123 Z3063 123) 127),Z4143⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1228 96),Z2281,Z3868⟩,⟨Z398,(R u86 Z1546 86),(R u34 (R u18 Z2557 18) 34),Z3972⟩,⟨(R Z616 u80 80),Z1866,(R u63 Z2823 63),Z4086⟩,⟨Z917,Z2060,(R u63 Z3126 63),Z4166⟩⟩,⟨⟨(R u65 Z231 65),Z1355,Z2342,Z3913⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),Z2647,Z4018⟩,⟨Z652,(R u98 Z1944 98),(R Z2911 u128 128),Z4105⟩,⟨Z1039,(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),Z1039⟩⟩,⟨⟨Z309,(R u96 Z1426 96),(R u63 Z2388 63),Z3931⟩,⟨Z524,Z1751,(R Z2721 u181 181),Z4037⟩,⟨(R Z720 u80 80),(R Z2006 u111 111),Z2992,Z4123⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2191 u59 59) u171 171),(R u63 Z3266 63),(R u86 (R u82 Z1115 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1182,Z2254,Z3641⟩,⟨Z344,Z1500,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3957⟩,⟨Z564,(R u98 Z1826 98),Z2787,Z4060⟩,⟨Z782,Z2044,(R (R Z3092 u59 59) u188 188),Z4154⟩⟩,⟨⟨Z139,Z1247,Z2295,Z3898⟩,⟨(R Z403 u80 80),(R u63 Z1571 63),(R (R Z2619 u59 59) u179 179),Z3978⟩,⟨Z622,Z1881,Z2859,Z4093⟩,⟨Z935,Z2064,(R u63 Z3136 63),Z935⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u59 59) u155 155),Z2368,Z3917⟩,⟨Z455,(R u98 (R u65 Z1694 65) 98),Z2665,Z4023⟩,⟨(R Z668 u109 109),Z1959,(R (R Z2935 u59 59) u185 185),Z4110⟩,⟨(R u86 Z1053 86),(R u98 Z2158 98),(R u63 Z3232 63),(R u86 Z1053 86)⟩⟩,⟨⟨Z316,Z1447,(R u63 Z2396 63),Z3936⟩,⟨Z530,Z1769,Z2732,Z4041⟩,⟨Z726,Z2011,(R (R Z3013 u90 90) u114 114),(R Z4128 u109 109)⟩,⟨Z1129,(R u123 Z2204 123),(R u63 Z3272 63),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 (R u86 Z1210 86) 96),Z2258,Z3670⟩,⟨Z348,(R u96 Z1529 96),Z2511,Z3963⟩,⟨Z594,(R u98 Z1836 98),(R u86 Z2795 86),Z4064⟩,⟨Z790,Z2051,(R u123 Z3100 123),Z4158⟩⟩,⟨⟨Z194,Z1274,(R Z2302 u173 173),Z3904⟩,⟨(R u1 Z417 1),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2624,Z3983⟩,⟨Z631,Z1905,Z2897,Z4097⟩,⟨Z962,Z2083,(R u63 Z3140 63),Z962⟩⟩,⟨⟨(R u86 Z276 86),(R u123 Z1387 123),Z2374,Z3922⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1730 98),Z2690,Z4028⟩,⟨(R Z695 u142 142),(R Z1982 u167 167),Z2947,(R Z4114 u109 109)⟩,⟨Z1065,Z2166,(R u63 Z3238 63),Z1065⟩⟩,⟨⟨Z320,Z1466,(R u63 Z2402 63),Z3940⟩,⟨Z542,Z1779,(R (R Z2747 u119 119) u125 125),Z4046⟩,⟨(R Z749 u143 143),Z2020,(R u127 (R u123 Z3049 123) 127),(R Z4132 u109 109)⟩,⟨Z1148,Z2223,Z3327,Z1148⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1158,Z2233,Z3505⟩,⟨Z334,(R Z1473 u157 157),(R Z2458 u176 176),Z3948⟩,⟨Z550,Z1794,(R (R Z2752 u119 119) u125 125),Z4052⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2029,(R u127 (R u123 Z3057 123) 127),Z4139⟩⟩,⟨⟨(R u65 Z118 65),Z1218,Z2268,Z3800⟩,⟨Z372,(R u96 (R u86 Z1540 86) 96),(R (R Z2538 u81 81) u114 114),Z3969⟩,⟨(R Z612 u80 80),(R u98 Z1841 98),(R u63 Z2817 63),(R Z4083 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,Z3111,Z4163⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),Z2333,Z3909⟩,⟨(R u65 Z434 65),Z1659,Z2636,Z4005⟩,⟨Z646,(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z4102⟩,⟨Z1023,(R u34 Z2119 34),Z3222,Z1023⟩⟩,⟨⟨Z300,Z1402,(R Z2379 u109 109),Z3928⟩,⟨Z519,(R u98 Z1739 98),Z2700,Z4033⟩,⟨Z716,Z1991,Z2966,Z4120⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2181,(R u63 Z3246 63),(R u86 (R u82 Z1109 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1179 u95 95) u119 119),Z2250,Z3632⟩,⟨Z341,(R (R Z1496 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3952⟩,⟨Z557,(R u34 Z1801 34),Z2781,Z4056⟩,⟨Z778,Z2041,(R u123 Z3068 123),Z4145⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2282,Z3895⟩,⟨(R Z400 u80 80),(R u63 Z1566 63),Z2594,Z3975⟩,⟨(R Z617 u80 80),Z1867,(R u63 Z2824 63),Z4089⟩,⟨Z922,Z2061,(R u63 Z3127 63),Z4167⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u59 59) u155 155),Z2344,Z3914⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z2652,Z4020⟩,⟨Z656,(R u98 Z1948 98),Z2912,Z4106⟩,⟨(R Z1048 u22 22),(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128),(R Z1048 u22 22)⟩⟩,⟨⟨Z310,(R u96 Z1427 96),(R u63 Z2390 63),Z3932⟩,⟨Z525,Z1763,(R Z2722 u181 181),Z4038⟩,⟨(R Z721 u80 80),(R (R Z2008 u111 111) u119 119),Z2997,(R Z4124 u109 109)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2193 u59 59) u171 171),(R u63 Z3267 63),(R u86 (R u82 Z1119 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1188,Z2255,Z3642⟩,⟨Z345,Z1507,(R (R Z2487 u80 80) u128 128),Z3958⟩,⟨Z565,(R u98 Z1827 98),(R u86 Z2788 86),Z4061⟩,⟨Z784,Z2045,(R (R Z3093 u59 59) u188 188),Z4155⟩⟩,⟨⟨Z172,Z1248,(R Z2297 u173 173),Z3900⟩,⟨(R Z404 u80 80),(R u63 Z1572 63),(R (R Z2620 u59 59) u179 179),Z3979⟩,⟨Z625,Z1894,Z2862,Z4094⟩,⟨Z937,Z2065,(R u63 Z3137 63),Z937⟩⟩,⟨⟨(R u65 Z239 65),Z1370,Z2369,Z3918⟩,⟨Z486,(R u98 (R u65 Z1695 65) 98),Z2673,(R Z4024 u109 109)⟩,⟨(R Z669 u109 109),Z1965,(R (R Z2938 u59 59) u185 185),Z4111⟩,⟨(R u86 Z1058 86),(R u98 Z2160 98),(R u63 Z3234 63),(R u86 Z1058 86)⟩⟩,⟨⟨Z317,Z1452,(R u63 Z2398 63),Z3937⟩,⟨Z531,Z1770,Z2733,Z4042⟩,⟨Z735,Z2013,(R (R Z3015 u90 90) u114 114),(R Z4129 u109 109)⟩,⟨Z1130,(R u123 Z2206 123),Z3317,Z1130⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R u86 Z1211 86),Z2261,Z3706⟩,⟨Z349,(R u96 Z1530 96),Z2512,Z3964⟩,⟨Z595,(R u98 Z1837 98),(R u63 Z2808 63),Z4079⟩,⟨Z792,Z2052,(R u123 Z3101 123),Z4159⟩⟩,⟨⟨(R u1 Z205 1),Z1280,Z2329,Z3905⟩,⟨(R u1 Z420 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u123 Z2628 123),Z3985⟩,⟨Z632,(R u34 Z1906 34),Z2898,Z4098⟩,⟨(R (R Z964 u81 81) u84 84),Z2086,Z3177,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u86 Z281 86),(R Z1388 u95 95),Z2375,Z3923⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1731 98),(R (R Z2695 u84 84) u114 114),Z4029⟩,⟨Z703,(R Z1983 u167 167),(R u123 Z2952 123),Z4115⟩,⟨(R Z1075 u81 81),Z2170,(R u63 Z3239 63),(R Z1075 u81 81)⟩⟩,⟨⟨Z328,Z1467,Z2435,Z3941⟩,⟨Z543,Z1781,(R (R Z2748 u119 119) u125 125),Z4047⟩,⟨(R Z750 u143 143),Z2021,(R u127 (R u123 Z3050 123) 127),Z4135⟩,⟨(R Z1151 u151 151),Z2226,Z3328,(R Z1151 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1161,Z2235,Z3524⟩,⟨Z335,Z1490,(R Z2459 u176 176),Z3949⟩,⟨Z551,Z1796,Z2753,Z4053⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2031,(R u127 (R u123 Z3061 123) 127),Z4140⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u86 Z1222 86) 96),Z2270,Z3818⟩,⟨Z385,(R u96 (R u86 Z1541 86) 96),(R (R Z2539 u81 81) u114 114),Z3970⟩,⟨(R Z613 u80 80),Z1852,(R u63 Z2820 63),(R Z4084 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2057,(R Z3123 u128 128),Z4164⟩⟩,⟨⟨(R u65 Z221 65),Z1341,Z2336,Z3910⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),(R u123 Z2640 123),Z4009⟩,⟨Z647,(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z4103⟩,⟨Z1037,(R u34 Z2125 34),Z3223,Z1037⟩⟩,⟨⟨Z302,Z1403,(R Z2380 u109 109),Z3929⟩,⟨Z521,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2703,Z4034⟩,⟨(R Z718 u80 80),Z1997,Z2969,Z4121⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2183,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u86 (R u82 Z1113 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1180 u95 95) u119 119),Z2252,Z3633⟩,⟨Z342,(R (R Z1497 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3955⟩,⟨Z559,(R u34 Z1802 34),Z2782,Z4057⟩,⟨Z779,Z2042,Z3071,Z4147⟩⟩,⟨⟨(R u65 Z129 65),Z1236,Z2283,Z3896⟩,⟨(R Z401 u80 80),(R u63 Z1568 63),(R (R Z2615 u59 59) u179 179),Z3976⟩,⟨Z618,Z1872,(R u63 Z2826 63),Z4091⟩,⟨Z926,Z2062,(R u63 Z3128 63),Z926⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u59 59) u155 155),Z2345,Z3915⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1689 65) 98),Z2656,Z4021⟩,⟨Z658,(R u98 Z1949 98),(R (R Z2933 u59 59) u185 185),Z4108⟩,⟨(R u86 Z1051 86),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128),(R u86 Z1051 86)⟩⟩,⟨⟨Z314,(R u96 Z1439 96),(R u63 Z2392 63),Z3934⟩,⟨Z528,Z1764,(R Z2724 u181 181),Z4039⟩,⟨(R Z723 u80 80),(R (R Z2009 u111 111) u119 119),Z3003,(R Z4125 u109 109)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2195 u59 59) u171 171),(R u63 Z3269 63),(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1189,Z2256,Z3644⟩,⟨Z346,Z1510,Z2488,Z3959⟩,⟨Z571,(R u98 Z1828 98),Z2793,Z4062⟩,⟨Z786,Z2046,(R (R Z3094 u59 59) u188 188),Z4156⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1251,(R Z2299 u173 173),Z3901⟩,⟨(R Z405 u80 80),(R u63 Z1573 63),(R u123 Z2622 123),Z3980⟩,⟨Z628,(R Z1900 u109 109),Z2874,Z4095⟩,⟨Z940,Z2076,(R u63 Z3138 63),Z940⟩⟩,⟨⟨Z244,(R u123 Z1371 123),Z2370,Z3919⟩,⟨Z489,(R u34 Z1719 34),Z2678,Z4025⟩,⟨(R Z670 u109 109),Z1971,(R u123 Z2940 123),Z4112⟩,⟨Z1063,(R u98 Z2161 98),(R u63 Z3235 63),Z1063⟩⟩,⟨⟨Z318,Z1455,(R u63 Z2399 63),Z3938⟩,⟨Z532,Z1777,Z2736,Z4044⟩,⟨(R Z747 u143 143),Z2016,(R (R Z3016 u90 90) u114 114),(R Z4130 u109 109)⟩,⟨Z1140,(R u123 Z2216 123),Z3318,Z1140⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u86 Z1212 86),Z2262,Z3756⟩,⟨Z350,(R u86 Z1534 86),Z2513,Z3965⟩,⟨Z599,(R u98 Z1838 98),(R u63 Z2811 63),Z4080⟩,⟨Z795,Z2053,(R u123 Z3105 123),Z4160⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1282 u81 81) u90 90),Z2330,Z3906⟩,⟨(R u1 Z421 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u123 Z2629 123),Z3990⟩,⟨Z633,(R u34 Z1912 34),Z2901,Z4099⟩,⟨(R (R Z967 u81 81) u84 84),Z2089,(R Z3198 u190 190),(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u86 Z287 86),Z1394,(R Z2376 u109 109),Z3924⟩,⟨Z512,(R u98 Z1732 98),(R (R Z2696 u84 84) u114 114),Z4030⟩,⟨Z704,(R Z1984 u167 167),(R u123 Z2953 123),Z4116⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2174,(R u63 Z3240 63),(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z331,(R Z1469 u157 157),Z2446,Z3943⟩,⟨Z544,Z1789,(R Z2749 u119 119),Z4048⟩,⟨Z761,Z2025,(R u127 (R u123 Z3051 123) 127),Z4136⟩,⟨(R Z1153 u151 151),Z2228,Z3488,(R Z1153 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1167,Z2240,Z3560⟩,⟨Z336,(R Z1494 u95 95),(R Z2460 u176 176),Z3950⟩,⟨Z555,Z1799,Z2755,Z4054⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2039,(R u127 (R u123 Z3062 123) 127),Z4141⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u86 Z1223 86) 96),Z2273,Z3866⟩,⟨Z386,(R u96 Z1542 96),(R u34 (R u18 Z2551 18) 34),(R Z3971 u109 109)⟩,⟨(R Z614 u80 80),Z1854,(R u63 Z2821 63),Z4085⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2059,(R u63 Z3125 63),Z4165⟩⟩,⟨⟨(R u65 Z225 65),Z1343,Z2339,Z3912⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R Z2643 u119 119),Z4017⟩,⟨Z650,(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),(R Z4104 u109 109)⟩,⟨Z1038,(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z1038⟩⟩,⟨⟨Z308,Z1404,(R u63 Z2385 63),(R Z3930 u109 109)⟩,⟨Z522,Z1746,Z2706,Z4036⟩,⟨(R Z719 u80 80),(R (R Z2005 u111 111) u119 119),Z2971,Z4122⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2185,(R u63 Z3265 63),(R u86 (R u82 Z1114 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1181 u95 95) u119 119),Z2253,Z3639⟩,⟨Z343,(R (R Z1499 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3956⟩,⟨Z562,(R u34 Z1810 34),(R u86 Z2783 86),Z4059⟩,⟨Z781,Z2043,Z3085,Z4153⟩⟩,⟨⟨(R u65 Z130 65),Z1239,Z2294,Z3897⟩,⟨Z402,(R u63 Z1569 63),(R (R Z2616 u59 59) u179 179),Z3977⟩,⟨Z621,Z1875,Z2829,Z4092⟩,⟨Z934,Z2063,(R u63 Z3135 63),Z934⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u59 59) u155 155),Z2367,Z3916⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1692 65) 98),Z2664,Z4022⟩,⟨(R Z667 u109 109),Z1958,(R (R Z2934 u59 59) u185 185),Z4109⟩,⟨(R u86 Z1052 86),(R u98 Z2157 98),(R Z3229 u128 128),(R u86 Z1052 86)⟩⟩,⟨⟨Z315,(R (R Z1444 u84 84) u90 90),(R u63 Z2394 63),Z3935⟩,⟨Z529,Z1766,(R Z2726 u181 181),(R Z4040 u109 109)⟩,⟨Z724,(R (R Z2010 u111 111) u119 119),(R Z3012 u114 114),(R Z4127 u109 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2196 u59 59) u171 171),(R u63 Z3270 63),(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2257,Z3651⟩,⟨Z347,(R u96 (R u86 Z1528 86) 96),Z2499,Z3960⟩,⟨Z593,(R u98 Z1829 98),(R u86 Z2794 86),Z4063⟩,⟨Z788,Z2047,(R (R Z3096 u59 59) u188 188),Z4157⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1260,(R Z2300 u173 173),Z3902⟩,⟨Z406,(R u96 Z1643 96),Z2623,Z3981⟩,⟨Z630,(R Z1903 u109 109),Z2877,Z4096⟩,⟨Z961,Z2077,(R u63 Z3139 63),Z961⟩⟩,⟨⟨Z275,(R u123 Z1376 123),Z2371,Z3920⟩,⟨Z498,(R u34 (R Z1729 u2 2) 34),Z2679,Z4026⟩,⟨Z671,(R Z1979 u167 167),(R u123 Z2942 123),Z4113⟩,⟨Z1064,(R u98 Z2163 98),(R u63 Z3236 63),Z1064⟩⟩,⟨⟨Z319,Z1464,(R u63 Z2401 63),Z3939⟩,⟨Z539,Z1778,Z2745,Z4045⟩,⟨(R Z748 u143 143),Z2019,(R u127 (R u123 Z3045 123) 127),(R Z4131 u109 109)⟩,⟨Z1142,(R Z2218 u111 111),Z3325,Z1142⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1216 96),Z2266,Z3773⟩,⟨Z351,(R u86 Z1535 86),Z2525,Z3967⟩,⟨Z607,(R u98 Z1839 98),(R u63 Z2814 63),Z4081⟩,⟨(R u18 (R u1 Z833 1) 18),Z2054,(R u123 Z3106 123),Z4161⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1283 u81 81) u90 90),Z2331,Z3907⟩,⟨(R u1 Z423 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2630,Z3995⟩,⟨Z634,(R u98 Z1932 98),Z2904,Z4100⟩,⟨(R u18 Z972 18),(R Z2115 u109 109),(R Z3200 u190 190),(R u18 Z972 18)⟩⟩,⟨⟨(R u86 Z289 86),Z1397,(R Z2377 u109 109),Z3926⟩,⟨Z515,(R u98 Z1735 98),(R (R Z2697 u84 84) u114 114),Z4031⟩,⟨Z705,Z1985,(R Z2963 u125 125),Z4118⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2175,(R u63 Z3244 63),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z332,(R Z1470 u157 157),Z2448,Z3944⟩,⟨Z545,Z1790,(R (R Z2750 u119 119) u125 125),Z4049⟩,⟨(R (R Z771 u80 80) u95 95),Z2026,(R u127 (R u123 Z3055 123) 127),Z4137⟩,⟨(R Z1154 u151 151),Z2229,Z3495,(R Z1154 u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
