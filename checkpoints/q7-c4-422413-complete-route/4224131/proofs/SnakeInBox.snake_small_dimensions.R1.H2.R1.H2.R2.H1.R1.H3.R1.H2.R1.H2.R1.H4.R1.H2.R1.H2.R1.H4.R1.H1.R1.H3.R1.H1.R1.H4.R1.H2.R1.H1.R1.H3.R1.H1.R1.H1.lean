import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 105563585773596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417385) (lf 98531217821732469624815622) (lf 132507057856721)) (node (node (lf 112710479126669) (lf 11677728814) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 62127843418129) (lf 1711436585663037500)) (node (node (lf 17044108140551) (lf 16241279054) (lf 17044108140551) (lf 17044108140551)) (lf 133602945179827) (lf 136903762043081) (lf 3244337)) (node (lf 85837127663781805736280076) (lf 35738222026805) (lf 62129454243913) (lf 3539313))) (node (node (node (lf 11208302727) (lf 12214255646) (lf 11208302727) (lf 11208302727)) (lf 819750800901554310) (lf 14027399305) (lf 134156727894194)) (node (node (lf 79174434898054) (lf 12214648886) (lf 79174434898054) (lf 79174434898054)) (lf 97318524477583) (lf 14430134419) (lf 3227907)) (node (node (lf 819738705199775878) (lf 16107044960) (lf 819738705199775878) (lf 819738705199775878)) (lf 7852204085) (lf 122060556353738) (lf 3506497)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 1630362445917274154) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 12214255651) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 6241755211) (lf 139104664330421)) (node (node (lf 6493974569610265067656) (lf 133053390143546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 16443416725) (lf 3490065)) (node (node (lf 88520954929289) (lf 16241279078) (lf 88520954929289) (lf 88520954929289)) (lf 12282380454) (lf 14832738461) (lf 3490127)) (node (lf 53328528793617) (lf 9298023808194401697948) (lf 1941613) (lf 9664512016))) (node (node (node (lf 13624254603) (lf 835619) (lf 13624254603) (lf 13624254603)) (lf 8633913991695816810658) (lf 15906480269) (lf 13798705061769037660214)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 999917878962077846) (lf 3490079)) (node (lf 32437673615371) (lf 1531963) (lf 827491) (lf 3342691)) (node (lf 105563922071704) (lf 614467) (lf 8855504637150434525356) (lf 117657945423896)))) (node (node (node (node (lf 1204363) (lf 10469769244) (lf 1204363) (lf 1204363)) (lf 1876141) (lf 1646665) (lf 1085498367919587504)) (node (node (lf 918828892453707914) (lf 131953073193006) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906349229) (lf 132505178579089) (lf 139104664527037)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 133603213631667) (lf 136903761928345) (lf 3178809)) (node (lf 86322065875085) (lf 33539064504349) (lf 108807751456828358694338600) (lf 3252619))) (node (node (node (lf 13355835527) (lf 639006) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 8560262142083443769480) (lf 68727597867123)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 1744981) (lf 3350935)) (node (node (lf 48929945346069) (lf 835685) (lf 48929945346069) (lf 48929945346069)) (lf 12148170901) (lf 120960373571738) (lf 3195205)) (node (lf 1288047087694594062) (lf 103916399599773) (lf 131407546245291) (lf 9663963152))) (node (node (node (lf 900812294652502150) (lf 12885426211) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884478223274941366282) (lf 7315628109) (lf 9298262528114529304756)) (node (node (lf 7674638256168252850312) (lf 12885540928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 5973401623) (lf 3424537)) (node (node (lf 119307280490633) (lf 133056611369066) (lf 119307280490633) (lf 119307280490633)) (lf 100617260679318) (lf 1135028616360984732) (lf 3178841)) (node (lf 35736342732817) (lf 1581121) (lf 110016382146554406048989228) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 1504246261309030414) (lf 8121131065)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 53332287348809) (lf 3227941)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 1876195) (lf 3391851)) (node (lf 319523) (lf 1745097) (lf 16175194287) (lf 10201382936)))) (node (node (node (node (lf 1105927) (lf 128653330300956) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 7047159881) (lf 1990771)) (node (node (lf 43432789811215) (lf 102266795671606) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 131955422757008) (lf 139104597409980)) (node (node (lf 84023517546404981246148614) (lf 131955757547606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8929043885775664726162) (lf 14967087307) (lf 3473723)) (node (lf 121508719763613) (lf 35738221977629) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 1875998) (lf 13745036271623) (lf 13745036271623)) (lf 11879653543) (lf 12175328511995280900106) (lf 139104933028083)) (node (node (lf 82209907429036952849072136) (lf 12482887738) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1071952929991475342) (lf 14564368595) (lf 3383707)) (node (node (lf 48932092846089) (lf 16108003440) (lf 48932092846089) (lf 48932092846089)) (lf 16443154581) (lf 53332555767837) (lf 3342661)) (node (lf 18144022470681) (lf 139101174472885) (lf 131407411962059) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 1335374) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 14832738507) (lf 991319)) (node (node (lf 1812111379) (lf 15369502784) (lf 1812111379) (lf 1812111379)) (lf 97318524526737) (lf 119311441748167) (lf 3277083)) (node (node (lf 972861642219094152) (lf 136355548954736) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524816023607) (lf 12986944727638820388896) (lf 3318163)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 139104127639757) (lf 10200834072))) (node (node (node (lf 9887797121270329483274) (lf 16644333688) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315267629) (lf 44535523155985) (lf 66527500640313)) (node (node (lf 86321931657363) (lf 16912449603) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320616) (lf 66526963769429) (lf 3162407)) (node (lf 12550627467) (lf 103916399583387) (lf 7047274595) (lf 3178861)) (node (lf 1368227) (lf 1876181) (lf 1657386792527921232) (lf 136349643374616)))) (node (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 15638012103) (lf 134706483716275)) (node (node (lf 43433863667727) (lf 117659958689846) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 133605092925651) (lf 1949918)) (node (node (lf 118207768879239) (lf 827488) (lf 118207768879239) (lf 118207768879239)) (lf 3825639475) (lf 14832722075) (lf 3350935)) (node (lf 8117288054694580748428) (lf 68723839311901) (lf 1925227) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 16241279006) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 15772246155) (lf 139104664576181)) (node (node (lf 114910844559503) (lf 15369453626) (lf 114910844559503) (lf 114910844559503)) (lf 35737416622097) (lf 16443449557) (lf 3326217)) (node (node (lf 84628054252200188107194376) (lf 16644874360) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825655831) (lf 12839492372788570325020) (lf 3342667)) (node (lf 18144022437905) (lf 139100905971869) (lf 1071986469458690218) (lf 117657408552976))) (node (node (node (lf 5033517067) (lf 1335392) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 15906513101) (lf 942135)) (node (node (lf 12013707411) (lf 133053792796736) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 999917878962176198) (lf 3359007)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (lf 35737953443865) (lf 1859683) (lf 3490145)) (node (lf 106113677893785) (lf 12953551008) (lf 139104396091565) (lf 102264782405656))) (node (node (node (lf 95118293049483) (lf 105564793733166) (lf 95118293049483) (lf 95118293049483)) (lf 11879686315) (lf 53331750412305) (lf 16712106200)) (node (node (lf 954862087250813074) (lf 1876046) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225878454323) (lf 66526963769369) (lf 3408175)) (node (lf 51131384569883) (lf 103366643826842) (lf 6913024039) (lf 3408241)) (node (lf 10773348927599370633250) (lf 56630151028807) (lf 132507192107241) (lf 10940022812))))) (node (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 118210990497927) (lf 132507057856689)) (node (node (lf 112711552868493) (lf 15369355310) (lf 112711552868493) (lf 112711552868493)) (lf 11879686285) (lf 62128917192777) (lf 1711436585662906428)) (node (node (lf 30238650343447) (lf 16643981390) (lf 30238650343447) (lf 30238650343447)) (lf 102816485367955) (lf 119311441666201) (lf 3162419)) (node (lf 85837127663781805736230924) (lf 35738222026797) (lf 62129454243881) (lf 3178869))) (node (node (node (lf 13355786375) (lf 12482723870) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 15638143177) (lf 134156727763122)) (node (node (lf 95667176464522) (lf 128655075131446) (lf 95667176464522) (lf 95667176464522)) (lf 131403519221927) (lf 133605092909203) (lf 3260675)) (node (node (lf 963853893275631750) (lf 16241279072) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094074901) (lf 999920077649821850) (lf 3522881)) (node (lf 18144022454287) (lf 139101174472891) (lf 1630361895557480490) (lf 83572547584016))) (node (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (lf 58827026571307) (lf 6241787981) (lf 9298276040563618513108)) (node (node (lf 7674566190327676371080) (lf 136351925076026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672337) (lf 1761367) (lf 3522833)) (node (node (lf 119307817394327) (lf 16643981414) (lf 119307817394327) (lf 119307817394327)) (lf 12282380438) (lf 16980353181) (lf 3539279)) (node (lf 53330676293663) (lf 9298023808194401632412) (lf 68727060930667) (lf 128652524994576))) (node (node (node (lf 10403045515) (lf 1335398) (lf 10403045515) (lf 10403045515)) (lf 8633859947400709554314) (lf 8707854109071898132620) (lf 2039929)) (node (node (lf 12013756563) (lf 786499) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 999917328870719638) (lf 3522847)) (node (lf 10404224881745549475850) (lf 33539064422427) (lf 860261) (lf 3178857)) (node (lf 105563922071696) (lf 811075) (lf 9298226494919463764140) (lf 10201333784)))) (node (node (node (node (lf 1335435) (lf 10469810204) (lf 1335435) (lf 1335435)) (lf 1876149) (lf 5973286983) (lf 1085498367919390896)) (node (node (lf 1171471) (lf 133052584837166) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 132505178546321) (lf 139104664395965)) (node (node (lf 30238650327047) (lf 15369683030) (lf 30238650327047) (lf 30238650327047)) (lf 133602945163411) (lf 977398781112287384) (lf 3211577)) (node (lf 103914386186389) (lf 68723570860085) (lf 136905372803273) (lf 3277175))) (node (node (node (lf 11208417415) (lf 14362001438) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 1663051) (lf 68727329415221)) (node (node (lf 44533509398541) (lf 138550679928886) (lf 44533509398541) (lf 44533509398541)) (lf 1071953480082866342) (lf 6241853525) (lf 3482023)) (node (node (lf 48929945346057) (lf 1876070) (lf 48929945346057) (lf 48929945346057)) (lf 16443154611) (lf 122059885199514) (lf 3227973)) (node (lf 1288047087694561294) (lf 139100906021037) (lf 130307900334283) (lf 10939924496))) (node (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 6241755149) (lf 9298276040562678857908)) (node (node (lf 7674638256168252833928) (lf 117660629778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 5839052823) (lf 3522841)) (node (node (lf 720660063086346376) (lf 136355146301546) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953558581) (lf 1827031) (lf 3211609)) (node (lf 53328528777233) (lf 35738222010417) (lf 139104396091627) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 16241279011) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 1504245711217672206) (lf 8121032793)) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 66526963769431) (lf 3260709)) (node (lf 10537361547) (lf 1414162721943142426) (lf 1908965) (lf 3457387)) (node (lf 352291) (lf 1876169) (lf 16040943791) (lf 128653061865496)))) (node (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (lf 56628540203047) (lf 5973286921) (lf 7852679267)) (node (node (lf 43433863553039) (lf 105565330604086) (lf 43433863553039) (lf 43433863553039)) (lf 11142049619144025096206) (lf 131955422724240) (lf 139104597278908)) (node (node (lf 100615582834835) (lf 133055269191766) (lf 100615582834835) (lf 100615582834835)) (lf 8929061900174174208146) (lf 14967087259) (lf 3506491)) (node (lf 103914386137229) (lf 68723839311925) (lf 1117024664621449416) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 835614) (lf 40133852274697) (lf 40133852274697)) (lf 11342766217) (lf 15772262603) (lf 136905641320661)) (node (node (lf 97316511015053) (lf 117660227125306) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 14832804051) (lf 3178761)) (node (node (lf 84628054144109948558278664) (lf 16241279077) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1098981675319574676) (lf 68725987057741) (lf 3342663)) (node (lf 18144022470673) (lf 106115557073053) (lf 131407411962027) (lf 105562780467216))) (node (node (node (lf 5033287691) (lf 14362001443) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 15906480331) (lf 991287)) (node (node (lf 1812127763) (lf 12885737536) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 119311441748119) (lf 3391773)) (node (node (lf 972865490711134344) (lf 138554572243056) (lf 972865490711134344) (lf 972865490711134344)) (lf 66524279136281) (lf 1585320401323098144) (lf 3375457)) (node (lf 53330676293657) (lf 106115557105825) (lf 139104127639725) (lf 10939990040))) (node (node (node (lf 86321394720907) (lf 16912769148) (lf 86321394720907) (lf 86321394720907)) (lf 4094009357) (lf 53331750412361) (lf 136905641238745)) (node (node (lf 117108257235091) (lf 14362001486) (lf 117108257235091) (lf 117108257235091)) (lf 8855234388183685070992) (lf 53332287332377) (lf 3326247)) (node (lf 837755303000948874) (lf 102816351084699) (lf 7047274567) (lf 3309933)) (node (lf 1400995) (lf 125358554317000) (lf 1657386792527921200) (lf 138548666662936)))) (node (node (node (node (lf 4764917767) (lf 286750) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 13490512009) (lf 134706483585203)) (node (node (lf 96216999387275) (lf 12214599734) (lf 96216999387275) (lf 96216999387275)) (lf 1360112928808026126) (lf 118211795902611) (lf 3162371)) (node (node (lf 118209782161559) (lf 1876064) (lf 118209782161559) (lf 118209782161559)) (lf 7852171315) (lf 14967005387) (lf 3375425)) (node (lf 8117414157133615939732) (lf 95509714816837451367415836) (lf 59930564976683) (lf 3473789))) (node (node (node (lf 92919001325703) (lf 16643981342) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 128656552321162) (lf 139104933028053)) (node (node (lf 97316510998665) (lf 12483084346) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446959) (lf 14564368533) (lf 3244301)) (node (node (lf 88520954929301) (lf 16913309820) (lf 88520954929301) (lf 88520954929301)) (lf 3691307031) (lf 16980353237) (lf 3359055)) (node (lf 35736342749209) (lf 139100905906333) (lf 1071986469458493610) (lf 9664462864))) (node (node (node (lf 9597722763) (lf 1876003) (lf 9597722763) (lf 9597722763)) (lf 129204361715851) (lf 14027432077) (lf 843863)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 8191327264458147414166) (lf 3408159)) (node (lf 17044376608779) (lf 66524816023593) (lf 106994141352965631956762658) (lf 3514795)) (node (lf 106113677893777) (lf 106115489988768) (lf 132507057627309) (lf 105563317338136))) (node (node (node (lf 112710479093899) (lf 11677491246) (lf 112710479093899) (lf 112710479093899)) (lf 12684992683) (lf 62127843434513) (lf 16712007896)) (node (node (lf 954862087519248530) (lf 835662) (lf 954862087519248530) (lf 954862087519248530)) (lf 92487031301390908245950482) (lf 103972048106303450790821912) (lf 3457327)) (node (lf 51131384569877) (lf 103366643761306) (lf 6912794663) (lf 3457393)) (node (lf 1384611) (lf 56630687948871) (lf 132507192107185) (lf 95667980976156))))) (node (node (node (node (node (lf 1204359) (lf 10469621788) (lf 1204359) (lf 1204359)) (lf 1876137) (lf 13423403142) (lf 132506789224625)) (node (node (lf 112711552966797) (lf 11677777966) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 53331750363153) (lf 1711436585126035516)) (node (node (lf 47830836387863) (lf 16912449614) (lf 47830836387863) (lf 47830836387863)) (lf 133603213615283) (lf 136903762043033) (lf 3277107)) (node (lf 103914654638235) (lf 35738222026781) (lf 66528037642313) (lf 3309941))) (node (node (node (lf 10134610055) (lf 12885426206) (lf 10134610055) (lf 10134610055)) (lf 3825541159) (lf 14564270217) (lf 133605831098546)) (node (node (lf 95667176464518) (lf 131953610063926) (lf 95667176464518) (lf 95667176464518)) (lf 131403384971431) (lf 16309182611) (lf 3293443)) (node (node (lf 963870385950048390) (lf 16643981408) (lf 963870385950048390) (lf 963870385950048390)) (lf 93091568025198314593337364) (lf 122060556353690) (lf 3547567)) (node (lf 17044242358287) (lf 103916399665309) (lf 131407546245347) (lf 85771570872336))) (node (node (node (lf 900803498022609030) (lf 12482723875) (lf 900803498022609030) (lf 900803498022609030)) (lf 58827831894059) (lf 7315529805) (lf 9298276040563618513076)) (node (node (lf 7674638247921714299016) (lf 138550948364346) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 5973401671) (lf 3162391)) (node (node (lf 119307280507017) (lf 16912449638) (lf 119307280507017) (lf 119307280507017)) (lf 100617260679318) (lf 139103053717661) (lf 3359063)) (node (lf 18143888220177) (lf 9298010295745849426076) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 15704809578) (lf 11476787339) (lf 11476787339)) (lf 8633913990596238000266) (lf 1504246261309063238) (lf 8121131113)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 1777753) (lf 3178789)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 893029) (lf 3342697)) (node (lf 105563922038928) (lf 11953940565911115726914) (lf 9298240007367613317292) (lf 10201374744)))) (node (node (node (node (lf 1335443) (lf 15369207836) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 4899528713) (lf 1085498367650955440)) (node (node (lf 43431850270727) (lf 136351119769646) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 131955422757064) (lf 139104127525053)) (node (node (lf 47830836371463) (lf 14362132566) (lf 47830836371463) (lf 47830836371463)) (lf 133603213598867) (lf 1117012018828214424) (lf 3359035)) (node (lf 121506840682645) (lf 68723570860077) (lf 136905372803241) (lf 3342711))) (node (node (node (lf 13355901063) (lf 786462) (lf 13355901063) (lf 13355901063)) (lf 3825541129) (lf 58829174317131) (lf 68727597867061)) (node (node (lf 82208726765350394861289480) (lf 105565599039546) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1071953480082866318) (lf 5973385237) (lf 3514795)) (node (node (lf 48932092846103) (lf 15705350250) (lf 48932092846103) (lf 48932092846103)) (lf 12685058197) (lf 1810525) (lf 3260741)) (node (lf 1288046537603203086) (lf 139100906021021) (lf 130307900334251) (lf 95667175669776))) (node (node (node (lf 1006739467) (lf 1335363) (lf 1006739467) (lf 1006739467)) (lf 96218878664843) (lf 7315496973) (lf 991347)) (node (node (lf 1204243) (lf 12885688384) (lf 1204243) (lf 1204243)) (lf 91882494582086001678942224) (lf 12617969311018801217558) (lf 3162395)) (node (node (lf 7969714099905612644488) (lf 138554169589866) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 53332555800657) (lf 3277145)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 132507057873101) (lf 85772107743256))) (node (node (node (lf 13624500363) (lf 16241680498) (lf 13624500363) (lf 13624500363)) (lf 4094042157) (lf 1712209) (lf 8121032761)) (node (node (lf 15944596496403) (lf 16241279043) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607889) (lf 53332287348761) (lf 3309861)) (node (lf 12550643867) (lf 103916399648939) (lf 1941733) (lf 3506539)) (node (lf 417827) (lf 1745101) (lf 131957436268718) (lf 131951596797976)))) (node (node (node (node (lf 4764803079) (lf 133051376877596) (lf 4764803079) (lf 4764803079)) (lf 56628003266567) (lf 14027399367) (lf 7718330419)) (node (node (lf 43432789794827) (lf 12214362166) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 1728595) (lf 139104060407996)) (node (node (lf 118207768879251) (lf 136353804124246) (lf 118207768879251) (lf 118207768879251)) (lf 8929061901273685835922) (lf 14832787659) (lf 3522875)) (node (lf 121508719730837) (lf 35738221912093) (lf 1080992018976014504) (lf 3375485))) (node (node (node (lf 9740205152083120300038) (lf 15704342558) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637749927) (lf 13758980235) (lf 136905641320629)) (node (node (lf 114908697059465) (lf 12483035194) (lf 114908697059465) (lf 114908697059465)) (lf 35737416622125) (lf 16443416787) (lf 3211529)) (node (node (lf 84628054252200188107210772) (lf 16242221170) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 53332555702301) (lf 3162443)) (node (lf 35736342749213) (lf 139101174472877) (lf 129207851638955) (lf 9664225296))) (node (node (node (lf 2885902347) (lf 14362632278) (lf 2885902347) (lf 2885902347)) (lf 129204227498123) (lf 13758980237) (lf 942183)) (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 122610110881943) (lf 3490077)) (node (node (lf 972865490711117960) (lf 136355683172466) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737953542169) (lf 1585320401323032608) (lf 3408225)) (node (lf 53330676293649) (lf 106115489988768) (lf 130307900154029) (lf 95667712540696))) (node (node (node (lf 95117487743115) (lf 100067235512366) (lf 95117487743115) (lf 95117487743115)) (lf 7315365933) (lf 44535523123217) (lf 136905574121688)) (node (node (lf 99516339658901) (lf 786510) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 66526963769417) (lf 3244331)) (node (lf 1286173) (lf 846779546229620890) (lf 7047274535) (lf 3285391)) (node (lf 1466531) (lf 1630279) (lf 1657386792527724592) (lf 10469228572)))) (node (node (node (node (lf 9597689991) (lf 1335326) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 14564335817) (lf 133605898215603)) (node (node (lf 96216999387271) (lf 12214640694) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510375) (lf 16309199059) (lf 3187075)) (node (node (lf 118209782145171) (lf 835680) (lf 118209782145171) (lf 118209782145171)) (lf 4094107701) (lf 14967005339) (lf 3408193)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 1630362445917470794) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 16912449566) (lf 110511187370119) (lf 110511187370119)) (lf 1044931881915957384) (lf 1679437) (lf 139104933028021)) (node (node (lf 114910844559501) (lf 128655343566906) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688721) (lf 16443482325) (lf 3293453)) (node (node (lf 84122774184073) (lf 15704342630) (lf 84122774184073) (lf 84122774184073)) (lf 100617327796375) (lf 14832803997) (lf 3408207)) (node (lf 53328528793625) (lf 7084401006900703232156) (lf 1062978719843958954) (lf 9664503824))) (node (node (node (lf 10403029131) (lf 1335397) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 15906611405) (lf 843831)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 999917878962176150) (lf 3440927)) (node (lf 32437673631771) (lf 66524816023577) (lf 128658163130530) (lf 3539297)) (node (lf 106113677861009) (lf 12953452704) (lf 139104127393965) (lf 10201096216))) (node (node (node (lf 112711552835723) (lf 11677581358) (lf 112711552835723) (lf 112711552835723)) (lf 11611234445) (lf 62128917192781) (lf 2072701)) (node (node (lf 1237015) (lf 15704342606) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 136903762043093) (lf 3506479)) (node (lf 85835946946058649289785356) (lf 102816283967642) (lf 1908841) (lf 3482023)) (node (lf 1417379) (lf 47834057990151) (lf 132507192074449) (lf 100066027552796))))) (node (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 14362927238) (lf 1085498367919587536)) (node (node (lf 918828891648401546) (lf 128654538260526) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992653) (lf 62128917192721) (lf 139104664527069)) (node (node (lf 30238650327059) (lf 14362083414) (lf 30238650327059) (lf 30238650327059)) (lf 102816619585683) (lf 136903762026649) (lf 3473717)) (node (lf 121506840682651) (lf 68723839311931) (lf 66528037642281) (lf 3342709))) (node (node (node (lf 11208351879) (lf 548894) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 15638012041) (lf 2007157)) (node (node (lf 95667109314694) (lf 133053121708086) (lf 95667109314694) (lf 95667109314694)) (lf 131403384938639) (lf 1089988771796639890) (lf 3326211)) (node (node (lf 1253401) (lf 16912449632) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 122060556288154) (lf 3178821)) (node (lf 1288047087694594070) (lf 139100906021045) (lf 131407546245323) (lf 9663922192))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026554891) (lf 5436448781) (lf 9150688575524852891828)) (node (node (lf 7674638256168252850316) (lf 12885450816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446953) (lf 48934106488855) (lf 3277079)) (node (node (lf 119307817394325) (lf 131957099724906) (lf 119307817394325) (lf 119307817394325)) (lf 12282282134) (lf 139103053652125) (lf 3539287)) (node (lf 53328528777241) (lf 9298023808193998979228) (lf 68726792478765) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 16107044899) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 1504246261309063182) (lf 8121131097)) (node (node (lf 14161436819) (lf 835651) (lf 14161436819) (lf 14161436819)) (lf 106114751733905) (lf 53332287348821) (lf 3195173)) (node (lf 10537361555) (lf 1414163272303001626) (lf 958565) (lf 3359083)) (node (lf 1335331) (lf 1679561) (lf 16175194347) (lf 15369175064)))) (node (node (node (node (lf 89070240874630) (lf 10469818396) (lf 89070240874630) (lf 89070240874630)) (lf 1368103) (lf 5973352521) (lf 1085497268139327664)) (node (node (lf 25840603766799) (lf 138550143057966) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 114912656949392) (lf 139104597410012)) (node (node (lf 47832447049751) (lf 128657222615126) (lf 47832447049751) (lf 47832447049751)) (lf 6863008549520194945170) (lf 14967087315) (lf 3391803)) (node (lf 103914654638221) (lf 68723570860061) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 13356032135) (lf 827422) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 12175202411205714526218) (lf 112434528969722038816768052)) (node (node (lf 82209907429036952849072140) (lf 12482797626) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1071953480082833550) (lf 7852433429) (lf 3547567)) (node (node (lf 48932092846101) (lf 16107044965) (lf 48932092846101) (lf 48932092846101)) (lf 16443220149) (lf 68725987057749) (lf 3293509)) (node (lf 1318945) (lf 106115557138589) (lf 130307900137643) (lf 100065222246416))) (node (node (node (lf 2885787659) (lf 639011) (lf 2885787659) (lf 2885787659)) (lf 129204361732267) (lf 14027432139) (lf 991335)) (node (node (lf 1543675923) (lf 12885729344) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 122610110882003) (lf 3244315)) (node (node (lf 972865490711134356) (lf 133057014022256) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737953558553) (lf 1585320401323098192) (lf 3244381)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 132507057873069) (lf 10200793112))) (node (node (node (lf 7453250302387237781643) (lf 16643981347) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288702989) (lf 53331750412365) (lf 8120901689)) (node (node (lf 46731190542357) (lf 16643981379) (lf 46731190542357) (lf 46731190542357)) (lf 7084346957107568115856) (lf 66526426882073) (lf 3326245)) (node (lf 12550627475) (lf 103916399648923) (lf 2007269) (lf 3539307)) (node (lf 811043) (lf 1876173) (lf 1974385) (lf 133051108442136)))) (node (node (node (node (lf 1543626759) (lf 136349911810076) (lf 1543626759) (lf 1543626759)) (lf 88859811120682653817520134) (lf 14564270279) (lf 134706483716307)) (node (node (lf 43432789794823) (lf 12214452278) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417102) (lf 14430150867) (lf 1958111)) (node (node (lf 100615582834823) (lf 138552827412566) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 14832787611) (lf 3277117)) (node (lf 6936696433977169445004) (lf 68723839311917) (lf 1117020815994978472) (lf 3391869))) (node (node (node (lf 9740205152083657170950) (lf 16107044894) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879653513) (lf 129206375243915) (lf 139104664576213)) (node (node (lf 114909770817679) (lf 12483076154) (lf 114909770817679) (lf 114909770817679)) (lf 35737416622121) (lf 14832836821) (lf 3293449)) (node (node (lf 84628054252200188107210760) (lf 16643981413) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772698647) (lf 68725987057693) (lf 3244363)) (node (lf 53328528793629) (lf 139101174472861) (lf 1071986469458690250) (lf 9664315408))) (node (node (node (lf 5033385995) (lf 786467) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 14832771277) (lf 942167)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 122609976631447) (lf 3522845)) (node (node (lf 1269787) (lf 138554706460786) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 1585320401054597152) (lf 3473761)) (node (lf 88521223381137) (lf 12953551024) (lf 139104396091597) (lf 100065759117336))) (node (node (node (lf 112709673787531) (lf 102266258800686) (lf 112709673787531) (lf 112709673787531)) (lf 7315234829) (lf 62128917192783) (lf 16712106216)) (node (node (lf 117108525703317) (lf 827470) (lf 117108525703317) (lf 117108525703317)) (lf 32439150206995) (lf 53332287234073) (lf 3359023)) (node (lf 33537051025421) (lf 103366643826858) (lf 6913024071) (lf 3375473)) (node (lf 1859747) (lf 47834058006599) (lf 1657386792259289136) (lf 10469269532)))) (node (node (node (node (lf 10134560903) (lf 11677319198) (lf 10134560903) (lf 10134560903)) (lf 783718705347707014) (lf 15638077641) (lf 134156727894226)) (node (node (lf 783705509597364358) (lf 15369420854) (lf 783705509597364358) (lf 783705509597364358)) (lf 131403519221931) (lf 16309215443) (lf 3195139)) (node (node (lf 118209782145159) (lf 15704342624) (lf 118209782145159) (lf 118209782145159)) (lf 3825639445) (lf 14966939803) (lf 3473729)) (node (lf 8117414155484147122316) (lf 106115557187757) (lf 1630362445917470762) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 11678277678) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 5436448843) (lf 136905641074869)) (node (node (lf 114910844690577) (lf 131953878499386) (lf 114910844690577) (lf 114910844690577)) (lf 35737416605713) (lf 14832803989) (lf 3457297)) (node (node (lf 119307280507029) (lf 16107044966) (lf 119307280507029) (lf 119307280507029)) (lf 100617260679318) (lf 16980353229) (lf 3457359)) (node (lf 35736342749201) (lf 9298023808194401697964) (lf 1071985919098699946) (lf 15369109520))) (node (node (node (lf 11476770955) (lf 1876131) (lf 11476770955) (lf 11476770955)) (lf 6862972516324592599178) (lf 14832738445) (lf 712759)) (node (node (lf 12013723795) (lf 639043) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 972895731106496662) (lf 3473695)) (node (lf 32437673615379) (lf 94300641405253634983526424) (lf 133056209641634) (lf 3260771)) (node (lf 88521156264080) (lf 581699) (lf 9298240007368016167084) (lf 10201186328))) (node (node (node (lf 95118293082253) (lf 117659421818926) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 53331750395921) (lf 1711436585663037532)) (node (node (lf 17044108140563) (lf 16107044942) (lf 17044108140563) (lf 17044108140563)) (lf 100617462112403) (lf 119311441764505) (lf 3522863)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 66528037642343) (lf 3506545)) (node (lf 1482915) (lf 56630151012359) (lf 132507192074417) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x256e3dd82bd1101 0x21e615e82cb10f1 0x21e43d682bb0f65 0x257623b846490f3) (w 0xa5a4afc41d07e5 0x1e8436c4961811e 0x69c4b2c71b12c7 0x25a627c87e892cf)) (q (w 0xf3a4b5c7a10e35 0x13e43f6496d92ca 0x1c8a4b7c9511242 0x25a448e47238d5e) (w 0x1ab439049699286 0xfca4b8c6e107a2 0x1e8437b49738a06 0x25de0e1855692eb))) (q (q (w 0x6ac4bcc9630ea5 0x1c363d0870c92f7 0x25f649f84870f81 0x257a4b5c96b0ded) (w 0x1e843bb497f889e 0x260e23183f29303 0x1b024c2c6af0dc5 0x8fc1bd46c18eb6)) (q (w 0x1bdc0d4829702ae 0xd1a358c6b10db2 0x1bde08b86d9843a 0xf424c3c9750eed) (w 0x1df436f49898576 0x83c1a4498b8df6 0x121c0e88556931b 0x264608c84e0931f)))) (q (q (q (w 0x264e32786511219 0x264c4a1865b1229 0x194432f88a8932b 0x24543298898932f) (w 0x194c4504999932e 0x19744a1499b8c9e 0xa5a4cdc99b1152 0x207c411899d848a)) (q (w 0x70c0df87ba933f 0x155c33885f69343 0x1c6c3a9877707a2 0x7d4186800e8ce3) (w 0x1b943c887029347 0x1a02381c1f905f6 0x1221c5c62d0716 0x1074270462d8042))) (q (q (w 0x105420249a5882a 0x26a603385ba934f 0x262c0d449ab855a 0x6f408181aa935b) (w 0x26c6386871a935f 0x70c1c383cd06ca 0x26d62e586069367 0x188a4dbc5050cf5)) (q (w 0x25940d549b98c62 0x1e643aa4965879e 0x162c33a49bb8f2e 0x26fe42a800e937b) (w 0x1c844e0c75b0eb1 0x1cfe3be873e9387 0x1bf44e2c75b0e81 0x15524e4c469138f))))) (q (q (q (q (w 0x1e6438e49cb92f2 0x5ac00749cd8f2e 0x1e6438749cf82ce 0x273a4e9c6db13a3) (w 0x3a4e7c16d108e 0x212c00749d590e6 0x216642c800e9097 0xf12423c847001d)) (q (w 0x275e1ec83dd0502 0x1bbc1f286a90e61 0x13fe27f897293b3 0xf3a4b9c49f09b1) (w 0x1aac37d49db9386 0x277e38f829913bb 0xfcc42fc85f001d 0x278e17a836693c3))) (q (q (w 0x27962b6856f0d1d 0x25623a2c7a10e89 0x1e024f3c9170ca2 0x4924f4c5f70d5e) (w 0x197c44949eb81ba 0x20aa4f7c8cb13db 0x3a4f8c8210cbe 0x1abc37f48439086)) (q (w 0x27d612682ac93e7 0xed44fbc2cf07b5 0x27ee32f88aa93f3 0x1d4a4fec53f07e5) (w 0x1e643cb47458e8a 0x1b8635686e08f2f 0x8324ffc5050cf1 0xd444924a01846a)))) (q (q (q (w 0x1b9a501c89b119a 0x28160fc870b0f26 0x281e48386511249 0x215648588550419) (w 0x1a42504c72707c9 0x832505c56d0ade 0x230a439c93b10e6 0x20ea506c8b30ca2)) (q (w 0x20ea507c82b0ca2 0x1aa43774a118ca6 0xc7c39886a983f2 0x18c433c431f87ca) (w 0x284e0b8837a8ddf 0xe7c1eb827906ed 0x15bc31a8a00942b 0x28060f886790cf6))) (q (q (w 0xdda50bc3a306f1 0x1d4a50cc37900d2 0x287614c8a1b92ea 0x95c42c4a1f8aaa) (w 0x128426e4a219102 0x289612c82aa9447 0x289e46d864d11b1 0x28a644d86531249)) (q (w 0x28ae465865711b1 0x1882516c2dd07ad 0x17dc3f64a2f8c62 0x28ce4ef83ce9463) (w 0x1d4c51ac7a10e75 0x19d251cc469146f 0x11a44144a3b8c62 0x28fe39f86de947b)))))) (q (q (q (q (q (w 0x175c3054a4188d2 0x12fc0ca80fa9487 0x29040d5432d865a 0x1d040d58a3c948b) (w 0x1bf435586ad0dbe 0xc9c1a046ad8df6 0x1d0606b832c8df7 0x28f649c86511215)) (q (w 0x291e1c383851031 0x292645d8385101d 0x292e40a83851181 0xd7a526c9710355) (w 0x293e49b8a05940a 0x11a241fc83f001d 0x21440074a518e7e 0x294e19480fa90a3))) (q (q (w 0x187a52ac5410331 0x6aa52bc5690ade 0x87a52cc2991316 0x107c2cb421f83e2) (w 0xaba52dc60b0c12 0x244a52ec21905aa 0x298632d8a5f8caa 0x22ec419815d101d)) (q (w 0xe7417e837694c7 0x15ac2b7867694cb 0x44c183834294cf 0x1074211860c94d3) (w 0x29b6355877a94d7 0xa242dd4a6f8bee 0x1e843b34a7184f6 0x1e8612283688ecf)))) (q (q (q (w 0xae41e84a73871e 0x277e4ef83d094eb 0x30253bc16d03bd 0x136a53cc05f00ca) (w 0x27341e644db892e 0x29f624b83f294f7 0x29fe236860b129d 0x1a6a2f1c56d0bc5)) (q (w 0x43728a818f22 0x90c1238a8383f2 0x2a1621280468487 0x2a1e14b896b079d) (w 0xcfa544c2b9070e 0x1a6c000433f85ea 0x1e5c3bc469b8d3a 0x2a2e31386808d3b))) (q (q (w 0x1c3c546c7990df1 0xd3c1a887f0951f 0x26c64d883689523 0x2232549c3c507ad) (w 0x1c5254ac8c3048a 0x15a42af46af8d5e 0x1c343ca455f83ee 0x182c20f848e8e2b)) (q (w 0x172c2dc4a978c12 0x1cee4c0873a9533 0x1aae3bd86ab0e3d 0x27f23bdc5cb0d1d) (w 0x2606290853b8a76 0xab23b5c77d0ed5 0x1da24fec27b0502 0x12d42534a9b8f32))))) (q (q (q (q (w 0x2a7e2e08694953b 0x1da24c3c987052d 0x12f434a4769951a 0x1cd63c88734951b) (w 0x10be1f2842f0e4e 0x235a550c3a30d25 0xae43e24aa38c1a 0xa3c15d8aa59112)) (q (w 0x2a9643c8aa4954f 0x236a554c5c30d09 0x127c295435386a6 0x2ab62e185f49557) (w 0x2abe015802f09c5 0x165a558c4b707e5 0x2ace303860b0472 0x2ad625c842507e5))) (q (q (w 0x10ea55bc4530875 0xc9c1de4ab980d6 0x1c3c3cc873c9577 0x2af62be867a8e1f) (w 0x1bfa55fc2390cf5 0x1f4c00746ff93d2 0x454087268fa7 0xcc018872787ca)) (q (w 0x4d409b80ef01da 0xc9c1ec4031838a 0x3b62f5855c8067 0x716345832f0c95) (w 0xd220fdc1fb001d 0xc241be49e98612 0x2b061cf837a9503 0xf624ecc9d903f1)))) (q (q (q (w 0x1a3a561c3dd0502 0x164433a4ac58972 0x15762b4855c958f 0x10e102804307e5) (w 0x155a4edc9db0aa5 0x1d6c3bf4ac9890e 0x2b3624f84dc9597 0x2b3e29f84330a4d)) (q (w 0x187a4c8c4ff1321 0x12742928ad1897a 0x138c20b84dc95a7 0x2b5e4bc855295ab) (w 0x14840ab852d034e 0x2b6624f854b1556 0x2b6e29584510a49 0x189256ec105034d))) (q (q (w 0xbfc1a14adf8612 0xd9c4e981a895c3 0xda2571c387037e 0x57456e8ae593a6) (w 0x2ba6144868e95cf 0x2ae62928ab90a41 0x191a575c3990799 0x1822576c32b0c36)) (q (w 0x170c2ce4aef85d2 0x8c20d804895e3 0x2bd60ec83d895e7 0xdda57bc5db07e5) (w 0x155a57cc32b065e 0x2bf60d48afb92f2 0x69a57fc09108f2 0x740244b0182ba))))))) (q (q (q (q (q (q (w 0x16da581c0cb018e 0x2b2c3ac4b058ba2 0x2b2e18486208eb3 0x1192583c4390b7d) (w 0x2c2e2ab8b09946e 0x19e2586cafb034d 0x17c2587c63309fa 0x9745404b1188ee)) (q (w 0x2c5623985569627 0x21fa58bc2e707b9 0x8c410f4b198cb6 0x2c762a58b189637) (w 0x223258fcb191109 0x2c8e4428b218c9e 0x2bd2592c21b068d 0x1cc41f24b278742))) (q (q (w 0x52a594c46f0e63 0xedc57a4b2b8072 0x27364e68684965b 0x1552597c08b0355) (w 0x101426c4b3188da 0x2cd64bc81a69667 0x2bae3ae872315d5 0x137259bc1dd07b9)) (q (w 0x154a016c4d9005a 0x1d642a74aeb95d6 0xba41eb4b398be2 0x2cce0168b329677) (w 0x87a59ec4770be9 0x2cfe1a083430056 0xfca5a0c10f034d 0x3841a14b43893a)))) (q (q (q (w 0x18d41808620968b 0x1cae39583e4968f 0x16ea5a4c6310d1d 0x2b625a5c23f0856) (w 0x1014271881f01fa 0xd1a56ccb3309ca 0x2b645a6caaf023e 0x71c442865d10ea)) (q (w 0x1fec59985050faa 0xfcc21985210a82 0x2b662a588811106 0x2c7a5a7c5b30c49) (w 0x14ec5a44ad995b2 0x2d4e11a859496a3 0x2d5631a83010c45 0xf925abc6270cfd))) (q (q (w 0x10cc290472f8e5e 0x1894195864a96b3 0x2b645904b5b8c3e 0x1b8c0d54ad9910a) (w 0x1552371c72501fa 0x2445aec467146e 0x28e651c855696bf 0x5c42954b618122)) (q (w 0x2d9627e8b3296c7 0x2c7456c88851632 0x179c5594ad9910a 0x221456c8b209567) (w 0x2c6617a836495b3 0x6a258ec3a106f1 0xac1a04b218122 0x29040d44b678686))))) (q (q (q (q (w 0x3f44c64a418122 0x18b6119862c931b 0x1572529c0d914a5 0x7d4189455d83ee) (w 0x8860f882208627 0x191a321c56f0c85 0x15bc32446478ade 0xc460fa83108c93)) (q (w 0x98212fc1f304bd 0x7cc132426183e6 0x98e0f9826284cb 0x191218ac1f50629) (w 0x7d418746458ade 0x192e2b7864a861f 0x164a2f0c56d0bc1 0x15ac2ca45938ad6))) (q (q (w 0x17962b685e48b2b 0x165a2efc56d0bbd 0x152c55545978ad6 0x2a961e48aa49557) (w 0x3b255ac56f1569 0x15bc57640ed83ee 0x71625e81c495db 0x1002124c1eb0491)) (q (w 0xf84218440187be 0x16262b185888863 0xbea317c5670c5d 0x15942e442fb83da) (w 0x85e0f482168b93 0x2c922adc1ef0ab5 0x7b43814b25822e 0x1c0e4378a4e83db)))) (q (q (q (w 0x2121c1eb0485 0x1a9c00046a58d4a 0x1a7e34f80008d4f 0x2350c6a10001) (w 0x1b940fc40018d46 0x1b9637381f88d47 0x7e2373c6e903f1 0x1bb40fc46e98dd6)) (q (w 0xc96383832483f3 0xf92375c72907c9 0x1e2c33043e58e5a 0x19863c686608ddb) (w 0x1b22369c7990da5 0x1df435f46c98f1e 0x1b563ad86d48d7f 0x1b2a361c7250d85))) (q (q (w 0x1c9436b46cb8e4a 0x1b163c886c48daf 0x1bc2366c7910d99 0x1e4c34f46f18f22) (w 0x1b963c986e48d3f 0x1a82375c7930dd5 0x1e2437346a18f12 0x1c1e3c4872a8dcf)) (q (w 0x2392c7750ebd 0x1dd437440018eea 0xf963ba83e48dd3 0x1af235bc7510d6d) (w 0x1d4435246bd8ea2 0x1ca63a8872e8d4b 0x1bca35cc7190d71 0x1c6435346f38e32)))))) (q (q (q (q (q (w 0x7c60f8800e8d4f 0x3a0ffc1ff001d 0x79c00741f783ee 0x7ce0f9800e83cf) (w 0x3a0fac1f5001d 0x213400741fd83fa 0x1cae42e800e8e33 0x3a396c81d001d)) (q (w 0x21b4007472f90c6 0x1d6e434800e8ea3 0x3a3afc7f9001d 0x2194007477590e2) (w 0x3e3d5800e8efb 0x832003c0070419 0x34106400b8016 0x15841f1855a801b))) (q (q (w 0x3b62b480ec841b 0x7122adc4b515d9 0x6c457341c58ade 0x1e2e0e08afe8f13) (w 0x1a023c6c9d106cd 0x8410f478f8e2a 0x2c00381f48f23 0x1e661c283cc8f27)) (q (w 0x98a3d5c45d0c15 0x9ec13147f980d2 0x3941be881d86f2 0x1aac2fa484d8012) (w 0x218e107834690bb 0x1892432c4b315a1 0x6a2434c621096a 0x21c6235886d947e)))) (q (q (q (w 0x181c30682850bc5 0x1a4c14485e0949f 0x43408486a695a3 0xe5c3544ae78356) (w 0xff41fb872695db 0x217642e83ce87ef 0x2c0068007107d 0x21b6436846695ff)) (q (w 0x1a525b4c09108f6 0x47c41f4b6b8746 0x8c41a04b6d823a 0xc2440e8a8096df) (w 0x2341ff8468903b 0x2dc607e84e0811b 0x1dca5b9c02703e1 0x9d43b9c5c90e52))) (q (q (w 0xf6414082f296eb 0xe7c1ed4b7787ba 0x170c2f84b7985c6 0x2df60ab81a696f7) (w 0x18ec568cad10d1d 0x2e060ab852696ff 0x14825c1c63b0d1d 0x189c33c4b858856)) (q (w 0xf4435585f6970f 0x2e2e0738b449713 0x191a5c6c32f0d29 0xfd42714b8f865e) (w 0x2e4e01484e29723 0x2e3e3478b8f0d29 0x276a57fc88315fd 0x151c1f94b95839a))))) (q (q (q (q (w 0x8ec0a945458a8a 0x2b1625b8ac4972f 0xde25ccc1d30799 0x10543034b9b8656) (w 0x107c3044b9d8832 0xbb43064b9f8c16 0x18dc24c861e9743 0x2e9608d84e09747)) (q (w 0x11925d3c6390c41 0x14e25d4c4430882 0x16da29cc7070e9e 0x2a3a7c5cd0866) (w 0xbb41ee4bab875e 0x10c25d7c1db175b 0x14e234846500a6 0x26d25d8c4550185))) (q (q (w 0x11042ce49b58bce 0x1aa43b24bb38892 0x2ed62f386988ecb 0x2ede34189bb0aa5) (w 0x2ee61e689c30aa5 0x149a5ddc16b1555 0x14a25dec1710872 0x5425dfc1710872)) (q (w 0x10ac2334bc194a6 0x18825e2c08b1787 0xeac1314bc78c4e 0xe8c1bd4bc986fa) (w 0x2f361c28b949797 0x69a5cecb9d09b1 0x108c4da4bcf9396 0x172c5ce8bd1883a)))) (q (q (q (w 0x5a41bd4b9d8bce 0x188c0ab89e297a7 0x39c4264bd58a4a 0x54c3a08154909b) (w 0x94c1bd474187b2 0xc241a04bd7873e 0x15662ac8bc697b3 0xfca5e3c5370aa9)) (q (w 0x19da5edc5410a7a 0x1bd41244bdd8c4e 0x1cd45044bdf8dce 0x100c2704be180a6) (w 0x15544dd868497c7 0x1a3a5f2c537071e 0x139433c4be78bae 0x2fae2c583f297d3))) (q (q (w 0x2fb628084fd07e5 0x2fbe284850707e5 0x2fc644586551109 0x257e25b845712bd) (w 0x19e25f9c58b0cf5 0x4ac0d54bf58c92 0xe1c1e6412b8162 0x2fe61c383ce97ef)) (q (w 0xfd42688b851615 0x19da268c54b09ca 0x10cc5824b858c7a 0x174c1d58694960b) (w 0x18f41d3869297f7 0x1a541b885bc97fb 0x2b3e2198acf0ba2 0x2ffe1bd80e30621)))))))) (q (q (q (q (q (q (q (w 0x1a5c5674c0186ee 0x18fc33c4acf960a 0xe9417e8378960b 0x301619786489807) (w 0x54a603c58d0cf5 0x80c3244c09807e 0x127c56c4c0b8b2a 0x221432d887f0a02)) (q (w 0x182a606cb2317e2 0x106426c4c0f88da 0x18d433c4ad995b2 0x29ee53d86829823) (w 0x2c7c24f854b15b1 0x304e252862495b3 0x2c8c6068ad90cf5 0x170c59c4ad997e2))) (q (q (w 0x134c1a14b3988ee 0x3056172860e981b 0x157430f4c178bb6 0x306260dc6731833) (w 0x1d543cb867f0c4e 0x307623b85c30a9e 0x2db260fc103034d 0xfd43fd84e302d6)) (q (w 0x28d41b38465071e 0x153c3ae87530d5e 0x55c2a58bf1093e 0x117422985208ff7) (w 0xbac60b8afe96db 0x11b423c860f0f5a 0xdac2cd867e8f5b 0x1d743aa86af0f2e)))) (q (q (q (w 0x21dc3d6854f0ff6 0x189443a82f50612 0x18d4442855d0cba 0x30744448c190c4e) (w 0x55c27288871836 0x2c8c5f68b6d15b6 0x2fc424f854b1106 0x1fee29f8b488b37)) (q (w 0x2fb45b6859b111e 0x2c8c441849f0a96 0x2b644408b1f17e2 0x21de07e84e28b37) (w 0x55c27284d1161a 0x1eb2268c54b0a4a 0x11dc4448c190c6a 0x207c0de8c1b09a2))) (q (q (w 0x2fb42828b6d0faa 0x2c7c441849f0a96 0x2b644408b2317e2 0x2fb2268c59b0a5a) (w 0x166e24f854b16da 0x2cca3d6c9c10aad 0xfca3eac4d90832 0x1f5433d488388ae)) (q (w 0x2e02442c49f0a96 0xc241bc48878a5a 0x2fc44428b1e9113 0x2dea268c4d11646) (w 0x166c3fd488588ee 0x1764348459b97da 0xfcc2eb8b488ff7 0x2b6624e853b111f))))) (q (q (q (q (w 0x2cfa57fc39f07ad 0xc0904b1f8612 0x2dee11c85949647 0x19e25c0c5cd07e5) (w 0x12d41f94bf18c76 0x306e2c6821e9833 0x1a4260ec63b07e5 0xb143544c218ba6)) (q (w 0x2dfe5bf83f29847 0x2e0e29d8b8307e5 0x30960d4815b15cd 0x17d2613c32f06f1) (w 0x2f6c2934c298eb2 0x30b607e81aa9857 0x3a2617c1df07b9 0x18a434140f381e6))) (q (q (w 0xb0416386a88c53 0x30ce0ab81a89863 0x7b261ac10f0355 0x76c1ec4c378632) (w 0x1ca43c2862e9873 0x30f62288ab09877 0x137261fc1711625 0x187a620c4a3023a)) (q (w 0x311624c8c438c66 0x311e252816f0a55 0xfca624c49d0c3d 0x2b162e58bd1158a) (w 0xdf25abc79716ad 0x1d642ab4c4b861a 0x13ac2ab4c4d8be2 0xfb42eb8b8e989f)))) (q (q (q (w 0x31461f685e0971f 0x2b24629c7590bed 0xbd41a04c55890e 0x1346268887c98af) (w 0x19d243ec63d0cf1 0x1db262cc68f12be 0x19cc3034c5b938a 0xf5a62ec5d70d1e)) (q (w 0x12e43244c5f8566 0x2b22631c67718c3 0x155a632c4871852 0x11540434c6798a6) (w 0x31ae2be85f698d3 0x31b601580e103e1 0xc7a637c25706f5 0x8a41378447095a))) (q (q (w 0x2082137c18102fe 0x14dc575431f8386 0xe6429b89da895b 0x31c61ae88a895d7) (w 0x7ca639c25906f9 0xe3c3424c7580d2 0x31e611f82ac98ef 0x225a4e6c9cd17f1)) (q (w 0xd745dc4c7b8132 0x25ac14b4c7d89f2 0x57c0b086a698ff 0x320e1c983cc9903) (w 0xe4c1e683210d05 0xad415b86a2990b 0xe1c4d88bf8990f 0xe041aa83cc9363)))))) (q (q (q (q (q (w 0x290e2448a429913 0x322e15a82b703f1 0x2bce579823b0cf5 0x32361bd832706f9) (w 0x227c006800b1085 0x32460b6837a991f 0x308e39882bf1845 0x187a647c007191d)) (q (w 0x1482649c4b90962 0xb4c1564c9592be 0x32661938692992f 0x326e29380e50a41) (w 0x32762ab89bb0d01 0x119a64fc30506ed 0x227c6474ca1946e 0x20840de889a991f))) (q (q (w 0x329618683789947 0x329e1d681650335 0x323a654c3af07b1 0x2c0a655c3b3075e) (w 0x32b6065823b084e 0x304e42189a31825 0x32be1cf839d191d 0x32c61bd80e306ed)) (q (w 0x1f8a659c7530aa5 0x280e1a78a030a0a 0x149265ac1cb0fe9 0x302c33c4cb78a76) (w 0xcac1884c0b8cf6 0x32ee2e085f49973 0x32f610082d314b5 0x8fc65fc9f3052d)))) (q (q (q (w 0x1bfe37f82989983 0x261e5568245130d 0xf1a661c44f091d 0xcf41be4cc5864e) (w 0x332606f81f4998f 0x14ac29384b31105 0x187c195830e9107 0x105c2024ccb8c4a)) (q (w 0x333e27184dd199b 0x127c3124cd18942 0x187c195862499a7 0x9ac5414cd5893e) (w 0x3354187862499af 0x17a41564cd9893e 0x7cc0f882b099b7 0xe140e483ce99bb))) (q (q (w 0x280e501889a8393 0xdec1be839d0621 0x338622e85e499bf 0x1682671ca8f06c9) (w 0x1dac2d147698ed2 0x80c189834299cb 0x2a0a673c347043e 0x1ec2108c2150422)) (q (w 0x299c49c4ce9857a 0x33b6272867499d7 0x2a0a4b5c96b0529 0x2bfa2b0c3e30ac2) (w 0x10642704cef85c6 0x1aec0384cf18846 0x1a2c60246bb8d42 0x33d622e85bc99e7))))) (q (q (q (q (w 0xd1a67bc4330a4e 0xa6a67ccce7004e 0xae45fc4cfb99c6 0x3306660875c99fb) (w 0x149a5e4cbc906f1 0x33fe5b184a70966 0xd9462bc20f18ad 0x34064f986af052a)) (q (w 0x2e02681c2131239 0x18c45654b8194d6 0x341e2c586069a0b 0x34262dc84530b7d) (w 0x2444685c65b127d 0x24c04c87a69a1b 0x20a404787b69a1f 0xfec2344d0f9a1e))) (q (q (w 0x344e23d85f69a23 0x3456452865d127d 0xf1a626c4771899 0x226a68bc19907ba) (w 0x32842ab4d039a06 0x7043d94ca188ee 0x20ca68cc8cd104a 0x34764158d1b8cb6)) (q (w 0x347e32d865d1131 0x3486486865f1141 0x3482691c65d112d 0x187c24f8d1f9a3e) (w 0x20a40ae88049a43 0x5744094d259162 0x2022693c8bf106e 0x154a694c82d02ba)))) (q (q (q (w 0x173c2dc4d2b8a6e 0x127c30f4d2d8bce 0x34c623b84669a5f 0x241a699c65b11f5) (w 0x2644124d358cb6 0x96c1584d379192 0xb6c46c4d398bd6 0x1c3a84d3b8f8e)) (q (w 0x2daa69ec9350016 0x1a69fc5c10a5a 0x34f26a0c2d5059e 0x1e4a6a1c2d5059e) (w 0x9926a2c2d5059e 0x1c4234d4784f6 0xaaa6a4c8b90016 0x2c00381f303e2))) (q (q (w 0x3536418800a9a97 0x1cb26a7c831000d 0x2dca6a6cd4f1a9a 0x2dce15682ab00c6) (w 0x352a6a4c00d1a91 0x346a64d4b801a 0x152c4154d4d9062 0x1a4425e86469a9f)) (q (w 0x2c006884a9aa3 0x2dca6a9c8d1000e 0xd226aac5e905a6 0xaaa6abc21d022e) (w 0x11642f14d598bd2 0xde26adc6090c1a 0x2fea6aec37d04f6 0x35461d585d31aa2))))))) (q (q (q (q (q (q (w 0x532546ca8d0c8d 0x17a465e4d5f807a 0x27f41bd4cbd8bb2 0x2a343224d618496) (w 0x11e424388fe8c8b 0x358e0768620951b 0x359640b84f90f99 0x119a6b3ccf10b2d)) (q (w 0x172c3044d69946a 0x35b62518cce9ad7 0x35be2958adb0875 0x155a6b8c21d0691) (w 0x35d62728d7388f2 0x1a426bbc5e70ab9 0x19c5554d798c62 0x35f61ce83d89af7))) (q (q (w 0x96422ec45d0bc1 0x20d26bfc6930d22 0x11743494d818b86 0x744632445d8d22) (w 0xb40904d8389f2 0x2d2441c4d8589ba 0x361e4158a0f0cae 0x116420f86010919)) (q (w 0x9401582ae9b13 0xd1c1a08cc90d2e 0x363629d86949b17 0x157c6c7c24f1a59) (w 0x364618582ff001a 0x19dc33c842316a5 0xfa45a9867a9b27 0x36566c986490972)))) (q (q (q (w 0x10e46cbc16b0a4d 0xfa41f6848e9b33 0x12441f384929b37 0x124e03483788923) (w 0x3676195832f15f2 0x20ea6cfc4770aa9 0x195432788391af2 0x368e2bf85f29b43)) (q (w 0x5326d2c6190abd 0xeb46484da78082 0x36ae1d183d69b53 0xda6d6c6571071) (w 0x155c2348413002a 0x1dea00ac4790162 0x183a5c6c5cb171a 0x368441d82810b16))) (q (q (w 0x36862ec88330c9e 0x20ec41c863118b1 0x20cc418864f0caa 0x31662ec8da1083e) (w 0x18dc290844f07e5 0x20ca6d0c54b093e 0x36846c34daf8caa 0x361e4188d8d0d16)) (q (w 0x20e46c3853b0d1d 0x361e2ec88311b5e 0x36bc41c8b510b2d 0x80441882810c1e) (w 0x20c46c68d870bb2 0x77a2cbcc590bb2 0x1ac0b94c598a86 0x18f41d386909b0f))))) (q (q (q (q (w 0x36c62c5853a9b43 0x19da6d9c65d1065 0x36bc41c4db58b1a 0x35346da86311b6f) (w 0x36ee2e586909b73 0x36f6603887d1a99 0x2fb46dfc65b1055 0x19cc418868f0bae)) (q (w 0x20c42c5853b1066 0x197c4104dbd9b7a 0x36f45c28db89b83 0x36f624583f29b73) (w 0xda26e1c16d0a49 0x25d4386829700a2 0x9142cf4dc5848a 0x37264e382989b8f))) (q (q (w 0xfcc624c6331891 0x13ac33d883a9b97 0x81c1e14dcd89ca 0x13ac67543c18782) (w 0x13bc3f143c39236 0x13b449244ef89d6 0x1f82277c4ef0fe2 0x1f3a6e7c90709f2)) (q (w 0xb541ee4dd189f2 0x375607383129ba7 0x336a6ebc32b0c36 0x181620f85950c0a) (w 0x13be2778dcf1229 0x336e3ef84ed11e5 0x3126e7c32b0681 0x4743964dd9884e)))) (q (q (q (w 0xb3c1da83d69bb7 0x377e03282aa9bbb 0xd1c1a080df0625 0x378e2f586989bc3) (w 0x1e9c3fa8487178d 0x2f1e0d781dd03b2 0x37961d983af1a99 0xaba4d5c25b1355)) (q (w 0x11840434ddf9bbe 0x68434a805d1bcf 0x2d2c41a4de98336 0x11e44cf829708ce) (w 0x207c3d388291a1e 0xba41718d4c903f 0x2d2e6d98820933f 0x2a226d9c64f1065))) (q (q (w 0x12e45c04a8983aa 0x2e0633d8d5b0cee 0x307a6f5c58d1ab5 0x106433d4c1f8362) (w 0x19ec2774ded89b2 0x142c33a4def89ca 0xfac2b783f10ad6 0x37ce29685249be3)) (q (w 0x20b26fac3a107b1 0x26864d087a703aa 0x323a6fbc479112d 0x16ea6fcc2e905c6) (w 0xfca6fdc5cd0866 0xb9c647463f8c7e 0x70444d4dfd85c2 0x380607a81549bff)))))) (q (q (q (q (q (w 0x3ac17a86270665 0x1e5c0bf83670d06 0x3ae1c786d313a2 0x380e04c847715f9) (w 0xfca702c4770aad 0x37fc41046418c82 0x38065f78e009bff 0x381e1f383ed0a15)) (q (w 0x31a2679c4bd19e5 0x15ac5a94c6980c2 0x25ce2a5897296a7 0x34623a7c5e70e9d) (w 0x122460b49a19342 0x1e4e0068792982f 0x35aa65ec2091979 0x47c6b84d198bce))) (q (q (w 0x280e1e48a029ad7 0x333a0f7c1ef0ac1 0x81c6a845618d2e 0x26ae2f589aa9aa3) (w 0x2d6a6b8c5011bd9 0x159c61d4b5b94ae 0x30ee5338d928acf 0x37aa575c1cd15d5)) (q (w 0x82c7004d938402 0x8460f482109bd7 0x28e05180030149 0x31f2052c53f159d) (w 0x6dc40c4acf83a6 0x22e46a44c7d924e 0x21a432586209173 0x2e4e0128b929a93)))) (q (q (q (w 0x37b6001800502e5 0xaa2700c39914f5 0x9d44ec4d479a8e 0x382e4e085529c13) (w 0x11e43e54e0d8a6e 0x11e44024e0f920a 0x9fc1324e118f4a 0x245a709c2ab1bbe)) (q (w 0x3856403890717ca 0x385e1898005043d 0x38662b5856d0c11 0x296a70dc3270685) (w 0xd1a70ec5e90432 0x1e5c5544e1f804a 0x30ec1a34e218eaa 0x38960348b729c47))) (q (q (w 0x20a2713c3fb120d 0x11dc48e4e2988ee 0x16dc036825e9c57 0x3bc4ec4e2d8b72) (w 0xc6025803081df 0x37823b2c7650b11 0xcbc33b4e2f8462 0x1eec23d88f49c63)) (q (w 0x19dc19583429c67 0x15fc33b883a9c6b 0xc041a04e378afa 0x18d461d83409c73) (w 0x34242f24e3b8602 0x3466e4e3d8b72 0xb546a0800b1c7f 0x343974e41859e))))) (q (q (q (q (w 0xb541678d410016 0x2c00687749c87 0x3562722c939000e 0x109c0244e47849e) (w 0x392e29d86929c93 0x352a726c4610111 0x142a727c39f073a 0x3741bc4e5189aa)) (q (w 0x1fe63fc83789ca7 0x39561ce820714ca 0x1a5272bc11b0685 0x15746a44e598bb2) (w 0x1a6272ec3091cb7 0x19143fd4e5f8a96 0x9fc1bb47fb8bb2 0x2c7c1188bd89cc3))) (q (q (w 0x2c00681f69cc7 0x1e4a732c569000e 0xb3c57f4e6785fa 0x39ae25a86489cd3) (w 0xf5a727c2191c9d 0x39b61ce8a65053a 0x1c5a737c091112d 0xb541eb46e98dd2)) (q (w 0x302e25e8c0a8e2f 0xb2738c3a11921 0x5643534e73893e 0x38846cf4e7582b6) (w 0x226273bc5371c43 0x4043534e798a96 0x39f60b685269cf7 0xdf273fce671ca9)))) (q (q (q (w 0x10e45b14e8182e2 0x29a437b872c9d07 0x2aa434e8aac9d0b 0x17a416f82ac8d3b) (w 0xdec1d48e669d0f 0xbf41ba4e8986fa 0x2741584375874a 0x3a362af85bc9d17)) (q (w 0x3a3e17082e71ccd 0xd0a748c30906ed 0x3a4e1848bd90056 0x86c74ace670685) (w 0x152c2714e978056 0x3a6e32286909d33 0x3a762ad85170d25 0x137427184171561))) (q (q (w 0x105e20b850c9563 0x1cb274fc37f06ed 0x114c2934ea182e2 0x376e6b58dda9d47) (w 0x117474d8c510c8d 0x2db65b685e098a3 0x387a752c11702a1 0x107433d4e1f804e)) (q (w 0xbf4324441f883e 0x18c4fe4ea78612 0x5a41ba4ea986fa 0x3aa6754837686eb) (w 0x3a6a755c11b0f9d 0x20b2756cc51050a 0xaf43d34eaf978e 0x3ace08e83429d63))))))))) (q (q (q (q (q (q (q (q (w 0x48a75ac7771559 0x19ec1a3814309aa 0xf6473382390462 0x14a275bc37907ae) (w 0x98c31285490b6a 0x142c00480e107ce 0x3ae60a184d50246 0x2d3e6368b4f04c5)) (q (w 0x157475dc4d315bd 0x2d3c004825d0246 0x50c6308eb90d32 0xe8433d86770972) (w 0x8d410c821b0746 0x8c41ee83710686 0xdc61cf839d1a9a 0x20cc5a7c64f1075))) (q (q (w 0x20cc1b88b4e9d73 0xdf406e8ea086e3 0x353410d834306e2 0x18a21b8c39f073a) (w 0xd024ddc5531376 0x318c33d437186e2 0x36da75ec58d1d43 0x2d2c1b88ebf8612)) (q (w 0x192425a802c86e3 0xe9c1bc4ec198c2 0x309e6138aca9d87 0x3b16034806d1555) (w 0x1f9c005800d0fa5 0x6aa3e9c7e7000e 0x2ba43494ec78996 0x9cc11689d895d3)))) (q (q (q (w 0xf3c1e885550896 0x1c6c3a980af0162 0x258c27484e70d7e 0x11e4590878b0dbe) (w 0x139c4ec4ec98122 0x112c139822d0826 0xf3c1e889770aaa 0x1c6c3a980af0162)) (q (w 0x9ce36f89630d7e 0x3400580070ef9 0x8641a34413925a 0x3400381f28897) (w 0x2c0038850925b 0x123a765c8f9001a 0x3b36304860d0bae 0x18ec1f985d71b19))) (q (q (w 0x3b4617f83409d9f 0x3b4e1a3811703bd 0x1da612287691339 0xf5c34886030ced) (w 0x19641a08df89dab 0x2c0038d3d03e2 0x18c431e8793001a 0xb8c59d8ed50ade)) (q (w 0x15f45ee4df987ae 0x28bc32c8d3c97bb 0x33ac0068e650f26 0x37e41d883b50cc6) (w 0x3b541a08c8e9dab 0x1e4c006800703e2 0xed43318ceb0016 0x326a76acdf90762))))) (q (q (q (q (w 0x2bbc307897f0d2e 0x19ec34586890c76 0x37e42c682050cee 0x19da64dced505d2) (w 0x1a5c4c04ed78c62 0x330c33d8505153a 0x1a24577860f083e 0x3b5c64d82050cee)) (q (w 0xba42c683dd03be 0x2bbe6fc83b71daa 0x183c20f848907e5 0x8146fc86890c76) (w 0x326e76a858d05d2 0x2bbc64d8db51da9 0x326e1d1837695df 0x250254cc5e71531))) (q (q (w 0x1c42c4db58cba 0x3a6fcc00b001a 0x34003875f0396 0x4144594ed58016) (w 0x1eea76cc7d91046 0x3a76dc1b9037a 0x246c6fc4edd8016 0x286e50d82969bf3)) (q (w 0x2c00680070e5d 0xf62770c92b1dbf 0x3469e4ee38762 0xa5c4e384669dcb) (w 0x2b6c55885249dcf 0x25ca774c54b093e 0x25ca775c4190846 0x1f52776c415083a)))) (q (q (q (w 0x14945558eeb187a 0x25ea777c49f0a96 0x11aa778cd9f0132 0xfee1fd8ef38132) (w 0x3a4277ac1b51059 0x26447a4ef784a6 0xf3a77dc82d1df3 0x6ec1e64efd8576)) (q (w 0x3a5c1a34eff869e 0x226c08f89069e03 0x922781c65d0cb6 0x3c161b2836700aa) (w 0x1622783c4610bc9 0x2962113c575044e 0x152c48345898132 0xae40478a4c9e13))) (q (q (w 0x196432f89129e17 0x154c3138be89e1b 0x2d40234be98d06 0x15ac33a4f0f8842) (w 0x21e446b4f118ade 0x170c6e34879954e 0x1fa40dd8832954f 0x3c5618486229e27)) (q (w 0x3c5e07685b304c5 0x20aa78cc2e107b5 0x232c4838f1b8386 0x3c7e29787289e3b) (w 0x2bb25ccc35d1731 0x30c43c34aed8726 0x3c860b889be8f0f 0x14cc29783210acd)))))) (q (q (q (q (q (w 0x170c5548681079a 0x14cc29787309e47 0xc843c3862e9e4b 0x1e5c2aa86810a5e) (w 0x17c43bf87791382 0x13d627a8b148ef3 0x21523c3c5331e3d 0x3dc2534b158602)) (q (w 0x324611f8c90894f 0x120c2f884110aad 0x3c7e69888f28907 0x3c7a793c21910a9) (w 0x3ca60458f1f8856 0x14cc2978477085d 0x3aa612b8ea8885f 0x2aa45568483085d))) (q (q (w 0x1c843cb8a6d1382 0x170c1e7871d0e3e 0x120e32e890c885f 0x284a795c0fd034d) (w 0x45c0a74a1384ba 0x3cbe12d82ac9e5b 0x2d161858b450c49 0x201a798c1c11055)) (q (w 0xe845548f338a6e 0x2640d44aa986fe 0x3cde0eb80c89e6b 0x29ec3ce866f1c15) (w 0x199c5dc4a7b8d06 0x2262333ca7b0cd2 0x58434d44838906 0x29ee0ae88068cd3)))) (q (q (q (w 0x2ee616c82d310a9 0x382e37386f51e09 0x31e2782c3b310a9 0x31e60d483690116) (w 0x2bd279cc5e90d31 0x7641ee4f3b875e 0x3cfe0ed83dc9e7b 0x1abc63c4f418f72)) (q (w 0xb3c42a4f43930a 0x3cf679e8f3b05aa 0x6b2782c3af1e09 0x3d1e1b48f4593a6) (w 0x1c9a7a4c10b0d35 0x12bc0678017081e 0x15543418447009a 0x5fc0d481a70aa6))) (q (q (w 0x1b844e087950302 0xd9c389870d0daa 0x5e1c7815d0a6e 0x2152026c3271459) (w 0x1832067c3b90776 0x1cc20bfc4270842 0x2e7c29d44af89e2 0x1b56211859489e3)) (q (w 0x143c31147278cf2 0x16345f7867a9e97 0x5741b34f4d8bae 0x2aee1448aba9e9f) (w 0x19e47a8c53f17dd 0x358c34c4f538c62 0x2aec5a44d638c62 0x18c43494abb9ac6))))) (q (q (q (q (w 0x3d5e34386749eab 0x21527accb310c15 0x17045454f5b876a 0xcde19b81aa9517) (w 0x15666e385590d01 0x3a32334c15f0cd1 0x41c7a445e58bca 0x3d7615e869c9e93)) (q (w 0x2d427afc57d1dad 0x5744154f618b16 0x3d6e1d88f5a9ec7 0xc3a7b2c2b30531) (w 0x179c3054f6781ce 0x3d1a7b5c5cb1ed3 0x262c14b4f6d8132 0x6ac04b8c809edf))) (q (q (w 0x19344894f71834e 0x244c32689149ee7 0x189c2be8cec9eeb 0x27043408b110aae) (w 0x1c7c390879714da 0x1e72676c4770e3a 0x19ec79184e50f5a 0x2fe43bc857d0b02)) (q (w 0x11dc2e18ced079a 0x17ac4868911121e 0x242447086990bd2 0x22cc48b838710a6) (w 0x70c30889950cc6 0x182a3d6c8f3120e 0x11e42e087b905be 0x1554342891108da)))) (q (q (q (w 0x270438e87971b3e 0x11b45e24f238e42 0x93c30582ad0b76 0x30425e2c2d30b9e) (w 0xb7c42a87b91aea 0xc5c2b34d7585b2 0x17042c6868110aa 0x11b4239860b0c1a)) (q (w 0x21527bbc66311c2 0x1394608867b0b1a 0x2f146ba8f770aae 0x1e5c38d8a350c22) (w 0x14cc39089c10e3a 0x2f825e2cf230a5e 0x16ea5f0c5810ae6 0x362a794c2ad1e52))) (q (q (w 0x26ac794824f1402 0xf943764f798d2e 0xacc2fb841117c2 0x155c2e084e51ef2) (w 0x2f14488847719da 0xcd448488e10b32 0x1c6c51a86110cc6 0x1c844e0871f14da)) (q (w 0x1a5c791852f0a66 0x2f861698d74978b 0x67408081d70fc1 0x1fc1448f711902) (w 0x3ddc3058f250f72 0x2384236847308f2 0x14cc29688531212 0x55c29b88070a5e))))))) (q (q (q (q (q (q (w 0x3dc40808c809aeb 0xd0a7b8c4f71e4a 0x1ee46eb8091185a 0x182c22784890a52) (w 0x162c34083f30b82 0x19e433d86270c66 0x55c6ba855709ca 0x18444858be118f2)) (q (w 0x1c6c38689630906 0x1c844e0871d0f2e 0x2f864598f230a5a 0x2f8448885c319d9) (w 0xf345e2cbc5121e 0x26544598917070e 0x23cc48381c30906 0x120a5f0c7ad0d2e))) (q (q (w 0x2d525e2c697178a 0x162c1f98855093a 0x18342e785cd0b1a 0x16ea63cc90b0c16) (w 0x21542198d75849e 0x18cc2c6860107e6 0x242c60886790cf6 0x7b47054601883e)) (q (w 0xe1c3428c8504e2 0x1cd40294e0b97f2 0x1dcc3b883f900a7 0x1e0a2e4c2710b92) (w 0x159c31783f900a6 0x14bc2e486810642 0x1e5c0af8e0b0a66 0x1d543578f43146a)))) (q (q (q (w 0x13942ab875d0ea6 0x166463c846d0c02 0xcd4429890911c2 0x120c14786110cc6) (w 0x17bc48682290d2e 0x2f145fc82b317c2 0x245c1c388f30f5a 0x265445989070386)) (q (w 0x28043198af680a7 0x176c58a45678cf2 0x324c33983f30c42 0x1834709858b0ace) (w 0x159e241890b0c16 0x1aa4640831915c5 0x23423483f91e4a 0x375c1a145c98122))) (q (q (w 0x55c07e85290c03 0x1d0c4c28f430356 0x12243dc80910b92 0x18cc13383f3089e) (w 0x1394608867910aa 0x23842aa85570a5a 0x8a4429890b1212 0x15742b3841f08da)) (q (w 0xacc0298d93121a 0xe1c4798bc517f2 0x22cc48381c3122e 0x2f8424187ad0d2e) (w 0x2341664735932a 0x7e437386a50e02 0x2363428c850b8e 0x17243dc84891b95))))) (q (q (q (q (w 0x2345a3885504ce 0x28d43cb816102be 0x1d743a987551e86 0x159c236841f0e6a) (w 0x14c4878d930aba 0x242447085ef121a 0x120c14788531216 0x2fe411482b30d2e)) (q (w 0x265447987ad178a 0x241c0e18917070e 0x13ea029cbe11166 0x3dc4046c6eb0e96) (w 0x2d4c4c28f430812 0x26ac7bc8d8b0e86 0x19ec2be87790b82 0x155c299852f09ca))) (q (q (w 0x214c48488e10aaa 0x1a5c24186110cc6 0x2f145fc82b317c2 0x245c1c389950f5a) (w 0x244423b88b30386 0xb36479890700a6 0x3ca46c5824f1e4d 0x1a022b3c6971356)) (q (w 0x170458885c797ba 0x28d453687970ace 0xb343a987570eaa 0x1eb45e28bf90566) (w 0x70c48b838711e6 0x38ec48888b3120e 0xb36241899500a6 0x19dc27286271939)))) (q (q (q (w 0x170c3bc857d0cf6 0x244423b82cd121e 0x2f845e28bf900a6 0x214c48488f30f5a) (w 0x198c4598917070e 0x20ac0e18611132a 0xadc14a4053920e 0x5840af81ed0422)) (q (w 0x1c341b283690632 0x7b6122838712ea 0x84613c82850b75 0x170c6e2842f0b41) (w 0xf3c38d8767048a 0x2faa166c3870576 0x10be305860d0bb6 0x10bc2b3c4891b79))) (q (q (w 0x2d1c42a8c49085f 0x263414d45c98aba 0xbd44b189750356 0xe1c1e689b30e36) (w 0x2a2c30746e78386 0xe479b46eb8cee 0x19e44df850b1c3e 0x2b6c2938dd7086a)) (q (w 0x2cfc1f98bdb0616 0x242c375858d0b16 0x2b4c40385670906 0x22cc485815702ba) (w 0x1c0657281a88dd7 0x1b9c0f687950dd6 0x1ee434c8d77121a 0x2a1c54482b3056a)))))) (q (q (q (q (q (w 0x23845da890f048a 0x21fc47980991212 0x184441581c300a6 0x241c48b8387132a) (w 0x7b64598483066a 0x6a478f88871b3d 0x1c844b18a351382 0x244415d83cf0e36)) (q (w 0x21fc479809903da 0xe1c41581c300a6 0x7b64598907122e 0x25d4373c8630531) (w 0xf3c4b2871b01fa 0x23cc04c82b30dd7 0x20ac0e1805310fe 0x120c4838917070e))) (q (q (w 0x40435247359166 0x6ac0fc816102be 0x1c8c4c28c890352 0x141c2ab87e10eba) (w 0xfcc319867909ca 0xadc15a87b90912 0x11b420f86eb0572 0x242c48488e118f2)) (q (w 0x21fc479809910a6 0x265441581c300a6 0x120c4838917070e 0x1cd40f686971166) (w 0x2a242e487b88e97 0x1d2c4878d93048a 0x21fc47980991216 0x245c4ca882b00a6)))) (q (q (q (w 0x1a5c4598483120e 0x16ea2e4c73503da 0x243c51a85c11e3e 0x261c38d8ced047e) (w 0xaec23b83cf150e 0x7b434b85c91222 0x14c43f88f30132 0xe1c483882b0386)) (q (w 0x14e4ca88b3122e 0x2cfa0f6c24506c9 0x35461b45c98602 0x243206ac36906ca) (w 0x14c39ac9130caa 0x1d2e03f80c680a7 0x3652029c0531195 0x362a3b8cc3b0656))) (q (q (w 0x3d2a3b9ce1d1356 0x35623bcc3010c72 0x1e0e169824f1c3a 0x21545c687791ee5) (w 0x172c3b9878305b2 0x2454241890b176a 0xc042ae8ba68ee7 0x1eb66ef8d8a8f07)) (q (w 0x2ee465e88550432 0x1dcc7b986990f06 0x1dce48889150906 0x14a3c1cb9f1b19) (w 0x2f3440347738ee6 0x19e4296854509ca 0x2e1431e8b8d0b16 0x22cc48582b31772))))) (q (q (q (q (w 0x157c3a78b82910f 0x3f458684e50dde 0x201c6c8815d0686 0x363410e80cf137e) (w 0x2e7c236858d1b16 0x221c7b58d191356 0x22cc4858bb50b96 0x2d1c53048878906)) (q (w 0x24445dc890d0aba 0x29ac56c498d8906 0x242c31886ef0c3e 0x24342ae89ab94c2) (w 0x20ac4888887131a 0x14c46589070ee6 0x3b5c2118b7a8ee7 0x17bc53088878dde))) (q (q (w 0x108c2a2498d921a 0x26ce3778ed71eaa 0x1c9a544cc3b0f59 0x2af2393cb850c7a) (w 0x2a2434c4a8b89ca 0x120c4c687350c62 0x21fc3b989950bde 0xc045d3477380a6)) (q (w 0x2a2627286ee931b 0x2d241bf852d13b6 0x243453085cb1af2 0x1ee42448b8295c7) (w 0xacc15c8f6b173e 0x2b8e48585cb15c6 0x29843868b19145d 0x26ca57bc3cf0e36)))) (q (q (q (w 0xe144038a611216 0x91457b837f162b 0xacc4d54b199166 0x2b8c487855d1632) (w 0x2d224d5c907121a 0x276c2f9852d0b82 0x1bbc76b84e50afa 0x195458cc91315c7)) (q (w 0x1c7c5368911121a 0xaec483837f079e 0x14c3b989ab1222 0x2c625bdc9951196) (w 0xf3c38f865514da 0x201c4d98a5e9633 0x242c58c8a5f870a 0xaec48689071166))) (q (q (w 0x26545bd89ab1222 0x1dce3b988cb00a6 0x26ae486855d15ed 0x244415d890d162a) (w 0x1dca57bc90f048a 0x1dce46589071e36 0x265458c837f14bd 0x21fc488890d0576)) (q (w 0x22cc48585eb0bce 0x31342e08b5094bf 0x13942be8423162b 0x8646f086ef1dae) (w 0x120c48580cf0772 0x3d8c1b34b199222 0x14b46cf875d0d5e 0x29846b18abb05ea)))))))) (q (q (q (q (q (q (q (w 0x22cc1bf8b19100e 0x1a5c4ca88f3121a 0x17a4488890700a6 0x3d7c5884abb8ee6) (w 0x14b46cf875714da 0x1cd46bc8f550b82 0x17a448888f31576 0x14c3b98995120e)) (q (w 0x163476b8a609577 0x2a242a940cf819e 0x1c4c5a489c10a5a 0xbd41de83650bb2) (w 0x29841bf8a2f131a 0x26ac15d8911019e 0x2654241890d0aba 0x22cc55d887f048a))) (q (q (w 0x14c3b98a5f121e 0x33e1bf88cb120e 0x29846bc85f91dad 0x33c459890d15ee) (w 0x297c4ca8abb10fe 0x1dcc02988cb120e 0x14e46589071e36 0x17ca067c2191bc1)) (q (w 0x3f41a345718ae2 0xa6c3b9c1ab041e 0x1c4c4ee86e11357 0x2a3c1b44a5f8e22) (w 0xefa544c245133a 0x2e043044a8f81ea 0x13c13b86ba9577 0x1a1407f8101089a)))) (q (q (q (w 0x1e5c580818106d2 0x1d544c286d70d5e 0x13e0ae838f0eba 0xf641ee82e71e09) (w 0xb7459f418180a6 0x194432b895484ef 0x1aee0108150889b 0x67a57bc4791205)) (q (w 0x25ec2ab4b199bce 0x3a241258e6696f7 0xd1c225821d10be 0x6ac0ab80fd0686) (w 0xa4a42fca690352 0xdec1a3823f041e 0x6ac1bf815701fa 0x27cc4c283cf0352))) (q (q (w 0x239435042938e46 0x58c74486cf10b6 0x42402582570896 0x6ac42f80fd021a) (w 0x5b40ba83610352 0x3a2412b885090b7 0x23e43d68219043a 0x258c3a9855708f2)) (q (w 0x216e0b68a6910b6 0x1344472c2b90525 0x2442ab885b0eba 0x236c41d890308f2) (w 0x8743d6485b8ca2 0x2e0e12b8bd29703 0xb6412b83751d95 0x11e447f885105a6))))) (q (q (q (q (w 0x1bdc5348ac90aae 0x217c048885086eb 0x1bdc5348b831d0a 0x3f459782b090bf) (w 0x212c118844b04ae 0xa041e78d53104a 0x261442f837f074a 0x29a41ba875d0e46)) (q (w 0x25921bac6f70566 0x112c15880fd0116 0x2e0c744837f0462 0x240a42fc25702d2) (w 0x155c23c8b2f8ca2 0xacc04782930eba 0xdd42618a0f09a2 0x194446d437590b6))) (q (q (w 0x3a221bac37510b7 0x86412b8b8382d2 0x2e9e5c087ad0eea 0x11e45dcc4c508d1) (w 0x23c14987431206 0xf0c5d384d10572 0x1dd25d3c4eb1076 0xacc53486f710be)) (q (w 0x11e4688894290bf 0x23c14987431206 0x2e9c159885f09a2 0x13ac1e188db1076) (w 0x78c4cb8a6906ea 0x19443e44375835e 0xd221bac3750787 0x34003800b03e2)))) (q (q (q (w 0x5b4744485f9cce 0x3a2413e819e974f 0x13ac57b4bc58752 0xf1a57bc5530aaa) (w 0x2f361bc837d04f6 0x1b3e35086cf02c5 0x3a025e9c0991205 0xab410c82d11cce)) (q (w 0x2f7612b809b0562 0x1d425f0c80d0ebe 0x35825f5cbd91bbe 0xc2469e87510136) (w 0x2b2c3a84c37979a 0x96412b832f0aba 0x30dc17e837d06f2 0xd0c1b982ac986f))) (q (q (w 0x69c0d480fd0116 0x5c47424c7982ae 0x2fac10c8c3718f2 0x1d544c287970c52) (w 0x2bac2a982b30eba 0x29a45f085370732 0x2f744ea46298dee 0x29a427586291276)) (q (w 0x3f45be46298dee 0x1c6c1a1837d12c6 0xacc16883cf1cce 0x26c15882ad0432) (w 0x20ec3ba839904ae 0x18a449c8959102e 0xa6a314ca690dee 0x8fc49dc1ab1316)))))) (q (q (q (q (q (w 0xd0c1be820f01fa 0x9fc1bd498b8682 0x24125eec28916fb 0x2f4c4c54be18132) (w 0x18a4268844d0612 0x6bc0eb86511076 0x3a4c0b881f08c53 0x19544a14bd397b2)) (q (w 0x18a45e98beb92aa 0x18a642d8a690ca2 0x29621bac375132e 0x3f410782b9011e) (w 0x29a41a183411442 0xe941d48df9164a 0x262a42dc37d06f2 0xd0c08b8a211df2))) (q (q (w 0x21625e9ca6906fa 0xd0c61bc11702e2 0xdd45034c9d94d2 0x163445243758986) (w 0x37dc3d74c8f991e 0x1b6c3cb8be8997b 0x18325f4c9630ea6 0x13946594ced8b1a)) (q (w 0x28d476384689967 0x34f63ae8753130a 0x155c26484c51489 0x225c0488a459a7a) (w 0x32f632f87af197a 0x75c0d7865f1042 0xe6e374839a9ac3 0x8643b882d31ccd)))) (q (q (q (w 0x3f4268834718f2 0x299c0d481a7011e 0x2502374c30902ae 0x358e32d8c798cae) (w 0xd1c11a8bc51ccd 0x19e433b8143028e 0x2f14003414794ce 0x17c0cf4d8b964a)) (q (w 0x343c4b24d9186f6 0x3f415584d1154a 0x8d411c858d068e 0xdfc1d4836d1cce) (w 0x19ec6c581f51b22 0x51c7538c6101ee 0x75c0d7830905fa 0x7ca0a3ca6914ce))) (q (q (w 0x45c33d82350016 0xd041d283a90286 0x51c1be83790686 0xdd45348a6702da) (w 0xc246d64d8b9ac2 0x353411a867a9b23 0xd041d283a90286 0x5b46c883790686)) (q (w 0x35861ba8d611b16 0x229a6c5c08f12c9 0x2aea6dec65f0cae 0xacc15d88a5191e) (w 0x37162c68aba991f 0x1b3a6e5c43d07e5 0x3a2a6f3c095012e 0x196c4504df784b2))))) (q (q (q (q (w 0x164433d4e0b8cbe 0x14dc3fa4e1387e6 0x3a167498d629c3b 0x358a745ca690ebe) (w 0x3f41a18f1b8612 0x14dc0ab8be9034e 0x3a2e0b88e8b0732 0x3a2c0b88e850e59)) (q (w 0x3042742ca69035e 0xc245e683430286 0x7d401c8ea49d17 0x29a433c8ea70982) (w 0x3c7e0a186789d4b 0x2f341bc8343065e 0x3c9e32b88149e47 0x3ca610780550535))) (q (q (w 0x358a793c5371e4d 0x10ba742ce851d16 0xd1c33b8b5305ca 0x1c284850718c2) (w 0x27547528117164a 0x299c18482fd02e2 0x5c44ea4f3794d2 0x29a41a181171e87)) (q (w 0x3a140f18f371d0a 0x3d7e32b89569e6f 0x382c7428f371d16 0x30d26b0c3751ac2) (w 0x11e4048855512f2 0x27b66b089ec9d0b 0x5a46ce8bc51aa5 0x19ec33c884b046a)))) (q (q (q (w 0xd040a1813b022e 0x2f1653488d10686 0x2f14515c3091455 0x27b41ba81e30986) (w 0x130c5154bc59ac2 0x1a474f8be89e6f 0x45c0ab884b034e 0x3cdc1a18f2301fa)) (q (w 0x14dc4128a69035e 0x2f1446e81d71002 0x27b61ba8d6113da 0x226a5e2c2b91b15) (w 0x362e4f68d618cbe 0xd0c0b4811710b1 0x248a42dca6910b6 0x216c74fc3090cae))) (q (q (w 0x27b446681af105a 0x27b43dd81e31b16 0xd0c61b8f2290b7 0x216c0eb8a691d3e) (w 0xdd66c5837513da 0x37040ee81af1979 0x154c27587c890b7 0x384462749ed95ee)) (q (w 0x383c6274c37902e 0x27b461b853712b2 0x30de1748dc493db 0x1f12627c427008d) (w 0x2a3654687b708ee 0x362e47d84790f81 0x3706677858d1ccd 0x9e45604f378cf6))))))) (q (q (q (q (q (q (w 0x36740054f6395fe 0x2a342728f369b3b 0xd1a79bc5550aa6 0x19dc0a18f71846a) (w 0xdfc34186270cf2 0x3d8c7338b251d6e 0x13427bbca6714d2 0xf5c0078d0f1a82)) (q (w 0xdbc37481710352 0x26143cb8f7702ae 0x6bc79b875d0eaa 0xbf45338a6903ba) (w 0x3d7c18481d91e4e 0x36740f846e98612 0x45c33d8679046a 0xd0c1a08a150286))) (q (q (w 0x216c5338a690dd2 0x39046a546e986ea 0x23c2688e6914ba 0xc242264d4b8116) (w 0xdf412b81f09e4f 0x69c687815709a2 0x27b43ae89850356 0x3cde1a180fd0682)) (q (w 0x1ba47938343022e 0x29a40ee81d9035e 0x31d2374c37510b6 0xd0c1bc8377022e) (w 0x29a437483711b22 0x2542374c37510b6 0x1ba46b04d9189d6 0xdf44c58a209ebf)))) (q (q (q (w 0xe7448d8c9d1a96 0xd0c08b88591432 0x20b47af8e9f14d2 0xdd40ee86e90f76) (w 0x61c1bc4375835e 0x12f475346e98322 0x327678d8e0a9443 0x78c2898f230c51)) (q (w 0x382c1ba8c9d0dd2 0x1ba65a983468c53 0x299c0a185091b82 0x288479386790cee) (w 0x2d4e314885b06ea 0x3cdc5008cf30cf1 0xde40a1811706e2 0x3d8c5a983430682))) (q (q (w 0x77442d851314d2 0xdd40d7862903b2 0x197c74f889a8c53 0x35825a9c62910b7) (w 0x6bc5a9851317a6 0xdd61ba8629105a 0x12dc314c4230a15 0xab25a9c6790cee)) (q (w 0x107c6ec4bd385a2 0x31ee63d8820993b 0x352e47e8ca1128d 0x31c65488c710fad) (w 0xd4e54883530fb5 0x6aa6e0c123068d 0x3c8e0828dd98132 0x3cde16b8219055d))))) (q (q (q (q (w 0x24b27afc64d1271 0x1744043492d8016 0x240788263033e 0x3d5434a831104fe) (w 0x294c06f8150810f 0x19e4377863b0622 0x21f43c9887d007e 0x3ec0a84f779e22)) (q (w 0x3dee15d88a49ef3 0x1a527bec5d90c15 0x3dfe2a283f30bae 0x19e433d863b0b16) (w 0xeac1d38df89f03 0xb9417587929f07 0x3e1e59280069f0b 0xde2730c3ab1cc1))) (q (q (w 0x5b45fe8087810e 0x78c6d48543075a 0xf3c1bf8f549f13 0x17cc3c087230a76) (w 0x19dc377857d0a12 0x3e2e31885c10ada 0x9fc574851306f5 0xaec7c54f8d8756)) (q (w 0x3e2c32f88a49f17 0x3e343c986770b1a 0x15b40d78631060a 0x81c13f8bfe9f1f) (w 0x241318cb097ff 0x2ffc22e863d0622 0x114c073852897ff 0xdbc34685e10622)))) (q (q (q (w 0x1a365ff83ab074e 0x17645ffcbef1eed 0x75c7c7868d0bae 0x15b434b837509a2) (w 0x174c2e88bfe8d1b 0xdd40eb856d0d1a 0x295c5f7468d8d2e 0xeac287853f1eee)) (q (w 0x1a346de8d791692 0x1a5c1ba8f8903ae 0xdf42d6855c8d1b 0x18c451786230a3a) (w 0x1fe63fc83768b5b 0x1a5c1ba85ad1b79 0x144c1bc45ad8d1a 0x3d2c5a44bff8d2a))) (q (q (w 0xbac3044cb18c62 0x3b927a5c6970b1a 0x3d2c47f4ee5926a 0x32c46de4f779d96) (w 0x1a5c1ba868d0b5a 0x2df22d6c4c313de 0x286c2aa468d8756 0xdec296823f1437)) (q (w 0x24c5434b7d8d2a 0x9e43c14f898572 0x1a5c1d5868d06f6 0x3e461d58e589f1f) (w 0x3e427a6cf4d1e95 0x21f27c7cf8f0a26 0x98a7a8cbfd1ea2 0x1a34294806d0b5e)))))) (q (q (q (q (q (w 0x1a4c1bc86950ab6 0x36a42a183ad02da 0x3e4e23b88a48ab7 0x163c2ae8b430c3d) (w 0x16b62d689969f2b 0x265e03685af156d 0x3d5434a8a9d0a52 0x150c1d6816d0d26)) (q (w 0x195c4804ab79b52 0x3e660d78f8b1f2f 0x3e3c2e58e670ff1 0x3e6447f8f9b9e9a) (w 0x2cf27ccc4d114ce 0x3e1c3ad4b3d8576 0x2ff436f8a6d167a 0x55c28981710352))) (q (q (w 0x3e1e04c8a6914ce 0xaec59e82930f01 0x2a742944f9d8132 0x1b42f0845d0a7e) (w 0x2c947ce875b04ba 0xde418482fd0f26 0x29a45338f8706f6 0x3a446b14f878b82)) (q (w 0x3e2c41c4f9f84fe 0x195c7cf8f87106e 0x3d343c94f878986 0x3e6c7c34fa185fa) (w 0x134453381af1f32 0xd1c11a885e9f33 0x1a2433c86770286 0x299c7cc83ab074e)))) (q (q (q (w 0x45c1288cc890bf 0x1042c881511cce 0x299c5f783f30cf6 0x14fc25e837b01f6) (w 0x1a543488bff0a26 0x130c5348ab701f7 0x10e42dd4bff9b42 0x29b45718f969f33)) (q (w 0x3ddc15d83cf0e3e 0x2a2c2ab4ae39b42 0x1c8453689c10bee 0x11dc1e78a8b8e3e) (w 0x2d9c3ad4f778576 0x3e627cdc17106de 0x195c4a74fa38d2e 0x2647cd898b0612))) (q (q (w 0xd027cdca69106e 0x1c0058fa583e2 0x3e6c7a58e671f4f 0xdfc1d58ae31eee) (w 0x6bc42f8da117fe 0x217e2688a6914ce 0x2b8e53381171e01 0x2b8c4258a2b1431)) (q (w 0x368653484c31f3e 0x13942be8c4d11ad 0x354c33c86771e9a 0x36841d583a70d12) (w 0x262a6d0ca670b82 0x2b8c42581711456 0x34dc6d08bff0756 0x6bc42f88251192))))) (q (q (q (q (w 0x217e2688a690986 0x216433d8e1f1939 0x144c0b88bef16fe 0x176414585dd050a) (w 0x29a4533868d0ba6 0x216474f8a188d1b 0x3ea515ca6915c6 0x29a451582070d1a)) (q (w 0x248415d86ea81f7 0x3ec1bf8f831e9a 0x20b446688f50132 0x78c53381af10be) (w 0x130c2d68a69156e 0x3ee34b837509a2 0x3b341f48a6b1ef1 0xe470f80c48d1b))) (q (q (w 0x191c1f4848d03ea 0xa2c2ee82851d22 0x81c13f8f911cc2 0xa2e34a869314d2) (w 0xbf43c98e9703f5 0x1dd2323c343068e 0x191c08b885f8ca2 0x29a428981710516)) (q (w 0x3c9c1bc428b9416 0x2d9c42f428b8516 0x262a323c17106de 0x2cbc507885f8132) (w 0x113426181af0612 0xdd4268828b0c8e 0x156c0f18a690d2e 0x16b434b837501f6)))) (q (q (q (w 0xa2e32a891c81f7 0x1a5c34645ad9246 0xdec12e8c508c8f 0x2cf43ac8d9e8d1b) (w 0x11dc6298d9e8eb3 0x294a628c2bb1457 0x1b8c3ae44c18982 0x2a3443c8a1a8dc7)) (q (w 0xe945cd4a1b89a2 0x1e4c496837c9737 0x29d419b829898a7 0xae439189f3130a) (w 0x14bc205808c866f 0x11a42aa85570882 0xcdc3a1875d08ce 0x152c241408d88f2))) (q (q (w 0x30ca53ac0fb066f 0x8fc3ae837b130a 0x286e5468a1b0aaa 0xdea619c54b1331) (w 0x78a043c3ad010e 0x152c4654da18ab6 0x1ac6358871a9cc3 0x3d447a68f8f10a9)) (q (w 0x13c47c84e9f9216 0x13c634b85d905ca 0x12ba358c6b107a1 0x154c73a84af88de) (w 0x27040d484f50aaa 0x39d638d872112c6 0x1cc23c1c6970f05 0x154a29ac5350a62)))))))))) (q (q (q (q (q (w 0x87a257c555095e 0x8d428280f70d76 0x1aee4db811b068e 0x3e0454685f711fd) (w 0x399c1d486bb1d4e 0x15f414982350f02 0x343c4148679068e 0x46c4db82b903c6)) (q (w 0x23243db8e570a0a 0x3ec0d788f311ea 0x3c062688a7514ce 0x1d747a5c52d0aa9) (w 0x5b4472885f028e 0x11e40d786971056 0x1ee40f18093120e 0x1aec75341479196))) (q (q (w 0x395c28281e30cf2 0x134453a80fb028e 0x83c50f41479e02 0x29a455b81e28d77) (w 0x51e53a81470a96 0x29847458e931e41 0x287e0eb8a69121a 0x170434a851316f9)) (q (w 0x3ddc7ce82bb06fe 0x287c74f891108ee 0x232c479882b0132 0x3ec26881af120e) (w 0x51e2a5814714ea 0xd6c11f8aed1f11 0xae404986b106f6 0x88c35f8014943f)))) (q (q (q (w 0xea41e788550e3e 0x1ae450f837f074a 0x1d7427a85551e4a 0x20ac0b688e50e86) (w 0x242447081af024e 0x24c483847910a6 0x232c0f182b911e6 0x368448b40158f72)) (q (w 0x51c48a8a75002a 0x199a00ac0fb09a2 0x245448b83990a6e 0x1d7427a84ae8d73) (w 0x1ac41ad82930d52 0x2641bf8391072a 0x25d400c8298895f 0xf3c4b2871b1cea))) (q (q (w 0x3dca257c099095e 0x172c3fc8a1f8612 0xacc485878316fb 0x1e0e26882bb1222) (w 0x26fc0b88a1f1315 0xe9c42a8b2514d2 0x244427887831b43 0x23840d784af0576)) (q (w 0x201c429890b1212 0x1344415809903ae 0x1d4c27a8534895f 0x6a41ad89630d52) (w 0xe441ca81790d62 0x14d23c1c09906fe 0x34c0ad80190d4e 0x27040d4829909ea))))) (w 0x1c6c390896312ea 0x2643c183cf12ca 0x9eb 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,552185942137020978368959684752),(11,20771215915279992755492794126762762269),(22,999917878962176135),(24,3122293541407430269144091266337316039026720785),(25,106115020251296),(33,954875282531164297),(38,1085473625216540847),(39,480499473145944359174848778923432426545168),(41,117660630597718),(67,344407132007951687922305863251728260079760),(70,766337574229008976385001608027861513278384783785831047182),(81,11678122127),(82,1139539913509281979),(103,8929061901823508865193),(106,52174511276858908223245567086349860904),(117,8458230324886023307713366859161626),(118,16040878255),(119,136125575894832257351907518491613175422997),(121,64383048328715367900954771),(125,67404698835508679593369687),(149,47525417885100442990887960881211252750),(163,75263860383661485056073881),(191,1085498365570318473),(192,7896044221049846505558),(226,136355885326525),(228,11806208973588706598929),(243,80273610948643),(246,11585037196439035723823),(247,29922832695026112912244742),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,194621209362531),(264,1071985917487882413),(267,10847144912192706764806),(271,95668787273862),(272,100067236438150),(275,1621361843598065703),(289,2170465435547780508135207559380998),(292,10994736874783114616842),(303,837765199746654346),(304,1053944579064430763),(305,1053937981860438154),(306,1053944578930204810),(311,212523165492200682788326650029407069528578917757329434),(313,214768032062890090241803503869556212477074084810858510),(315,8892199938873347154088),(325,942176),(329,8782746403266620566089461848596494),(358,20771479611373918284407259527203119136),(381,11289920813158069854226),(391,837769598330101906),(392,1089971177462849682),(393,1089973376486105234),(394,1089973376620322962),(399,819708462857895969),(402,128150416794022560659816468),(406,121508719665298),(411,14966767702),(415,100616455241779),(425,1116998270905163831),(440,106115557187614),(442,76171108290306255799656535),(453,14020088512500382261301),(461,2515266397298923014271456770277404),(480,1135012671898730652),(481,136349106233360),(498,14794739153262386675778),(507,16617114724944771795730637837180223498),(509,100949106358957323512569887),(512,12027736550504451858438),(521,1053941280395296874),(523,1117012018828206232),(527,16711819465),(535,616566986126428274668372074641),(536,1486246156249423882),(549,100617059377302),(550,16644980823),(558,9335151511563211866284),(577,14362787926),(584,16107839632),(585,846779546229629067),(595,73147908243494456064647314),(598,37782510927659966457446429),(599,1551052375316893185922731720515668178782639296237212917825),(608,134702188167317),(616,1425454),(621,8191327264458348740758),(631,136353804386393),(632,76473450448212146441789585),(634,139941066485911588892586921976812427112677226582368285),(639,1026940026482163865),(666,123314123386407213708361757),(668,307039356319737415769300418588),(669,139103523545288),(674,1139536064882999453),(684,63145672633752686771464434882573721647),(685,1139547057717362845),(686,1917155),(687,1982691),(688,1076478522535624838),(691,1085492868750647441),(696,13577312604388663779376),(708,23878056036510077672480790),(713,136355549880520),(714,131957033337000),(715,139104395567134),(717,9335174031210213744855),(726,1982560),(739,14020646961053199835196),(740,1094475326913101992),(751,1135039063399415980),(752,1080994218401956012),(753,1135037413930401964),(754,623994928667413957070988607658),(768,1103497919666249878),(770,8597124086889448800398),(788,1049458024551973016),(790,109962371203209),(791,13724918087124272185396),(799,9187582055974079889589),(800,9335156008563756302517),(801,1135043461982863572),(802,9150688575525389566132),(803,2821372338367970912898834326199753801139880072),(804,1135041812513849524),(805,1135043461982617780),(816,15053083658781287170102),(819,37783396411922745173442592),(820,117570471193471488694116358),(824,1020099166546597742856454406176),(838,42041866003515191594967011814043500683),(845,14351864145614343323654),(846,37783101309053563100954672),(847,14499438098204019736582),(848,14647012050793696149510),(849,14315123789751604543522),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,3023169),(854,11179087235123232555022),(855,3547451),(856,3813556014708317592197497857761294),(859,3318025),(860,623996741096291125552895754269),(861,413501292967003890497974697998),(862,3318029),(863,3481873),(864,3514641),(865,3547409),(866,3186967),(868,3449113),(869,3547417),(870,3186971),(871,163425615864559321056148537350),(873,3416349),(874,131957033476264),(875,3547421),(876,100617059221639),(880,3514655),(881,1589853683737419790),(882,14499591230488700059682),(883,11142657661718971670542),(884,1080992017096827030),(885,453105701636843405805099409422),(886,14757935753601934344246),(887,139104933011672),(888,3186983),(889,3350823),(891,100617059246215),(893,103916131229862),(895,34155991687194967395319822),(896,18136064199188913963876366),(897,614054529363309102598229131288),(899,14647165200672710262850),(902,3383611),(903,2744635),(906,3121467),(907,106115489980585),(908,80273610948675),(913,3547457),(914,3285347),(915,1139547611030003880),(916,14942313105852063088706),(917,80273610948709),(918,80273610948638),(919,80273610948710),(920,15052993570294320398402),(922,16242098262),(925,3023183),(927,3481935),(928,8154433764212744593544),(930,2892119),(933,62870636653085369849487502),(935,132506923581645),(936,1089951383434608754),(940,279807093454708262015361998880),(941,1080944184179867760),(943,702641815480746012),(946,2434149150677748454006948261855266),(947,3383659),(948,32644945066125572801159182),(949,3481963),(952,76171514204273411884474535),(953,10552361790336296804366),(954,1116972981198831736),(956,9335146998616863203509),(957,1139544862318485724),(958,1053922586415644778),(963,122408351372412926619615298),(964,26296350451642499535708185),(965,3579064710499651502097),(966,1878034033922162714),(967,1418702609883955260),(968,95668787273865),(969,1026919683100868776),(971,3416445),(972,11806208973589243494429),(976,11585037196439035699226),(981,8892402621749313249456),(982,8781654582419776725158),(1001,810742502202212376),(1002,1049460773465284818),(1020,8633923006042299809964),(1021,76473708765689468830515373),(1038,73450877460088965743984778),(1039,55501394701051332684372751736346378270),(1055,783706608773414958),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,1053958323832209555),(1064,80273610948686),(1066,963869287847886934),(1068,80273610948704),(1069,102816350470231),(1070,34156139261156903793066016),(1071,463044889616714080114094374943),(1073,12282150951),(1074,133605831188693),(1076,133605831123122),(1078,24181431311140196295327758),(1080,23879015370781403396653070),(1081,1135006073687965820),(1083,999917328870719511),(1084,8855301942176215605295),(1086,139104932790453),(1089,8412715211641354518682),(1090,111225787599529900205940815),(1091,1139547611231813809),(1092,1094478076094898330),(1095,626472924476876542457211945160),(1116,837768498281513018),(1138,8782746403266620561577615816794126),(1174,1026919682631098536),(1181,14206428078128464511811598),(1197,783705507583754289),(1198,12322934001327489499206),(1199,125359158403281),(1200,11142049619144025038865),(1201,3383583),(1202,19647258394216945615552526),(1203,1445673074652561430),(1204,136349643227225),(1205,1445681871819456550),(1206,1292568831210160160),(1207,1117024659184681049),(1208,1292568830941724704),(1209,133605160050886),(1210,3383599),(1211,12986944725439260139551),(1212,2892063),(1213,1589788262728384526),(1214,1080943082252017745),(1215,1026940026280878283),(1216,9335079444071958790344),(1217,584376615431939793531317059724),(1218,3547423),(1219,309519165923712734181814820878),(1220,11806425149669892284448),(1221,463044889616714062520901689358),(1222,1139544311555612853),(1223,12987016787981636935697),(1224,68916963040788673358667911),(1225,1753209),(1226,2031830),(1227,15906463915),(1228,16644751542),(1229,2031798),(1230,11142315338119512449038),(1231,1085473625149415454),(1232,12886081569),(1233,1094477525801844870),(1234,999917328803635350),(1235,14027382918),(1236,8781713157801831948427),(1237,747802228676192155277136748558),(1238,1364608281359892494),(1239,10551974489564368805902),(1240,37781330205425513064038426),(1241,9335174031210213507229),(1242,1139543212648366288),(1243,136904768675993),(1244,1139547611231568050),(1245,309521584070576447957808676896),(1246,1121530463808848073),(1247,963850593868234838),(1248,3514721),(1249,2892097),(1250,3514703),(1251,2744623),(1252,1364634672860545038),(1253,1292586425543950368),(1254,309517654212968340240143351840),(1255,86322065752122),(1256,3416379),(1257,2580767),(1258,1134987379708313724),(1259,9298028310144358809756),(1260,2028448957264014187371642338213922),(1261,29319845722916825407553568),(1262,3481903),(1263,19647110820272602746191886),(1264,7822338331537795268742),(1265,1414228693312036890),(1266,16980418780),(1267,138555109851260),(1268,1094477526070509718),(1269,963870386218524806),(1270,871585959133831136440144814112),(1271,117660630564928),(1272,14362787870),(1273,3547439),(1274,8781442908839042203787),(1275,869298093920985248),(1276,1139516820342284448),(1277,138550679928919),(1278,1071960626908471438),(1279,136905573982361),(1280,1121529912374952103),(1281,8006855301971831169081),(1282,2434136757675242939008448914014232),(1283,16644751456),(1284,14315123807345938333762),(1285,16980418748),(1286,136353804664890),(1287,16644751390),(1288,16643448862),(1289,129205234262155),(1290,106115422896301),(1291,1139516821147631770),(1292,103366643826827),(1293,326702977529555810560582338858180713635854),(1294,1589797059895279630),(1295,7896048737295333793878),(1296,9298262516566905512115),(1297,999917878961684627),(1298,8781708627814328426662),(1299,136355683762240),(1300,16644489312),(1301,34155991763780352463994912),(1302,132504104698031),(1303,1139547611231699122),(1304,111230030526305587991805976),(1305,19647258394225192422604814),(1306,3383631),(1307,2892111),(1308,29319698112943135964528654),(1309,1139547611231748312),(1310,16644874454),(1311,2744607),(1312,24181431293125797785845777),(1313,9335137999662871871633),(1314,29319661219454985995280398),(1315,1134992872366907451),(1316,837755299443515453),(1317,8929061886975671803965),(1318,19647110820264355939139598),(1319,76171219038350535755956428),(1320,1914073827399745550),(1321,116560246309013),(1322,7563885732483294199948),(1323,16309330130),(1324,14508844000472858901004302),(1325,74962293218737005824180392),(1326,8781519474430888452238),(1327,95209660014675299582337038),(1328,16242098279),(1329,102265051201563),(1330,869297544702107818),(1331,2040037),(1332,102816619372691),(1333,1085498366644265136),(1334,3481969),(1335,1914091971019407408),(1336,1071985917487980717),(1337,94905289007684416478355482),(1338,67404698835513078512361625),(1339,842261651407437968),(1340,6494024117452704669832),(1341,7895909072372517560347),(1342,1026938926702100680),(1343,73148793799810427550302289),(1344,1094477526070542490),(1345,2028404384168011861222355525255174),(1346,977373487780929670),(1347,19647258394225192691040270),(1348,32340979549718945017839630),(1349,97025484011582788202790944),(1350,131951059804241),(1351,623979815212880184710983262357),(1352,1116976274834137143),(1353,76169447916702588443394204),(1354,9150422825756194070571),(1355,8892402629995381784720),(1356,1139543212648317098),(1357,3416427),(1358,1103514963975757970),(1359,139102986403949),(1360,1139544860908855483),(1361,71939646493174924548374592),(1362,1080959577744744497),(1363,109412398870107956040917039),(1364,63142670713340669229180433065040420950),(1365,133605092835482),(1366,13577366650333239574576),(1367,999917328870465671),(1368,68916963067816319242567830),(1369,74962293209729256813887688),(1370,134704738697353),(1371,9335174015264543187090),(1372,1053964373361049804),(1373,623997044324505297013253210284),(1374,16711876713),(1375,136903694622889),(1376,869297544030929050),(1377,12953428128),(1378,9335137998015148269772),(1379,1121530462131003561),(1380,12987016787981636993041),(1381,1099011914909311159),(1382,1094496769738989718),(1383,4464548965583463874585),(1384,9335151511563212128460),(1385,1094498969164882074),(1386,999917328870744214),(1387,1292586425544015904),(1388,76473745663681218561597640),(1389,122059885224090),(1390,10551929440923711389721),(1391,1094498968359362743),(1392,100617461874835),(1393,9187320822454532907143),(1394,1292566082363932698),(1395,8296213655892576140887563882840074),(1396,139104597278893),(1397,4612122915974116933661),(1398,123617277192009961460531234),(1399,139104932995265),(1400,13356005721448725102666),(1401,1121515067826962569),(1402,106115489833113),(1403,106394622148047674540294161),(1404,134702725243050),(1405,1292586425275514912),(1406,29319698112917294823981070),(1407,106115422879917),(1408,10551803340134145040406),(1409,515043509127709532471063355532),(1410,136903694917813),(1411,1071985919098437771),(1412,1589814654229102662),(1413,29319698112943136233275424),(1414,29319698112917294823981078),(1415,136905506873557),(1416,13577312604388730871887),(1417,8966176068551893532811),(1418,344407132474548625327209693460047279546400),(1419,106114214789265),(1420,4807475826508591366795195292188810),(1421,97318457368710),(1422,869297544366366874),(1423,1094477526070575272),(1424,10551893412126692425745),(1425,819738705199775883),(1426,100616656593031),(1427,106115422724249),(1428,1010189298781407367250928271426),(1429,5903647236803349586055),(1430,139101174210713),(1431,16643711054),(1432,1585381974309830688),(1433,999917878962176200),(1434,1589788262728417302),(1435,106114684493969),(1436,309519165923820841466545766479),(1437,132504104698025),(1438,111225344855148633803726895),(1439,100617260744872),(1440,10551929453568162258970),(1441,1094500067938238664),(1442,133605830877331),(1443,1121529913046130869),(1444,1139547611231781084),(1445,1490974),(1446,999917328870596743),(1447,16643842078),(1448,9335174031210750705864),(1449,1121530462466654360),(1450,1121529911972389045),(1451,1878135743177392220),(1452,1058467972988420301),(1453,9298276039463033012434),(1454,29319845686895725909377038),(1455,240188175867049786649616834577),(1456,240186966941230169821418872849),(1457,999914579554689163),(1458,9187478466036428849352),(1459,12282380423),(1460,34155069322960886986653713),(1461,1139540462862344379),(1462,8855504637150031921324),(1463,100617260769449),(1464,999917878962077719),(1465,8781442908838840983698),(1466,2271899778577775247328590166507581),(1467,8855306445777454497936),(1468,1085473625619144864),(1469,29319698112917294823948302),(1470,344405803124823716844279791567335202955350),(1471,626472924366164552817562976456),(1472,8781654582419776725127),(1473,68915671624569631903293579),(1474,139104932921525),(1475,16711876725),(1476,34155991687204313848217632),(1477,14161469587),(1478,1139543212648267957),(1479,9335169527061703000269),(1480,999917328870326343),(1481,999917328870269063),(1482,29319845722916825407553565),(1483,8597155608787634299030),(1484,11806461196059701379097),(1485,1103484725190959258),(1486,76473450479736795956920521),(1487,1085498367919333552),(1488,8892402627796627103889),(1489,1139544311555875029),(1490,8191327264457341984921),(1491,8412557571358597644445),(1492,1504253408134668358),(1493,68915893012521213693763723),(1494,132504104468625),(1495,132504104444049),(1496,62871706699349633019265160),(1497,1630361895557636173),(1498,16175161566),(1499,37783211944482009621430304),(1500,12322825909438941618190),(1501,1094492920508293259),(1502,1058467972988231819),(1503,1058466872805515403),(1504,65289816484907333759189128),(1505,1504313881341321230),(1506,19647258389713345988182033),(1507,871568124268244830591187165214),(1508,76473192009122789901680778),(1509,1139516821147566234),(1510,76169411027718040785748122),(1511,29319845686869884500394006),(1512,1139543212648243401),(1513,8781438404139701903502),(1514,777500098112332844916797833275),(1515,1058452027854921882),(1516,133603213631654),(1517,125359158263965),(1518,130304678666394),(1519,2150183021712667094620374800023562),(1520,1134975278972657679),(1521,8191327264457543041159),(1522,37782916796570231252451357),(1523,1139544862318362829),(1524,86749614598901636551639072),(1525,16644980856),(1526,1121521666105204940),(1527,1121521666105114777),(1528,139104932790485),(1529,136905372664009),(1530,9298280542512233480372),(1531,11806479192865622130720),(1532,11806479192865622065184),(1533,1139539913106481325),(1534,1139547609687875765),(1535,42041886271064376840479511936505094231),(1536,8929070911221921120426),(1537,842273747780214938),(1538,1135041812513849533),(1539,136905372663977),(1540,7969754636150751019153),(1541,623997044472097268399016181960),(1542,977399330800853170),(1543,1085498367919128657),(1544,136905506881717),(1545,73450582312183234219262006),(1546,8892393620597372199057),(1547,1085495067303846033),(1548,1103507267192979656),(1549,9187564044322335940742),(1550,9335174032309725266120),(1551,10551785325185745502233),(1552,1139544861915447469),(1553,16617053857906804223007045228454756369),(1554,8296213655892576140887563882962958),(1555,73450582312183786861117594),(1556,1589832798117167152),(1557,8412715207792929251482),(1558,1288112508703596558),(1559,869291495575978128),(1560,123616834470152191827386402),(1561,16644825270),(1562,10551929453568162258958),(1563,623997044324505294811881111721),(1564,106115489833105),(1565,136905574187175),(1566,1026942225639629000),(1567,1094503914618151051),(1568,8966117537701804040339),(1569,1121529913046376658),(1570,1121529913046393045),(1571,1094496768799236243),(1572,136905506963669),(1573,1094477525197996179),(1574,34156139369260888915304480),(1575,1049431081818857606),(1576,279805884528888647386187292704),(1577,8412557569709464420506),(1578,34155991763778151360233489),(1579,12281339943),(1580,1139532212565377168),(1581,2974031),(1582,626472924403076050965243756749),(1583,12953550897),(1584,1135041812513890484),(1585,9298280542513307263156),(1586,34156139337730741036646417),(1587,34155991763778153507848224),(1588,111611974123661),(1589,1657452763560935472),(1590,116009685147786),(1591,846779546028163211),(1592,1116992773347090489),(1593,1058448728716075162),(1594,94018647244934),(1595,14020088505352482938909),(1596,16241180759),(1597,100059182391311),(1598,1134992876326101023),(1599,1445681871819456526),(1600,123615100291544634567647238),(1601,11806479192865420779552),(1602,114859759342597481028821024),(1603,117269494144196338226946082),(1604,11806208973589042167833),(1605,122105197422654854925770786),(1606,102816485294234),(1607,343046002905452818017403824577809937211439),(1608,103366643654699),(1609,133605831155925),(1610,8412715216039937974474),(1611,8892402596458196713614),(1612,1139544860908757171),(1613,1139516821147631786),(1614,75264229359069306633175180),(1615,1094478076094881962),(1616,34155733468823776722681870),(1617,100059182276633),(1618,1094478076094660755),(1619,76472675500278829288685715),(1620,106115020095645),(1621,7121294492848293650486),(1622,70427603630808318149271692),(1623,7121294495598012334134),(1624,9335174031210750664882),(1625,1855602349998571552),(1626,702614870398582801),(1627,9335079444071958773914),(1628,1103514961828012178),(1629,1657454962584191024),(1630,6715263414508770820127),(1631,1950085030084952078),(1632,1589864679927570446),(1633,114912589840528),(1634,9298023808193931870364),(1635,6899906535768877908119),(1636,98416425255046),(1637,8966135548799832473746),(1638,14564253830),(1639,999917328870326406),(1640,999917324843769990),(1641,133605831139506),(1642,133605831139509),(1643,16616688737389691836617105506075492358),(1644,8966135551548611543186),(1645,963853889651286094),(1646,8781438389294415822982),(1647,73147133372170714242826386),(1648,1135039063399309484),(1649,1364623676401926186),(1650,1914088672081821738),(1651,73146875099734884410867846),(1652,6862837375892594237487),(1653,1876088),(1654,9187564047073396785321),(1655,132504104689837),(1656,1049460773398061206),(1657,134706416558269),(1658,8670987649669068832938),(1659,8670987650218824384666),(1660,73146875099734884410867855),(1661,18136064235225958058344462),(1662,96718677547955175890878481),(1663,599230082293228958457462407307),(1664,130872971751863002314694698),(1665,100062000963623),(1666,9335174031210079281335),(1667,9187564047075276095689),(1668,1071985919098724522),(1669,16107044951),(1670,16107880560),(1671,9664061455),(1672,12322888959833724805134),(1673,13577312602188029493265),(1674,16107618416),(1675,41875144465333396369748214071780606092),(1676,1139543212648366256),(1677,712734),(1678,1753118),(1679,1753270),(1680,134156727894198),(1681,12214657102),(1682,102265051004955),(1683,1080966175620202523),(1684,85768349900827),(1685,12987070831177165439005),(1686,1085496717980573866),(1687,134156727894231),(1688,12322934001327489499150),(1689,712782),(1690,14362140768),(1691,105557411618831),(1692,1058442130840731787),(1693,8929021365024385925136),(1694,106690913674791253176475662),(1695,1139516821147066461),(1696,8412584591307564245127),(1697,73147133340642768407642226),(1698,68915892971992665942253714),(1699,579413066993516285054074077322),(1700,9298276039463032750258),(1701,594281944928576628932057759758),(1702,98967590600734),(1703,14965981214),(1704,9335169527061300076717),(1705,864790096045736000),(1706,8892118868581959295122),(1707,824256600088977543),(1708,1085464278964977830),(1709,76171219038350535755694252),(1710,102816283992218),(1711,65289410570967669760229511),(1712,12214599767),(1713,1982551),(1714,9150287705671201398812),(1715,9150634521333335392406),(1716,1860030631871332366),(1717,968374537145409671),(1718,8966117537147685855366),(1719,1053964372689502346),(1720,1121518367436062921),(1721,12986944725439192760337),(1722,8781713157803979694253),(1723,16175194339),(1724,1139547611231781052),(1725,1094492917286953099),(1726,106115422920864),(1727,626471413208682846405227020459),(1728,1053911039865626654),(1729,36574175493945280184918033),(1730,67103352950441142543122578),(1731,914332989407846546),(1732,15906709713),(1733,79171683098705),(1734,1139540463399272636),(1735,1085496717980590253),(1736,9150665986049667965015),(1737,76171514199768713148104873),(1738,76171514204273411884482727),(1739,999920077112582283),(1740,1058467972987986059),(1741,14295900304),(1742,9039931519648602062987),(1743,12987016787981905813536),(1744,23112381077315688979509716613668686389165947084814),(1745,13577348635934797389872),(1746,16443531443),(1747,65289410570967669760229521),(1748,139100771664029),(1749,139101174456496),(1750,16241057822),(1751,942110),(1752,9335174030111037751517),(1753,991262),(1754,16241279031),(1755,1982494),(1756,1139547611097038878),(1757,1139544862318485692),(1758,16241836119),(1759,14362140702),(1760,7896030713549163741318),(1761,999920077649698973),(1762,623997044324505294810740261033),(1763,13355929156955920621615),(1764,1508732266602610702),(1765,125358554284109),(1766,1044888445837303838),(1767,134702456807590),(1768,684613670324084766),(1769,106114617516192),(1770,1089987120784113843),(1771,134704335896755),(1772,10551893420373096783894),(1773,64986515114354246910296094),(1774,139101174358189),(1775,1071953480082833547),(1776,1089973376687440038),(1777,15772401839),(1778,869298643206905886),(1779,1602473784304346536324238242103311),(1780,626464157735231702525732356240),(1781,75263159357832243644145800),(1782,102265051635847),(1783,127557711364185),(1784,136904567341208),(1785,122059884806237),(1786,106115422748829),(1787,71939757079054428111249543),(1788,98967590600800),(1789,1085498367852257450),(1790,7121262966551994310710),(1791,100059182276625),(1792,37783211921949165929889821),(1793,279803768576604364068803043354),(1794,12987016787981637378080),(1795,119311374590104),(1796,18112759891526742782501747786997104674),(1797,1491031),(1798,15827869418528436387869),(1799,1134986279256858705),(1800,702640713217220636),(1801,9187505488183881728169),(1802,623986463087051628251510693920),(1803,73146875086226835918618791),(1804,132507124932784),(1805,103916131229846),(1806,702630267856855070),(1807,12282093703),(1808,309519165923789313519502458912),(1809,1121530463741468822),(1810,8781442908837834277003),(1811,963826951549214791),(1812,62128917192734),(1813,62129252737103),(1814,71939794188743396533059756),(1815,8929061901823508881577),(1816,136904768463029),(1817,79172421288017),(1818,1121523862846480534),(1819,1098940438532644894),(1820,133602945179814),(1821,1121529913985654965),(1822,76171182144862937689718954),(1823,4827778040735130712100415426609286),(1824,71939498851661743459262606),(1825,8412584591307564245094),(1826,1116991675178483832),(1827,8892389086209204658342),(1828,1049431082355728518),(1829,1139544861445783740),(1830,1067447680156934282),(1831,4827778044664656202244267141619879),(1832,8228225254555254980759),(1833,846779546229465235),(1834,70729281732942006387622062),(1835,118209782366361),(1836,1139543211641372845),(1837,9298276039463569621170),(1838,76171477315285562806427828),(1839,1949911),(1840,122608432103488),(1841,1094477526070599854),(1842,124806650757288),(1843,8412557571359201657000),(1844,106115422871725),(1845,1135041812513841332),(1846,7121285486199667286183),(1847,819684821075894287),(1848,106115422830749),(1849,1094496769738989703),(1851,309519165923789306371401580573),(1852,122607761014838),(1853,1012654900665982928595003260938),(1854,999920077112828061),(1855,4746648406249975715556685142917288),(1856,102816283967627),(1857,1058467972317143179),(1858,240188176125304193236190093329),(1859,1085463728873414798),(1860,68915671624569631903293594),(1862,1090000867967975594),(1863,68915893003520062491336849),(1864,1094478076094898346),(1865,133603213631623),(1866,8412557571358731862166),(1867,8412557571358731853959),(1868,118211594469526),(1869,9335169527061367193780),(1870,9335169510015715664027),(1872,1135044011537268916),(1873,1067475172243120282),(1874,5111783779548679231942298262708362),(1875,9298262511619103187123),(1876,8781492450084345192587),(1877,968374535332282392),(1878,626472622208523650349258932401),(1879,106392593294463480296775710),(1880,648580472037040158),(1881,118209782366355),(1882,15200680128819680116784),(1883,338959124974589823007798957254045955408006),(1884,2031646),(1885,73450582447309368270971031),(1886,9298280542513910939817),(1887,102816619585566),(1888,76171366630310925731004551),(1889,1139513522210095258),(1890,133605092581515),(1891,10551929462364255281166),(1892,9135466937891663127740337780236323776850680823825),(1893,98967590600782),(1894,76473450493253091390259344),(1895,76473745672688417816248508),(1896,100617462005907),(1897,6752256017036995592327),(1898,564555065922452715531917860897),(1899,139104933011688),(1900,963872585039691799),(1901,79167052046361),(1902,564555065922452710034360025104),(1903,1026919682631073894),(1904,98967590600806),(1905,139101174407328),(1906,1089970077414260850),(1907,24181431311148993462222862),(1908,1094500068206264470),(1909,133606300901577),(1910,133605092892873),(1911,1094502817858248858),(1912,279803768724178316658479456278),(1913,12322780866295170981919),(1914,52780920479773),(1915,8966176069101918019757),(1916,52779712503823),(1917,6442835983),(1918,11806425149670160719904),(1919,11806208974138932191257),(1921,83022188437600),(1922,7896075762190894997590),(1923,1135039063398908045),(1924,14966063190),(1925,19647110815760756311769105),(1926,16242098231),(1927,941344690694856838),(1928,16711983320),(1929,83569729347617),(1930,1099011913835569335),(1931,1076485117055426698),(1932,869298093786661009),(1933,102816619585623),(1934,117660629778465),(1935,1121530458439622807),(1937,86441406191725022686732313),(1938,123315045737123898500644930),(1939,1116995524207468631),(1940,11142585547498675355659),(1941,1288112508703596570),(1942,7969817686545534189703),(1943,8781708621766947094667),(1944,963823652342865937),(1945,7895909093815544946774),(1946,10551893420373096783898),(1947,8781474434036165386382),(1948,16175055023),(1949,106115020071065),(1950,7896075754493575372886),(1951,106114684526737),(1952,7896075755043330637840),(1953,9298001271501882441852),(1954,1418650926796947470),(1955,18136064199188363872485390),(1956,117570471175457090184601610),(1957,1585388571379499040),(1958,626472924403031016615015817361),(1959,11584825526706189361181),(1960,9335174022961124778137),(1961,9335174031210213777561),(1962,1139547611231649980),(1963,9335174027911947329752),(1964,871582634219252620298099064864),(1965,9335016377732847435862),(1966,309519165923766788923020664849),(1967,16644874355),(1968,76473745663681219098648804),(1969,106115422855322),(1970,1360184397399375886),(1971,950361788171845811),(1972,1085497268340654256),(1973,1139543212648169648),(1974,195612662271311795843720495126),(1975,1292559484488859662),(1976,128105386942614),(1978,136355683942486),(1979,616528295297547660582319415328),(1981,8855256846250518388783),(1982,9335137999663073198253),(1983,76473450448206100000374941),(1986,8892357563211104788625),(1987,1551071833202187068642564739387393815247196233126432333856),(1988,23878683284360327426474001),(1989,5132066197314424724028084787208224),(1990,9335151509913206218925),(1992,1139543211641364653),(1993,8855256863844516618294),(1994,604188190307191776822351724713),(1995,16241057870),(1996,1071986469458231435),(1997,39880673712007455047012067483364745248),(2000,344407132433983813073960289348635721932945),(2001,1062978719642370187),(2002,824256598142697606),(2003,68915524037110641659805842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x368448a8b7d0d29 0x13d415d891109e2 0x26435c84af0a5a 0x540eb88071056) (w 0x241c46588f3122a 0x2384484890b10a6 0x3ec2688a75035e 0x2f1200ac54b028e)) (q (w 0x1eec45a8387021e 0x14c65e89271136 0x84c6e48d1081f7 0x84e2cb8db8828f) (w 0x54257ce0b00a5 0x11a46128b2889eb 0x1bf426386e1138a 0x13a404c82990b12))) (q (q (w 0x10bc45f44c789ce 0x22e426382b30576 0x18ec6f0820f046a 0x19ec33c86ef10fa) (w 0x299c268869709ca 0x131e45b88af108a 0x25dc2a984730a69 0x165e37089c1184a)) (q (w 0xe441ca82251409 0x1c841e783d10532 0x196c45d46b98dfa 0x242e00a80530f07) (w 0x2cfc76783bb0f25 0x19e443e858b0b1a 0x251253aca670cf6 0x1bac1c38b298cb6)))) (q (q (q (w 0x1f025becd0f035e 0x36e615c8da18cb6 0x2fa44a24b7d96fa 0x3a2e29b89449ceb) (w 0x291e5238e75101e 0x6a269ecd3d12ed 0x196c5238e7594c6 0x75c523cd330132)) (q (w 0x2df626881af16fa 0x9cc0d584c91a79 0x23b44998e9f88f2 0x3d5448087c710d6) (w 0x1bac32b837f0702 0xee43c94ecf9a1e 0x1634339869315d2 0x50c28483431d9a))) (q (q (w 0x3b3c1598aa514ea 0x6bc34b81e30a86 0x242c5be84d114ce 0x29d600a805309ea) (w 0x3f44f1c9e30685 0x1c6c4b1870d1602 0x20146928385079e 0x292c7a98f549d9f)) (q (w 0x264375865706fe 0x34ca767ca671d9e 0x306c68c4f018132 0xbd449e834116ce) (w 0x5741b48367048a 0x346636d89d1101e 0x342c32d8a491cea 0xacc15d8f0109a2))))) (q (q (q (q (w 0x29d40eb8e759d9e 0x14c26881af16fa 0x242e48584f5002a 0x346a53ac3bb1cb1) (w 0x242e00a80531216 0xd9c1e683191409 0x1b6c4b189d10e36 0x75c404815d0352)) (q (w 0xad415c82b70f76 0x6bc09383870dd6 0x2df642b8919066a 0x195c1bf89b31245) (w 0x1eec0f182b90dd6 0x346272cca67035e 0xacc15d89210cb6 0xe140ae86eb0352))) (q (q (w 0x249c72c81d71012 0x6bc47a809916fa 0x13d4331805309a2 0x20b400a890b116a) (w 0x8e4177490b9216 0x3f44bd855285df 0x83c35483470a6a 0xa641c8839506b6)) (q (w 0x240a4bdc3cf07a2 0x24dc43787c91d3e 0x343c328838111de 0x2df668781af0dd6) (w 0x14c5be82b90785 0x134427a890b141a 0x194440b43c3802a 0x2df268cc38516fb)))) (q (q (q (w 0x1c6c4b181a902ba 0x2645974b7d879e 0x2df668c8b7d1cb3 0x1c0c74fc31906cd) (w 0x258c4e8871b079a 0x205c0ae81a90db6 0xadc68c8e590ca2 0xf0c0eb8b7d056a)) (q (w 0x13440d78127141a 0x13d419a801500a6 0x283c4858a071216 0x306c33d43c39216) (w 0xd0c1a08b670286 0x242e23c8a4489eb 0x14c5bec65b11a5 0x330a00ac0150786))) (q (q (w 0x172c2dd8f6b173e 0xa441b443c38d2e 0x34663908713079e 0x39663fe8653102d) (w 0x1b9e36f89dd0dcd 0x281200ac54b0029 0x70c3754a05913a 0x3c0604782b90dd7)) (q (w 0x262a790c1c31979 0x5b447981c31e36 0x23cc6878f2109a2 0x139c2a9498b89a2) (w 0x11fc24285350e52 0xd3413986a903f2 0x3c2c3a98391072a 0xae40878963178a)))))) (q (q (q (q (q (w 0x1edc4028897186a 0x237c42788f71a1e 0x262c26881c311e6 0x1214116803684e7) (w 0x1a7c05780ad0d6a 0x5640bb815b021a 0xdfc0d481ab0d62 0x1ae478086c10dc2)) (q (w 0x23cc19a81270cc6 0xae447b884f11be 0x25ea01bc1c309a2 0x1b7c4b189dd0e36) (w 0x25dc2428535184a 0xdc4818af709d6 0x201415c88e50eba 0x213c47b8d0f0f6e))) (q (q (w 0x262c13988f311be 0x2dd201bc1c309a2 0x2b633f8683088a 0x13942a68c6b0cf5) (w 0x8b6172874a82b3 0x2fba139c3050ff1 0x66c0cb867908be 0xd3607a83a51736)) (q (w 0x3b2a1cac0810185 0x23e47a884f11e9a 0x13c632f8896888b 0x8c4060469f91e6) (w 0x9441bd46b5807e 0x2cfa4bdc3ab0e97 0x1fc0ce498b9cce 0x52c25d8a5295ef)))) (q (q (q (w 0x45c5b38b7582a6 0x399c7614b9b8072 0x9e40604c258016 0x2b8c785ce8900fe) (w 0x2b8e01c8b251c3e 0xea449680650d69 0xc245ec837906fa 0x21447cb80731806)) (q (w 0x5b447c88f315c6 0x3c2c00346b594d2 0x300c01c8b251c3e 0x23cc35a8b2e95c7) (w 0x5c40b788508d6b 0x2f341848f969e17 0x80c59f4f5191e6 0x3e2c6584f5385fa))) (q (q (w 0x111447f8f970612 0x2e6c7858f531ea2 0xdc34f88f30d6a 0x2cbc00a84d10386) (w 0x23448b403791e6 0x238448487b91132 0x65a046c0990386 0x11161d4837b04fa)) (q (w 0x13443318f210119 0xea43a5408d824e 0x23604680368d3f 0x14b45ed8b9f1435) (w 0xdec13e8279033a 0x1a5c10483a917ba 0x2344cc427d82da 0x150c5fe8086811b))))) (q (q (q (q (w 0x21e046816d0ab6 0x9e45ed841f0195 0xea403f837b033a 0x299c0b68039000e) (w 0x3c432f8842811b 0x23462984450d3e 0xd3235aca6702da 0x1a5c6474a1b94ce)) (q (w 0xe5c5024b9b94ce 0x8fc3588a87063a 0x281642081c306f6 0x258c0d480550d9d) (w 0x4260848c8f8e36 0x22ac3318b9b1409 0xf3c0868108940b 0x2e6c0e18a8712ca))) (q (q (w 0x210444a8a0506fe 0x1ad410082230cbe 0x2641b081271436 0x7f2084c16d02ea) (w 0x234222869f01e2 0x299c0b6834d10aa 0x1b8419c81aa811b 0x70c35882970dfa)) (q (w 0x371448843398132 0x299c34b82b30576 0x8fc19c434d8402 0x323a19cc4d106f6) (w 0x2a1c4b283cf020e 0x70c008833906fe 0xce6268809906c2 0x52c02580f1137d)))) (q (q (q (w 0x1b840d580fd1e92 0xa5c1cb86fd0d46 0x1ac411f834b150e 0x242447081c306f6) (w 0x42c647434b90a6 0x2a1c4b283cf020e 0xd3419c834b06fe 0x245c0468223007e)) (q (w 0x42447088531132 0x134404c83610386 0x329a046c16d02ea 0x2342a18ab701e2) (w 0xdc00a80871332 0x23678d885e810f 0x41e0e184d102da 0x25dc0fc840b0f0d))) (q (q (w 0xe4c11184690aaa 0xe5c73387430eba 0x9f423c88e51e02 0x242442987b9122e) (w 0x33ac04c810711c2 0x13440b6885f0cc6 0x41e5348ab70386 0x3a9405381490181)) (q (w 0x1fc222869f04f2 0x33ac5718e891cce 0xfec39741098cc6 0x34c0b1804b00ae) (w 0x1c240d481ab0d9a 0x1bf418e835f0dc2 0x2a1c14b86b10e86 0x2641b081c30526))))))) (q (q (q (q (q (q (w 0x1634631410b866a 0xaec53c875b1d4a 0xdec11f810b0566 0xc245348663024e) (w 0xfc11181c310be 0x9f604c86ea8217 0x2f6c68b84a70a51 0x3040658067083e)) (q (w 0x9f415981fb00e6 0x29a455b8c0306fe 0x2b8c0e1885f0612 0x8043318ceb02da) (w 0x107c5ed4293807e 0x1cc032819d0186 0xa4c1bd810b137e 0x41c5718109007e))) (q (q (w 0x33ac534885f156e 0x5d426881c30cc6 0x217a083c16d1806 0x42626881c31e4e) (w 0x287c42f410b82da 0x41c08589150386 0x134400a816d010e 0x3476e4087806e)) (q (w 0x26e46de4107800e 0xe9c1d58c528217 0xcde70583368527 0x79c39582b90d71) (w 0x2dd20f3c75f001e 0x45c5b383470042 0x6a437081e68673 0x79e0e1815702e2)))) (q (q (q (w 0xd2e5cf8cc30c15 0x79c0e1808d09a1 0xdc2688099024e 0xce45348663066a) (w 0x23600a8087066e 0x5c40fb8adf1ac5 0x3a820f3ca690a3a 0x2c01f8a790472)) (q (w 0x29fa1a6ca6704a2 0xa241408a450cae 0xdec1bf83c71eee 0x29a434b81f5069a) (w 0x79c42f82fd0612 0xd360e180990672 0x2ffc7c38bdd1f41 0x70c268885f14ce))) (q (q (w 0x3ddc7a68f9a8727 0xd341c9837f0526 0x299c19c808d03ce 0xdc26881c3002a) (w 0x79a046c337010e 0x23408480150672 0x23601b8087066e 0x5c442f83090e69)) (q (w 0x70c5348339137e 0x79e27281528213 0x21c19b808d0211 0xde2688015006e) (w 0x7fc01c83951bd5 0x23631f8678810f 0x4266f58bef0082 0xa4e01b84f100a5))))) (q (q (q (q (w 0xee408485470d25 0x94092434d8c7a 0x4921c9c1530186 0x1042c88153000e) (w 0x19ec33c863b07e6 0xeec57b439597de 0x54c2318bee872f 0x30c0658025050a)) (q (w 0x11b452243fb8072 0x7f404c81c307f6 0x7c4f543fb80fe 0x6245f7814f02aa) (w 0x3e4c522401f8102 0x157431241898cbe 0x14a222c30f0c92 0x70c26880990312))) (q (q (w 0xfca253c293006e 0x19e2278cbef17e6 0x1c0534445888a 0x52406580c305d6) (w 0x13c423185cd088a 0x11161df81a101ee 0x7fc01c80250295 0x21e22280f5010e)) (q (w 0x4245f78c071dbd 0x21c23684891a22 0x1cfc28e801f094e 0x55c0d486df07f6) (w 0x59c289851f0132 0xa4c0e180fb02d6 0x54268803700a6 0x21e32f889e803f)))) (q (q (q (w 0x26141e78c351ef5 0x25da1fdc1c30e46 0x304236802503ce 0x260a0f3c0390196) (w 0x32c063804100ce 0x1bc05a8152888b 0x12344bb844f09ca 0x7f4222846d083e)) (q (w 0xfec3ae81e7024a 0xa24140827b01ee 0x1fc0ce819906fe 0x10420f8392816b) (w 0x79e2a08bdb17de 0x2d414080f7085d 0x1a5c0f3819d0332 0x327433d40b580fe))) (q (q (w 0x6645f7828117b6 0x3c40538a55032e 0x1fc05a80050012 0x6260e18188816b) (w 0x134404380990169 0x6745478198816b 0x626278818883cf 0x4241df819b01ee)) (q (w 0xe4e04c81e70102 0xe4c2a0853d0311 0x21c00f80b50132 0x13440e1801501f6) (w 0x7e01b80530526 0x59c28e830f0215 0x21e2a189e5069a 0x52473282390195)))))) (q (q (q (q (q (w 0x1bbc5178cb11b12 0x20452a8dbd1dae 0x27941a6830f072a 0x55205ac543072e) (w 0x66401f808117de 0xd3405a80f1001a 0x21c2a1839713ca 0x14c00a801f1e42)) (q (w 0x11c0aa401f806e 0x2fbc27883e901ee 0x2fbc603808794ce 0x3dc79640b594ce) (w 0x299c5f784f1010e 0x181a043c0b5164a 0x2d634b860b05de 0x299c2c88793167d))) (q (q (w 0x3dc25e819a81f7 0x19ec33c80fb07e6 0x299c0848bef077e 0x14f407b81988213) (w 0x52607a814a8217 0x62601b8d3300a5 0x109c59f833d02a5 0x19ec33c863b07e6)) (q (w 0x1a52149ca6717de 0xbbe1dd85470bba 0x19ec33c80fb1839 0x3ee5338bef10fa) (w 0x19ec37782351bc1 0x3d41dc8de8861f 0x2c00381f08727 0x299c377830f1bc2)))) (q (q (q (w 0xe5e3c98fa6872b 0xd1c18982351dad 0x1ec0cc813f0686 0xe541cb8b2503f6) (w 0x52a1cac54714ce 0x44c00683470466 0x37821cac39501e2 0xeec17782931366)) (q (w 0xa4e53382070402 0x6a40fe81170dcd 0x70c0ab816b02ce 0x21c5468a4487f7) (w 0x21e26880990386 0x111604c8db907f5 0x13441bf8f011b41 0x1504042819c894f))) (q (q (w 0x129c2688087088a 0xe470f80c0888b 0x59c1fd81fd0566 0x251a1fdc07f02d6) (w 0x31444ee88bf133a 0x6740d5852d0dbe 0x29c03380fd0b76 0xa1413c82811c3e)) (q (w 0x32c06181530566 0x13c41f98041083e 0x1a5c5f7867b0afa 0x134404c8a670386) (w 0x10bc68544a780fe 0x6741bf82811eee 0xfec08584a70a82 0x26453381c30d2e))))) (q (q (q (q (w 0xfee222807f09a2 0xd1c00380210291 0x3e920a4c117164a 0x5ac0b3844583ea) (w 0x3c40fd8396894f 0x9f41bf819b01ea 0x118422d80b510f2 0x21c2a081e700f6)) (q (w 0xfec0a484a709a2 0x15040f3408794ce 0x129c04381090102 0x21e53383fb0292) (w 0xe4a05aca670729 0x52425380b5069a 0x150c533829301f6 0x5400f8189010e))) (q (q (w 0x12ba00fc03700a6 0x291c3c14087806e 0x155205ac1c309a2 0xe444e08ec902f2) (w 0xae423c8f010d72 0x22dc45887b10ffe 0xcd40e18845115e 0x87c6f041099a1e)) (q (w 0x8042ec8b9f16a2 0x5265338697040e 0x1a54347832f0779 0x52407d853f0bae) (w 0x3b3c1598aa501f7 0x70c26881270212 0x3ec45f41098cc6 0x165c35c82b30576)))) (q (q (q (w 0x22c43ff8099098e 0x49c42288af116e 0x42419a86630386 0xce405a8e7509a2) (w 0x134400a801f010e 0x7e01b80530386 0x1a9201bca951295 0x2652043c3471e52)) (q (w 0x1934480401f803e 0x54c11a8790816b 0x46c28289b7068e 0x4261808e5681f7) (w 0x5261ef83e110e1 0x7a0c4c6971485 0x196c48e401f8a96 0x7c483801f03cf))) (q (q (w 0x28645b381f2803f 0xc84340427d86ee 0xc8603980c28527 0xa6a19cc1e7120d) (w 0x14a21a6c36518ae 0x332421c85bf0c3a 0xe4634b83470682 0x306a1c9cea70cf1)) (q (w 0x152c00f43958042 0xef66cf88a4803f 0x1a421fdc45f0185 0x3dd222dce9b0656) (w 0x44c396444d889a 0x170c47f44a7822e 0x1ddc63544af91fa 0x131e4fd8916897b)))))))) (q (q (q (q (q (q (q (w 0x2c003800d0ebd 0x32402d8e4c89e3 0x24322a3c60b0196 0x34722cbca6118f2) (w 0x7e00f85dd8a96 0x1d6a31fc5430d29 0x1a8e0058007001a 0x662358c2330f21)) (q (w 0x38b235ac3bf050e 0x1ae634b85b904f6 0x1b3630f8f670c41 0x5145f780770181) (w 0x1bae5f88e128dcf 0x1c26449865d11a5 0x11e430582e50f65 0x27ba395c69708da))) (q (q (w 0x19da39ac01f0a96 0x193c46d47918c6a 0x21e632a88d290bf 0x3ec46548b791b2) (w 0x1cd400f80150cb6 0x1ae42888694802b 0x217a07dc6970b6e 0x5600f88d3002a)) (q (w 0x282200fc1b71001 0x176439547358d8a 0x7d2395c47711ae 0x9e4496485f8616) (w 0x196432a88a091cb 0x260c6da88a69307 0x20a4688883293d7 0x154c6608bca93df)))) (q (q (q (w 0x24424fdc52d0a26 0xed43fd4a058a96 0x81c19587f88ff7 0x19dc2838c61180a) (w 0x5740d445078cf6 0x22e250fc1b71437 0x2bd41ee828105ce 0x39e2521c1d91e76)) (q (w 0x3c32523cdbd0cb2 0x291e52388a70a96 0x142436682030b29 0x2bbc37786311dae) (w 0x204404c8a1e8d9b 0x287e45e88fd106a 0x291c2ae86cd1335 0xec473246cd802a))) (q (q (w 0x32f44f84a79876a 0x9143e14a7f8906 0x7043d24a8f8f62 0xec47224aa5836e) (w 0xec422e4ab7876a 0x1e4c3fc4ae3840e 0x9cc57bc2e905c6 0x282c6d5827385c6)) (q (w 0x221c4cd4b758746 0x291c3668b751b56 0x144c5b546cd802a 0x20aa289cf63050a) (w 0x28d40d48b7593de 0x2e6e3ae8753130a 0x6a45ffceb1106d 0x30764f989850532))))) (q (q (q (q (w 0xc9c310c32f0c41 0x20ec0ae8a72986b 0x31464618959102e 0x347a61ac55d1869) (w 0x30d44394c5393fe 0xf741ec82e905c6 0xf7432f8dfc986b 0x32f40e087ae98af)) (q (w 0x120c62b89f10cbe 0x27c62a580151e76 0x27c41e2863518a5 0xf641ee8281148e) (w 0x23f24f8c6cd002a 0x20f2629c8b1133a 0x27c44cc4c5798fa 0x70419d87ae93e3))) (q (q (w 0x261414c81a9035a 0x261c3e24c6393e6 0x31ae3d887c30f96 0x29fa4f8c54b13e1) (w 0x27c40d781dd0a96 0x123c52749f1802a 0x293e1f583ef0ad6 0x3cec1ed8af705da)) (q (w 0x9ca53fc6970742 0x3a139c20b073a 0x152c29b89bf1d0a 0x34003800b1d96) (w 0x32bc1b884f11daa 0xf6417482ed04e6 0x2de45338c3507ba 0xf7253fc01514fe)))) (q (q (q (w 0x293c3c94c3584e6 0xba41768e651a92 0x30d453f869707ba 0xf5a53fc01516f2) (w 0x2152139c39d04e6 0x1a5c6c98aff0a96 0x1a5c1ba8c3316f3 0xf4c5278af6986b)) (q (w 0x29fc0ee8273186a 0x1b3452380150d2e 0x14741be427393e2 0x399449687930c4a) (w 0xcec65e889894ff 0x27cc4c282990356 0x19ec27285570eba 0x8e45468d0f154a))) (q (q (w 0xacc6be8a7f05ce 0xe7c5938a6707ba 0x26642a583d906e2 0x134452389f104e6) (w 0x3d7219dc54b002a 0x201c3dc890f0a6e 0xdfc2a584c71222 0x347a44cca8d07ae)) (q (w 0x291e1798239136e 0x318c53fc7811559 0x131c488882b121e 0x291c7b181570a96) (w 0x343c61988990566 0x7640ee8375151a 0x1b344f882730676 0x9ce26880150d2e)))))) (q (q (q (q (q (w 0x1eec7198093130d 0x197c784433b91ea 0x3c22139c2731136 0x57440644c786ea) (w 0xd0c0898d4d072e 0x1b361b4836505ea 0x277414b80991a99 0x22e412286cd0e22)) (q (w 0x3b8c5968ecb0826 0xacc1ec83b506fe 0x5743c546cd87ba 0x1f0c487881109d6) (w 0x22f447e894b106a 0x914671899c9133 0x343c44c89f1941a 0x378408d82f51dae))) (q (q (w 0x8e411883470682 0xdfc15986cd162e 0x2cb41ec83dd1dc6 0x22662a58898948f) (w 0x395a1cbc00d072d 0x11345e0c11b1782 0x8cc76683e914d6 0x7745778de1046a)) (q (w 0xe5c59684d1148e 0x38641eb83b50762 0x30ce13980150d2e 0xc2c11a82330c8d) (w 0x265408d8e57068e 0x2cb40ee8aef1866 0xf5c1da83b1072e 0x134452386971c32)))) (q (q (q (w 0x1a4a323c273002a 0x1de622686390ef2 0x1de63bc8a3d072d 0xf4c17182e90a96) (w 0x9cc5238aef0c8e 0x367a1e9c01509a2 0x1e2c536875302b2 0xaf40ae86df12c6)) (q (w 0x1f0c4088a1f1132 0x22f447e8947106a 0x34c421585288c8f 0x375c0ab8d251a4e) (w 0x2e6c51a863119e6 0xd0c1a387531876 0x139428281430aae 0x6bc5338397061e))) (q (q (w 0x2a341da83b1132a 0x291c0ee8d0f07a6 0x9cc00a8b2d09a2 0x81c1794a3d8a96) (w 0x18c47174c338406 0x30d6619845d05e6 0x35e429686bb1bc1 0x134461a82850d2a)) (q (w 0x201a35dcc330566 0x6ac2ab815d0992 0x1bf437089c10352 0x13445068a0f133a) (w 0xacc5968647186b 0x2a3451e83d70d76 0x6bc0ee8d0f07a6 0x13441398015148e))))) (q (q (q (q (w 0x1aee7a586948c8f 0xbcc37e82851382 0xd1c10782310532 0x343c0d786470236) (w 0x291c0ee83d3151a 0x28f41eb82b309a2 0x2eb21e9c01504e6 0x14dc5f4464783ba)) (q (w 0x25344088a1f1132 0xd9452f8d1c9133 0x29144114a3d848a 0x134451e88b11166) (w 0xd1c1ca8150947b 0x294c51e811b0a0a 0x2e7c236848f07da 0xe5c144860b0c12))) (q (q (w 0x13d46c982f5064e 0x226468786971c32 0x6bc0ec83d706fe 0x54139864707ba) (w 0x26521cac3d309a2 0xe561ca8a3d8a96 0x1e9a523c697149d 0x2cfa527caa5196a)) (q (w 0x291c1cb8a5f864e 0xba417183d30c8e 0x2eb600a8273072a 0x2534408838f1131) (w 0x27fc2cb4899917a 0x13d627a832b0602 0x1bf41a186e11859 0x1134507899d0602)))) (q (q (q (w 0x226427a854b141a 0xf642688d0f035e 0x291c1cb8f3b175a 0xe5415982e305d2) (w 0xf4c00a82730c8e 0x340423b8a7e872b 0x104c43982451262 0x3cec52183971d96)) (q (w 0xf64140837f162e 0x13d60ee83dd0566 0x20d440881b70b11 0x2644114a4391fa) (w 0x2ab441e4a7f9162 0x349469381a308ee 0x1e0437c89d106d2 0x29fc1228d01052a))) (q (q (w 0x349c23b8aac8347 0x6b44114bad9a4a 0x1ddc62b8bad1512 0xa6437e89750dc2) (w 0x26441e41a38346 0x27441b48d25175a 0x340414a87810df2 0x2a220d6ca7f048a)) (q (w 0x208c41e8777175a 0x6b414c8a5912ea 0x386c07e8a430346 0x13d41e286fb041e) (w 0xf741bf82810566 0x9cc26881dd07b2 0x68e1ca83d3002a 0x20d448781c11489))))))) (q (q (q (q (q (q (w 0x261c41b41ad91fa 0x2dea27ac823107a 0x19ec27284f50382 0x343c63581ad13e2) (w 0xd0407e811b05ea 0xacc11c8231068e 0x2bd41ee8b7706fe 0x6b654684d103b2)) (q (w 0x1b6c4e882450699 0x22ca1a6c6df13ba 0x6ac1a688b1148a 0x33ea4f8c0fd0236) (w 0x33a445f4a43848a 0xd1c17a820f1486 0x2a345ff89f10686 0x3ad445f4be99a1e))) (q (q (w 0xa645218975118a 0xd0c1a382f5041e 0x2a345f484f513e2 0x344c45f49f19a1e) (w 0x27742be899d18a6 0x30d436f867b14da 0x3f408d81430356 0xacc27a8c6b07b2)) (q (w 0x343c4f8837f07ae 0x9cc0d68a4f1132 0xe540d18a8d002a 0x20625f4c4d107a6) (w 0x2bc0d48bad02ee 0x25d436086e10eee 0xd1c10782990dfa 0xacc63584f517d2)))) (q (q (q (w 0x22644f8837f07ae 0x2a340d68d0f149e 0x13441e983950346 0x1fe2057c01504e6) (w 0x282c1718af705fa 0x11320bbc3a31b56 0x397411a83470236 0x356c1ce8b79072e)) (q (w 0xf7457f83d706ea 0x68e3238a470d2e 0xba47338e55072d 0x5dc52381a305c6) (w 0x2bc00a82730c8e 0x5c44bd8eb68347 0x9f450581171992 0x3ab20d6ca690746))) (q (q (w 0x29a413e81ad0612 0x20da0d6cdab0746 0x6a429688291b3e 0x1b844e0815716d6) (w 0x399c37e8f63050a 0xd1c10782310532 0x30cc68781ad0686 0xf6415981af03ba)) (q (w 0x13441d18dab1416 0x68c057801504e6 0x14dc23b869c84fb 0x104c765880d1262) (w 0xe7c159839710e6 0x35f41ec83dd06fe 0xe5659381dd162e 0x23cc1e9c5371de1))))) (q (q (q (q (w 0x46c4888917100e 0x195449e44f581fa 0x1ee2360c9490d3b 0x281415e88998a96) (w 0x23fc15e87b692f7 0x2444554891693e3 0xa6437c87970a96 0xc2410786c112f6)) (q (w 0xdc427a8343068e 0x1a5c1ee83d706ea 0x2c9c1ca8a4f1a1e 0x141c79384f48d83) (w 0x8c45ec83470682 0xe7c1b882f30472 0x1b045938395149e 0x9cc05781a304fa))) (q (q (w 0x20aa283c01509a2 0x20f24bdc11b09ea 0x55c2aa81a91c3a 0x1bf47b186e11382) (w 0x83c118829905e6 0xf641ba897b068e 0x293c36082b30a0e 0x9f41ca8a8d1a1e)) (q (w 0x1a5c0578b270346 0x2be00a827309a2 0x27741bf8c5f1339 0x2c820d1c6df069a) (w 0x764404882d02ba 0x3cec694427d835e 0xacc1748a891bf2 0xf641ee837f0502)))) (q (q (q (w 0x1eec04981a304fa 0x46c7b843958c8e 0x356c1ce89071bf2 0xf7457f83d706ea) (w 0x39fc6fc45078d2e 0x5dc28382e305d2 0x542688395116a 0x9f20bbc91f1236)) (q (w 0xdfc3dd8d0f069a 0x23d41ee83d703ba 0x1a043098922869b 0x1dbc3cf8dc70ab2) (w 0xc9c4938d010b86 0xf646fc86cd06fe 0x9140ee8b1705c2 0x247c45a834d0566))) (q (q (w 0x5741bf8368872b 0x1be440483d913a2 0x68c4ce8b2d04fa 0xcec049882d124e) (w 0xd3415983950f76 0x247c00a88b5048a 0x9cc47a81771242 0xf7219dc0af09a2)) (q (w 0x5434b8dab098e 0xb846be8df8869b 0xd021cac1dd162e 0xe545bb823110b6) (w 0x144c6fc44c7802a 0xdd40d683470462 0x30cc2a58907098e 0x5dc19d834d072a)))))) (q (q (q (q (q (w 0x1a5c13980af11ea 0x15b435c40af802a 0x38f42b6892c82ef 0x6b634b8e650d72) (w 0x14a2139c1b71601 0x1dec5c780690c2e 0x9ec29d848f04be 0x3dac1eb8b9f0b6a)) (q (w 0x15a457786970786 0x157a12fc5cb01f6 0xcee3488e650c72 0x1a5c2e7834b14e1) (w 0x226c32e891c8697 0xe5634b8c36869b 0xf0e5eb851f0421 0x131e48a864f1219))) (q (q (w 0x367a283c1dd162d 0x27ec54f45138a6e 0x1e9c41584eb18ca 0x15662a588371076) (w 0x1a5c70c834b072d 0x39940bb87928697 0x5de193834b0502 0x2cfa0d9c1b31011)) (q (w 0x2bc19b864702ee 0x15b41cb4177802a 0xd2e1d88a7901f6 0xcdc1a58a5f0359) (w 0xa040bb8015015e 0xd2e1da834a8b6b 0x20dc2338a37178d 0x7745468829107a)))) (q (q (q (w 0x2d9c08981f08c27 0x332230bc3430682 0x1e92360c3471da6 0x349c15e87b102ba) (w 0x119c1b388b08d9b 0x307436d874313a2 0x119a37ccd0f0352 0x1be469286cd1b92)) (q (w 0x185c17a86c1041e 0x29c47d1842b0c26 0x297c0d6828904f6 0x5dc1bf8697151a) (w 0x77468781d9035e 0xd2c26885b507ba 0xce400a80af066e 0x5c40241778a96))) (q (q (w 0xcec07d41ad920a 0x3ee1eb82e30b96 0x113219dcb3f066d 0x353419583010cf2) (w 0xc0433d844c8b6b 0x16fc7d18e650c06 0xacc34b8297047e 0x277421c82e30a96)) (q (w 0x6bc2da81ab0dbe 0xb8c2a581dd1a1e 0xd1c36080fd0286 0xc046d645b583ba) (w 0x1d3a301cd4d1056 0x1be633c8bef0abe 0x1be242dca7b1165 0x299c3c9832b0602))))) (q (q (q (q (w 0x6a44f6885a8df3 0x6b248dc6e11382 0xa620d6c8df11ee 0x343c301891b0dfa) (w 0x16d410786f9140e 0x2bd417180fb0676 0x7741eb82b3035e 0x2bc19b817707b2)) (q (w 0x3ee2a584d1002a 0x119c48d815911fd 0x2a3430985550aae 0x27140ee8d0f035e) (w 0x9f43dd433b9382 0x1ddc19d88f5116a 0xa6437e89750dc2 0x185c3608695041e))) (q (q (w 0x8447d1842b0a22 0x3ec1798279050a 0x7741598d0f0a96 0x5dc1ec8af507ae) (w 0xcdc057869709a2 0xdb459f40fb802a 0xe5c732856d0b72 0x5de34b839d073e)) (q (w 0x3c2c41f85890e59 0xde450c80fd041e 0xcee1a1834116ce 0x399c42a8a0b06e9) (w 0xcec1e182fd0d2e 0xf5c0d782b31cbe 0x3ec534817707b2 0x5419b80af0d2e)))) (q (q (q (w 0x7046d087b881f7 0xe421e1cd1d02ef 0x14b427281550316 0xa5c2aa8557047e) (w 0x1b7c4b189dd0ea6 0x2a3468e83c30356 0xd1c6f080fd0672 0xacc17482370462)) (q (w 0x2c9410181d907ba 0xce62a585071a1e 0x1a242e88b430c45 0x1a5c2df85bb0abe) (w 0xf0e21c81fa8723 0x1b844e281ab16e9 0xe4411f829b0dfa 0x8d420384290786))) (q (q (w 0x44c0a18141041e 0x8141a1834101fa 0xe460d7854b164a 0x20ac41d84eb18a9) (w 0x14465ff88370f4e 0x1c1c2b28b11125d 0x119c22084310e6e 0x1b344f885b58292)) (q (w 0x16d2301ca8d1a1e 0x180c2fb88ff1a4e 0x1d4c2aa85570956 0x1b7c4b18a6d0e7e) (w 0x332402585110356 0x8f42be85930812 0x3f40a18141061e 0x2c941018599068e))))))))) (q (q (q (q (q (q (q (q (w 0x50654681af1a1e 0x20ac14c89c713dd 0x1c1a288cd0f17fe 0x10c430187370ac6) (w 0x119c23484410816 0x1b345468d0f0292 0x1642aa85570956 0x277414d89f108ce)) (q (w 0x2e6c36f87430f02 0x166436681a9183a 0x102e54685111a1e 0x216c2c9cd1114c5) (w 0x1b844e281a91a4a 0x144420582990dfa 0x2a341c88141041e 0x8041e2854b1a1e))) (q (q (w 0x50624881af0406 0xe4436d82f50f19 0x2024719827d02ba 0x22d441689210f76) (w 0x97c248814111ea 0xdfc2838d0f07ba 0xcdc2688339078a 0x80c1008015015e)) (q (w 0x3b5c4ca414181f6 0x50411c82311bc2 0x2bc2a58339078a 0x134407d82010406) (w 0x26520a0c015066e 0xd1c08d81430cf6 0xf641eb82390462 0x5419b80fb0282)))) (q (q (q (w 0x330c1f48bc08283 0x16fc684860d09fe 0x36ac1eb836d1c7a 0x8c411a82330abe) (w 0x46c72b83470612 0x141c10282010d2e 0xe544ca425f964e 0xe8c12f82050402)) (q (w 0x3e8c783806e84fb 0x9f40fd817104ba 0x29a41e182010746 0x3644488427d964a) (w 0x29b43a985f50aae 0x15640d586df12c6 0xce62688a8d1a1e 0xce442c81710d19))) (q (q (w 0x241a19cc45b0b82 0xce41ba84d112f6 0xd1c07e81430cf6 0x8e4118833b17b2) (w 0xf5c0d782b305d2 0x2c9c12f827d07b2 0x141c051814114d2 0x3ec1018201164a)) (q (w 0x5434b80af066e 0x81c31c845c802b 0x3ee1cf8f18815f 0xe5a0a0c2e91b55) (w 0xd1a12fc3b50762 0x37941ec427d8286 0xce617183d6866f 0xdd631e8b530d25))))) (q (q (q (q (w 0xe460e181bd0fb5 0xe560e181d30f9d 0x2294205c65312a1 0x1f5c32e87e888b7) (w 0x156632d8a628a23 0x3142368b0d10b6 0xfb400180250112 0x77c18580fd0246)) (q (w 0xf741a083470a16 0x221c61d84230476 0x13942cb86311dae 0xe8c1da83b1061e) (w 0xe5a12fcaef04be 0x77c17382e106ea 0x97e12f83d707b2 0xc3e0de81b70f99))) (q (q (w 0xc3c3e781c70fe9 0xf5c17681de838f 0x24c4351437587b2 0x283454a87888b6b) (w 0x11dc57d46038ca2 0x180c40246139e46 0x1a3632887f08c07 0x2542351c613165d)) (q (w 0x2bf2351c6a30ca2 0x1f6404c847702ba 0x1b063e687ed0fbe 0xa3c00a84ef0d46) (w 0x244442d8e028d47 0x5427786a311e6 0x68c50646a3851e 0x1a3430180991e46)))) (q (q (q (w 0x3782301c28f002a 0x3dac34482351f2a 0xe8c34b860b0c1a 0x1a3617482050762) (w 0xfcc2af86370ef5 0x8142e586b90a76 0x1c1e42d8f348df3 0x1be450f860311e6)) (q (w 0x122c2ab875d130a 0x77c0c4868d08da 0x13bc35182e907ba 0xe8c1bf828f002a) (w 0x104c0d18f228c07 0xd2c45c87d30132 0xec43018ecb1eb6 0xa3c00a83a3076a))) (q (q (w 0xd0c729833a8697 0xcee1eb82b31d1e 0x77c17082e70ef1 0x541a583d907ae) (w 0x37c412f434b851e 0x97e14780150696 0xd2e55b86511eb5 0x180e3ef84f91205)) (q (w 0x152c68e854b04bd 0x97e1478015038e 0x1a36481865111e5 0x3c62351c1db1519) (w 0xb8c54b46f983b6 0x1a5c17786f90bb2 0x13e446142ef876e 0x26143b982988e6f)))))) (q (q (q (q (q (w 0x2a3435d477393e6 0xbbe1db82ef050a 0x1aee1cb854313c9 0x1de6349832b167d) (w 0x11e43e484f90f45 0x1dee2a985550c06 0x1aec3bd852d0ef1 0xa3c00a82f315de)) (q (w 0xf640ed875d05de 0x25ba177c3b707ae 0x14b433d86951976 0x2a342ab855509ca) (w 0x1e0417782e90472 0xacc68787730eba 0x541ec83d703b6 0xbbe12f83b7051e))) (q (q (w 0xbbc35dc1af07b1 0x97e2ee825f076e 0x4aa177ca9f18c9 0x3982095c9850d86) (w 0x1de64c286c39e46 0x13b4730478d8eba 0x1e344f6c557138f 0x11dc55149fb8e56)) (q (w 0x22da506c69708da 0x13e434988db0c62 0x1e342aa85570a5a 0x1f6c464872b0776) (w 0x5412f88250722 0x18e4513472b851e 0x154c29686930c7a 0x13e443e88da8f1b)))) (q (q (q (w 0x1d4c3c688b789ca 0x23241dc86c312c6 0x97c41283910fb6 0x14e250fc28f002a) (w 0x6242c783f30952 0x235c3d982eb141a 0x11bc23b847908e6 0x232433e85570aa6)) (q (w 0xe4446788c711a2 0x1d744e38015104a 0x1cac50f8d530ef2 0xe443ed88c902ea) (w 0xa3c00a825f104a 0xe444fd87da8313 0x1e82254c28f002a 0x2e3445688d502ba))) (q (q (w 0x14b41bf83a711ae 0x155c2a9878d08ee 0x258c3a986db13a2 0xe440c488010d86) (w 0x232414780150fb6 0x1f6c45b825f104a 0x163e147801504be 0xbac506823b0a8d)) (q (w 0x11dc23c88d70f66 0x354c4f6869708da 0x1b0c4b187530b1e 0xe440c481e10952) (w 0x97c41288c90fb6 0x155a0c4c28f002a 0x24b464d425f951a 0x41e3df81068953))))) (q (q (q (q (w 0x151e3f984f912b1 0x23ca2c7c7370fb1 0x3c8c3f846c38a96 0x1cae2618651141e) (w 0x1cde3f98f231079 0x1cae3ae89850e55 0x11e43288c390f91 0x1e362a584ee8ef3)) (q (w 0x1b0c2a587071055 0x152c79989168e0f 0x1d744c287068f43 0x2b7245bc7a10aa6) (w 0x20a4467c7df1a4a 0x1d744c2872b11a3 0xa3c00a878d116e 0x387479187cc8e57))) (q (q (w 0xa3c00a87370a6e 0x27b629b8816938f 0x1946261865113ce 0x279e40285371209) (w 0xe5a328c6510aa5 0x299c17182770656 0x1dcc6a742778cf2 0x20a423c89ee93f7)) (q (w 0x343c4fd87730f4e 0x1d743a98a350566 0x1b0c23c889893df 0x22643bc8b2e9133) (w 0x1e342ab83d903b6 0xf640d7828f002a 0x139413b8a048ef3 0x1e042ab855502b2)))) (q (q (q (w 0x343c15989fb1132 0x226623c8da082b3 0x2964480820f1c71 0x22643ef81050cae) (w 0x155c54682e3072e 0xa3c00a82b314ce 0x15f45468a309133 0x13942768def04ee)) (q (w 0x543b987811132 0x226626182b3051e 0x20a44fdc4ed1ae5 0x56444c87cf0f4e) (w 0xa3c00a8d0f0ef2 0xf640d781db13de 0x14dc409415987ae 0x279c309877992a6))) (q (q (w 0x1fba44cc5530d82 0x13942768c110cae 0x27be14780151132 0x20a441b8e1d1b3d) (w 0x27bc3e94a05907a 0x130c44c84ef09da 0x204a4f7c28f002a 0x349c45f85b501d6)) (q (w 0x1b0c6cf86db12a6 0x28144f787a10e0e 0x1dcc04c88ce81d7 0xa3c00a8d1b130a) (w 0x1d744c287070566 0xdd40ef82e101d6 0xf641eb81af02b2 0x1e32075c28f002a))))))) (q (q (q (q (q (q (w 0xa3c00a84e50cf6 0x207c2e08c6482b3 0x343c3b987a7106e 0x207e4f98697051e) (w 0x97c3ae8753146a 0xb9c174823902b2 0xf641eb81af0566 0x11e43df40eb81d6)) (q (w 0x5b460183971d96 0x139413b878c82b3 0x56617181590aae 0x564179816d1ec5) (w 0x566147801503be 0x279c19d84771261 0xf640ed85570aa6 0xcea13bc3d705da))) (q (q (w 0x9dc272878d1e22 0x3ac147801502b2 0x245a0acc3d707b2 0x256213bc7f309da) (w 0x300c1cb47bf93da 0x1dcc418816d1ec6 0xa3c00a8d0f03be 0x23e404c877293db)) (q (w 0xacc147833b1062 0xacc1ec89ed07ae 0x3c8c42a433b87ae 0x35343e98ecb0a96) (w 0x1f7c08286c293db 0x1b0e0d481a70132 0x3ac0ac833b0eb9 0x27cc648829682b3)))) (q (q (q (w 0x543c685570eba 0x3a846878a8d051e 0x8c411c81df17b2 0xf5c15982e705d2) (w 0x540ac820307b2 0x3ae35d80eb051e 0x56666d89e70aa5 0x22dc2ab8c0f1131)) (q (w 0xcee14780150d2e 0x144e3e685130fd9 0x13b448887a11b3d 0x1e8213bc2770a26) (w 0x11b42aa8469098a 0x56404c82770c16 0xa3c00a86970a96 0x1c1c4e38b308a27))) (q (q (w 0x1d0c13b89850c16 0xcec2a5851302b2 0xcee14780150d2e 0x20f45028e1d1eb1) (w 0x1f6219dc6970676 0x233c79187cd02ba 0x26143838d1b0d86 0xa3c00a833b0eba)) (q (w 0x3ac14482810766 0xa3c5338a5f072e 0x194445b433b81d6 0x1cac14780150f1a) (w 0x194607583af0a27 0x1ae420981a313d9 0x22e4765856d0132 0xa3c1cb8d4d1cca))))) (q (q (q (q (w 0x68c1d985128347 0xa3c00a833b0ca2 0x26ec49a41a381d6 0x33ac565853709f2) (w 0x1f4c732856f101a 0xe841cf839710e6 0xa3c00a81a3073a 0x1f4a0d1c0eb06fe)) (q (w 0xebc6f283b3037a 0xa3c00a81a3038e 0xba467641a381d6 0x3cfa289c6970677) (w 0x11b419d465185ce 0x97e34b855704be 0xf0c5358a431a95 0x14a476c850b0856))) (q (q (w 0xc2c0c886970a96 0x3a841ee84b91bae 0x8c417a867b0cee 0xd0c10782350436) (w 0x6ac0ab80fd068e 0xdfc14780150d86 0x194468783a10406 0x30dc5ff881e8677)) (q (w 0x1d4c4c28a350676 0x80434b825f0eba 0x194407583a1040a 0x2f0c66d425f8346) (w 0x5439f854b0a52 0x353a19dca8d051e 0x1b7c0d587cf09da 0x61407e8dd70676)))) (q (q (q (w 0xf741a383410322 0x19ec11c82350b1a 0x5412f84e50cf2 0x343c07583a1051e) (w 0x97e51e81a30ca2 0x8c411c8bd91d41 0x144c3bc433b8406 0x154c2ab847708da)) (q (w 0x271c4f3415982b2 0x2f642cb45138f42 0x1cdc48246b99876 0x189c35c46bb922e) (w 0x1dc41a346b98d06 0x144c35c86ba8d87 0x1d544c28797186e 0x5434b81590eba))) (q (q (w 0xf14102837f051e 0x68c100820304be 0xd1a0acc54b01d6 0x163413b80990dc6) (w 0x5646f78cdb046a 0xdc414780150a96 0x804101825f078a 0x4ca075c0eb0346)) (q (w 0x3ac51e4133806a 0x180c23b896e81d7 0x1f3a0acc5530aaa 0x1e8a0e8c1c103a2) (w 0x97e0e887a7037a 0x68c07581c70ca2 0x245a075c28f002a 0x13b43f441a39652)))))) (q (q (q (q (q (w 0x144e3268ee484ef 0x23ea35cc6fb1bc1 0x1a1235dc9030c9e 0x3e2371c905095e) (w 0x12fe0cb819d097e 0x39840c480eb16f9 0x3b2a075c18901d6 0x76c1ec8ac3075e)) (q (w 0x2cfc5a387928313 0x76c65447079aee 0x20dc44c8a8d0b6a 0xa3c53386990e0e) (w 0xecc1eb47078aae 0x2262395c2e3101e 0x2b0c39588370d46 0x23ec23b89950e0e))) (q (q (w 0x165c2ab84c30cb6 0x1a8e29b81270986 0x4140d581891a1d 0x6260938829119e) (w 0x26140c48f231a35 0x1a8e35181898eba 0xcda383cceb0f25 0x6bc0e38337837a)) (q (w 0x1a8e09386a30e57 0x1cac35181890aa5 0x1f020c4cb29024e 0x2ebc68788fb1216) (w 0x196c17483d7078a 0x2dea351c2010406 0x2a4a395cd0f151a 0x1cac17387378ca2)))) (q (q (q (w 0x6f410082030d46 0x13b433e8189020a 0x30e20c4c3c901d6 0x1e4c51746a3876e) (w 0x2ba41d88a79103f 0x24fa44cc6311eaa 0x6f457788fb0c26 0x130c4ca865b09da)) (q (w 0x142a0c4c1891652 0x1bbc64986138b22 0x16cc40e48b79dae 0x2e2c06e8c4b15be) (w 0x1a641a181230012 0x165c40ec3091d26 0xf24075828f0312 0x77a0c4c4c3024e))) (q (q (w 0xf5c17082850c7e 0x81c3fd463f87b2 0x179c2e58e2c8ff7 0x242e01289e8919f) (w 0xdd24ddce8f167d 0x39545c683d9030e 0x399c1bb8379125a 0xe8c5058aef0ff6)) (q (w 0x271e06e852a8ff7 0xd0c10d81231716 0x129409149ed8682 0xd041a186250436) (w 0xf5c1d9880693df 0x242445982e3002e 0x215448b885311c2 0xfcc3398c16940b))))) (q (q (q (q (w 0x15bc6b88c451666 0x7141f68ab8941b 0xecc0ef8a0d0c96 0x1e4c1718ac307ae) (w 0x2814697849f0ade 0x157459f82f50602 0x2d4c2904a0d976a 0x18762d886190c3a)) (q (w 0x3284233812b0e85 0x18742de8a1f8856 0x1ee41598279050a 0x201c78281db07ae) (w 0x2b0c00b809908ee 0x22cc47989951222 0x245c42988e11212 0xbd40de812710aa))) (q (q (w 0x1246b881588c3b 0x11b44b180c50ea6 0x333c07e8bcf034e 0x37b4170807500c6) (w 0x14b40c381df02e6 0x289e295852102ae 0x289c21c8b4d03f9 0x127c52b87931586)) (q (w 0x2cfc180830b0c3a 0x6f40c48a0d0d32 0xa3c1e480eb024e 0x138c0178cce8c3b) (w 0x25e40ac4a27868e 0x14840ab852d034e 0x17b434c4a318a56 0x3ac535c28f148f)))) (q (q (q (w 0x2646924a718792 0x2d6a53cc1ab034e 0x18745384a7b9926 0x49c0de8189141a) (w 0x187614783c901d6 0x11e41b2870f08cd 0x27bc3dc824505ea 0x127c45988f3121e)) (q (w 0x343c29385250856 0xf145d781850322 0xf741eb855d06fe 0x80410182e9176a) (w 0x27bc2d889ec8e1f 0x19e4309867693db 0x1552309c49d1bae 0x14840ab852d1736))) (q (q (w 0x184c50f89ef8a56 0x3ac32887b9057a 0x2640de81270792 0x26540c488f308ee) (w 0x27b417a8017100e 0x23844298917037a 0x1c3c48888b31212 0x62434c81270c3a)) (q (w 0x3d02309c3c901d6 0x261c70a82b3057a 0x11dc309890f0b86 0x22cc47989110132) (w 0x187438781bd122e 0xf2407581270312 0x258c65989728c27 0x14b46b881a7080a)))))))) (q (q (q (q (q (w 0x2aac2908a3102ae 0x3f408f811d0786 0x29ac4f6c49f144e 0x1c3c30983c901d6) (w 0x49c1e480eb0c3a 0x261a309c189037a 0x18760478487057a 0x77a0c0c1db0301)) (q (w 0xf141ec83d705ce 0x165250fc2010406 0x19e433b8a6b8a02 0xa2414283d694e3) (w 0x1aea12ac2550b7a 0x2a266878a8d1472 0x2a3414c846913e1 0xecc37c49f19a1e))) (q (q (w 0x8d46eb86768df3 0x2a561a18347144e 0x2a5e1738f3f143d 0x25bc4a5861d0f91) (w 0x151e2c7854709f2 0x2a7e45d864f1185 0x2072551c2031cb5 0x2aa65da8b1f13da)) (q (w 0x7da574c3090685 0x207257bc11d023e 0x2aa42ae8adf093e 0xf24075828f0c26) (w 0xf5a309c1bd024e 0x2ddc17981df075e 0xa3c59f4afb840e 0x2cb604c893a9653)))) (q (q (q (w 0x23f44a383d31021 0x2ed457d43d3929a 0x22cc00b880703b6 0x245c42988e11212) (w 0x2ed45384811851e 0xf24075881110a7 0x24262968ad69023 0xa5c2ab8479151d)) (q (w 0x27743a98c53128f 0x343c0d586df12c6 0x20442cb8a7105da 0xf6433c82b309ca) (w 0xc4c193832b07ae 0x49c59482f501be 0x3f43098189037a 0x25a432a89549023))) (q (q (w 0x1cac56bc4f9151f 0x2b5a597c1bd024e 0x193c4a04ad7824e 0xecc5d54b318c9a) (w 0x2dd6628894a9687 0x19344f38477129d 0x1d4c5ba81590aae 0x29e436d896313a2)) (q (w 0x13e44e88c5096eb 0xf4c53c8b750db6 0x151e093854687a7 0x279c2ab84770ef1) (w 0x1d4c0ac8ad716eb 0x6f40938a7912c6 0xa3c5da8afb03b6 0x3f409383c901d6))))) (q (q (q (q (w 0xcf437d83d91022 0x2ca430980df0626 0x314c56b894696f3 0x1b7c4b189dd0ea6) (w 0x3f40de8d0f0356 0xf5c15982ed0c26 0x37c189833d0df6 0x49c1e949478c26)) (q (w 0x251c57d81db037a 0xc4c37d83d916f2 0x204459480df067a 0x184c093828f01fa) (w 0x204671a8ea087a7 0x251e48084790f8d 0x155c4a386551b15 0x343c14c86fd1382))) (q (q (w 0x19e415982ed09ca 0xc4c193832b07ae 0x83c1478c1b000a 0xd1c408877115af) (w 0x2ed2408ca670686 0x149a594c3c901d6 0x55c296819f18d2 0x1b844e081a90ef6)) (q (w 0xdd415982990dfa 0x81c193832907ae 0x83c1a183c901d6 0x35ba1bacd0f068e) (w 0x281400484a101c6 0xf2407583750626 0x49c0de81891022 0x2ca41e9834305ea)))) (q (q (w 0xc9c70b43758c26 0xd1c1ba82ed07ae 0x184c1e9828f0686 0x256400b881686eb) (w 0x230c477886f126e 0x2de61e983468ef7 0x279a5c6c64d129d 0x2e3e2a9855708ee)) (q (w 0x26453f81eb0359 0x154a0d6c299052a 0x6b437e89c116ea 0xf641eb81db0566) (w 0x2bec1a182f5064e 0xa7f851e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,14966702233),(11,20771215915279992755492794126762762269),(15,7084252339176946802719),(22,999917878962176135),(24,3122293541407430269144091266337316039026720785),(25,106115020251296),(27,9150639005139001606187),(33,954875282531164297),(38,1085473625216540847),(39,480499473145944359174848778923432426545168),(41,117660630597718),(67,551307616480813550813920455142348834324486),(70,9187505488183344824501),(81,11678122127),(82,1139539913509281979),(86,517249969260297448407461202620828797698114),(87,9335147007963584495797),(90,16241336398),(103,8929061901823508865193),(106,52174511276858908223245567086349860904),(117,1004403328727646255),(118,16040878255),(119,136125575894832257351907518491613175422997),(121,64383048328715367900954771),(125,869297544030847121),(131,810742502202146832),(132,1094492919233421465),(133,7859033637662647066764),(149,8782503735888453515113983645982734),(153,381160117260342301880228378392609048100870),(160,1139543209829425321),(163,255041945181199821217651351566),(164,2914887322415409610766),(172,106394622792095407274688544),(187,963849491604316191),(191,1085498365570318473),(192,7896075760540889260118),(196,58337422741633831140581401),(209,16913186940),(214,411102973695275341603516749460683725471775),(217,702614320642777105),(226,136355885326525),(227,85772108308513),(228,11806208973588706598929),(232,83569393541137),(243,786519),(246,11585037196439035723823),(247,29922832695026112912244742),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,194621209362531),(264,1071985917487882413),(265,139104932995102),(267,10847144912192706764806),(271,95668787273862),(272,100067236438150),(275,1621361843598065703),(278,72845455256526777952116878),(289,2170465435547780508135207559380998),(292,10994736874783114616842),(298,8670987639222902825099),(303,83572548182049),(304,1053944579064430763),(305,1053937981860438154),(306,1053944578930204810),(311,212523165492200682788326650029407069528578917757329434),(313,10551974491763392094230),(315,684603224963620951),(318,977381735594729625),(325,942176),(329,14020088505350335438901),(358,20771479611373918284407259527203119136),(375,5131994380164841107525385347923985),(381,11289920813158069854226),(391,702645111263338527),(392,1089971177462849682),(393,1089973376486105234),(394,1089973376620322962),(399,819708462857895969),(400,62870046285209169762017416),(402,128150416794022560659816468),(406,121508719665298),(411,58336869623076882640805913),(412,132504104698029),(413,9298280512273448837289),(415,100616455241779),(421,9335169511665318731944),(422,1491040),(425,1116998270905163831),(440,106115557187614),(442,41875570405840407016075949098639024153),(453,14020088512500382261301),(456,864774697848676383),(457,76171514087164425658622131),(458,83569393803297),(459,1026921332435419304),(461,2515266397298923014271456770277404),(478,871582329921136333856434470944),(480,1135012671898730652),(481,1058457524204880006),(489,41874596832847363938056681405156679705),(498,14794739153262386675778),(507,16617114724944771795730637837180223498),(509,66800826302568819349110920),(512,12027736550504451858438),(517,136355548889143),(521,1053941280395296874),(523,1117012018828206232),(527,16711819465),(535,616566986126428274668372074641),(536,1486246156249423882),(546,100615112966278),(549,100617059377302),(550,16644980950),(557,136355549462640),(558,9335151511563211866284),(577,14362787926),(584,16107839632),(585,846779546229629067),(595,824242854582894622),(596,626466575771405937512113602728),(598,37782510927659966457446429),(599,1080992561818869838),(606,1855611147165237296),(607,465519862336850895076083253388),(608,134702188167317),(611,16644751446),(616,1425454),(621,8191327264458348740758),(631,136353804386393),(632,8412526040113757782044),(634,343044506408246759654765398597418505994271),(639,1026940026482163865),(643,106114214731921),(648,12215058456),(649,1089970077414260857),(666,123314123386407213708361757),(668,307039356319737415769300418588),(669,139103523545288),(674,1139536064882999453),(675,343045836792533020598291793297664398057497),(684,102265051078683),(685,1139547057717362845),(686,1917155),(687,1982691),(688,1076478522535624838),(691,1085492868750647441),(696,13577312604388663779376),(708,23878056036510077672480790),(711,9150422813660022513722),(713,827000167049022112039967088654),(714,131957033337000),(715,1982678),(717,9335174031210213744855),(726,1982560),(730,1080962878159519856),(739,14020646961053199835196),(740,1094475326913101992),(750,1826846),(751,1135039063399415980),(752,1080994218401956012),(753,1135037413930401964),(754,623994928667413957070988607658),(768,1103497919666249878),(769,1116976276981882958),(770,8597124086889448800398),(777,623995229164640671784686051353),(779,100617260572810),(782,309519165923789295375412879377),(784,1094498966950027442),(788,1049458024551973016),(790,109962371203209),(791,13724918087124272185396),(799,1139516821214699672),(800,9335156008563756302517),(801,1135043461982863572),(802,9150688575525389566132),(803,132504104411281),(804,1135041812513849524),(805,1135043461982617780),(808,106114214764689),(816,15053083658781287170102),(819,37783396411922745173442592),(820,117570471193471488694116358),(824,1020099166546597742856454406176),(838,16644751438),(845,14351864145614343323654),(846,15704416362),(847,842268248611438731),(848,14647012050793696149510),(849,139101174210705),(850,14942159955973048975366),(851,15089733908562725388294),(852,15089887040847405711394),(853,3023169),(854,11179087235123232555022),(855,3547451),(856,11678310537),(858,41875144472763757057525538908229812372),(859,3318025),(860,1089975026156232870),(861,2031694),(862,3318029),(863,3481873),(864,39880612788016990415061760581847736344),(865,623997044361407790157883924630),(866,3186967),(868,3449113),(869,3547417),(870,594267439663627308493114171419),(871,163425615864559321056148537350),(873,3416349),(874,131957033476264),(875,3547421),(876,100617059221639),(880,3514655),(881,114857251103395480815124540),(882,14499591230488700059682),(883,41376846295514314814552975067329970315),(884,1080992017096827030),(885,9335174022963071123625),(886,14757935753601934344246),(887,139104933011672),(888,3186983),(889,3350823),(891,100617059246215),(892,106114483200145),(893,103916131229862),(895,34155991687194967395319822),(896,18136064199188913963876366),(897,614054529363309102598229131288),(899,810746350761476216),(900,12886392896),(902,3383611),(903,2810224689523002213873665211571810460987211823),(906,3121467),(907,106115489980585),(908,80273610948675),(913,3547457),(914,3285347),(915,1139547611030003880),(916,14942313105852063088706),(917,594254743765553351509401657366),(918,80273610948638),(919,80273610948710),(920,15052993570294320398402),(922,10293733599277256081474),(923,623980117333627604528285425809),(925,3023183),(927,3481935),(928,8154433764212744593544),(930,2892119),(933,846779545893945483),(935,132506923581645),(936,1089951383434608754),(940,279807093454708262015361998880),(941,1080944184179867760),(943,702641815480746012),(946,2434149150677748454006948261855266),(947,3383659),(948,32644945066125572801159182),(949,3481963),(952,76171514204273411884474535),(953,130872971697813208642609166),(954,1116972981198831736),(956,9298239962829606887517),(957,5111781294600513032167596247744543),(958,1053922586415644778),(961,12482961466),(963,122408351372412926619615298),(964,26296350451642499535708185),(965,3579064710499651502097),(966,136354408366169),(967,1418702609883955260),(968,136905507012789),(969,1026919683100868776),(971,3416445),(972,11806208973589243494429),(976,9298163401634934923350),(981,8892402621749313249456),(982,8781654582419776725158),(991,9298275991627162722397),(1001,810742502202212376),(1002,1049460773465284818),(1020,8633923006042299809964),(1021,5132048865547788658579312725000344),(1032,41875732786437475810338980794900799520),(1038,73450434859830586281148568),(1039,626472924476817994559859818664),(1055,783706608773414958),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,1053958323832209555),(1064,80273610948686),(1065,9187577556223951298728),(1066,963869287847886934),(1068,80273610948704),(1069,7896044218846057586715),(1070,34156139261156903793066016),(1071,1094475326778589318),(1073,12282150951),(1074,133605831188693),(1076,133605831123122),(1078,24181431311140196295327758),(1080,23879015370781403396653070),(1081,1135006073687965820),(1083,999917328870719511),(1084,12885844032),(1086,139104932790453),(1089,8412715211641354518682),(1090,111225787599529900205940815),(1091,1139547611231813809),(1092,1094478076094898330),(1095,626472924476876542457211945160),(1100,76473745663674071198998696),(1115,76473745663672971284521112),(1116,837768498281513018),(1127,76473450479738993033724076),(1128,86445058993886516537311264),(1138,1026919682966642856),(1156,1292654595600482336),(1157,8965959893569615552647),(1165,583966417348765104416382348974817032790030),(1174,1026919682631098536),(1181,14206428078128464511811598),(1187,1089950282312065105),(1197,783705507583754289),(1198,12322934001327489499206),(1199,125359158403281),(1200,11142049619144025038865),(1201,3383583),(1202,19647258394216945615552526),(1203,1445673074652561430),(1204,136349643227225),(1205,1445681871819456550),(1206,1292568831210160160),(1207,1117024659184681049),(1208,1292568830941724704),(1209,133605160050886),(1210,3383599),(1211,12986944725439260139551),(1212,2892063),(1213,41875550098662934528169604320973938720),(1214,1080943082252017745),(1215,1026940026280878283),(1216,9335079444071958790344),(1217,1491059),(1218,3547423),(1219,309519165923712734181814820878),(1220,11806425149669892284448),(1221,8412557571358866112680),(1222,1139544311555612853),(1223,12987016787981636935697),(1224,68916963040788673358667911),(1225,1753209),(1226,2031830),(1227,15906463915),(1228,16644751542),(1229,2031798),(1230,11142315338119512449038),(1231,1085473625149415454),(1232,12886081569),(1233,1094477525801844870),(1234,999917328803635350),(1235,14027382918),(1236,8781713157801831948427),(1237,747802228676192155277136748558),(1238,1364608281359892494),(1239,10551974489564368805902),(1240,37781330205425513064038426),(1241,9335174031210213507229),(1242,1139543212648366288),(1243,136904768675993),(1244,1139547611231568050),(1245,564558995484836350829318701201),(1246,1121530463808848073),(1247,963850593868234838),(1248,3514721),(1249,2892097),(1250,3514703),(1251,999914579554394259),(1252,1364634672860545038),(1253,1292586425543950368),(1254,309517654212968340240143351840),(1255,86322065752122),(1256,3416379),(1257,2580767),(1258,1134987379708313724),(1259,9298028310144358809756),(1260,2028448957264014187371642338213922),(1261,29319845722916825407553568),(1262,3481903),(1263,19647110820272602746191886),(1264,7822338331537795268742),(1265,11585379519488806314010),(1266,16980418780),(1267,1134992874514653262),(1268,1094477526070509718),(1269,1982646),(1270,330794342253941701184687564914348630736927),(1271,549710062722600516130481373198),(1272,827035228997100655193243377702),(1273,3547439),(1274,8781442908839042203787),(1275,869298093920985248),(1276,1139516820342284448),(1277,106389051186294267465375761),(1278,1071960626908471438),(1279,136905573982361),(1280,1121529912374952103),(1281,8006855301971831169081),(1282,2810221962777334153380386042630944244262764575),(1283,16644751456),(1284,14315123807345938333762),(1285,16980418748),(1286,188590986498641380442546711866415602278200778579771423),(1287,16644751390),(1288,16643448862),(1289,129205234262155),(1290,106115422896301),(1291,1139516821147631770),(1292,103366643826827),(1293,10551803340134145040398),(1294,1589797059895279630),(1295,9298028310143620579480),(1296,9298262516566905512115),(1297,999917878961684627),(1298,8781708627814328426662),(1299,999917328870596758),(1300,16644489312),(1301,34155991763780352463994912),(1302,132504104698031),(1303,1139547611231699122),(1304,41210936197346121962327582546363408406),(1305,19647258394225192422604814),(1306,3383631),(1307,2892111),(1308,29319698112943135964528654),(1309,1139547611231748312),(1310,2031839),(1311,2744607),(1312,24181431293125797785845777),(1313,32340979549720044529565710),(1314,29319661219454985995280398),(1315,131957100626094),(1316,837755299443515453),(1317,8929061886975671803965),(1318,19647110820264355939139598),(1319,85771571437601),(1320,1914073827399745550),(1321,116560246309013),(1322,7563885732483294199948),(1323,16309330130),(1324,14508844000472858901004302),(1325,74962293218737005824180392),(1326,8781519474430888452238),(1327,851280947035095208),(1328,16242098279),(1329,102265051201563),(1330,869297544702107818),(1331,2040037),(1332,102816619372691),(1333,9187559540725594644648),(1334,3481969),(1335,1914091971019407408),(1336,1121530463741730984),(1337,94905289007684416478355482),(1338,1139543211641249949),(1339,842261651407437968),(1340,86445058993828788485480470),(1341,9298276039463033053394),(1342,1026938926702100680),(1343,1544935112145448909300052248296648450920012921374404509727),(1344,1094477526070542490),(1345,2028404384168011861222355525255174),(1346,977373487780929670),(1347,19647258394225192691040270),(1348,614090800347824684875863416864),(1349,97025484011582788202790944),(1350,131951059804241),(1351,1117025758696374361),(1352,1116976274834137143),(1353,76169447916702588443394204),(1354,75263823593755579914723478),(1355,9298028310143620546705),(1356,1139543212648317098),(1357,3416427),(1358,1103514963975757970),(1359,16644522042),(1360,1139544860908855483),(1361,9298276039463569604777),(1362,702640713216827423),(1363,109412398870107956040917039),(1364,40380067287925579259070633911448240159),(1365,133605092835482),(1366,13577366650333239574576),(1367,999917328870465671),(1368,68916963067816319242567830),(1369,74962293209729256813887688),(1370,134704738697353),(1371,9335169500120178032760),(1372,1053964373361049804),(1373,623997044324505297013253210284),(1374,16711876713),(1375,136903694622889),(1376,869297544030929050),(1377,12953428128),(1378,9335137998015148269772),(1379,1121530462131003561),(1380,12987016787981636993041),(1381,1099011914909311159),(1382,1094496769738989718),(1383,4464548965583463874585),(1384,9335151511563212128460),(1385,1094498969164882074),(1386,999917328870744214),(1387,338961451488764856190569799982431833808928),(1388,76473745663681218561597640),(1389,122059885224090),(1390,10551929440923711389721),(1391,1094498968359362743),(1392,100617461874835),(1393,9335151511563211907253),(1394,1292566082363932698),(1395,8296213655892576140887563882840074),(1396,133603213631638),(1397,4612122915974116933661),(1398,123617277192009961460531234),(1399,139104932995265),(1400,13356005721448725102666),(1401,1121515067826962569),(1402,106115489833113),(1403,1022435325195247754),(1404,134702725243050),(1405,72542670435337403710505104),(1406,29319698112917294823981070),(1407,106115422879917),(1408,10551803340134145040406),(1409,515043509127709532471063355532),(1410,136903694917813),(1411,1071985919098437771),(1412,1589814654229102662),(1413,29319698112943136233275424),(1414,29319698112917294823981078),(1415,136905506873557),(1416,13577312604388730871887),(1417,8966176068551893532811),(1418,344407132474548625327209693460047279546400),(1419,106114214789265),(1420,4807475826508591366795195292188810),(1421,97318457368710),(1422,869297544366366874),(1423,1094477526070575272),(1424,10551893412126692425745),(1425,819738705199775883),(1426,100616656593031),(1427,106115422724249),(1428,8892389095555589742639),(1429,5903647236803349586055),(1430,23878019120503932116525078),(1431,5030636817225490665237952787062806),(1432,1982585),(1433,999917878962176200),(1434,1589788262728417302),(1435,106114684493969),(1436,309519165923820841466545766479),(1437,132504104698025),(1438,111225344855148633803726895),(1439,100617260744872),(1440,10551929453568162258970),(1441,8412584596254762442891),(1442,133605830877331),(1443,1121529913046130869),(1444,1139547611231781084),(1445,1490974),(1446,999917328870596743),(1447,16643842078),(1448,9335174031210750705864),(1449,1121530462466654360),(1450,1121529911972389045),(1451,1878135743177392220),(1452,1058467972988420301),(1453,9298276039463033012434),(1454,29319845686895725909377038),(1455,240188175867049786649616834577),(1456,240186966941230169821418872849),(1457,999914579554689163),(1458,9187478466036428849352),(1459,12282380423),(1460,34155069322960886986653713),(1461,1139540462862344379),(1462,8855504637150031921324),(1463,100617260769449),(1464,999917878962077719),(1465,8781442908838840983698),(1467,8855306445777454497936),(1468,41874596832847363938124235399567237145),(1469,29319698112917294823948302),(1470,12885614656),(1471,626472924366164552817562976456),(1472,8781654582419776725127),(1473,68915671624569631903293579),(1474,139104932921525),(1475,16711876725),(1476,34155991687204313848217632),(1477,14161469587),(1478,133057014079600),(1479,106394769987724187775205408),(1480,999917328870326343),(1481,999917328870269063),(1482,29319845722916825407553565),(1483,8597155608787634299030),(1484,11806461196059701379097),(1485,13024365130341813534734),(1486,76473450479736795956920521),(1487,1085498367919333552),(1488,8892402627796627103889),(1489,1139544311555875029),(1490,8191327264457341984921),(1491,8412557571358597644445),(1492,1504253408134668358),(1495,132504104444049),(1496,62871706699349633019265160),(1497,1630361895557636173),(1498,16175161566),(1499,37783211944482009621430304),(1500,12322825909438941618190),(1501,1094492920508293259),(1502,1058467972988231819),(1503,1058466872805515403),(1504,65289927314005407328051336),(1506,19647258389713345988182033),(1508,76473192009122789901680778),(1509,1139516821147566234),(1510,76169411027718040785748122),(1511,29319845686869884500394006),(1512,1139543212648243401),(1513,8781438404139701903502),(1514,777500098112332844916797833275),(1515,1058452027854921882),(1516,133603213631654),(1517,125359158263965),(1518,130304678666394),(1519,2150183021712667094620374800023562),(1520,1134975278972657679),(1521,8191327264457543041159),(1522,37782916796570231252451357),(1523,1139544862318362829),(1525,16644980856),(1526,1121521666105204940),(1527,1121521666105114777),(1528,139104932790485),(1529,136905372664009),(1530,9298280542512233480372),(1531,11806479192865622130720),(1532,11806479192865622065184),(1533,1139539913106481325),(1534,1139547609687875765),(1535,1080943078694838302),(1536,8929070911221921120426),(1538,1135041812513849533),(1539,136905372663977),(1540,7969754636150751019153),(1541,623997044472097268399016181960),(1542,977399330800853170),(1544,136905506881717),(1545,73450582312183234219262006),(1546,8892393620597372199057),(1547,1085495067303846033),(1548,1103507267192979656),(1549,9187564044322335940742),(1550,1072128614883190179116829851662),(1551,10551785325185745502233),(1552,1139544861915447469),(1553,16617053857906804223007045228454756369),(1554,626466575550026989830371754123),(1555,73450582312183786861117594),(1556,1589832798117167152),(1557,8412715207792929251482),(1559,869291495575978128),(1560,123616834470152191827386402),(1561,1080963428250927248),(1565,136905574187175),(1566,1026942225639629000),(1567,1094503914618151051),(1568,8966117537701804040339),(1569,1121529913046376658),(1570,1121529913046393045),(1571,1094496768799236243),(1572,136905506963669),(1574,34156139369260888915304480),(1575,1049431081818857606),(1578,34155991763778151360233489),(1579,138548935098401),(1580,1139532212565377168),(1581,2974031),(1582,626472924403076050965243756749),(1584,1135041812513890484),(1586,34156139337730741036646417),(1587,34155991763778153507848224),(1588,111611974123661),(1590,116009685147786),(1591,846779546028163211),(1592,1116992773347090489),(1593,1058448728716075162),(1594,94018647244934),(1595,14020088505352482938909),(1597,100059182391311),(1599,1445681871819456526),(1600,123615100291544634567647238),(1601,11806479192865420779552),(1602,114859759342597481028821024),(1603,117269494144196338226946082),(1604,11806208973589042167833),(1605,122105197422654854925770786),(1606,102816485294234),(1609,133605831155925),(1610,8412715216039937974474),(1611,8892402596458196713614),(1612,1139544860908757171),(1613,1139516821147631786),(1615,1094478076094881962),(1616,34155733468823776722681870),(1617,100059182276633),(1618,1094478076094660755),(1620,106115020095645),(1621,7121294492848293650486),(1622,70427603630808318149271692),(1624,9335174031210750664882),(1627,9335079444071958773914),(1628,1103514961828012178),(1631,1950085030084952078),(1633,114912589840528),(1634,9298023808193931870364),(1635,6899906535768877908119),(1636,98416425255046),(1637,8966135548799832473746),(1638,14564253830),(1639,999917328870326406),(1640,999917324843769990),(1641,133605831139506),(1642,133605831139509),(1643,16616688737389691836617105506075492358),(1644,8966135551548611543186),(1645,963853889651286094),(1646,8781438389294415822982),(1647,73147133372170714242826386),(1648,1135039063399309484),(1650,1914088672081821738),(1651,73146875099734884410867846),(1653,1876088),(1655,132504104689837),(1656,1049460773398061206),(1657,134706416558269),(1658,8670987649669068832938),(1659,8670987650218824384666),(1660,73146875099734884410867855),(1662,96718677547955175890878481),(1663,599230082293228958457462407307),(1664,130872971751863002314694698),(1665,100062000963623),(1666,9335174031210079281335),(1667,9187564047075276095689),(1670,16107880560),(1671,9664061455),(1672,12322888959833724805134),(1673,13577312602188029493265),(1674,16107618416),(1676,1059696320886729280101571313679),(1677,712734),(1678,1753118),(1679,1753270),(1680,134156727894198),(1681,12214657102),(1682,102265051004955),(1683,1080966175620202523),(1685,12987070831177165439005),(1686,1085496717980573866),(1687,134156727894231),(1688,12322934001327489499150),(1689,712782),(1690,14362140768),(1691,105557411618831),(1692,1058442130840731787),(1693,8929021365024385925136),(1694,1967611635298214669541350536634382),(1695,1139516821147066461),(1696,8412584591307564245127),(1697,73147133340642768407642226),(1698,68915892971992665942253714),(1699,579413066993516285054074077322),(1700,9298276039463032750258),(1702,98967590600734),(1704,9335169527061300076717),(1706,8892118868581959295122),(1707,824256600088977543),(1708,1085464278964977830),(1709,76171219038350535755694252),(1710,102816283992218),(1711,65289410570967669760229511),(1712,12214599767),(1713,1982551),(1714,9150287705671201398812),(1715,9150634521333335392406),(1716,1860030631871332366),(1717,968374537145409671),(1718,8966117537147685855366),(1719,1053964372689502346),(1720,1121518367436062921),(1721,12986944725439192760337),(1722,8781713157803979694253),(1723,16175194339),(1724,1139547611231781052),(1725,1094492917286953099),(1726,106115422920864),(1727,626471413208682846405227020459),(1728,1053911039865626654),(1729,36574175493945280184918033),(1730,67103352950441142543122578),(1731,914332989407846546),(1734,1139540463399272636),(1735,1085496717980590253),(1737,76171514199768713148104873),(1738,76171514204273411884482727),(1739,999920077112582283),(1740,1058467972987986059),(1741,14295900304),(1742,9039931519648602062987),(1743,12987016787981905813536),(1744,9664389136),(1745,13577348635934797389872),(1746,16443531443),(1747,65289410570967669760229521),(1748,139100771664029),(1749,139101174456496),(1751,942110),(1752,9335174030111037751517),(1753,991262),(1755,1982494),(1757,1139544862318485692),(1759,14362140702),(1760,7896030713549163741318),(1761,999920077649698973),(1763,13355929156955920621615),(1765,125358554284109),(1766,1044888445837303838),(1767,134702456807590),(1768,684613670324084766),(1769,106114617516192),(1770,1089987120784113843),(1771,134704335896755),(1772,10551893420373096783894),(1773,64986515114354246910296094),(1774,139101174358189),(1775,1071953480082833547),(1776,1089973376687440038),(1777,15772401839),(1778,869298643206905886),(1779,1602473784304346536324238242103311),(1782,102265051635847),(1785,122059884806237),(1786,106115422748829),(1787,71939757079054428111249543),(1788,98967590600800),(1789,1085498367852257450),(1790,7121262966551994310710),(1791,100059182276625),(1792,37783211921949165929889821),(1794,12987016787981637378080),(1795,119311374590104),(1796,18112759891526742782501747786997104674),(1798,15827869418528436387869),(1799,1134986279256858705),(1800,702640713217220636),(1801,9187505488183881728169),(1803,73146875086226835918618791),(1804,132507124932784),(1806,702630267856855070),(1807,12282093703),(1808,309519165923789313519502458912),(1809,1121530463741468822),(1810,8781442908837834277003),(1811,963826951549214791),(1812,62128917192734),(1813,62129252737103),(1816,136904768463029),(1817,79172421288017),(1818,1121523862846480534),(1819,1098940438532644894),(1821,1121529913985654965),(1823,4827778040735130712100415426609286),(1824,71939498851661743459262606),(1825,8412584591307564245094),(1826,1116991675178483832),(1827,8892389086209204658342),(1828,1049431082355728518),(1829,1139544861445783740),(1831,4827778044664656202244267141619879),(1832,8228225254555254980759),(1833,846779546229465235),(1834,70729281732942006387622062),(1835,118209782366361),(1836,136351656935452),(1839,1949911),(1841,1094477526070599854),(1842,124806650757288),(1843,8412557571359201657000),(1844,106115422871725),(1845,1135041812513841332),(1846,7121285486199667286183),(1847,819684821075894287),(1848,106115422830749),(1849,1094496769738989703),(1851,309519165923789306371401580573),(1853,1012654900665982928595003260938),(1854,999920077112828061),(1856,102816283967627),(1857,1058467972317143179),(1859,1085463728873414798),(1861,1134963187700703261),(1862,1090000867967975594),(1863,68915893003520062491336849),(1864,1094478076094898346),(1865,133603213631623),(1866,8412557571358731862166),(1867,8412557571358731853959),(1868,118211594469526),(1869,9335169527061367193780),(1870,9335169510015715664027),(1871,11584825526706659303450),(1872,1135044011537268916),(1873,1067475172243120282),(1875,9298262511619103187123),(1876,8781492450084345192587),(1877,968374535332282392),(1878,626472622208523650349258932401),(1879,106392593294463480296775710),(1881,118209782366355),(1884,2031646),(1885,73450582447309368270971031),(1886,9298280542513910939817),(1887,102816619585566),(1888,76171366630310925731004551),(1889,1139513522210095258),(1890,133605092581515),(1891,10551929462364255281166),(1893,98967590600782),(1896,100617462005907),(1899,139104933011688),(1900,963872585039691799),(1901,79167052046361),(1904,98967590600806),(1905,139101174407328),(1906,1089970077414260850),(1907,24181431311148993462222862),(1908,1094500068206264470),(1909,133606300901577),(1910,133605092892873),(1911,1094502817858248858),(1912,279803768724178316658479456278),(1913,12322780866295170981919),(1914,52780920479773),(1915,8966176069101918019757),(1916,52779712503823),(1917,6442835983),(1918,11806425149670160719904),(1919,11806208974138932191257),(1921,83022188437600),(1924,14966063190),(1927,941344690694856838),(1929,83569729347617),(1930,1099011913835569335),(1931,1076485117055426698),(1934,117660629778465),(1935,1121530458439622807),(1937,86441406191725022686732313),(1938,123315045737123898500644930),(1941,1288112508703596570),(1943,8781708621766947094667),(1944,963823652342865937),(1947,8781474434036165386382),(1948,16175055023),(1949,106115020071065),(1950,7896075754493575372886),(1951,106114684526737),(1953,9298001271501882441852),(1954,1418650926796947470),(1955,18136064199188363872485390),(1957,1585388571379499040),(1959,11584825526706189361181),(1962,1139547611231649980),(1963,9335174027911947329752),(1967,16644874355),(1968,76473745663681219098648804),(1969,106115422855322),(1970,1360184397399375886),(1972,1085497268340654256),(1974,195612662271311795843720495126),(1975,1292559484488859662),(1982,9335137999663073198253),(1983,76473450448206100000374941),(1986,8892357563211104788625),(1988,23878683284360327426474001),(1990,9335151509913206218925),(1992,1139543211641364653),(1996,1071986469458231435),(2002,824256598142697606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1004342865512ad 0xd8c39985c10a5a 0x1b3c3538e8d0a4e 0x8fc02a842b02ea) (w 0x55c23386cd03d6 0x28d43cb82990536 0x1d4c3aa89f3183a 0xf7c2ab80ff0eba)) (q (w 0x2a2435d8a8d165e 0x1efa200c1bd1a1e 0x1cce2a98b8f171a 0x25643df804f102d) (w 0x6f446188ef10de 0x2a2604c8ca0809f 0x1ccc0278b8d016a 0x37b42a485270856))) (q (q (w 0x1c20080a90df2 0xf9c1f5840914fe 0x138427284b10a1a 0x4401784c7155e) (w 0xa3c5bc820f043e 0xf4c40883c901d6 0x49c0de81890c26 0x39c5c8404f86ea)) (q (w 0x2bec107831313e2 0x28d41478343068e 0x155c3ae875313e6 0xf240758547151a) (w 0x20441ba804f089a 0x49c0de861307a6 0x2314122894c809f 0x76c598877a86eb)))) (q (q (q (w 0x14189832707b2 0xd0c1a382f5043e 0x2044027828f037a 0x13e30981bd07a6) (w 0x339a1e9cb3117d5 0x13845c58347005e 0x3a8c2f1440189ba 0x11b4306860f0bce)) (q (w 0x6ac4b187530aae 0x289c2cb44c7837a 0x131c07e8ce71716 0xf24075828f1a1e) (w 0x6440c28a970402 0x287c17483d707ba 0x378411a821b024e 0x131e309804f0406))) (q (q (w 0x131c1028d9507a5 0x13c30982031bc2 0x8d433d8a8e898f 0x131c27284f91bc2) (w 0x184c093804f0406 0x131e677898a809f 0x13c1e9850d94ce 0x2dea2a3c613051e)) (q (w 0x23cc399c09908ee 0xbf472a48119222 0x399c7478afe929b 0x27cc7b283d69317) (w 0x155c0ef875d0742 0xa3c6878a8d16ee 0x2d605a890293e3 0x29941ce849303fd))))) (q (q (q (q (w 0x2e344a8449385fa 0x299c4c58340943f 0x204408f821f07a6 0x6240de80fd0e56) (w 0xa3c2a38613009e 0x299c3618b3e9317 0x151c30983d30d87 0x2fd24c5c98b051e)) (q (w 0x3a842ca83e90846 0x24aa53fcb3f05fa 0x80c75e4a8f8c9e 0x3762597c3d315f7) (w 0x2e3c3ae80b5130a 0xb9c1eb83a1143e 0x24fa05ac0fd0e56 0x2de64a78b758caa))) (q (q (w 0x2e3647d86551201 0x179667b83c30bc9 0x8042f68811023e 0x1a6407e828f0abe) (w 0xd041b6836f060e 0xcec6ca83d7068e 0x81410183c901d6 0x2cbc05a4b8f965e)) (q (w 0x17942f640b5971e 0xf5c1b6836f0d32 0xd0c10d8231060e 0xf2407580b5068e) (w 0x2cbc147855f0402 0x6f40c4804f1316 0x11e46b440b58c26 0x29fc1e945e58ea6)))) (q (q (q (w 0x13c309828f0a8e 0x151c3098b2e8a8f 0xdbc25a85249317 0xf5c324834119e6) (w 0x3ac19d86791b2a 0x81410184e50792 0x2d42a3898b07a6 0x1a52027c613009e)) (q (w 0x2642ec81ab1212 0x2bbc55b89031c8a 0xce61da8338816b 0xce42a3ca8f0f25) (w 0x3f405a828f167e 0x3ac34c8d77131a 0x26946c640b58792 0x184e2ec82e30c1e))) (q (q (w 0xd0a324caef1329 0xed430949098f26 0x359c6bb898d1212 0x34ba309c69915de) (w 0x2d432486130ade 0xf2407586991aee 0x205c0ae8368816b 0x3db2309c8c3006e)) (q (w 0x24f447d8a63048a 0x2744309864f1176 0xa3c07e8a790db6 0x192604c8a428c27) (w 0x26544c5c49f144d 0x184c4d2c3c901d6 0xba41eb837f076e 0x3ac5da8aef016a)))))) (q (q (q (q (q (w 0x145c5b540b58792 0xde403482630bb2 0xc241d18adf1936 0xa3c34c8d77016a) (w 0x2d61e480eb176a 0x13c05a8aef07a5 0x5043fd40b5837a 0x57407e8f468283)) (q (w 0xdfc1db8d65134a 0xce472282e907ae 0x2ed414780370b1e 0x180c04c8d77131a) (w 0x2bbc1e480eb0d32 0x334a2c7caef07a6 0x50434c83091aee 0x2d427c84ef0b1e))) (q (q (w 0xf24075828f15de 0x332205ac04f024e 0x2cfc518852500d6 0x3f44f68899093e) (w 0x279408f86990bda 0x1d4c2a9858f8a5a 0x1cac3518a7912c6 0xf24075828f1022)) (q (w 0xed431f461381fa 0x6f409386128c7f 0x184e02780b50312 0xf5c5cd83b710b5) (w 0x26423b82310aae 0x262c48888f310aa 0xd1c1e480eb0c7e 0x308231fc3430602)))) (q (q (q (w 0x49c31f47fb876a 0x13c05a8189037a 0x105c27141898c26 0x18c461d441789ba) (w 0x180c2c78ef08c27 0xa3c377896f09de 0x3f427283c901d6 0x2cfc11883d68b1f)) (q (w 0x262c277463f8682 0x6242c784e50dde 0x6f409383c901d6 0xc4a0c4c0b5009e) (w 0x163e59f88530656 0x148411a84d30cf5 0x163c10183c31bc2 0x258c3a985530a5a))) (q (q (w 0x47439586a314f2 0x3ac14780fd023e 0x2e2c2c743c38792 0xa3c1e18a95144e) (w 0xa3c52383c901d6 0xf0e1e983c901d6 0xed42e986450ff5 0xf0e1e185968b1f)) (q (w 0x87c59f80050625 0x19e431e8de1046a 0x13941e985d38cf6 0x13c0de828f0786) (w 0x7ca0c4c189016a 0x16cc56f8b8b1d26 0xc241bc80690bda 0xa3c1e1c3a31d22))))) (q (q (q (q (w 0x2d41e480eb0d32 0x27c22d9c04f0312 0xd1c747820f0462 0xb9c4dd46458686) (w 0x36ac32280fd0e56 0x19161d18a0b051e 0x77c5fd818717ad 0x8e459f8e8f1cce)) (q (w 0x282c1eb83d90cf6 0x14b45de47fb8746 0x47c08e8ef10eea 0x399a408c4ef01fa) (w 0x36ac1a183470462 0x2044429c3a31416 0x1fec301896f1aa2 0x139427c86990bda))) (q (q (w 0xf24075828f0c8a 0x62405a81bd024e 0x346c027c5b3009e 0x1fd47068712816b) (w 0xf5c1bf8de503da 0x2cfc17a8301133e 0x3ac5da8835051e 0xf24075870f0792)) (q (w 0x2d441e8823024e 0x2d60278db7009e 0xacc5ff8f3f0fe9 0x20dc2e18aad17ca) (w 0x17dc2b984688313 0x20dc4148bff1a1e 0xfcc21b82548b67 0x289c6b8811f1992)))) (q (q (q (w 0x18cc6eb8da51a9a 0x2a5c5388b3f0c6a 0x20cc32d882b0b66 0x20d46db8831051e) (w 0x49c1e480eb0312 0x20dc23b883d1046 0x29b475c804f1052 0x155c3a98757146a)) (q (w 0x20a405a883708ee 0x19446f240b5809e 0x2a5c6f2418987b2 0x1e9c027812707b2) (w 0x2d40d781c703a2 0x62205ac04f024e 0x127c41c418983b6 0x19ec41987d50caa))) (q (q (w 0x13b441584f91076 0xf2407580b509ca 0x6243d340b5809e 0x2c520c4c1c703a2) (w 0x139421188291062 0x18c476b86ef1c6e 0x20cc57788370312 0x74632a88388313)) (q (w 0x13c09388330312 0x38a441b40b5816a 0x13c05a8eb88313 0xd0c06e8c74816b) (w 0x3a4c1b8837906ee 0x2bec28645b38612 0x16ce2d98db68c07 0x3e92027c04f016a))))))) (q (q (q (q (q (q (w 0xecc1cb40b5801a 0xebc0e347fb9e76 0xa043d18a970fa6 0x20460d783d907ba) (w 0x23c56482bd1439 0x226614282f29063 0x219c49780171025 0x25be4a988bf11d6)) (q (w 0x267e039816b032d 0x1fc24d2c3c507a9 0x32a43e949bb8c9a 0x1f3437c81db0fa7) (w 0x299c3fd8af493db 0x2876326881493e3 0x28c64a888310f91 0x26aa523c11315c1))) (q (q (w 0xf5a4d5c1c1011e 0x22ca538cc33065e 0x1e8a54ac9170c3a 0x1fcc3f687eb0c3a) (w 0x2a5448847eb8fb2 0x315254ac90f0f72 0xaf40e088310aea 0xa642bd846895c3)) (q (w 0x1e043bb89f3146a 0x2cbe15e8d13162b 0x139433d857d0fbe 0x2ed43f6848715c2) (w 0x3ac3d187e9011e 0x1caa570c04f0792 0xd1c4db80fd02ee 0x27c41ee82310472)))) (q (q (q (w 0x1b340d6417783b2 0xd1c0d482f5041e 0x3f44f989850686 0x293c2ab872b0eba) (w 0x5de5468d0f02ee 0x7644f8823907b9 0x1d4c6f98554835b 0x29e412a896300d6)) (q (w 0x54407e81171992 0x375c6d284c1084e 0x299c59f87930b2a 0x293c6088679151a) (w 0x5dc272867b035a 0xa3c1e480eb176a 0x8e4549425595c2 0x30440d682550402))) (q (q (w 0x2ed40bb84e50cf6 0x5de1e480eb15c2 0x95679d81ad1d41 0x13065338d951bc1) (w 0x29c43618f1f16ed 0x2ed40bb84c10406 0xf24075828f15c2 0xbd400b89ec82ef)) (q (w 0x1fcc4088a97167e 0x1f943e887dd0fb2 0x297c1e240a98152 0xf6417382e10ff6) (w 0x5dc05481dd07ba 0x5de027828f14ce 0x15fc24382bd0bed 0x1b3632787e88d87))))) (q (q (q (q (w 0x1f9602787d98fe2 0x289a3fdc11b1329 0x20c43e048118236 0x83c518864f127e) (w 0x27b64ca811b068e 0x7043e0864f0f91 0x5dc3f28b2913da 0x118c2d4806e93db)) (q (w 0x101c21483f3086e 0x332407b81930316 0xd043a081550236 0x8e41188237068e) (w 0x12440518205164a 0x1a6457a8b7707ba 0x3ac4f684e503b2 0xa3c59487e50792))) (q (q (w 0x1dfc361418b82ee 0x39cc48d87b9121a 0x13ac4bd8347043e 0x2cfc17a896f0ef6) (w 0x293c1e480eb051e 0x1dea203cd0f09ca 0xd0427a82f509d6 0xf141eb8231068e)) (q (w 0x1f9420382030402 0x62c5278b2902ee 0xbc10f418b93da 0x101e2708347005f) (w 0xd1c24c82331781 0xf4a24cc11b09ba 0xa5a0c5c1770316 0x5dc3f244f59a1e)))) (q (q (q (w 0x1dfe2a38e448e83 0x3cec1ee82e7167e 0x1f9614781dd0df2 0x2b0c17385c90789) (w 0x26922e4c3d907ba 0x246e101820105ce 0x5dc14787e50b91 0x62e0c5874103ba)) (q (w 0x172659f8e171bc1 0x5de0bb818b07a5 0x1fa4147865b1419 0x5dc3f587a30382) (w 0x62e1e480eb009e 0x1fac0c5865b0e1d 0x1fa40bb83c901d6 0x13c14780a9009e))) (q (q (w 0x62e32a87ee8153 0x2a602787e90152 0x1c3e57a83b30efd 0x251449e861d0f81) (w 0x1c3a30ec93f1176 0xa3c4f88b3f0602 0x46c32d8a948e83 0xba4118861d068e)) (q (w 0x1d040ec83dd0c3b 0x27c43878b3e8e83 0xa3c79d83dd05ce 0x151c383470f83b2) (w 0xa3c59f83010a8f 0x5dc38787408eff 0x5c407470f8152 0x251443088e71252)))))) (q (q (q (q (q (w 0x375c33c47419176 0x1f9659f85051022 0x1f9432d8a051529 0x2a40bb83c901d6) (w 0x2cfc17a87410602 0x1fae3878a4f051e 0x1d043f5864f0ef5 0x293c1478b3f05ea)) (q (w 0x18741eb47418e1e 0x18761018201078a 0x1c3c05481770e82 0xf74140877e8e83) (w 0x77448d81dd07b2 0x1c3e054870f0e82 0x1c3c054825507a5 0xbcc56b834684ab))) (q (q (w 0x19dc1eb83d90286 0xcac10383270cf2 0xa3c30e8b3f0b92 0x293c38780a902ee) (w 0x5de38783d304aa 0x246c59f80330b91 0x1c3c12a817703ba 0x36fa019c28f0152)) (q (w 0x1f3c5a781ad136e 0x2a60198833009e 0x36fc28284990fc9 0xa3c0548b4f1066) (w 0x13c3e783c901d6 0x20cc0e880331066 0x2bbc3ec40338066 0xacc4b087a28153)))) (q (q (q (w 0x5de1db83d70d46 0x2a6019804f0151 0x13c3f389b30fb1 0x6b601983b715ea) (w 0x13944ba84bd0cf5 0x378410788310532 0x1fbc4dd8487011e 0xacc3d18c33035a)) (q (w 0xf641eb86a3035e 0x2a43f687cf051e 0x13c01983b715ea 0x1bbc27286c0835b) (w 0x13c3e7830f0066 0x13c3ec80a9035a 0x1fbc32a87e88153 0x1f7a054c04f0152))) (q (q (w 0x9f41ee41d18132 0x95637788870c26 0x265413ec11b1315 0xf240758bb504aa) (w 0x39142728498897b 0x1f244c6815d0f16 0x230c40b89951206 0x2bbc32383391aee)) (q (w 0xacc59b43398d32 0x1b844d582950f92 0xdac388871313ba 0x395c1a382f5041e) (w 0x12f401b89950236 0x230c40b815d051e 0xf24075833904aa 0x245427289728673))))) (q (q (q (q (w 0x11a4688855707ea 0x1b7c4b1873f0ea6 0x240c04c84770352 0x205c0db89511286) (w 0x2a40d683388933 0x9f44c941ad8066 0x6b405483c901d6 0x165c28285d2835b)) (q (w 0xcc147827d87a6 0x9520d6c1ad0152 0x2a40198b4f15de 0x2a413e81ad1066) (w 0x2802019c28f0066 0xd0c40e855d1d76 0xc245ec8aa9142a 0xa3c3f887e90316))) (q (q (w 0xcc02783c901d6 0x2a8c61f87748153 0x8d41ee81430cf6 0x2c7c7318a690686) (w 0xa3c1848bd91d26 0x14920c5c0330152 0x46c33c8a9d1442 0xd041a3836f0286)) (q (w 0xcec6ca83d707ba 0x180c5348a7f0406 0xf24075828f14ce 0x2a40c583d30066) (w 0x6bc6fa830e8317 0xe7c19d84f0835b 0x299c1ec83dd073a 0x2c9c40b4255964e)))) (q (q (q (w 0x6bc0db81ad04aa 0x1b340c5c0330316 0x13ac39541ad809e 0x3f42f381dd12f6) (w 0x1a641a18aa307ba 0xa3c1848b1f1cc6 0x62c33183c901d6 0xf4c01981ad164e)) (q (w 0xa5a12ac18b0cc6 0x2034278427d935a 0xe840ec83d4861f 0x12f601784e08673) (w 0x2a9402e80630181 0x157411983391626 0x124c6a48b1f1cc6 0x2f647498a6903e2))) (q (q (w 0x2872119c1af0612 0x198c11981b7164e 0x6b412a828f0316 0x398c6d5418b8066) (w 0x2dac0c38bca835b 0x504179889904f2 0xf640ef8dab035a 0x139432241418746)) (q (w 0xe8c1ec81af0cf6 0x1b3a119c0330316 0x6ac10a805501a6 0x261414c81770352) (w 0x1fc4361878113e6 0xba43f687e90466 0x5d404781410472 0x1f443ee81df0f46)))))))) (q (q (q (q (q (q (q (w 0xacc1b0804f051e 0xe8c1ec81af1b56 0x131a0a0c0330316 0x17b20bac3a31416) (w 0x1a640bbc5191d1a 0x226413c8b6b1796 0xa3c0d6817505e6 0x62c6d583c901d6)) (q (w 0x3a744f741ad8066 0x169c5e58a8d1a1e 0x19ec74d8ead0b52 0x214c1a0811b0286) (w 0xe8c1ec81af0d32 0x2f6411c82010406 0xf2407581410462 0xcc6d581ad05d2))) (q (q (w 0x74413e41418316 0x326c1bc823f02ae 0x6bc0a081dd1d1e 0x13c6d583d90566) (w 0x62c01983a31416 0x13c2d98032809f 0x24f432d890e8067 0x383c29b8e10809f)) (q (w 0x203c32d88068283 0x6b6327894a8317 0x30406384210091 0x85611d8e4883a3) (w 0x39ca00ec01d1e1d 0x15ac77742338a96 0xce60b4869e84ab 0x390a0c0c18100a5)))) (q (q (q (w 0x15bc6ce44219256 0x131e34b8b808927 0x394a278c2070b1d 0xbf4613458f81be) (w 0x16ce34b87ac8b4f 0x296a2e9caef15f5 0x158c3b246039c32 0x19160df8bc48c3b)) (q (w 0x10ba00bc1b7002d 0x14641bd442f8412 0x1a8e5338d948d3f 0x4aa360ca670ee1) (w 0x386455d412b8372 0x1b0e2f58df68373 0x12b2217c2e5085d 0x50c37344ad839a))) (q (q (w 0x1b9e23c84668d9b 0x1e4a387c06719fd 0x29942dc83770ada 0x1cae13f892c8b73) (w 0x98a254c7930951 0x3754513474184f2 0x170c48f47658686 0x1dfe0b68b1c8ee3)) (q (w 0x1494290830b1b0d 0xcc50347ad8c4a 0x1f660828b008fa3 0x1f9641b81b11025) (w 0x1f9e1cf839d1dc9 0x2d23f5c3af1c89 0xcec38380070016 0xa045338663073a))))) (q (q (q (q (w 0xcee2e18da2816b 0x35ba406c47b130d 0x17ac512481181c2 0xc1c0fa481d8432) (w 0x17ac12c85b89063 0xcee19d84208b73 0x1fb441b87d91025 0x5fe0bf80469237)) (q (w 0x293c3dd81b31059 0x134416e83dc8367 0x203c3ec883292df 0x25ee48688bb0fd2) (w 0x246e488891b117d 0xb3c1d7833b0825 0xf741ec82b305aa 0xb5416787ea8677))) (q (q (w 0x27da209c3dd07b2 0x1f943f647eb8766 0x15744a68d488fcb 0x30fc0f849878612) (w 0x261c7498bd91d66 0x261e4ca83d30612 0xaa24c5c0911201 0xfd45b849a58136)) (q (w 0xa945328d489357 0xf4c34c830917b2 0x261e4c38de30aba 0x27624d6c30907a5) (w 0x34ba2c1c5830b02 0x24724d9c6810c4e 0x19fc1c681f90f0e 0x19942c385850d02)))) (q (q (q (w 0x193c49488e710c2 0xe3c4d9438b8716 0x1f046c1891c871b 0x16160ec81db0fd2) (w 0x13442c3c2451a01 0xdfc1d784210ccb 0xe34407858507b2 0x22ec1c585f30f02)) (q (w 0xe2e15985c30c9e 0x120439780fd0061 0x35ac1a18eb30fd2 0xb6c18081090f82) (w 0xe3c2c384d10842 0xacc49488e710c2 0xdfc33240318d96 0x203c2c283d90676))) (q (q (w 0x2ab4335866d0062 0x1e7c3cd8a6d0be6 0x22ec2ae82b30716 0xc6327893d0b86) (w 0x25a2084c5c31365 0x2f94695897d03ba 0x6bc45d880f123a 0x1f04564891c8677)) (q (w 0xcec0ec81db12d2 0xdfc084879d1382 0xc41ee83d7035e 0x193c4a2893d0b86) (w 0xf4c4c3855d132a 0x426327893e8063 0x23c41b40318062 0xe2e1c688168677)))))) (q (q (q (q (q (w 0x24940d787bf02b1 0xbd43bd8924871b 0x6bc1c68e571d5e 0xe364a88959132a) (w 0xf741408cd50789 0x1e744e0838d07b2 0x25444a585c30716 0xe2e4ca89591186)) (q (w 0xb3c16a8cd51c89 0x61424f8524871b 0x22341c683d70322 0x764492883b0152) (w 0x2a9a054c995035e 0x161c3b787810ae2 0x104c1bf82b309a2 0x230c05483d907ba))) (q (q (w 0x2a64ac89510b86 0xe3626880331249 0x250c4a580a90715 0x261c2ae83d30062) (w 0x2a6327891c8063 0x378c1c5c4d10066 0x80c06744818062 0xecc16783d6819f)) (q (w 0x1a642f5838c8ae3 0x248a018c4810062 0x134401984818c9a 0x161e15e880c8b0b) (w 0x3d3a332c49f0a41 0x16141c6477b871e 0x1eb44328b5a871b 0xe2c4924585893e)))) (q (q (q (w 0x3ce41c5c4d10066 0x1a62018c0310f0f 0xf0e01883d30786 0xf0c1d18b3b02e9) (w 0xa7c53241758062 0x207214fc3a31d5a 0xe8c27885b905aa 0x1a6414f8daa8787)) (q (w 0xc40ba855f0786 0x3a441528340853f 0x28b414f86990612 0x5d601883a302ea) (w 0x249214fcb6f167d 0x118a1e1c91d0c9e 0xec41eb44f180fa 0xedc53183668b73))) (q (q (w 0xd041eb82f506fe 0x3f477443b78432 0x24459081ab02ae 0xedc6ee8ee08f37) (w 0x11dc2ab875d0d5e 0x15744c688fb0842 0xe2c6f181af07a6 0xede0ba8a9f0062)) (q (w 0x1f2424f81dd082d 0x574580878b01fa 0x1e6c3e447bf835e 0x20ec3df881703b6) (w 0x11dc2ab875d130a 0xedc32789391206 0x6bc1e9855d1746 0xc44ca838b1bc6))))) (q (q (q (q (w 0x5d61e18175153e 0x5d41dbc10912a1 0x3b843278e4482eb 0x5d477189f91ba6) (w 0x1e4a0bac0310716 0x3bac20d8d45047a 0x137419e84051bba 0x334c119897314ae)) (q (w 0xf4c620898d093e 0xe2c4ca8de30aba 0xc60ba84e50062 0x5d64198b01101d) (w 0x1342018c7870061 0x1204492438b8fa2 0xc1c75943c38066 0xd0414e83768903))) (q (q (w 0xc2c759429d9cce 0xab45b98d7a8f0f 0x26c797479b9d8a 0x188c25c84168f7f) (w 0x128c620830b023a 0x1e40b584be8fa3 0x47451144bf83fa 0x252e08e8cd0901b)) (q (w 0x20924bec64f0e5d 0x7821c8c391072a 0xe5606480c500e6 0x35224c3c64f11a5) (w 0xc24589855d0b4e 0x1f444be81710b4f 0x38123e8c99507a6 0x1c8447d897d9382)))) (q (q (q (w 0x24fc3f483871732 0x2a7c327894511a6 0xc41c887d10062 0x263632789688fa3) (w 0x70c6d947d18fa2 0x46c24f8cce9367 0x1f463e883d31326 0x149a2b0c49f0ac1)) (q (w 0x15740368acb0d16 0x26ee589837906fa 0x27661bd83ab1849 0x3a024f6c4771191) (w 0xc244dd49ef84ae 0xc24762837c9377 0x27641288c2493e3 0x27de018898693b3))) (q (q (w 0x26433889630355 0x20cc47d82bb08ee 0x23ea338c0fd0c9e 0x2ba41e949f988ee) (w 0x27dc2688671140b 0x27de24089948ce3 0x1fec01883910ce1 0xc1c0f94671940a)) (q (w 0x4223fdc37b06f2 0x25ac1e746718ce2 0x5c40b7875a92d7 0x19b43918988940b) (w 0xaec2ab8c670eba 0x17dc3558988941b 0x19ae15d866b0cde 0x14b42a18a4913b5))))))) (q (q (q (q (q (q (w 0x10ac54488fa943b 0x288615d8a1d0a4e 0x289647d84770cd5 0x261c32788331442) (w 0x19c426887d10062 0x26ce4d989869443 0x52a510c0311442 0x2092518c0f103ae)) (q (w 0x127c598401f803e 0x2874290899314b7 0x261c327806b0576 0x134401886711442) (w 0x13443278a250fa2 0x264a338c031130e 0x1cbc06e80e5199e 0x19c63388a210c9e))) (q (q (w 0x70c0e6816b0fe9 0xc451089870ce2 0x1cb40b387f4943b 0x19c40e181cd143a) (w 0x19c60188a21130e 0x42250ec09911fd 0x26b41be46718ce2 0x292456749ad84ae)) (q (w 0x46c29685430fd2 0x24ac24f8ee90a4a 0x264c598864f1443 0x28964d68031130e) (w 0x1f4252fc25b160d 0x17da3e8c671144a 0x2dca336c3d10cda 0x29b433682b30ac2)))) (q (q (q (w 0x1d743ab80fd0e46 0x155c58689931662 0x296c26e456182ae 0x13ac4b480530236) (w 0x20cc4fc856109ca 0xc40b889870c9e 0x1f4403480090ce2 0x26543c38b308ac3)) (q (w 0x1e1e0eb81968ce3 0x158432786710e5d 0x39466789948ac3 0x70c3fa467181ba) (w 0x1cb200fc01f039a 0x150c29241cd8386 0x234c0e188328fa3 0x7360e6884a92d3))) (q (q (w 0x15862b080311365 0x27e60a78a850295 0xf4a084c5610211 0x1dd22b0c99513e2) (w 0x15862b089f193ee 0x20ec23b80991dcd 0x10ac21c8903006e 0xaec4ca83d31556)) (q (w 0x236c2b08951111a 0x3ba201bc1090062 0x26541e98561823a 0x42449c80370eea) (w 0xde08489f1135a 0x160a149c2930799 0xf3c2fb83830702 0x258c38d86df14da))))) (q (q (q (q (w 0x5742a188168b07 0x34bc5698bcf0c96 0x240c2ae847719aa 0x149407e84390a5a) (w 0x20ec24f8ee91556 0x254449c899507a6 0xde08480371186 0xdc3ba894b1329)) (q (w 0x17ac3df40378212 0x26b60b880368f7f 0x1c4c08d89c102b1 0x14b429f83671562) (w 0x334c2c287ad05ea 0x24e42ae83d3093e 0x236c4618817070a 0x12641e941598062))) (q (q (w 0x12646f1888c8933 0x26540b5883b02b2 0xdc0ab8109135a 0x564338877482b3) (w 0x20ea01bc0370212 0x236c01b81598386 0x3a1a01bc0310212 0xfc06241098136)) (q (w 0x199e1c386668933 0x7fc0fa8a991a91 0xaaa3d6c1f703e6 0x17a416c888d8432) (w 0x2a6413d88ce935b 0x1fee63787fa93e3 0x11124fbc32b1931 0x127c4ca45a78b4e)))) (q (q (q (w 0x3c52512c3d30a4a 0x169c1bc84a5038a 0x199c4a245a78612 0x169c54f864f11a6) (w 0xf4c0188a250a5a 0x2ed44dd8bc88b4f 0x288446946678612 0xdc33389930c9e)) (q (w 0x3ce401883d30b4e 0x14dc40045a7806e 0x394312466791ba 0x69c75c40e581c6) (w 0x26342a9875d130a 0x14fc55880fd0236 0x5ac29085850a5a 0x2b7c52b81f500d6))) (q (q (w 0x55c4ca849f19a6 0x169c1e9855d01ca 0x263625b8b328b0b 0x127c290854907d2) (w 0x16ec2e585cd132a 0x1eb4035806902d6 0x161401b85e70b4e 0x16162d3867107a6)) (q (w 0x7560ea81d30f45 0x161601889b30b09 0x278a2d3c4b107e5 0x175474646718e26) (w 0x27d4005425384a6 0x128c31245d59c82 0x5c467f47a38616 0x10d429047ad8012)))))) (q (q (q (q (q (w 0x15ac2b686069367 0x10d40b885268ad7 0x26ce4d98ab88c0f 0x24b24ddc2b91465) (w 0x302c33c49e385c6 0x161e04985869443 0x28961f6849d1571 0x3e252bc41509b1)) (q (w 0xd4c44940db81b6 0xa401284e081f3 0xd4e04887a48053 0x20b252dc0910f95) (w 0x97e12f87e31db6 0x29a677f810312cd 0x155253cc2451f11 0x179623c80930bca))) (q (q (w 0x7543f181cf0f75 0x11e44e58b20839f 0x1eae22b87aa83ab 0x23ea4c3c98711b5) (w 0x19744514a859a46 0x40c77848a3927a 0x360441b4a89837a 0x2a5655f83dc9527)) (q (w 0x2a5e2838f3b10e5 0x28a23b8c7711241 0x378c2684a298062 0x19744554aa38066) (w 0x6b60d6893c954b 0x2022553c4031321 0x7e00f88cd1dea 0x137466580df0c49)))) (q (q (q (w 0x2aee16f82ae9553 0x2afe07881150299 0x2b0e2e585e7173d 0x2f8a547ca8f1271) (w 0x8543074ac9823e 0x19ec2c6850c959f 0x2b8623c8b5e95af 0x5a40b281f316e5)) (q (w 0xb9417588b895f7 0x1dc63b8892685cb 0x2b8219cc3390015 0x95c0f94ae18382) (w 0x12ce259898c960f 0x263604882cb1499 0x226a0acc1591249 0xba44f1431f863e))) (q (q (w 0x2c762e58d8c93c7 0x3a4240fce65103d 0x3bda592c88900d2 0x112c74a4b298756) (w 0x124e24986789677 0x86433d82391bbd 0x223a249c6970926 0xc04383488f93ca)) (q (w 0x2d3e319867893cb 0x2d7e407838f1175 0x29625b7c0910355 0xcd44f54b71841e) (w 0x2dce4c28b6e93d7 0x19e24d5c9ab08d1 0x1cc0cc4b818662 0x2441658964971f))))) (q (q (q (q (w 0x13cc27b87309723 0x2e2655e8b889733 0x19e25cdc0fd16dd 0x2e6c1a34bab9b9e) (w 0x1bfc3c0820f130a 0x6aa37fc0991a26 0x258c51a89ab9356 0x2eb604c89009737)) (q (w 0x23625e1c2ff1d65 0x27ac45380330576 0x20343a84bc59246 0x2f1e213867a901b) (w 0x26c04e894b0ea1 0x33a04ec9eb114e 0x1245e4c2a904ae 0x1d4403b80c50c5a))) (q (q (w 0x1de4f588a71296 0x1dc316c11f0db1 0x14145f68501013a 0x1de4f588a7126a) (w 0x1741eb8cf30a4d 0x46c062839500c2 0x19e42ca8cf1084e 0x2764f588a70cf6)) (q (w 0x229c04e82191791 0x18b4406809d93d6 0xd22213c9eb114e 0x1d4408e84dd01ce) (w 0x109c014809b054e 0x27ac45385e900ee 0x155422485f48053 0x1de23e87530eee)))) (q (q (q (w 0x6a400c80d30221 0x2eb4153c1ab0532 0xf9403b896312ea 0x13ec3a4874d0d8a) (w 0x358c4768933024e 0x229c01988d90386 0x198c491883913d6 0x1b660f080c0884f)) (q (w 0x17ca406cbad1071 0xd640fc8275157a 0x262477e872906aa 0x24cc38d877700ee) (w 0xcc46c886b11da 0x2af649189eb114e 0x1c7c113847d14dd 0x1a6c1e887631412))) (q (q (w 0x3fc080812d00aa 0x6ac14c81a9052e 0x2af44b18975101a 0x24cc33184270fde) (w 0x70c272886b11da 0x27ac453803311b2 0x2402113c9231072 0x2554335842788ee)) (q (w 0xcc46c81c3044e 0x248c41c89eb114e 0x2e6c21f8734844f 0x240404c846b054e) (w 0x258c4ba8a3507ea 0x46c00a871b09c2 0x13e433787ef07a2 0x1394476893312aa))))))))) (q (q (q (q (q (q (q (q (w 0x70c1478d631226 0x27ac453803311b2 0xf92153c9231072 0x162c3a684b51b96) (w 0x26dc27d867909ba 0x1394093811b002a 0x162c60c41278cc6 0x11a221fc67b0cf2)) (q (w 0x176c27844b58132 0x18f41338ee489e3 0x2bb433c86a912ae 0xf441e7835506b2) (w 0x101a27cc86b1266 0x253c15384e5180e 0x358c489828f044e 0x1f52337c9eb114e))) (q (q (w 0x13e4398843d087e 0x20340d589630e36 0x70c4768933126a 0x248c41c803311b2) (w 0x1fbc4f588a7180e 0x139433780fd0cf6 0x89c4a782a7024e 0x229c6b18913051e)) (q (w 0x24d449988ed13d6 0x49e6b189130a96 0x1cc43a684f909f5 0x1394476893307ca) (w 0x2bec3fd42278cc6 0x2c141cb82d3098e 0x230440a87d50bd2 0x18ec4ab8bf90732)))) (q (q (q (w 0x89c21e843f07e6 0xdfc33d86790b16 0x244c2728935079e 0x1012113c9eb114e) (w 0x13841a3821d17e6 0x229c6b1891309ca 0x70c0d580fd13d6 0x258c2a588391246)) (q (w 0x248c0e182270e36 0x13446b189131072 0x395c0ef4227824e 0x182c00b80b705ea) (w 0x27f42b88289102a 0xcbc1ee88c11dca 0x28b416e89570fce 0x89c46c8aef0cf2))) (q (q (w 0x248c43588ed1266 0x358c489883909ca 0x13442f489eb114e 0x2bb2113c3d3024e) (w 0x109c4a742a786b2 0x38242fa44f99246 0xd541ac8a6d00ee 0x29344b286df12c6)) (q (w 0x2e22337c1c30356 0x23b4499866f025a 0x248c0e184e510d6 0x20e4113894f07a6) (w 0x240227cc22709f2 0x44400d873588d2 0x28d40d581a901a6 0xf9423e807712c6))))) (q (q (q (q (w 0x13ec3a4874d0d8a 0x23b449981c309f2 0x358c41c892313d6 0x89c1e98663129e) (w 0xf966ee8ee480ef 0xd1c23ec6c10656 0xcc268811b1cae 0x13e64f588a71246)) (q (w 0x13441a3847d0685 0x27ac45389230066 0x29b421385f688fb 0x11f407e81ab0dbe) (w 0x248c27c87ef037a 0x19ec2be86790bde 0x1d72213c59711b2 0x34ec4c7890116e6))) (q (q (w 0xcc268832f07ae 0x6f44f588a711b2 0x165c28287ef1246 0xf9463044f989ca) (w 0x11f407e883909f2 0x165c28085950cee 0x17bc491803309a2 0xf964f588a711b2)) (q (w 0x37746d580cf1dc9 0x27ac453803309a2 0x16cc3ea44f99246 0x350c27c86a31cd6) (w 0x248c01984d1023a 0x27ac453867b0cf2 0xd1c10c847c89f3 0x229c491803309a2)))) (q (q (q (w 0x11f633c84f913d6 0xacc69d898b084d 0x11f4101832f07ae 0x248c01984d11072) (w 0x229c46c86790bde 0x77a213c59713d6 0x47c664836d134a 0xd1c1a081430742)) (q (w 0xf7406787170b2e 0x109c1f2821905aa 0x229c46c803309a2 0xc21f2c92313d6) (w 0x27ac45388d90a96 0x165a1f2c3e5089a 0x253c213c5e91cbe 0x236401984d107ca))) (q (q (w 0xf9649189eb114e 0x13cc2208c23044d 0x11a42ab855507f2 0x258c39f87530dce) (w 0x46c0d587ef0dbe 0x21ac476893301fa 0xf9449189eb114e 0x89e41c85971282)) (q (w 0x155a1fcc11d0ea1 0x1afc3a980b10262 0x1b7c4b182cb131a 0x6ac3e389471202) (w 0xf94491808b0136 0xb2c04880768163 0x2eca03bc83907ca 0x160a098cba90aee)))))) (q (q (q (q (q (w 0x15540988b991862 0x258c54d873f0ea6 0x11dc27986db0dbe 0x11942b98b108263) (w 0x1db43b389c50eee 0x1cc42e2842d0b42 0x6ac0d380971902 0x13cc27b84770262)) (q (w 0x21ac47689331202 0x253c4a083e51246 0x1172098c317047e 0xdfc1c389570c7a) (w 0x438282fb06ca 0x261435781ab012e 0x25dc586875d02be 0xc5c098890108ee))) (q (q (w 0x93446089491dca 0xab411f825704b6 0x21ac4768ddf0432 0x4743a880b10096) (w 0xf941e48391023e 0x20e408d87ef1246 0x3f44f588a70b2e 0x1232098c427129e)) (q (w 0xa420f8883089e 0x2c340ab8697126a 0x1d744c28b6f0f8e 0x109c4a7847712ee) (w 0x3f441c81311202 0xf941e4811b0722 0x248c4f588a70b2e 0x5c466382a88053)))) (q (q (q (w 0x107c04e42fb84ae 0x33c03b85950f8e 0x13dc279867b05f6 0x1a5c480802909ca) (w 0xe443a880b10262 0x47c08e88390fde 0xf2449180fd0236 0x27ac453859707ca)) (q (w 0x30ea014c427129e 0x109c18980778656 0x229c0148343068e 0x276204ec00913d6) (w 0x4c636080b182e2 0xd0c2138935013a 0x229c01483470432 0x28fc698409d93d6))) (q (q (w 0xbfc2a58764885b 0x2740f884810686 0x165c0148347043a 0xfe2014c9eb114e) (w 0x229c2cb809d823e 0x34409943f993d6 0x16040fc86a50d6e 0xc741ac809704ea)) (q (w 0x6ac5b785f50bee 0x1b2c53683cf07a2 0x1d743ab8723130a 0x11dc0e18b0d12ee) (w 0x1cc5c0819e8267 0xdfc0bc8157102a 0x261477283cf034e 0x1e0429682d10e46))))) (q (q (q (q (w 0x2442fb8a2b0f8e 0x19ec337857d0472 0x4cc27284f309ee 0x21ac476893308ee) (w 0x20e40e180290566 0x12c480892307ca 0xfe42cb811b0fde 0x25044f588a701fa)) (q (w 0x24418b82268267 0xb643e389471dca 0x4cc4a782df05a6 0x20e40e180291202) (w 0x682099c92307ca 0x292c4ab807b0a8a 0xf9449a83cf17f2 0x251c2ab42279182))) (q (q (w 0x89c39089c104eb 0x13942828bed03ca 0xca43a8858b0cf2 0x2f0c71a832b064e) (w 0xb7c1698ee51cce 0x70c15983c9126a 0xd0c49183e51072 0xa41a3821d0432)) (q (w 0x27ac45381330b2e 0xd0c03b8346844f 0x89c4f588a70266 0x24098831280ef) (w 0x86403b8343126a 0x229c0998227068e 0x2f1c2a2413193d6 0x7944ab850502a2)))) (q (q (q (w 0x292c0cb8bf9033e 0x120407180d91182 0x2a2c1e7813103e2 0xa0414187c7090e) (w 0x253c03b8ee505a2 0x86410e8597044e 0x70c09983470686 0x24d401482b31072)) (q (w 0x229c1f283c91246 0x33c42ca402993d6 0x3662a5859680ef 0x325a098c54b1295) (w 0xe4452641338bd2 0x229c07e811b1072 0xf941e4892313d6 0x89e0e1883882a3))) (q (q (w 0x6aa014c02907a5 0xb7e04782839ede 0xa444587c71072 0x982194c2b3047e) (w 0x2eac17e8bed0e9e 0x157c2cb83d3167e 0x229c49a8ee505e2 0xa41f283c913d6)) (q (w 0x15ec35642f184f2 0x2642c48477052e 0xa444589231202 0x8fc07e89411072) (w 0xbc4175894f0566 0x1cd2178c0fd0652 0x175c5f6432988da 0x163460386090372))))))) (q (q (q (q (q (q (w 0x17345f643c98402 0x1cac2cf8bab1292 0x27ac45389350b82 0xca430543f9847e) (w 0x15ec2bc83c907f2 0x253c4a0859707a6 0x277439f8297178a 0x24ec36d86df1536)) (q (w 0xa444589350356 0xbc6178823f01fa 0x20e40148bad1115 0x20e45d682f08653) (w 0x24ea178c0291116 0xbc410788390652 0x8fc07e80291116 0xc004812285e3))) (q (q (w 0xf9411389228793 0x113608d859687f3 0x31222ec9eb114e 0x167c23685c1159e) (w 0x25242bd8579096a 0x1f1c4a785e71282 0xa5c15982b9178a 0x1b7c54d89dd0e7e)) (q (w 0x2646ec893b0db6 0x3f4014888b07ca 0x17c032811f047e 0xbc422e8597013a) (w 0x24044f588a707f2 0x358c48942f19072 0x13dc279812688bb 0x49e014888b1246)))) (q (q (q (w 0x11f609a83231915 0x10d4399843f129d 0x1f4429384d31202 0x20544ab854b02d6) (w 0x222c49a85310a5e 0x229c22e809d0052 0x154c29683d313d6 0xca40d589630ea6)) (q (w 0xfe4491883901fa 0x25941358282887f 0xd541ac8c8b03f2 0x54423e83cc8903) (w 0xf9443589330902 0x46c3f780291116 0x1b244f588a708ba 0x6ac4b1871b0dba))) (q (q (w 0x20e41fc80fd0652 0x1ca4239890082a3 0x154c221843f02a2 0x248c47689330aae) (w 0xca40d589630ea6 0x54641c83f901fa 0x18ec4ab8f250d05 0x162c313843d07e6)) (q (w 0x19ec33c86a90e52 0x24d41aa84810796 0x1e5c43588ed1266 0x3f419481ab0db6) (w 0x13cc27b84e507f2 0xf9415a82b71246 0x5440938bc5129e 0x229c22e811b0fde))))) (q (q (q (q (w 0xa4445883913d6 0x11bc48043cb87a6 0x119c480443f9246 0x248c21f85550882) (w 0x258c3a986df0e7e 0xfe407e83290356 0x1d4146443f9072 0xc5c4ab8ee50bb2)) (q (w 0x10fc5cc86a915da 0x301c1e583cd06fe 0x2f1415b82b5129e 0x54427281270566) (w 0x6ac4b1871b07a6 0x27408d87ef0652 0x21ac476893308ba 0xf9449189eb114e))) (q (q (w 0xfe407e80291116 0x9d204ec83905e2 0x229c08d87ef024e 0xf9415c892313d6) (w 0x23c0d589630ea6 0xa4445809d0f8e 0x117441c83f901fa 0x641128cd6813b)) (q (w 0xa6414b80d300aa 0x26144f981ab0352 0xf3c5d68151863a 0x21ac476893307a2) (w 0x1c8c014888b07ca 0x89649185570eba 0xc8c09c840d0069 0x1b1c0888355079a)))) (q (q (q (w 0x1a6c00086b3190e 0x34c763801b00ae 0x376425a84670352 0xae415b89010132) (w 0x26143658a35044a 0x155c3ae87530e46 0x27ac43588ed1266 0xa444583e51246)) (q (w 0x8fc431829a8037 0x229c1c088c106f6 0xf9404c809d13d6 0xa444589f302ae) (w 0x28dc235403586fe 0x85c792857b0aa6 0x56c02b829b0736 0x26433486a500aa))) (q (q (w 0x26146ec80d313e6 0x230202bc6f10d52 0xa6c11f836306f6 0x322c64380570032) (w 0x24cc1e6837f006a 0x2644f5886b11da 0xadc491801b08e6 0x27cc0ab83e5056a)) (q (w 0xa444589851bb2 0x40404340359202 0x1b943858b3106be 0x21ac47689331916) (w 0xadc04e89eb114e 0x34c014888b056a 0x1634203405787ca 0x542cb89b70a0a)))))) (q (q (q (q (q (w 0xd5c1aa89550fde 0x26146ec803500ae 0xf944f588a713e6 0xa44458099013a) (w 0x544c840359202 0xd5477287ef0106 0xa41f28935062e 0x27ac1a388a680af)) (q (w 0x1fc74b4083813a 0x19a429a88c1102a 0x31402b8c870d52 0x87c0108011004e) (w 0x24cc49a8083005e 0x27ac453886b11da 0x222c15a82b71246 0xacc2cb83e50052))) (q (q (w 0x2fb404640118b1a 0x1fc04080579dca 0x87c0108027018a 0x862cb8029126a) (w 0x5e440a80878106 0x162c2c68011079a 0x1002008c2b307ca 0x305c1448bed06f6)) (q (w 0xa449a872b1212 0x27ac4538e350b2e 0x175c630408d813a 0x234603867717da) (w 0x183430786971c6a 0x229c49a85970022 0x55c159809d13d6 0xd43ae855307a6)))) (q (q (q (w 0x2404239894708da 0x21a008c9230036 0xacc307858b0b1a 0x19dc2fc8698806b) (w 0xd42e086810c4e 0x34ac57688150a96 0x21ac47689331e4a 0xf94014888b056e)) (q (w 0xd62cb89230aa6 0x234043cbed180d 0x183430786970bae 0x20a046c597126a) (w 0x17e43478673097a 0x165c04e80290d2e 0x175c02b40838b1a 0x20c30580578bb2))) (q (q (w 0x255c046858b0b1a 0x14b41e98597006a 0x1c843cb89c10aa6 0x24d40ab80110e3a) (w 0x2404239894708da 0x4615989230036 0x16342c5893500ad 0x1aa45768292806b)) (q (w 0xd44ab80579e4a 0x21ac47689330b82 0xd1a01ac3e51246 0x255c69588150042) (w 0x163401a860b0106 0x2744f588a70b16 0xa444582b5056e 0x248c2a9852d07ca))))) (q (q (q (q (w 0x3b92010c2b30b2e 0x255c2ec85d7010e 0x183c2e08e3500ae 0x154c1e985970042) (w 0x258c3cb871b0ea6 0xad400881a90db6 0x24cc49a82b3056e 0x27ac453886b11da)) (q (w 0x251c236809d07ca 0x11cc014888b0132 0x46491801b1202 0x2984010c54b0a4d) (w 0x9f4106842b02ae 0xe6c1228dc70ed2 0x248c35487610a6a 0x1dbc18e867d0a5a))) (q (q (w 0xf941e883cf02a2 0x23b443580291116 0x2fbc43e40359266 0xd6c77287ef12aa) (w 0xf9449a822306b2 0x10ac010859680af 0x9ac13e85a102ae 0x5443b78057006a)) (q (w 0x23b449983d1079e 0x222c04c83e510d6 0x58a010c52d0052 0x435386d10a6a) (w 0x2674069801900aa 0x37640d48299052e 0x8438d896312ea 0x172c2ec85d71292)))) (q (q (q (w 0x248c43588ed1266 0x1704014888b0132 0x6402a86a68003 0x6a414c829701a6) (w 0x2644b189751bb2 0x9fc74b821e8043 0x23041118ba7068e 0x1c6c1e78bf915da)) (q (w 0x2bac79288150042 0x24cc49a800112ae 0x27ac453886b11da 0x274014888b07ca) (w 0x248c00d890108e6 0x9c11640018022 0xd0c0eb821f1cce 0x88c1ac87ef068e))) (q (q (w 0x2fe457688151182 0x21ac499893515d6 0xa449189eb114e 0xf941e883cf013a) (w 0xdfc34a89571e4a 0x248c4768933079e 0x2a6201ac52d07ca 0x1b3c4ce89490abe)) (q (w 0x6411f805512ae 0xa5c29a8f2501a6 0x846ec81a90532 0xd438d896312ea) (w 0x21ac47689330002 0x222c04c894708da 0x6c48084730052 0xf42000c0111246)))))))) (q (q (q (q (q (q (w 0x276c3ae872302a2 0x26400880010aa6 0x21ac47689331202 0xa444583e51246) (w 0x27420340019072 0x27ac45383d3180e 0x358c489854b0052 0x2832000c00109ca)) (q (w 0x8bc30e40118cd6 0xf440a883ce8033 0x3440d3401b8e46 0x1ba201ac0ff026a) (w 0x138402ac67b0832 0x155a02bc0150a0a 0x49c04c801b0eba 0x21ac47689331072))) (q (q (w 0x11dc4458bc507ca 0x1fbc4a789231202 0x42cb83d300ae 0x27ac4538029013a) (w 0x649183e5044e 0x3892014c0bd0341 0x109402440578012 0x20e13486a88093)) (q (w 0x28e2043c09910e1 0xaf44b0408d88ee 0x3462af8a5e813b 0x44618380dd06f9) (w 0x2042093c3070686 0xc1c0f8413982de 0x5461a38343043a 0x23320adc73b08cd)))) (q (q (q (w 0x166c37740eb81d6 0x1d5c536888482c7 0x19dc272857d0aa6 0x5472842238cf2) (w 0x2c0038e3e844b 0x91417a836a844f 0x98c03687ac845f 0x3e663880f884d7)) (q (w 0x32dc215815710d9 0x3d5c30742758a42 0x9ae135826084ff 0x32dc215815710e1) (w 0x6ec46642938a42 0x36c434742978722 0x3b2c2ec88f90cea 0x2e32178cc0710fa))) (q (q (w 0x29a2178c2f10c62 0x8642d941bb8376 0xca61278bd2862f 0x39a438b829d07ad) (w 0x8646ef80a0853b 0xe7414e435794ba 0x4145b7435b8416 0x6dc483435f8f9a)) (q (w 0xd8e0c0882b100e 0xe061b181af1af9 0x3ec1c08b1710a9 0x3ee78e81af06c6) (w 0x3ec3dc8f31120d 0x21fc019890681f7 0xd8e02984831e7a 0x31fa1c0c0150a15))))) (q (q (q (q (w 0xe6e15d89890132 0x1552073c0e70621 0x17046264311890e 0xc4469f85f48797) (w 0x2be434843e5890e 0x145c31143a7874e 0xc1431c8ec31542 0x35dc31087f887f3)) (q (w 0xc1618282070bce 0x100627384e90e61 0x4c13683231505 0xf4401a81350456) (w 0x1492009c1ab026e 0x1e6209bc5211b0e 0x18c15441b5836a 0x9b60b8875a8457))) (q (q (w 0xc8e10c89311d29 0x2de2203c36f0685 0x9ec203840d9502 0x22245bc43238646) (w 0xd1c10e8a050646 0x101e0b887fa8647 0xf32009c0130799 0x874136441992ce)) (q (w 0xc8c088837d0682 0x9b41848a1e84db 0x10fe0e1892084db 0x2f64636855d15bd) (w 0x287c12cc25704b2 0x1d6a136c26d0646 0xc8c74982590222 0x47408f875a8887)))) (q (q (q (w 0x117432b891088bb 0x110e221894f0646 0x259223ecbd916f1 0x18c206448186fe) (w 0x110a206c44304ae 0xc8e206832305f6 0xa042da832f1875 0x11f410c826d0646)) (q (w 0x9b47488b7884db 0xa52136c44304ae 0x2d41ee42958576 0x274c3bd40b587b2) (w 0x1dec0ae8f448647 0x110e32a8000881b 0x31223ec6ab1679 0x10e1f98043083a))) (q (q (w 0x2ec20adc15b0be9 0x21346b74487889e 0x3bf225ec00902de 0x75c6d3447d88fa) (w 0x13e60b2819689ef 0xa227dcc290aa9 0x542704029817e 0x7645ec83c4817f)) (q (w 0x14c64398dd30432 0x15de10a86050189 0x19c2318bed1c25 0x177c62484910246) (w 0x378c07680250142 0x64418b82ab0552 0x374c6a28531031e 0xf141df8de10ca2)))))) (q (q (w 0x8641a380df135a 0x2e420c7ca670f26 0x134c51041bf837e 0x164467f85270a56) (w 0x9466480671d42 0x1a5c1b7830901be 0x3a8411c82ab0552 0xd1c4d6818f0612)) (q (w 0x63e53387930432 0x2e344698b910f81 0x313441645318886 0x26842988a931052) (w 0x26c221872e8a63 0x139401280fd0a62 0xa63 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,36574175444396339576037408),(9,239478555724302879372056982676053456799775627191435274),(10,14966702233),(11,2535548817783202240660741470543901),(12,297137347494716231541116469282),(13,71946493676246668789299004826024402958),(14,114910240563337),(15,12886179873),(16,8377647825138995449960361045000223),(20,66498631664601462463430801),(22,999917878962176135),(23,109413085282471),(24,136354341593271),(25,106115153797167),(26,708186330525489717430808944659),(27,9150666046528579223649),(33,4624926719690226215583152151314572),(36,977373488317800582),(38,1085473625216540847),(39,15705227370),(41,117660630597718),(42,9187559531378537586838),(43,1071953480082743435),(59,8855486616153982566550),(65,123616354638624696568184866),(67,23879015370789649801011226),(70,34155733468823776454246414),(78,11142342353119804121105),(81,11678122127),(82,1139539913509281979),(84,991328),(86,517249969260297448407461202620828797698114),(87,9335147007963584495797),(88,9335079424828693086347),(90,9298280515572252205216),(95,7969961822625740300438),(103,1089973376687399081),(104,1090001967479382155),(106,52174511276858908223245567086349860904),(108,1982687),(109,954879131560116373),(114,133605830647955),(115,1089987120515678387),(117,1004408282301333551),(118,16040878255),(119,136125575894832257351907518491613175422997),(121,64383048328715367900954771),(124,1116998272919207993),(125,14362001441),(131,810742502202146832),(132,1085463728873414795),(133,7859033637662647066764),(136,842273747041968275),(147,102816619511955),(149,1072082975572320985181528924174),(152,118209782112390),(153,1085463729074946190),(155,8191345276106266869906),(156,8634076128427818246282),(160,9297861653862831333457),(163,255041945181199821217651351566),(164,2914887322415409610766),(168,842273747377504394),(172,136347495440417),(173,34156139261164601313984526),(177,1139547611231715543),(186,10552240227782786023446),(187,599235523381907569054596808859),(191,72846562074686396581355654),(192,963872585375948886),(196,131947905556510),(197,14362574876),(199,41875732655212809110160705548562284668),(209,16913186940),(214,16644915306),(217,10470162465),(218,11806208973589243486237),(220,76171514199768713013887148),(221,2398346975798534291481),(223,34155069282443883503075345),(226,136355885326525),(227,85772108308513),(228,11806208973588706598929),(230,7084207325725359611937),(231,83572547919905),(232,435805674616520401644369838214),(234,29319845682366284873023505),(243,786519),(246,11585037196439035723823),(247,29922832695026112912244742),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,99515601338502),(262,194621209362531),(264,1071985917487882413),(265,139104932995102),(266,128103306305670),(267,10847144912192706764806),(271,95668787273862),(272,100067236438150),(273,5050924143831538510193329028325408),(274,8228225254555255160983),(275,71939498793112199188775054),(277,6494042137350181707915),(278,72845455256526777952116878),(279,11585361481450729627674),(281,133605160050823),(289,2170465435547780508135207559380998),(292,10994736874783114616842),(297,8929282590301354418349),(298,133606300901530),(300,8965959893570219761815),(303,10201727009),(304,1053944579064430763),(305,1053937981860438154),(306,1053944578930204810),(309,73148646162828337838653611),(310,1080966727188471920),(311,212523165492200682788326650029407069528578917757329434),(313,10551974491763392094230),(314,344403642825109284231253850388331359363086),(315,684603224963620951),(318,14508844018487257410519054),(319,626472924403049029917168238768),(321,14508844018487257410486286),(325,942176),(329,344403642825109284231253845879783929667598),(330,11142342363015744405542),(331,864774693553692697),(334,8412584595706281910447),(335,100617260769454),(339,1012672734756945604285812719641),(358,20771479611373918284407259527203119136),(367,14508844018487257410486289),(370,8892168412026620747834),(375,5131994380164841107525385347923985),(376,1139547611097399374),(381,56524034368044643432644747),(386,8966203118737228734638),(391,810742502202245148),(392,12987016787981905428497),(393,1089973376486105234),(394,1089973376620322962),(395,1004403334030155945),(399,100059920646177),(400,62870046285209169762017416),(401,10588994080701652656157),(402,128150416794022560659816468),(404,8781708621217057087630),(406,121508719665298),(411,58336869623076882640805913),(412,8412557569709195894923),(413,1080925486374330383),(415,100616455241779),(421,9335169511665318731944),(422,1491040),(425,5756032712776511356943),(427,589317796122938477440385810566),(429,869297544702107823),(431,5801155429879026014521381324292113),(433,963872585376014422),(440,106115557187614),(442,9298212957725321977899),(448,8228225255655572308142),(453,1117010368285565102),(454,1117025761448353966),(456,105563317608481),(457,76171514087164425658622131),(458,515041091275998237371667669128),(459,1026921332435419304),(461,279798327561762288056119066655),(467,1139540460647653546),(475,16644964464),(478,871582329921136333856434470944),(480,1135012671898730652),(481,1117025761448353839),(484,117657945956491),(485,71633024244755130426712096),(489,2031858),(498,61151627840742612990354422816785563665),(507,16617114724944771795730637837180223498),(508,1139544309341053109),(509,66800826302568819349110920),(512,123314123386405015691821122),(515,6936818045462168821894),(517,136355548889143),(518,37781108803954885181751310),(521,9150454351506026242168),(523,74961592138866218084008086),(524,19647258430245742634549270),(527,16711819465),(528,869293696008708198),(531,16242319535),(534,10588940058398791647246),(535,9187564047073665196177),(536,1486246156249423882),(543,1080925487582421023),(545,1982567),(546,100615112966278),(549,100617059377302),(550,133053189136535),(557,136355549462640),(558,8855405529915917942896),(574,279807093454649707523289243680),(576,57124143269711187126960142),(577,14362787926),(579,7564079388915934544008),(584,16107839632),(585,616561545148398606066157715595),(588,62870636635067122243977356),(595,824242854582894622),(596,76472970675220451356410024),(598,4612122915974116999197),(599,1080992561818869838),(601,999920627741270216),(602,12322785372643577421855),(606,1053964371146162323),(607,465519862816479753440681148550),(608,76171514204273409065935028),(611,1004403334030155911),(616,1425454),(621,8191327264458348740758),(631,136353804386393),(632,72845898136035275971076235),(634,1360166255524700202),(635,65289410557456870878118033),(636,56826413324833400558870668),(637,34156139337732942207516704),(639,1026940026482163865),(643,106114214731921),(646,75264524470951738831388840),(648,12215058456),(649,1089970077414260857),(664,22107888672594084954647753583005035097657097125948),(666,123314123386407213708361757),(668,307039356319737415769300418588),(669,139103523545288),(674,1139536064882999453),(675,98968060395688),(684,102265051078683),(685,1139547057717362845),(686,1917155),(687,1982691),(688,8966144558747664728211),(691,1085492868750647441),(693,132507124932816),(696,106114617548957),(699,38717335514656316788325348935403143302),(706,9150584960291521372257),(707,37783101309046414865981457),(708,23878056036510077672480790),(711,103366643605651),(713,827000167049022112039967088654),(714,131957033337000),(715,1982678),(717,9335174031210213744855),(723,1026940026213728456),(726,1982560),(730,1080962878159519856),(732,139101174407344),(739,14020646961053199835196),(740,8929061901823508857000),(745,1121529364297031849),(746,589328374592813001318297878667),(750,1826846),(752,1080994218401956012),(753,1135037413930401964),(754,29319845682389375690997777),(768,1103497919666249878),(769,9150670558927856730280),(771,999920077314154635),(777,1139547611231813799),(779,100617260572810),(788,1049458024551973016),(790,118209782341767),(791,13724918087124272185396),(799,869298094457897134),(800,9335156008563756302517),(801,1135043461982863572),(802,2398346971400487747601),(803,132504104411281),(804,264943046905883796468719206431),(805,1135043461982617780),(808,106114214764689),(816,15053083658781287170102),(818,1094496770007425226),(819,9298023790046486437952),(822,911220587444230069240163860512),(824,15791237168294584082458),(838,16644751438),(846,15704416362),(847,995407130697097386),(848,14647012050793696149510),(849,9298280542513843830951),(851,15089733908562725388294),(852,15089887040847405711394),(855,3547451),(856,11678310537),(858,41875144472763757057525538908229812372),(860,1089975026156232870),(861,2031694),(862,3318029),(864,9298280542513843822759),(865,8670811983992216232071),(868,3449113),(869,3547417),(870,5050884557557899726109563908374667),(873,3416349),(874,131957033476264),(875,3547421),(876,475422173577717847109814812808),(880,3514655),(881,114857251103395480815124540),(885,9335174022963071123625),(886,14757935753601934344246),(887,139104933011672),(888,3186983),(889,3350823),(891,100617059246215),(892,106114483200145),(893,103916131229862),(895,30408382573380872833985644574714093585),(896,18136064199188913963876366),(897,614054529363309102598229131288),(899,810746350761476216),(900,12886392896),(902,3383611),(903,599230082293161386320573096075),(906,3121467),(907,106115489980585),(908,80273610948675),(913,3547457),(914,3285347),(915,1139547611030003880),(916,14942313105852063088706),(917,1067478468093370536),(918,80273610948638),(919,80273610948710),(920,15052993570294320398402),(921,279803768576604364068803043350),(923,623980117333627604528285425809),(927,3481935),(928,1053939631262097546),(930,2892119),(933,846779545893945483),(935,132506923581645),(940,279807093454708262015361998880),(941,1080944184179867760),(943,702641815480746012),(949,3481963),(952,1135039063197065312),(953,130872971697813208642609166),(954,1116972981198831736),(956,9298239962829606887517),(958,1053922586415644778),(959,106115422896285),(961,12482961466),(963,56825306493165181198278796),(964,26296350451642499535708185),(965,3579064710499651502097),(966,136354408366169),(967,1418702609883955260),(968,136905507012789),(969,1026919683100868776),(971,3416445),(973,73451025160138496763117707),(976,9298163401634934923350),(977,1094498968694874259),(981,1085498366912733360),(982,8929224048454000926859),(991,1058442681200550027),(1000,1139532765609566362),(1001,58337017233059922631131160),(1002,1049460773465284818),(1004,86441406101644783734988825),(1010,1080949682677350433),(1013,869290946961080477),(1020,8633923006042299809964),(1021,6936818045462168944774),(1038,8670811988390934077609),(1039,76473745663674068514472104),(1048,842273747645841542),(1055,783706608773414958),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1064,80273610948686),(1065,9334921798841735151766),(1066,963869287847886934),(1068,80273610948704),(1069,7896044218846057586715),(1070,34156139261156903793066016),(1071,1094475326778589318),(1074,133605831188693),(1076,133605831123122),(1078,24181431311140196295327758),(1080,23879015370781403396653070),(1083,999917328870719511),(1084,12885844032),(1086,139104932790453),(1090,111225787599529900205940815),(1091,1139547611231813809),(1094,8781474434586324058281),(1095,76473745663681218024734920),(1100,8855504605810728960144),(1105,15704965226),(1115,76473745663672971284521112),(1116,837768498281513018),(1127,76473450479738993033724076),(1128,86445058993886516537311264),(1138,1026919682966642856),(1157,8965959893569615552647),(1165,708174245916458613843268861984),(1174,1026919682631098536),(1181,14206428078128464511811598),(1190,8633945524040772264110),(1197,783705507583754289),(1198,12322934001327489499206),(1199,125359158403281),(1201,3383583),(1202,19647258394216945615552526),(1204,105559962165281),(1205,19647258394225192691089440),(1206,1292568831210160160),(1207,132504104468526),(1208,1292568830941724704),(1209,133605160050886),(1210,3383599),(1211,12986944725439260139551),(1212,2892063),(1213,86446092146664836478844960),(1214,15827815375332908326944),(1215,1026940026280878283),(1216,9335079444071958790344),(1217,1491059),(1218,3547423),(1219,16644571200),(1220,11806425149669892284448),(1225,1753209),(1226,2031830),(1227,15906463915),(1228,16644751542),(1229,2031798),(1230,11142315338119512449038),(1231,6936696433976766767243),(1232,12886081569),(1233,1094477525801844870),(1235,14027382918),(1236,8781713157801831948427),(1237,55501070142877549440903508809371344910),(1238,1085468127255675049),(1239,10551974489564368805902),(1240,37781330205425513064038426),(1241,1053964373361049739),(1242,1139543212648366288),(1243,136904768675993),(1244,1139547611231568050),(1245,19647258389716644590133262),(1246,1121530463808848073),(1247,963850593868234838),(1248,3514721),(1249,2892097),(1251,999914579554394259),(1252,1364634672860545038),(1253,1292586425543950368),(1254,309517654212968340240143351840),(1255,86322065752122),(1256,3416379),(1257,2580767),(1258,1134987379708313724),(1259,9298028310144358809756),(1260,76472970648196653763477643),(1262,3481903),(1263,19647110820272602746191886),(1264,7822338331537795268742),(1265,8892357570357997478059),(1266,8965941876972485673080),(1267,1134992874514653262),(1268,1094477526070509718),(1270,864753257372328000),(1271,102816284008587),(1272,76473450479738993235148974),(1273,3547439),(1274,8781442908839042203787),(1275,139102986346675),(1276,50780788071051228687237254),(1277,106389051186294267465375761),(1278,1071960626908471438),(1279,136905573982361),(1280,1121529912374952103),(1281,8006855301971831169081),(1282,1080966725309087856),(1283,16644751456),(1285,16980418748),(1287,16644751390),(1288,16643448862),(1289,129205234262155),(1290,106115422896301),(1291,1139516821147631770),(1292,103366643826827),(1293,10551803340134145040398),(1294,1080925486374445071),(1296,76171514204273411415015624),(1297,999917878961684627),(1298,1094503367211450581),(1299,999917328870596758),(1300,136354341593184),(1302,132504104698031),(1303,1139547611231699122),(1304,5792966772361025167496),(1305,19647258394225192422604814),(1306,3383631),(1309,1139547611231748312),(1310,2031839),(1311,2744607),(1312,24181431293125797785845777),(1313,32340979549720044529565710),(1314,29319661219454985995280398),(1315,100617461899411),(1316,837755299443515453),(1318,19647110820264355939139598),(1319,85771571437601),(1320,1914073827399745550),(1321,116560246309013),(1322,7563885732483294199948),(1323,8191327264458147504329),(1324,14508844000472858901004302),(1325,9297807599670978142223),(1326,8781519474430888452238),(1327,1071985919098478731),(1329,102265051201563),(1330,869297544702107818),(1331,2040037),(1333,9187559540725594644648),(1334,3481969),(1336,9039985566143269421200),(1337,94905289007684416478355482),(1338,1139543211641249949),(1339,842261651407437968),(1340,264943047090355745753244368913),(1341,9298276039463033053394),(1342,1026938926702100680),(1343,623997044361407767617895514280),(1344,1094477526070542490),(1346,1491022),(1347,19647258394225192691040270),(1348,279803768724178321057532600345),(1350,131951059804241),(1351,2031845),(1352,1116976274834137143),(1353,1080992561818869790),(1354,1121515067424448672),(1355,76169447853639547732762748),(1356,1139543212648317098),(1357,3416427),(1358,1103514963975757970),(1359,16644522042),(1360,1139544860908855483),(1361,1058467971176259681),(1362,138550679928935),(1363,68916963040788673559994503),(1364,601707171592830304607492587702),(1365,133605092835482),(1366,13577366650333239574576),(1367,999917328870465671),(1368,68916963067816319242567830),(1369,74962293209729256813887688),(1370,134704738697353),(1371,9335169500120178032760),(1372,1053964373361049804),(1373,8892402596457726746766),(1375,65289927079803932852248712),(1376,869297544030929050),(1377,1139543212648112304),(1378,9335137998015148269772),(1379,1121530462131003561),(1380,8191327264457543311495),(1381,1099011914909311159),(1382,1094496769738989718),(1384,9335151511563212128460),(1385,1094498969164882074),(1386,999917328870744214),(1387,75264524574537829064302766),(1388,76473745663681218561597640),(1389,122059885224090),(1390,10551929440923711389721),(1391,1094498968359362743),(1392,3579082724901046706193),(1393,9335151511563211907253),(1394,1292566082363932698),(1395,8296213655892576140887563882840074),(1396,133603213631638),(1398,123617277192009961460531234),(1399,139104932995265),(1400,13356005721448725102666),(1401,1121515067826962569),(1402,106115489833113),(1403,1022435325195247754),(1406,29319698112917294823981070),(1407,106115422879917),(1408,10551803340134145040406),(1409,515043509127709532471063355532),(1411,842269349062525062),(1412,1589814654229102662),(1413,29319698112943136233275424),(1414,29319698112917294823981078),(1415,136905506873557),(1417,8966176068551893532811),(1418,111527207249060129654824974),(1419,106114214789265),(1420,4807475826508591366795195292188810),(1421,97318457368710),(1422,9335137998015148130492),(1423,1094477526070575272),(1424,10551893412126692425745),(1425,819738705199775883),(1426,1094478076094898315),(1427,106115422724249),(1428,9335147005211651268781),(1429,5903647236803349586055),(1430,23878019120503932116525078),(1431,279805884750195533073965260814),(1432,1982585),(1433,999917878962176200),(1434,1589788262728417302),(1435,106114684493969),(1436,309519165923820841466545766479),(1437,8412557571358933221526),(1439,100617260744872),(1440,10551929453568162258970),(1441,8412584596254762442891),(1442,133605830877331),(1443,1121529913046130869),(1444,1139547611231781084),(1445,1490974),(1446,999917328870596743),(1447,136905506881749),(1448,9335174031210750705864),(1449,1121530462466654360),(1450,1121529911972389045),(1451,1878135743177392220),(1452,1058467972988420301),(1453,9298276039463033012434),(1454,29319845686895725909377038),(1455,837755300987322429),(1456,240186966941230169821418872849),(1457,999914579554689163),(1458,9187478466036428849352),(1459,12282380423),(1460,34155069322960886986653713),(1461,1139540462862344379),(1462,8855504637150031921324),(1463,10551893412126692392977),(1464,50474424068028620913950734),(1466,16107069552),(1467,8855306445777454497936),(1469,29319698112917294823948302),(1470,12885614656),(1471,626472924366164552817562976456),(1473,68915671624569631903293579),(1474,139104932921525),(1475,16711876725),(1477,14161469587),(1478,1982542),(1479,66496823744058005491163275),(1481,999917328870269063),(1482,29319845722916825407553565),(1483,8597155608787634299030),(1484,123314123386405014953541657),(1486,76473450479736795956920521),(1487,1085498367919333552),(1488,8892402627796627103889),(1489,1139544311555875029),(1490,8191327264457341984921),(1491,8412557571358597644445),(1493,1121515066753458342),(1495,132504104444049),(1498,16175161566),(1499,37783211944482009621430304),(1500,12322825909438941618190),(1501,1094492920508293259),(1502,1058467972988231819),(1503,1058466872805515403),(1504,65289927314005407328051336),(1505,118209782390931),(1509,1139516821147566234),(1510,76169411027718040785748122),(1511,29319845686869884500394006),(1512,1139543212648243401),(1514,777500098112332844916797833275),(1516,133603213631654),(1517,125359158263965),(1518,130304678666394),(1519,2150183021712667094620374800023562),(1520,1134975278972657679),(1522,37782916796570231252451357),(1523,1139544862318362829),(1525,16644980856),(1526,1121521666105204940),(1527,1121521666105114777),(1528,139104932790485),(1529,136905372664009),(1531,11806479192865622130720),(1532,11806479192865622065184),(1534,1139547609687875765),(1536,8929070911221921120426),(1538,1135041812513849533),(1539,136905372663977),(1540,7969754636150751019153),(1542,977399330800853170),(1544,136905506881717),(1545,73450582312183234219262006),(1546,8892393620597372199057),(1549,9187564044322335940742),(1551,10551785325185745502233),(1557,8412715207792929251482),(1559,869291495575978128),(1560,123616834470152191827386402),(1561,1080963428250927248),(1565,136905574187175),(1566,1026942225639629000),(1567,1094503914618151051),(1569,1121529913046376658),(1570,1121529913046393045),(1571,1094496768799236243),(1574,34156139369260888915304480),(1575,1049431081818857606),(1579,138548935098401),(1580,1139532212565377168),(1581,2974031),(1582,626472924403076050965243756749),(1584,1135041812513890484),(1586,34156139337730741036646417),(1587,34155991763778153507848224),(1588,111611974123661),(1590,116009685147786),(1593,1058448728716075162),(1595,14020088505352482938909),(1597,100059182391311),(1600,123615100291544634567647238),(1601,11806479192865420779552),(1602,114859759342597481028821024),(1603,117269494144196338226946082),(1604,11806208973589042167833),(1606,102816485294234),(1609,133605831155925),(1610,8412715216039937974474),(1615,1094478076094881962),(1616,34155733468823776722681870),(1617,100059182276633),(1618,1094478076094660755),(1620,106115020095645),(1621,7121294492848293650486),(1622,70427603630808318149271692),(1624,9335174031210750664882),(1628,1103514961828012178),(1631,1950085030084952078),(1633,114912589840528),(1634,9298023808193931870364),(1636,98416425255046),(1637,8966135548799832473746),(1638,14564253830),(1639,999917328870326406),(1641,133605831139506),(1642,133605831139509),(1644,8966135551548611543186),(1645,963853889651286094),(1646,8781438389294415822982),(1647,73147133372170714242826386),(1648,1135039063399309484),(1650,1914088672081821738),(1653,1876088),(1655,132504104689837),(1657,134706416558269),(1658,8670987649669068832938),(1660,73146875099734884410867855),(1662,96718677547955175890878481),(1665,100062000963623),(1666,9335174031210079281335),(1667,9187564047075276095689),(1670,16107880560),(1671,9664061455),(1672,12322888959833724805134),(1673,13577312602188029493265),(1674,16107618416),(1676,1059696320886729280101571313679),(1677,712734),(1678,1753118),(1679,1753270),(1680,134156727894198),(1682,102265051004955),(1683,1080966175620202523),(1685,12987070831177165439005),(1686,1085496717980573866),(1687,134156727894231),(1688,12322934001327489499150),(1689,712782),(1690,14362140768),(1691,105557411618831),(1692,1058442130840731787),(1694,1967611635298214669541350536634382),(1696,8412584591307564245127),(1697,73147133340642768407642226),(1698,68915892971992665942253714),(1699,579413066993516285054074077322),(1700,9298276039463032750258),(1702,98967590600734),(1706,8892118868581959295122),(1707,824256600088977543),(1708,1085464278964977830),(1709,76171219038350535755694252),(1710,102816283992218),(1711,65289410570967669760229511),(1712,12214599767),(1713,1982551),(1717,968374537145409671),(1718,8966117537147685855366),(1719,1053964372689502346),(1720,1121518367436062921),(1721,12986944725439192760337),(1722,8781713157803979694253),(1723,16175194339),(1724,1139547611231781052),(1727,626471413208682846405227020459),(1730,67103352950441142543122578),(1735,1085496717980590253),(1737,76171514199768713148104873),(1739,999920077112582283),(1740,1058467972987986059),(1741,14295900304),(1743,12987016787981905813536),(1744,9664389136),(1746,16443531443),(1748,139100771664029),(1749,139101174456496),(1751,942110),(1757,1139544862318485692),(1760,7896030713549163741318),(1761,999920077649698973),(1766,1044888445837303838),(1768,684613670324084766),(1769,106114617516192),(1771,134704335896755),(1772,10551893420373096783894),(1773,64986515114354246910296094),(1774,139101174358189),(1776,1089973376687440038),(1777,15772401839),(1779,1602473784304346536324238242103311),(1782,102265051635847),(1785,122059884806237),(1788,98967590600800),(1789,1085498367852257450),(1790,7121262966551994310710),(1791,100059182276625),(1792,37783211921949165929889821),(1794,12987016787981637378080),(1795,119311374590104),(1799,1134986279256858705),(1800,702640713217220636),(1806,702630267856855070),(1807,12282093703),(1808,309519165923789313519502458912),(1809,1121530463741468822),(1811,963826951549214791),(1813,62129252737103),(1816,136904768463029),(1817,79172421288017),(1821,1121529913985654965),(1826,1116991675178483832),(1827,8892389086209204658342),(1829,1139544861445783740),(1831,4827778044664656202244267141619879),(1835,118209782366361),(1836,136351656935452),(1839,1949911),(1842,124806650757288),(1843,8412557571359201657000),(1844,106115422871725),(1845,1135041812513841332),(1846,7121285486199667286183),(1847,819684821075894287),(1848,106115422830749),(1851,309519165923789306371401580573),(1853,1012654900665982928595003260938),(1854,999920077112828061),(1857,1058467972317143179),(1859,1085463728873414798),(1861,1134963187700703261),(1862,1090000867967975594),(1863,68915893003520062491336849),(1864,1094478076094898346),(1865,133603213631623),(1867,8412557571358731853959),(1868,118211594469526),(1869,9335169527061367193780),(1871,11584825526706659303450),(1872,1135044011537268916),(1875,9298262511619103187123),(1876,8781492450084345192587),(1877,968374535332282392),(1881,118209782366355),(1884,2031646),(1886,9298280542513910939817),(1887,102816619585566),(1888,76171366630310925731004551),(1890,133605092581515),(1893,98967590600782),(1896,100617462005907),(1899,139104933011688),(1900,963872585039691799),(1904,98967590600806),(1905,139101174407328),(1906,1089970077414260850),(1908,1094500068206264470),(1910,133605092892873),(1912,279803768724178316658479456278),(1913,12322780866295170981919),(1916,52779712503823),(1917,6442835983),(1918,11806425149670160719904),(1921,83022188437600),(1924,14966063190),(1929,83569729347617),(1931,1076485117055426698),(1937,86441406191725022686732313),(1938,123315045737123898500644930),(1941,1288112508703596570),(1947,8781474434036165386382),(1948,16175055023),(1949,106115020071065),(1953,9298001271501882441852),(1955,18136064199188363872485390),(1957,1585388571379499040),(1959,11584825526706189361181),(1962,1139547611231649980),(1967,16644874355),(1968,76473745663681219098648804),(1969,106115422855322),(1972,1085497268340654256),(1982,9335137999663073198253),(1983,76473450448206100000374941),(1986,8892357563211104788625),(1988,23878683284360327426474001),(1990,9335151509913206218925),(1992,1139543211641364653),(1996,1071986469458231435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21443be8b3910b1 0x77c269809b1be6 0x374c1d081430246 0xdfc2be84e50a62) (w 0x16341368239103a 0x3a8411a8347004a 0x15ee03385288a63 0x160626880330b59)) (q (w 0x39ac1b7857b1991 0x16446d583d71442 0xbf418485d30472 0x15ee33c867b004a) (w 0x2bfc7348e8f0145 0x299c17e857b0f26 0x27c0318ac08af7 0x2bfc73482791d1e))) (q (q (w 0x299c01282fd0f26 0x16061848580813f 0x63c09184d50a61 0x50c6d5836d06de) (w 0x16046e982d50e2e 0xc242bd809f0402 0x27e01282fd060e 0x18c3fd8531031d)) (q (w 0x804012830704ae 0x30aa0c7c30905fa 0x1fec7508cc50b22 0x18c033802505fa) (w 0x8042498309013e 0x8e433b409f840a 0x124c18b818e8927 0xbf4184809f18c2)))) (q (q (q (w 0xfa42118392813f 0xbf41848ea10b2a 0xb4c5338792831f 0xbf404f818f1ab2) (w 0x1e4a04fc257067a 0xbf44d68d5905a6 0x124e2e9850c8727 0x20c408f83090b2d)) (q (w 0x77c0c386948a1b 0x3d8c6d58b771132 0x1fa20c3c3ab15de 0x14c6419891d037a) (w 0xe443f182971059 0xe4614785ec852f 0x2c653382010161 0x11e430782eb0f81))) (q (q (w 0x258c3a9897708da 0x24742eb8b8d1bb2 0x234c08d8bed1e26 0x2bbc07e84430b2e) (w 0x15ee60384e50b1a 0x1142eb84890c1d 0x8f42128145156a 0xb642bd84d0808b)) (q (w 0x16346038677008a 0xbf418480b10f26 0x299c2868003067a 0x95c1c940459d7e) (w 0x2fb45f781228163 0x1f042f2891c828b 0x1bc2218b8d0856 0x134c6568df30146))))) (q (q (q (q (w 0x1344001812303c2 0xdbc1d4844d003e 0x1e4c03e849304a2 0x1a642ff85fd0b1a) (w 0x162c0a283ed044a 0xc19e8a670162 0x11475083070a1a 0xa321c9c2fd0612)) (q (w 0x1a642ff83930bb6 0x5141f6807d044a 0xcf40588003060e 0x16343c982510b16) (w 0x299c18480451d42 0x1c203ec50d05fa 0x7e42aa84470d7a 0xd5436b89c10306))) (q (q (w 0x1e7c3ce812f06b2 0x1a0c5db8e010c8a 0x247440785370732 0x251443089290fd2) (w 0x165c08d844311a6 0x134413380fd003e 0x2e0c33c86270926 0x94475f804b00fa)) (q (w 0x114750858d0f26 0x299c058830905fa 0x2b1a022c33d0a1a 0x276429d868b09a6) (w 0x19c04f852716c6 0x5c400187fb0a96 0x33cc30340718a1a 0x8e433d8677028a)))) (q (q (q (w 0x1c417d82810f26 0xc240b8854b0ff6 0x143400182fd060e 0x1434001812314ce) (w 0x101a038c4d1060e 0x1f6268850d0006 0x27c1548239031d 0xcf417e83091d42)) (q (w 0x27e2868257008a 0x95c158869715b5 0x2c619e850d06de 0x2c4033805b08c5) (w 0x51454e8cf30d12 0xb5c33d86770922 0xc18383090472 0x2764038811b008a))) (q (q (w 0x1f42868a6706de 0xaa202dc4d1013e 0x276402d83170e1e 0xc1c184807d06de) (w 0x1c408d8a67067a 0x134404f850d04ae 0x542a5812280b7 0xc1c2f6869900e3)) (q (w 0x16c147850d0006 0x134c5b1407d808a 0x1434509807c813f 0x89404f87ac80fb) (w 0x51425b842308a2 0xc67986790cee 0x2ef42f6409f94ce 0x27c00180710d32)))))) (q (q (q (q (q (w 0x11402d828f00fa 0x11618483070a1a 0x16e6ec8a3f1de5 0x248203ec0991065) (w 0x74204fca8d1c66 0xd1a058c00300ea 0x3af40018045043e 0x15aa097c30905fa)) (q (w 0x1a5c1f583ef091e 0x52c2a5850a8307 0x366c7538a530cf2 0x162c305804503c6) (w 0xb4c7508bdd02fe 0x2cec19c8cef1aaa 0x4bc12b81090306 0xbf418383091d7a))) (q (q (w 0x4be0018697008a 0x1b040bfc045068d 0xd1a097c12f0612 0xc243c98ebd0d82) (w 0x29fa0c1c04505fa 0x39a4100830919de 0x7467348309071a 0xa1474781871d35)) (q (w 0x80417e830915fe 0x39a400a839f0412 0x156c0ef418783a2 0xf5c4298e8f008a) (w 0x1e4c38b801507b2 0x61c17e83a31416 0x78e18483c283a3 0x134414e8f5f1a85)))) (q (q (q (w 0xbf4183830903c6 0x193438341e387ae 0xb5444642259dca 0xbf41848697044a) (w 0xc240f1836d071a 0x33ac0c141e3830e 0x61c0e881e30cc6 0xd6c10c8396830f)) (q (w 0x9742c781fe83a3 0xe5c532839d129a 0x78e3318ceb03a2 0x8fc021808b1275) (w 0x77c1f381270112 0xdc428581230792 0x18fc26a86330742 0x8c4750867b0cee))) (q (q (w 0x13440f18203046a 0x83c5b380b5035e 0x74400a834301fa 0xd043318ceb142a) (w 0xcc41f4043830e 0x22650c858f10b2 0x2d9c0e880430746 0xd046758a150686)) (q (w 0xd0a021c1870cc6 0x2260c38b670112 0x49c11f8ef91275 0x13441b8803300e2) (w 0xe5c11883dd035e 0x28540e88089073a 0x3f41a0820f16ce 0x144a038c1870686))))) (q (q (q (q (w 0x82c2b785691596 0x1c450a8939040a 0x2cc2021c043030e 0xe5a038c6910c72) (w 0x282c38b80711bba 0x22616a831680e3 0x1c4044854b0695 0xec4044839680e3)) (q (w 0x31620c3c56d076a 0x2a3427d4205822e 0xacc0d785c1044b 0x28b477185b905b6) (w 0x27dc2968071030e 0x272c0d542518682 0xa3669c808b151a 0x20dc14682050889))) (q (q (w 0x16e416d81af04a2 0x3b8c1a380fd1da2 0x61c516832b15c6 0xd044fb852d00e2) (w 0xccc3438b18840b 0xd0c0ef80dd01ae 0x35e22282ff148e 0x28b42e880af1661)) (q (w 0x61c2b68717072e 0x18e406840af80e2 0x77a068c6970d26 0x1a1c199818d0276) (w 0x892068c34301a2 0x178406889f70a5a 0x35c15981af015e 0xb6c102821d145a)))) (q (q (q (w 0x1c5c1cb8ee30b72 0x1c40c3856d0b82 0x1c40c38a2d076e 0x15cc04640719bba) (w 0x69c41d40af989a 0x2faa068c1af01fa 0x2614068834313ca 0x25443e483110eba)) (q (w 0x16e40d78a2d05b6 0x1c438b8e451dc6 0x22455b40d19bba 0x1a4c31c83d281af) (w 0x1c5c72280d10a5a 0x3460388ddd01ae 0x3cec2a1878d05dd 0x205c0ae80d08277))) (q (q (w 0x25443e4883b0276 0x6bc51682b305b6 0x1c5c7228ee30b72 0x1c44618ddd01ae) (w 0x25e469540718086 0x24543f8878d0fb2 0x2cdc41d81b70a96 0x6dc0ea87c905b6)) (q (w 0x240c41d853702ba 0x2440828b7a81a3 0x1f243f8878d08f2 0x104c0d781db03b2) (w 0x240c48a80d1102e 0x230c4ac854b1076 0x293a038c0710086 0x3460d783dd05b6))))))) (q (q (q (q (q (q (w 0x34206bc54b1325 0x1c2068c1af0fd6 0x11dc4a9407181ae 0x35e3418555120a) (w 0x152c32d8e8b0315 0x30ec31380d70f42 0x1e845dc89e681af 0x182c23685570aaa)) (q (w 0x35c04582890d2e 0x1b7c39f86db0f2e 0xdfc2b889630ea6 0xaac4fe8ddd01a2) (w 0xb3c34b83d704f6 0x286c41e40d780e2 0x62209dc8c51032 0x61e34b846d0c16))) (q (q (w 0x27f40458a1b0bb9 0x196c42d418d8d2e 0x22ec41181a90a96 0x1a5c4fe808b031a) (w 0x152c0c5418d8ae2 0xf5c0688571031a 0x34606b82cf0086 0x35e48e865b1e11)) (q (w 0x388c1e940d181a2 0xd0c026832b0602 0x1c603880d68317 0x1e4424e81430c51) (w 0x165c2a58b551822 0x62e0c580710a96 0x1bec1978c3b00e1 0xa3c0c5896f07b2)))) (q (q (q (w 0x63653383968317 0x1c4044818b01a2 0x134401980d680e3 0x221c6f0408980e2) (w 0x80459f40d18462 0x21e04384d081af 0x2d61ec83a30169 0x333c0c5c65b11e5)) (q (w 0x388c10e8dd711f6 0x81601883470686 0xaa4045840d1051 0x89607e82f5067a) (w 0x89432d8cd311e5 0x23ec13d8de30aba 0xf5c2608905100a 0x81c1678ddd0ae2))) (q (q (w 0x89645882050062 0x23ec76586350885 0x89401882191876 0xcac36a867684a3) (w 0xb546a2828d9756 0xc41a080df14ce 0x149424f818a853b 0xaae1e281850322)) (q (w 0x1ae415581630315 0xf741eb88fb0df6 0x299c1128251053a 0x20aa102c2050062) (w 0x296441642259bb6 0x2792128c92112b6 0xf641ee86b90502 0xa761a08663162e))))) (q (q (q (q (w 0x23d2155c3231601 0x814158c4d10066 0xed417083d6840b 0x3b2c31e8ae285df) (w 0x1bec1ec42fb9bba 0x81479c82b085ff 0x81403882b0840b 0x16e417e829e840b)) (q (w 0xc438b82fa85fb 0x8141d180431bc6 0x7441a042fb8562 0x299c1588e690306) (w 0x81402182fb0062 0x5fe0bf834083a3 0x2b7c47d84d30315 0x2bbc0c183431aee))) (q (q (w 0x33bc0bf8a0114ce 0x1a620c5c20503a2 0x62e102818b0086 0xd0c0c585d303c5) (w 0x5fc67781831d2e 0x7441028a6715de 0x62e10280430062 0x35e1848f3901ad)) (q (w 0x1aec4798c0d180d 0x35c76588fb0cb6 0x35dc56f8f39060a 0x242a06bc3090d32) (w 0x9ec2c74027804e 0x163c0f941d18222 0x3c5c56f41e39d22 0x2408880e103a2)))) (q (q (q (w 0x16f42f640e195d2 0x5c4070885083a3 0x95c2f642058d32 0x81454081f31626) (w 0x3a4c34c80d701c2 0xfa431d8e4a81af 0xfcc5f68ac8840b 0xbee10d817e8563)) (q (w 0x31c062803903c1 0xc062b6872a818f 0x7a183c55d19a5 0x70c49343118fa2) (w 0x17ac52f432391ba 0xd2e2a586648673 0xc121adc6310c3d 0x6c43ec43058bd2))) (q (q (w 0x4c600281308363 0x78a1b6c5e71bf5 0xfc410241e3964a 0xdc61f38aa6840b) (w 0x2c209cc0090271 0x2d414e40b18402 0xe363f2891a853b 0x7521c9c5051781)) (q (w 0xfa425941d58382 0xe7e0f58bde872f 0x2cba1d8c207097d 0x14ec13a43c388f6) (w 0x173c4d4813284eb 0x1612127c24f0bd2 0xfac1b843ef8cc6 0xfae004879a86e3)))))) (q (q (q (q (q (w 0xd5a1e1c0930785 0x25b40d4435785aa 0x8ca047c08f0572 0x26426843f18a0a) (w 0x10365f0893a880f 0xe2a209c42d0355 0xc6018854b00e2 0xd0c1a080fd16e1)) (q (w 0xe8c50584a88717 0x80c0688030884b 0x6360c6803081a3 0x10b61ee8ee301a2) (w 0x142a223ca5b1079 0xd1c0a1842302c6 0x15743778ed71926 0x378c0c680cf0432))) (q (q (w 0xc43318ceb1bba 0x58e0b188b6889b 0x17b40b185a516a1 0x1bbc76b86990846) (w 0xc43318ceb1bc2 0xf5c44c8d7882c7 0xed46ee82ef1bc2 0xc40bf82070402)) (q (w 0x1bbc0a1816285df 0x10b41a38de1031a 0x58e018817f05de 0xe7c37a82f70d41) (w 0xd9c0f580590492 0x170c1eb837f06d2 0xacc16482c30aca 0x27445368d130be2)))) (q (q (q (w 0x290436d86df07fe 0x11ec5908b690292 0x1660c583c30122 0x2bfc1eb839d0319) (w 0x6346ee85c88293 0xc444380d10e4e 0xcc30985ac81a3 0x16e404484d102c6)) (q (w 0x36ac044844d0062 0x3440b1c3dd0b72 0xa140bb8b6a81a3 0x23940c68bcb1d22) (w 0x8c434c82a305fa 0x3440bf83a30086 0xc43318ceb02c6 0x15742d889c681a3))) (q (q (w 0x2e2c5a286990686 0x86c35188590616 0xc406880890406 0x375c2718d3482c7) (w 0x2cfc017833d031e 0xc461d808902c6 0x3442688033123a 0xd1c7818cc882c7)) (q (w 0xcc48e81630682 0x1c46f1416389a2 0x33c146417782c6 0xd040b180d10982) (w 0xf5a0c7c03102fe 0x387c0bb8d411a8e 0x38ec0bf866319d6 0x11140188163031e))))) (q (q (q (q (w 0x5de1a0834701be 0x11dc0c7c5c317c9 0x1d6c3be88470ebe 0x6bc5a2885913aa) (w 0x6342b88e6913ae 0x344018818b1c76 0x15740bb821d0432 0x3acc2cb424982c6)) (q (w 0x34412486c103e2 0x58c0bb821d0062 0x1c60b180711bc6 0x3b145f68da519e9) (w 0x19ec21c834b0716 0x256c37f857d0cee 0x198c6758de309a2 0x248471980710062))) (q (q (w 0x58e0c587bb0122 0x1640bbc15704a9 0x241c06889270afa 0x8aa02cc9210cb6) (w 0x333c56d833d1a8a 0x2fb424f8ec519a6 0x161c44080590cf6 0x38ec0b1855d123e)) (q (w 0x20b432d89070886 0x249c3dd88b5123a 0xc43318ceb1242 0x1c4004800301a2) (w 0x150461740598316 0x26cc6a2811b07e6 0x334c6228ccf1ae2 0x198c6758e3b093e)))) (q (q (q (w 0x1c400480030062 0x4ac3c041638aba 0xf5c1598aad18ca 0x203c79d83af0fd2) (w 0x110c4a2818f0b86 0x2a3401881630982 0x34402c803309a2 0x3702095c18b0122)) (q (w 0x6341ee821903b2 0x15c42cb8e3b0842 0xc44a2818f101e 0x134403880090006) (w 0x1a8a115c0d10066 0xd0c1a3832b1402 0x15c427281230cf2 0x170c40380af06c6))) (q (q (w 0x8ac32d8917031e 0x2400180310256 0xcc2688a8d00e2 0x62c04880d100b2) (w 0x243c0b18442815f 0x1344057893d0cb6 0x13446f180590066 0x58a057c0590066)) (q (w 0x24fc68684431546 0x16401984d1015e 0x196c0b187b8815f 0x16401984d10886) (w 0xcc2688de30f82 0x20aa057c0af00b2 0x110c32d8aa302c6 0x2bc419803309a2)))))))) (q (q (q (q (q (q (q (w 0x15f444240af80b2 0x139451a867b0eee 0xc40c58ca11a62 0x149c4e787fe8257) (w 0x1d520b1c52d0a6e 0x58c2aa822316ae 0x22f42e1812b0856 0x1ec441180911bc6)) (q (w 0x134405788bf118a 0x62c02c8033151a 0x1c400180d10062 0x3f457440598112) (w 0xcc68786a304a2 0x83c06884d114e2 0xc402c817f1876 0x864736818c815f))) (q (q (w 0x1640bf80af1cd2 0x30fc2f640598062 0x87c10186a30d32 0x5fc038800301a2) (w 0x522021c0310086 0x5fc021821905b6 0x142a021c0590062 0x10744af897f0696)) (q (w 0x15dc33d8049018a 0x63431982a500ea 0x86419784c10baa 0x3443318ceb1876) (w 0x1c404d80430006 0xb6c1ee81dd07ae 0xf1203ac0590062 0x1d437d82a9049a)))) (q (q (q (w 0x26c1eb83dd03b6 0x16403880d105b6 0xaac40440758086 0xbd407e81db105a) (w 0xc41a08347053a 0x80439b40af916a 0x2bc10f8b1b0406 0x1d42688033124e)) (q (w 0xc06880590086 0xcbc2ea404380e2 0x2c6c15182a10462 0xc3318ceb1876) (w 0x97c282890680b3 0x2a54019891d0cb6 0xbfc6a2818d09a2 0xa0402c8341053a))) (q (q (w 0x10c0d783d907ba 0x24018866319d6 0xa7c307404380e2 0x2bbc1f3841f0bc6) (w 0x189202cc0310086 0xf5c6ad8c051aee 0x134c41685890566 0x19dc25c80590a16)) (q (w 0xa3c56b8c1b0286 0x2245da8e970316 0x2d40d7817f041e 0x33bc0c1834301fa) (w 0x198c675804315de 0x393c51640718062 0x198c67585e905ba 0x1d6018817f0086))))) (q (q (q (q (w 0x1d4268803300e1 0x1d65da804280e3 0x157428584d30c49 0x2cfc750820100b2) (w 0x19ec71884b90286 0xd0c0158c1b0cee 0xf741eb804315de 0x192445a402b8062)) (q (w 0xac17a891f105a 0xf5c1bf828f0316 0x1d4038820f0066 0x2245da402b8112) (w 0x27942d640598086 0xba41478663053e 0xc4015804305c6 0xba44f2402b8066))) (q (q (w 0x10c018866305c6 0x1b846ec882c80eb 0xdfc0d781ed0e26 0xbd403a83d707ba) (w 0x22d41a380fd0682 0x62c019802b00e2 0x247a015c0330b5a 0x224019802b176a)) (q (w 0x2d1c221402b8086 0xc402c855d123a 0x29041c98e268067 0x1eec41681df02ba) (w 0x11b405b801d1b36 0x27f414488090c16 0x364c019818d0ae2 0x62c45a891d00b2)))) (q (q (q (w 0x6bc51685e915de 0xac26882dd07ba 0xce018804300e2 0x57402cc53703a9) (w 0x245c41587b9100e 0x1f0402c880e80eb 0x1664a28a631066 0x16432d80751165)) (q (w 0x746cd81df0726 0x27f4144860b016e 0x2bbc0c582010ae2 0xb741ee8a2d0bd2) (w 0xc4038802b09a2 0x1d7a00ec0430066 0x201a02cc9d51a56 0x16475989171a56))) (q (q (w 0x8940d589630ea6 0xb741ee81af15de 0xcc021802b09a2 0xd0c07e8e1f0116) (w 0x378c2f140338062 0xcc261850b07da 0x77c04d80b70c16 0x162c33c84e50286)) (q (w 0x134718832f0686 0x2bbc04485e9078a 0x134416e83dd145a 0x10c01880710056) (w 0xd5c0c64033803a 0x387c0198baf075e 0xac2688a2d0bd2 0x312019c01d0086)))))) (q (q (q (q (q (w 0xf2402f8bed0912 0x1646f1826480b3 0x19e40a1804903be 0x1341d7832f0686) (w 0xab452e821d125a 0x33ac00e8033055e 0x28b42f480890cc6 0xac26882dd07ba)) (q (w 0x76018804300e2 0x23ea015ccfd0f4d 0x196c45d87c114f2 0x73c2a58053009e) (w 0x34b407580150ace 0x8246d286330d32 0xa04305827b06fe 0x81c2e484d10512))) (q (q (w 0xc600e8201167e 0x187c64984cf0701 0xd9414884668067 0x1c8c3578a3517f2) (w 0x23ec2ab875d0ea6 0x196c4a2891d1176 0x6bc28f81988087 0x13f425d81810086)) (q (w 0x16ec215897f1986 0x11b407580330aba 0x1a6427284d1003a 0x9ec1bf820912be) (w 0xa0430582f5050e 0x81c2e483c10512 0x19e400e8201167e 0x362018c58b0062)))) (q (q (q (w 0xc434c8201163e 0x118c51283f28063 0x85a019c42b17b6 0x290c23582b707fa) (w 0x1c4439f89dd133a 0x1d84379807d03da 0x1dac01985a3041a 0x23ec0f682450e22)) (q (w 0x13c32d88d31176 0x184400e833500a6 0x1c441068ce48087 0x1bb40f682450e4a) (w 0x184445d893d0066 0xd1c08f82148067 0x31411686b103ae 0xa1c140808b1a1e))) (q (q (w 0x1c442bc8ce48093 0x1360f682451486 0x273a027c18504a9 0x95424f8673005a) (w 0x16600e83c11a5e 0x6ac41e802b1049 0x13c41f9402b84be 0x31458180a70322)) (q (w 0x47c08d82150056 0x1b8438d834701fa 0x1c4c386820f0856 0x1640f68a43009a) (w 0x1246bb8c450502 0xf0402184c30066 0x17f458f84d1003a 0x162c01886970bce))))) (q (q (q (q (w 0xa241008b3f05ea 0x198c104837f050e 0x1ac41a3402b866a 0xce58180cb0236) (w 0xcc3e18177011d 0x247c02788350386 0xa1c140837f11aa 0x80458f83c109a2)) (q (w 0xf04021802b003a 0x82400e8b1f09a2 0xbd4144828706fe 0x1a5c2c58201167e) (w 0xae01885fd0bce 0x110c46989bb0f81 0x3140d984d11a1e 0x83c358821f1c3e))) (q (q (w 0xac2e4817f0752 0x81c00e80310bfa 0x804143828106fe 0x8244bf8c948057) (w 0x1a5c33d84b90c1e 0x186c14482810c12 0xac7508b3f0cee 0x3b5a015c201040e)) (q (w 0xac1d585c91ec2 0xa241048201040e 0x247469e88fa8057 0x7432d8d1d11a6) (w 0x133c02989a10063 0x159c2dd855d0c3e 0x9ec104801d12fe 0x182433984e508da)))) (q (q (q (w 0xa042f4860b1e72 0x26c42f40338512 0xcc2588d9b0c46 0x1824339808b0c16) (w 0x87414482810bd2 0xac13d81331ab2 0x159c05040338502 0x12619e86248087)) (q (w 0x87433c86330085 0x12602484de8087 0x3ce402484d70c01 0x294447d40498cf2) (w 0x196c01884c50dbe 0xd0c07e8d1b0356 0x12402985291bae 0xfcc4d0855d0f56))) (q (q (w 0x42402b824f00ce 0x19e431989a70086 0x2e7c104801d0066 0x4cc0458d59043a) (w 0x17a4305846d04f6 0xc614082890056 0x3aa40fb8c6d15bd 0xc418481270686)) (q (w 0x9ec6ac821d0bd2 0xac213802b0502 0xc635a819a8057 0xce251830d0c49) (w 0x97a021caa51289 0xa243c94049802a 0x1365178f551692 0x2542027c15911b5))))))) (q (q (q (q (q (q (w 0x15e45288d706a2 0x166448865d1175 0x6bc37c87eb0091 0x3d541448b488093) (w 0x167462d846680e3 0x1f616887be80eb 0x2afa044c1151461 0x287441b40a189fe)) (q (w 0x2d608a80e8815f 0x16fa05bc3871399 0x1112068c5b70602 0x120a06cca470dee) (w 0x235a029c053003a 0x10e45dd40e993da 0x4ae23b88be81d7 0x4ce31a8b471a41))) (q (q (w 0x18920a1c3190d51 0x149466480dd03ee 0x127c016843909ba 0x188a0a4c54b0696) (w 0x56631c89f70b4e 0x3994006886913c1 0x5640058793000e 0x155c2398f2482b3)) (q (w 0x2bdc4cd41638aa6 0x13fc5f684b9082e 0x334c2ae81490866 0x1ac0ab836705ea) (w 0x24ac1a5852517aa 0x8ca0bbc49f0a96 0x2bdc0fa899b17da 0x3ba456d843901be)))) (q (q (q (w 0xbd41b381571556 0x189c30f86230aba 0x127c0bb852d0d06 0x1e5c4e8892b0a96) (w 0x1f3c1ae883a82ef 0x60e207826e8303 0x14a0c2c2d9062d 0x62e27284eb0466)) (q (w 0x1eda0c6c0f109f1 0x73e3d787c1028e 0x24e04982bd028d 0xf342aa81830aa5) (w 0x1b4c38d8753079e 0x51e1c286db12c6 0x60e002854b1ad9 0x76e2a5849f1725))) (q (q (w 0x10020efc9a318e5 0xe7464f41ed95ce 0x8564438daa841b 0x203a111c23b189d) (w 0x1f12112c9450732 0x10fc41b422b8676 0xbe01780be845b 0x3812016ca7b0059)) (q (w 0x20ca05fc9891386 0x2f6a11dc65d036e 0x127c495854b1ae2 0x197411d891c8493) (w 0xfa45ce85488477 0x2aa42ae8b3307ce 0x946124849f0a96 0x5de5af81770ea9))))) (q (q (q (q (w 0x166c48e89450aa6 0x203c11d825109ca 0x197449583610492 0x197c241852d1336) (w 0x8ee32c8001066a 0x332c31280df0305 0x9245ac855c8493 0xd8432c80010a96)) (q (w 0x197c241892b17da 0x197419a899b0476 0x9240a4855c84a3 0x197c241849f04a2) (w 0xcd41b086590002 0x295c599423b8476 0x15040bb854e84a3 0x10cc4a2834b0a5a))) (q (q (w 0x24ac2728bed0b36 0x345432e88fb08ee 0x127c124855d0476 0x196400083611336) (w 0x5de19a865f0906 0x2aac6cf842b1611 0x1cbc08a81670a62 0xf9c51d854901d6)) (q (w 0x2ccc3ea83f50a5a 0x2b344b982330292 0x92423b855d02ee 0x34541b0854b11f6) (w 0x120c24f899b0476 0x196400083350cbe 0x266c587865d123a 0x419a865f0906)))) (q (q (q (w 0x9dc48e41778cb2 0x9262a18e7c8477 0x1494215852d16b9 0x3d2c29042658a56) (w 0x21b44b1842b0ea6 0x99613281570352 0x2c72137c9970d29 0x47442542779586)) (q (w 0x34ba08ec01d023e 0x2d3c1f9428781da 0x334c000428d97da 0x194437c87d28523) (w 0x1ddc3a983e4853b 0xa8673787ae853f 0xa8e28b861b1541 0x109410686391afd))) (q (q (w 0x36ac16e82d5059e 0x742418d630746 0x746b18482841b 0x1f240e08924854b) (w 0x319441b42ab9076 0xa146bc8998855b 0xa941d1801d1b56 0x8565778214850b)) (q (w 0x10946d582e718b1 0x18f41d183d9050a 0x29dc1bc42a596a6 0x36ac17383a307b2) (w 0xa141528bfd084a 0x248404988f4855f 0x220448e889b0f76 0x16bc2944093813e)))))) (q (q (q (q (q (w 0x39c1b9800904c6 0x2ff460082af1972 0x8541528aa116d6 0xa1410683a3003a) (w 0x1a62073c01d1332 0x856073820d002a 0x10a42728afd0559 0x187c0e7863707e6)) (q (w 0x27c2488d0f0126 0x170426885a50ba2 0x55c505848316da 0x1a7c30c81d0839f) (w 0xacc0e78b6b0d22 0x8e410a8015035e 0xddc15182f3046e 0x834619801d1802))) (q (q (w 0xa141ec81dd1b56 0x1eda0e7c0e70746 0x12d447a88ff053e 0x6a436f89630e7e) (w 0x373404641d1813e 0x74441b882d1052 0x120c0e783f51a1e 0x6bc159801d09a2)) (q (w 0x774179823902ae 0x36ac10683a307b2 0x15420e7c28501ce 0x14b413e875d1b9a) (w 0x27c6878093197e 0x1a43a085a916d6 0xbcc11c81cf047e 0x83400e84d10906)))) (q (q (q (w 0x7740d78dab0566 0x39c1d1828507b2 0xe9a034c21502ae 0x17ec21287f906e6) (w 0x1a41d182e90bce 0x8341428dab042a 0x2744ba829e80d3 0x43c68782828127)) (q (w 0x25d427a409d8f5e 0x1e9c41b882d053e 0x2720e7cbcb047e 0x8fc268801d0126) (w 0x43c14140939796 0x7404988a50456 0x24e5e5823f09a2 0x226c3dd810f05bd))) (q (q (w 0x134400e81cf0126 0x24e5e5823f0566 0xfe41958dbb04d5 0x2f2c50b809313c6) (w 0x6bc0ee801500d2 0xa140738dab07b2 0x120c1d18a0b041a 0x18940004069803a)) (q (w 0x42ae8a2e8127 0xe2417c8366813b 0x299c5f686ea81cf 0x60e0c18000821f) (w 0x152c0e7cb7d1195 0x194419b829c83a3 0x71e0d781c704be 0x2dba106c2d31c8d))))) (q (q (q (q (w 0x20ea10ac4791396 0x127c000422b9ba2 0x9ae308831284c7 0x213ec6350001) (w 0x188c00042858c3e 0xa7e3088642853b 0x2151c9a30001 0x18c400042a58c32)) (q (w 0xabe31b8000855b 0x215ec49d0001 0x184418a42c3894a 0xb3e18480008593) (w 0x216ac6330001 0xc2c00042d9861a 0xb76500800085b7 0x157a16fcaab0001))) (q (q (w 0x2b7c00042e38c22 0xbce569800085df 0x217bcb5b0001 0x27a400042f99692) (w 0xbfe5aa800085fb 0x2180cba30001 0x25cc000430990ca 0xc362cd80008617)) (q (w 0x2189cad90001 0x2c7c00043159822 0xcde62380008657 0x219dcc930001) (w 0x3354000434199b2 0xd5e682800086a3 0x33e21aec61119bd 0x304c00043638c22)))) (q (q (q (w 0xe06652800086f3 0x21c4cd490001 0x34bc00042338466 0xe4e74980008717) (w 0x21ccce910001 0x35e4000439d97b2 0xed63088ec0874f 0x21e0ced70001)) (q (w 0x2d4400043c39d8a 0x95612a8000878b 0x21e4ceed0001 0x184474643e59dd2) (w 0xfe67aa800087db 0x21ffc6ef0001 0x32c4000440f968e 0x107e4dc8000883b))) (q (q (w 0xf4a210c6110b2d 0x18445c643d38c22 0x109e45b8000884b 0x2067c611019d) (w 0x1e8c000442995d2 0x10fe5a28000885b 0x21f5c3eb0001 0x184412944438ac2)) (q (w 0x396072800084a7 0x2226ca250001 0x2ca4000434b8696 0x119e443800088c7) (w 0x223dca810001 0x223c000435b86b6 0x123e3088e6a8913 0x212cc2590001))))))))) (q (q (q (q (q (q (q (q (w 0xc1400044918f22 0x35e06b8000860b 0x20f1c1e30001 0xfc40004307860e) (w 0x386070800087e3 0x2013c0270001 0x1c400044939886 0x127640f800080e3)) (q (w 0x20a4c1490001 0x13400041338266 0x62e0c58000809b 0x2075c0eb0001) (w 0x56400040338066 0x77e0ef800082b3 0x224fcc3f0001 0xb400044a3959a))) (q (q (w 0x12965878000805b 0x20edc1db0001 0xa340004287850e 0xe04583837a8003) (w 0xe061318d6e851b 0x12a616b82d10015 0x1a5434985d70c81 0x80c393420b8416)) (q (w 0x12ce23b8b0a8963 0x2ae40a48ac50919 0xd2c1e48263089e 0x12d665187d6891b) (w 0x1ff441081b71135 0x12e66ff87ae896f 0x55427f8bef1331 0x224a25dc1af113e)))) (q (q (q (w 0x13066fe84bf863e 0x20425d84cf81ea 0x12dc0d780c30192 0x64c1ea84be8977) (w 0x224a269c4b7035e 0x6bc26ac31f07ba 0xebc6fe40bd817a 0x257c01484bf09af)) (q (w 0x12dc0d7889f02aa 0x12ec05e80c1099e 0x1352014c4b7035e 0x2e60d780290172) (w 0x6bc06584d70f0d 0x2cc1ee40bd896e 0x37418f8893017a 0x52c01280b91086))) (q (q (w 0xb7a059c029035e 0x19c03181251306 0x52c01280b30012 0x32a012c029035e) (w 0x9405c81af09a6 0x12dc01280f50982 0xa614083be804b 0xfc25b8cab097d)) (q (w 0x2f6c25b40b3804a 0x2e60128041113e 0x6bc07a8dfd07a9 0x2ec1ea40bd896e) (w 0x224c05e80b90342 0x6bc01280b3063e 0xa72012c4b9096e 0x9425a40b385ea))))) (q (q (q (q (w 0x224c07c8bf6804b 0x170405b40b9804a 0x1e5c34040bb8566 0x122c60a40bd8e3a) (w 0x3e62a584d88197 0x29d218fc58b0195 0x1764104831f0a8a 0x21640e0800e8413)) (q (w 0xefe08c8858801f 0x122e454864f1141 0xa4407280df07c9 0x2fb44cd40df8682) (w 0x98c56d889f01cb 0x3e1406243418a96 0x11dc23c88a50f5e 0x2c242aa44b5913e))) (q (q (w 0x18444d8025096a 0xfd420d889700ce 0xd04119830b1086 0xfcc296842b0792) (w 0xbcc29282df15b6 0xb641a882630a96 0x227c2ae80df0522 0x98c1ad899a85e7)) (q (w 0x22ac59a8d2a8683 0x1ff40ab88210682 0x3f40128dc30a4a 0x1394131854b09c6) (w 0x227c06f830b1136 0x210c74182f28683 0x152c56d8bed0466 0x37c14882d904c6)))) (q (q (q (w 0x37f40f042f3913e 0x8c15080c3018a 0x6a407e808b09c6 0x258c4108025034e) (w 0xfc427285530ea6 0xde422b845f0466 0x55c0b681710a92 0x152c01282f705e6)) (q (w 0x227c06f835104c6 0x3caa22fc3090a5a 0x14fc3ae8ab1130a 0x139444d845f0aa6) (w 0x5c41bc88210466 0x37c131854b004a 0x122a22fc52d113e 0x55c22f42f385e6))) (q (q (w 0x12d458542f385e6 0xfcc44b889b08aa 0x8c272833b12fe 0xde40ed82330806) (w 0xd04215817107ea 0x37c179834b0a4a 0x227c012829106a2 0x392179c2630a96)) (q (w 0xbcc44f855d0866 0xcee119834b01cb 0x3742718ccd0945 0x1494035833b1086) (w 0xcee131854b0696 0x2edc1b386270165 0x22ac0128891071e 0x21d4361855c8167)))))) (q (q (q (q (q (w 0xfd40468c7b0542 0x21dc4108897004a 0x7dc4108aaf179e 0x55c059833702e2) (w 0x14ec61e87fd05be 0xbcc131854b17b6 0x1d7435784770a5a 0x227c19d889b1c0a)) (q (w 0x23601284e5112e 0x229404685010915 0x14fc05987fc811b 0x69c07e8ab10a82) (w 0x98c2a581571042 0x154c3ae86af130a 0x1394012889f1136 0x22aa059c33b0a5a))) (q (q (w 0x1ebc2a18ba10172 0x945808ae10ffa 0x2fb427f88210a5a 0xb7c56d80fd0856) (w 0x2244059825507ca 0x1c8c4af82630a96 0x226c2a9875d130a 0x14b42728025113e)) (q (w 0x2346bb88970676 0x2aec43a40b385e6 0x76c55787af18f6 0x55c0fb81d50352) (w 0x39416f833716c6 0x2346bb80b31042 0xbcc131854b112e 0x226c2a9875d130a)))) (q (q (q (w 0xcec29684e5004a 0x26d41de889a811b 0x1e5c3a98c771156 0x2c042e086db12c6) (w 0x224441087fd0b76 0x210c74180eb0786 0x14b4012851901ba 0x128c07e82330676)) (q (w 0x23412887d5112e 0x2e62059c2630a96 0x11bc04b80950d4e 0x1d4c232846b0aa6) (w 0x2e636f89630e7e 0x154c6cf84f30159 0x2b63a987950aaa 0x25744cd8d071149))) (q (q (w 0x150c45580ad146a 0x77c4488b010ffa 0x227405c8dd910ea 0x14b401288951082) (w 0x166407e83f50676 0x1014204889704a2 0x3342d5842b0616 0x7dc41081150fae)) (q (w 0x332414e862705e6 0x128c05982df0872 0x98c04682330a96 0x2b6179855d1136) (w 0x21d44108ef11135 0x2b46bb80ed114a 0x23425180fd112e 0x152c179833b0a5a))))) (q (q (q (q (w 0x2f444de408d804a 0x2b62e583c5055a 0x29b444285c30b8d 0x2ce3aa87970eae) (w 0x1f2c70781cb0aa9 0xec0a540b9924e 0x3365338a8e8077 0xf6a072c52d1b3d)) (q (w 0x73442c41cb8742 0x1840358198839b 0x6660eb8b8e80d7 0x7a007c00f0e59) (w 0x162035c1af00d6 0x63c46e405982ee 0x233446a88d7115a 0x1d1426641779002))) (q (q (w 0x76452a41d78aae 0x5ac06684ff00f6 0xc0908125027e 0x8dc1ee407b803a) (w 0xc09081d9027f 0x3345a141df803a 0x150c14f8332846f 0x741ae830b0592)) (q (w 0x106c634867b05be 0x65c023822307d2 0x2c03981d90336 0x8dc0cb807900be) (w 0x4840ec812503be 0x33403d801d0006 0xc09081d902aa 0x482023c07b003a)))) (q (q (q (w 0x17e00e800315ea 0x7411c89b71335 0x8f42c8899a80f3 0xc00e822100f2) (w 0x9840374079846e 0x1e41f98d99086a 0xe841d980a3002a 0x7640928dd3019a)) (q (w 0xc09080f7027a 0x64c0ca8237003a 0x8dc58b804700be 0xc09081d900be) (w 0x26da023c16b003a 0x4640fe405f8b1a 0x3345f68d8480df 0x1ee06683f280f3))) (q (q (w 0x14ea051c0cd09fd 0x33453e4125819a 0x36066800c827b 0x1a005c0cd0015) (w 0x3345f64007819a 0x6560668b7e8327 0xc4a0ecc0cd0619 0x3345ed41df819a)) (q (w 0x8de0668bee8443 0x260211cc0cd0a89 0x3346a2423d819a 0xa7e0668e6684c3) (w 0x2ac2164c0cd1d2d 0x3341f242f3819a 0xc4e066892c861b 0x30aa199c0cd0d99))))))) (q (q (q (q (q (q (w 0x3344ec4337819a 0xd0606684428677 0x2aca1aec0cd1f09 0x3342b343bd819a) (w 0xa4e0668292878b 0x9d2113c0cd044d 0x3345d34275819a 0x516066814487b7)) (q (w 0x1272158c0cd0561 0x33402643e5819a 0xfa60668f7e809b 0x9da0acc0cd02b1) (w 0x3340004277819a 0xfce06684a88003 0x282201c0cd0919 0x33406f40a1819a))) (q (q (w 0x2b606680ac81bf 0x81c066c2c902fd 0x8840b3819a8593 0x110e32e88e6880b) (w 0x239a22fc2bd0925 0x200a232c8e10cb6 0x3ac41388af04e6 0x333c38c80fd093e)) (q (w 0x4c4131854b11c6 0x12ca235c443112a 0xfc427287dd03a6 0x231c1f083df0466) (w 0x238c2218895003a 0x23c20e9c8eb08ca 0x23a42ae8af106b6 0x119413183e308d6)))) (q (q (q (w 0x1cf454d8743130a 0x23ac1f088e312ba 0xffa0e9c1d307be 0x193c47343e383b2) (w 0x74e46f81d311de 0x264235ce8710f5 0x18c0ea87b510e2 0x74c1f083df02ae)) (q (w 0x7446388270386 0x7564718443112a 0x8543da805b08d5 0xc3416f80fd00ce) (w 0xf7c41381c303aa 0x225400e88c707c2 0xf0c0e988e30886 0x2efc09b41d591be))) (q (q (w 0x75429689b31b32 0x756131854b0012 0x239c0c9864f11dd 0x8561a581490866) (w 0x11543da835d0189 0xd443c58023089e 0x138c46f843b0522 0x8cc08f855d09ca)) (q (w 0x238c221889503b6 0xd2c0e9882703aa 0x152c131852502ae 0xb6c75941d3842a) (w 0x22540e98719042b 0x22520e9c1d50886 0x5ca1efc443042a 0xc3417e82f30a82))))) (q (q (q (q (w 0x225438c8aaf023e 0x754131854b0886 0x74e23283df03a6 0x3d3a0eac5cf1ae9) (w 0x195447342fd870a 0xbec18941d383a6 0x152455c43df8592 0x74c07f8e7a87c3)) (q (w 0x10ee4b881a881ff 0x101a221c1bd124d 0x22c428872d19ba 0x3ce24d80f2889f) (w 0x109a232cae5034d 0x110c41e44278aba 0xeae1d5837a8887 0xa7211dc23b1219))) (q (q (w 0xb8c16d807b05aa 0x8740f88603173e 0x83416984330a36 0x80412781d51b1e) (w 0x14a0eac6970b9e 0x2322106c54b03ce 0xd0c00e82f505fa 0x9cc5a080fd112e)) (q (w 0x279a127c9850d5e 0x155c2aa84e505e2 0xe3c5c38682853b 0x13942a682f10172) (w 0xbc462e823685ab 0x34ac2a989050a5a 0x1a5c14e846d05aa 0x195c1ff429d900a)))) (q (q (q (w 0x155427289e705ab 0x1e7c14e809f0aae 0x2014692824f0eba 0x152c02988291162) (w 0x93e51e820d0366 0x111c29b83531c39 0xb542628469053b 0x27c2ab855509ca)) (q (w 0x155a178c7430366 0x5041a9c7431772 0x2f9c11b4141853a 0x50432b82ad07fe) (w 0x93c17881b30a5a 0x152c029820d147a 0x41c1698f7c8283 0x41e603869710fa))) (q (q (w 0x1a0c18d86570c5d 0x41c05c838f002e 0x1ea43de87290f0a 0x11e423787b10f4e) (w 0x13a4273846d1c22 0x5042a9855509ca 0x152c029879f05e2 0x198c10680150366)) (q (w 0x2e60e9824f147a 0x2d0407e83430541 0x5741398a1b05ea 0x1e9c3d487bd002e) (w 0x384423c8e0f0f62 0x7b42ab401783a6 0x1ffc3fb81a902c2 0x14dc70e85331016)))))) (q (q (q (q (q (w 0x5c2aa829d0276 0x8340d9854b00a6 0x74c05c8985049e 0x155c27282d48173) (w 0x8340d9854b00a6 0x317209dc0b9147a 0x41c2848237024a 0x11b45468479020f)) (q (w 0x5434b80b90276 0x2e61278a3d041a 0x2a3423c8107002d 0x152c029869708da) (w 0x28f410680150366 0x2e43ae8985049e 0x1ecc17a82fc802f 0x3f4150801d0686))) (q (q (w 0x5741398a1b1682 0x41e3d887a70f4a 0x347404885931641 0x5c3a98a35049e) (w 0x1d744c286af020e 0x14c0d9820d0172 0xd7c3fa40178a96 0x2dbc50d8ed88173)) (q (w 0x196c4bd41078122 0x6cc2a580530277 0x13b42ab4141802e 0x20a44fd87ce83db) (w 0x746b0420d905a 0x34440f6891c849f 0x5f214ec0530122 0x2ac15f82c501de)))) (q (q (q (w 0x1b4c1c281c91912 0x74c4b1871b0db6 0x2ac12788cc8157 0x215c48c88b502ba) (w 0xa7423c847508e2 0x1d4c36f873f00a6 0x11e41a940ef92c6 0x261404880ef0fc6)) (q (w 0x5044b18753041a 0x152c02981b3002e 0x2ac57788c881df 0x34ac23f8485120a) (w 0x22c469281ed151a 0x336c3ef88f7109e 0x152c02980ef11ea 0x258c3a980170366))) (q (q (w 0x7b43e640ab8282 0x1d4c05588091c22 0x152c029814112c6 0x281a055c0170366) (w 0x14c0d980ab03da 0x11e434640ef8a96 0x152c05580ef140e 0x2e40838a0e81df)) (q (w 0x14c3ae898511a2 0x152c00b80ab0366 0x1f8c6b987de8173 0x2ac27780b901de) (w 0x368400b81b30a96 0x20a00bc54b00a6 0x1e24041c3cf06b2 0x14d41c281b51912))))) (q (q (q (q (w 0x2bbc430892911a6 0x20a055c94503a6 0x24fa041c1b51912 0x11cc23b865b0156) (w 0x1d4c69585530e36 0x2ae2a5805312c6 0x2e60c482131079 0x34ac05c80ab0f05)) (q (w 0x152c02989630ea6 0x208c2ac8adc8157 0x2e5441240ef80a6 0x17040c382b305da) (w 0xe3c3aa879718ee 0x6c405c85371a56 0x14c055838d01de 0x5e23b80170a96))) (q (q (w 0x14c00b865b101d 0x196c3f440178a96 0x152c02980170157 0x1d744c2813a802f) (w 0x152c02980170aae 0x19ec11a817e802f 0x3be0e983f68173 0xde4148843f137d)) (q (w 0x10b40fa41078546 0x41c029808d0522 0x41e32d86550cba 0x454282854b1445) (w 0x20dc0db89208277 0x3741a141419026 0xd0206ecd1501c6 0x3746868d1516ea)))) (q (q (q (w 0xf3411480d481bb 0x35639186af079e 0xbca071c54b0701 0x274c17e417d822a) (w 0x38434c418784e6 0x6260e9824281c3 0x1ca20d8c1d30a71 0x74c39841b583a6)) (q (w 0x8360e98c808393 0xb32109c1d31e49 0x74c6f3424383a6 0x6e0e9801a849f) (w 0x82139c1d31731 0x74c009402183a6 0xa760e984008027 0x51a0b1c1d302c5))) (q (q (w 0x5b423d414783a6 0x55c4b181a883a7 0x3743ad42a18e36 0x28141e1837c857f) (w 0xe5c2a442c5857e 0x149456d8bcb059b 0x11c1318a050786 0x152c16282bf05b2)) (q (w 0xb56502830c858b 0x115c1fd42c5858a 0x1f140ee84870696 0x76c05189210f16) (w 0x8c47f823309ca 0x7762a5826309c6 0x76434982af082d 0x154c4a9852d0746)))))))) (q (q (q (q (q (q (w 0x1394131854b1a56 0x1d4c49082c50466 0x7743f68c1f12c6 0x776162801d114a) (w 0x34ac4a981d90815 0x69c4b187531242 0x50427281dd01fa 0x7445288130466)) (q (w 0x20dc0b68157058a 0x46403c845a8283 0x504131830d15b6 0x152c00e82c5000a) (w 0x26bc02881a6800b 0x1c8c4c286cb0026 0x1fb42a98a910eba 0x4642968079114a))) (q (q (w 0x149456d80fd023e 0x152c433892f061a 0x8cc27280dd04c6 0x5ec2a940138386) (w 0x258c3648753026a 0x40c0dd8c1f0dba 0xd22028c1c3069e 0x16d203cc2cf023e)) (q (w 0x134416882d706a2 0x10cc05780c70aba 0x8f43e2829308aa 0x254c3c5853f0806) (w 0x138c25688ff07ea 0xfc408c80a300ae 0x204c02887ed06e2 0x70c009815702da)))) (q (q (q (w 0x76c490800511ae 0x1e4452823309ca 0x20dc2a58263155e 0xa1c4db81c48027) (w 0xa3464683f307d6 0x3e41fa805b09a2 0x48457080a30f8a 0x11ec47f8837045a)) (q (w 0x3f41e1842b0a5a 0x14ac2928adb04aa 0x4c50282d50eb6 0x1446b854b1242) (w 0x162002c0dd04c6 0x152c2514013866a 0x11e004804680a3 0x5d202bc5eb0651))) (q (q (w 0x1662aa875d130a 0x23343dd808f1059 0x1ec45f287a480f3 0x260c06f8d1e815f) (w 0x3e632d8052818f 0x2a5a09ac54b0345 0x1f2c3f988dd0092 0x7040de81c318ae)) (q (w 0x1492024c927107a 0xcc06f414184c6 0x27540b38c568067 0xc3409a80631726) (w 0xe4243417584c6 0x1f2c1a589d502f7 0x315c0e0822102ce 0x14456a80a3124e))))) (q (q (q (q (w 0x6bc1318175061a 0x152c22187f3107a 0x5d4326895882eb 0x53c198848e8377) (w 0x6ec28284dd0cf2 0x249c02481bd0fe6 0x1260ba883d035e 0x15d42b989c90531)) (q (w 0x3d0a0a7cb150bee 0x7419141758222 0x251432789588377 0xe4c0ba8342837b) (w 0x81c1d4827b179a 0x10320bac01d059e 0x80c1e381d3047e 0xd0c107821f01fa))) (q (q (w 0xb3c0ba839d0726 0xd0a0bac4d1003a 0x706167839303c6 0x27bc4ea417582ea) (w 0xe4c1a182590222 0x44641e8175059e 0x44608881bb1079 0x1b6c4e8833f06cd)) (q (w 0x70c46e41758352 0x8dc0aa41bb907a 0x34673280d082ab 0x3e620e1c47704c9) (w 0x104400c41c584b6 0xf3c1e88e05063a 0x120200cc71b0ea6 0x8e410541d981fa)))) (q (q (q (w 0x9c434241dd8772 0x321457681f912ca 0x1b6c3cb89630e36 0x4541df41e38356) (w 0x81e32c802483f3 0x1242105c1af07b9 0x1964514831514d6 0xb9c1708df9043f)) (q (w 0x942a5820b05da 0x71e12f81c7003a 0x7ee08c804703f5 0x37a105c1af162d) (w 0x9406fce650cb2 0xecc06f422d803a 0x82c00e8025075e 0x6bc0e581af07aa))) (q (q (w 0x72e08c8b2a81bf 0x6bc65485470efd 0x8e606f82e10416 0x3d404480410809) (w 0x97c4cf81fe84bf 0x8e411680f50396 0xb8410581af038e 0xebc11641cb81be)) (q (w 0x37c17081cb0742 0x6dc6fc40df8416 0xf720e5c30f1a9a 0x72a0ffc1af05c2) (w 0x37c0e381ff0a0e 0x7fe32381c68397 0x7419789ff1cb1 0x37c0db81c70396)))))) (q (q (q (q (w 0x152c10f81af07b2 0x72c101801d004a 0x196418a40df83fe 0x740128a110a0a) (w 0x37e0e580df038e 0x71a0dbc6530555 0x72e06f81b31e76 0xee08c803b000d)) (q (w 0x71c08a8047001d 0x3a0ffc0df0366 0x82e0d9816b02ce 0x7fc4fc813f0295) (w 0x71c0d783b30076 0x4fe0e580df0366 0xf401184db00f5 0xec04280a3029a))) (q (q (w 0x66c0d0820b0232 0x71c0d7854b027e 0xee0e580df0366 0xf628181191abd) (w 0x7fc0a6841b09c1 0x152c1108503007a 0x37c0d981c7035e 0x2c007403b8076)) (q (w 0x7ec5cb4007800e 0x88a007c5050cf6 0x152c0a984e10046 0xf4023806e807b) (w 0x141433d800f000e 0xec07881cb035e 0x1e06f81b3038e 0x92007c435066d)))) (q (w 0x37c003801d036e 0xee21b8210800f 0xf60fb81f50711 0x28a023c55d05ed) (w 0xd2c14b89a102f6 0x76c1198007035e 0xdf 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121514518407086194),(2,1080982120619196528),(3,14429986849),(5,98967590600843),(6,98967590600851),(7,8191277716612352000139),(8,36574175444396339576037408),(9,1523767),(10,14966702233),(11,5050872168787593895997200164053024),(12,4594116865210905763658227894359473756846702624),(13,8782530966035846037480816169443342),(14,1581239),(15,12886179873),(16,1022662088029581465168818470943),(18,12214255649),(19,842273745229897842),(20,9298023808194401697969),(21,1121528811051475117),(22,623996741539576004203577925746),(23,65289927142860375888961686),(24,5111711971772808855189187672096916),(25,1017931725500735602),(26,708186330525489717430808944659),(27,9150666046528579223649),(29,8781708637710000169099),(30,76171477031510404481728626),(33,16912924796),(34,1121499123834839191),(35,9298276034514291146866),(36,9298127369542132793377),(38,76473745587108476802629746),(39,136352327729185),(40,118761685434482),(41,14362820694),(42,9187559531378537586838),(43,1058442131310518414),(44,386268123444521544262277660694),(45,23879015370789649801011222),(47,1121528812796190873),(52,139102583791803),(53,8117481728719608438817),(55,990910124582125601),(56,1139547609687761010),(58,32644945174223510810738702),(59,8855486616153982566550),(60,58033752436173981467541530),(61,14228750536),(62,1058442131310518411),(65,4560937971145839686183611232787326504962072601),(67,52591188072104872689000474),(68,7932807100959110078600),(70,118209714733110),(71,19647258389713345988214801),(73,124258908258418),(78,1139547610627326066),(79,16107307089),(80,64987289796530653948436616),(81,119311441690777),(82,1139539913509281979),(84,991328),(85,10201260056),(86,1139547611097555058),(87,3772914467097409416087126382215184),(88,53199119357152700186869899),(89,874060927979944468760570224700),(90,64987511238522682488291475),(91,37782916774043986778521632),(92,1121515067021910185),(93,71635385522569407101362208),(94,1445724207648178236),(95,279803768576604373966018437152),(99,15168127158),(101,8892393620596902437009),(102,1121499123834781831),(103,837770147750289523),(104,8781708636060934045864),(106,71946777714161043026866710741162213408),(107,999901933895303246),(108,824258249356419210),(109,954879131560116373),(110,16107331696),(112,999901933895573618),(113,1053960520640577650),(114,12987503185538090393632),(115,11585073224685896048666),(116,1080969470195408960),(117,1058464120469282930),(118,16040878255),(119,2028456387322359838346022978994186),(121,64987621918987124745617555),(124,14362820711),(125,14362001441),(127,15089589791725851959306),(131,124254076059751),(132,1085463728873414795),(133,7859033637662647066764),(135,1139547609352470697),(136,1135009922716500082),(142,968374535333167168),(146,16980353224),(147,102816619511955),(149,8855274878243026100282),(151,76171514118675878886400139),(152,14429905043),(153,136904365744242),(154,16913260668),(155,8191345276106266869906),(156,1053964371145973907),(157,136903627317395),(158,118211661627592),(160,999920077984972914),(161,123616354661143794283773986),(162,9187455941986816770182),(163,47688082829932397421023843468236267546),(164,1058466873208397938),(167,34155954793723862473629710),(168,842273747377504394),(170,9187397371002539376776),(172,626464158805286995980201558130),(173,34156139261164601313984526),(177,1010265462141132823407404638240),(186,3712091998898230544401024973750286),(187,5111761502068322764302068058947616),(190,67103537417881881115041939),(191,136901748514982),(192,1116976274834137118),(193,118207567519858),(194,1085490118025142441),(195,29318849468124207614500886),(196,264949393471234821048244518918),(197,6862796847897752903769),(198,56826413324833400894414988),(199,309519165923789306921090285597),(201,136903762043084),(202,76473745650166570851860680),(204,66496713050082214595928203),(209,16913186940),(214,16644915306),(216,37480390175749196260900892),(218,1824012830304206920),(220,76171514199768713013887148),(221,1135012667535925281),(222,16913465468),(223,34155069282443883503075345),(224,103366643867762),(225,549708850217639663341953867790),(226,1071986469458272395),(228,1837523629186318408),(230,864771402066083873),(231,14362869824),(232,14966849600),(233,842273747042017394),(234,8892389112048264798381),(235,240186967199498103152342990870),(236,57127316186261854995341326),(238,1139543210299138205),(239,9335174030109561127026),(241,4561052310175672571901300630257953891300851726),(243,786519),(246,12986944724889504055321),(247,29922832695026112912244742),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(252,968358042658750560),(254,95117554827398),(258,139104932765884),(259,12214755361),(260,9335174030107010637969),(262,15089702383366206349318),(265,15053106169082507141192),(266,118209782112370),(267,10847144912192706764806),(272,14832697501),(274,1134992874849968189),(275,8781460923237484789902),(277,1116976276981882910),(279,11585361481450729627674),(281,118761685311602),(283,136903761952921),(285,117657945555033),(286,1139532765609935048),(289,2535581007247792759326507889188896),(292,1139532765072941213),(295,195612056885992719552767737871),(296,999917878962176209),(297,8670893063630325391475),(298,128107534303346),(300,6899906538517925388402),(304,7121253958802984001682),(305,14430134386),(306,549708849627267291789582917646),(309,837768498751094899),(310,1080966727188471920),(311,1139531665628430507),(313,15052993577442018426905),(314,5131999338577299913829628325912590),(315,1139543212648005808),(318,136905640812658),(319,626472924403049029917168238768),(321,14508844018487257410486286),(322,134155586912370),(325,942176),(328,124259243802738),(330,11142342363015744405542),(331,12886147105),(334,15052993577442018517068),(335,842273747646120104),(336,1445740694684819470),(337,842271545871089778),(338,134705409581170),(339,1012672734756945604285812719641),(342,139104933027954),(344,75263823593769874975285383),(350,14295916658),(351,131950657454192),(353,14161174642),(356,1121499123834855559),(358,9298158933777355210908),(359,102816619585650),(365,100617327632498),(366,1121515066015146098),(367,118211057238130),(369,1859699),(370,8892168412026620747834),(375,1017928977057505394),(380,1139547610761887858),(381,1121499123834757255),(383,1121511768218574962),(384,1139534964968824946),(386,1085498914386649202),(387,128657290313842),(388,124259646742642),(389,118761685827698),(390,118207835979890),(392,9335052415875916447777),(393,98967590625448),(394,136903694655602),(395,1004403334030155945),(399,9187564045973415370897),(400,62870046285209169762017416),(402,128150416794022560659816468),(405,842273747310542962),(406,121508719665298),(409,616559730283776518244101374091),(412,129207784300683),(413,9334894775043940892811),(416,968374535534567538),(421,120960709116018),(422,1491040),(424,124259243827314),(425,1069686582993754852333218693134),(427,9335174021861613166706),(429,1139547610090717298),(430,1085466478256726161),(433,56221802904120042653343859),(438,132506923409578),(442,9298212957725321977899),(453,134155586953330),(456,131957436268591),(457,102816619225202),(458,515041091275998237371667669128),(460,846779546565165170),(461,279798327561762288056119066655),(462,102816619479154),(463,262473513392659557448776220682),(467,1139547610761625714),(469,1139513521673158810),(472,56825896815999336959852678),(474,76171366540235082543718515),(475,16644964464),(478,9150670557828278255816),(480,139104932921458),(481,118208976740466),(482,132505379938449),(484,118211527385202),(485,71633024244755130426712096),(489,2031731),(493,842273747042107549),(495,9187320822454533054599),(496,76170960711863813679972508),(497,139104932782194),(498,9335173996571838972018),(500,9335137985368885264541),(501,8781618549774399660146),(502,1062978718233084019),(503,999899731583770721),(504,1121514514984001650),(505,810745251450986635),(508,1139547609687883890),(511,139104932790386),(515,95662813470735),(519,1121520564311597170),(521,279803768244540444497489870862),(524,19647258430245742634549270),(526,9335174027361587183730),(527,1139547609016713330),(528,1753203),(530,942158),(531,76473745623133974548381810),(532,102816619348082),(535,9187564047073665196177),(536,1486246156249423882),(541,19647110820264355939172366),(543,124257096065138),(546,100615112966278),(549,100617059377302),(550,1053964373361074290),(551,1071936984925126671),(558,8855405529915917942896),(559,136904366006386),(561,9335110950026084720754),(562,18136064199188913963876374),(563,1139547611029971058),(573,842273747041992818),(574,279807093454649707523289243680),(577,14362787926),(580,76473745654662473360932978),(588,62870636635067122243977356),(591,1058448729051324530),(594,136903627808882),(595,824242854582894622),(598,4612122915974116999197),(599,1080992561818869838),(600,139104932987061),(606,1053964371146162323),(611,1004403334030155911),(616,1425454),(631,136353804386393),(635,65289410557456870878118033),(648,12215058456),(675,98968060395688),(686,1917155),(708,23878056036510077672480790),(714,131957033337000),(750,1826846),(779,100617260572810),(790,118209782341767),(805,1135043461982617780),(816,15053083658781287170102),(819,9298023790046486437952),(822,911220587444230069240163860512),(824,15791237168294584082458),(846,15704416362),(852,15089887040847405711394),(856,11678310537),(861,2031694),(869,3547417),(876,475422173577717847109814812808),(880,3514655),(881,114857251103395480815124540),(888,3186983),(889,3350823),(891,100617059246215),(896,18136064199188913963876366),(897,614054529363309102598229131288),(900,12886392896),(902,3383611),(906,3121467),(913,3547457),(918,80273610948638),(919,80273610948710),(921,279803768576604364068803043350),(927,3481935),(933,846779545893945483),(935,132506923581645),(940,279807093454708262015361998880),(952,1135039063197065312),(953,130872971697813208642609166),(954,1116972981198831736),(956,9298239962829606887517),(967,1418702609883955260),(971,3416445),(1000,1139532765609566362),(1048,842273747645841542),(1059,837749804301860922),(1061,864771402066083904),(1064,80273610948686),(1066,963869287847886934),(1068,80273610948704),(1070,34156139261156903793066016),(1078,24181431311140196295327758),(1080,23879015370781403396653070),(1084,12885844032),(1086,139104932790453),(1105,15704965226),(1116,837768498281513018),(1127,76473450479738993033724076),(1181,14206428078128464511811598),(1201,3383583),(1202,19647258394216945615552526),(1204,105559962165281),(1205,19647258394225192691089440),(1210,3383599),(1214,15827815375332908326944),(1217,1491059),(1218,3547423),(1219,16644571200),(1220,11806425149669892284448),(1225,1753209),(1226,2031830),(1229,2031798),(1230,11142315338119512449038),(1232,12886081569),(1237,55501070142877549440903508809371344910),(1240,37781330205425513064038426),(1241,1053964373361049739),(1248,3514721),(1255,86322065752122),(1256,3416379),(1262,3481903),(1263,19647110820272602746191886),(1267,1134992874514653262),(1271,102816284008587),(1272,76473450479738993235148974),(1273,3547439),(1274,8781442908839042203787),(1281,8006855301971831169081),(1287,16644751390),(1293,10551803340134145040398),(1299,999917328870596758),(1305,19647258394225192422604814),(1306,3383631),(1310,2031839),(1314,29319661219454985995280398),(1316,837755299443515453),(1318,19647110820264355939139598),(1329,102265051201563),(1334,3481969),(1337,94905289007684416478355482),(1338,1139543211641249949),(1346,1491022),(1347,19647258394225192691040270),(1348,279803768724178321057532600345),(1353,1080992561818869790),(1356,1139543212648317098),(1359,16644522042),(1384,9335151511563212128460),(1386,999917328870744214),(1389,122059885224090),(1394,1292566082363932698),(1398,123617277192009961460531234),(1401,1121515067826962569),(1406,29319698112917294823981070),(1411,842269349062525062),(1414,29319698112917294823981078),(1425,819738705199775883),(1427,106115422724249),(1430,23878019120503932116525078),(1433,999917878962176200),(1445,1490974),(1446,999917328870596743),(1449,1121530462466654360),(1452,1058467972988420301),(1456,240186966941230169821418872849),(1457,999914579554689163),(1458,9187478466036428849352),(1463,10551893412126692392977),(1466,16107069552),(1474,139104932921525),(1486,76473450479736795956920521),(1490,8191327264457341984921),(1498,16175161566),(1499,37783211944482009621430304),(1502,1058467972988231819),(1505,118209782390931),(1509,1139516821147566234),(1511,29319845686869884500394006),(1528,139104932790485),(1529,136905372664009),(1531,11806479192865622130720),(1532,11806479192865622065184),(1539,136905372663977),(1540,7969754636150751019153),(1560,123616834470152191827386402),(1587,34155991763778153507848224),(1601,11806479192865420779552),(1603,117269494144196338226946082),(1604,11806208973589042167833),(1636,98416425255046),(1639,999917328870326406),(1648,1135039063399309484),(1655,132504104689837),(1665,100062000963623),(1667,9187564047075276095689),(1670,16107880560),(1676,1059696320886729280101571313679),(1678,1753118),(1679,1753270),(1682,102265051004955),(1683,1080966175620202523),(1688,12322934001327489499150),(1689,712782),(1691,105557411618831),(1707,824256600088977543),(1710,102816283992218),(1717,968374537145409671),(1720,1121518367436062921),(1723,16175194339),(1739,999920077112582283),(1743,12987016787981905813536),(1744,9664389136),(1748,139100771664029),(1751,942110),(1772,10551893420373096783894),(1777,15772401839),(1782,102265051635847),(1794,12987016787981637378080),(1795,119311374590104),(1807,12282093703),(1808,309519165923789313519502458912),(1809,1121530463741468822),(1813,62129252737103),(1835,118209782366361),(1839,1949911),(1842,124806650757288),(1848,106115422830749),(1851,309519165923789306371401580573),(1857,1058467972317143179),(1868,118211594469526),(1871,11584825526706659303450),(1877,968374535332282392),(1884,2031646),(1904,98967590600806),(1912,279803768724178316658479456278),(1913,12322780866295170981919),(1917,6442835983),(1918,11806425149670160719904),(1937,86441406191725022686732313),(1947,8781474434036165386382),(1948,16175055023),(1955,18136064199188363872485390),(1972,1085497268340654256),(1988,23878683284360327426474001),(1990,9335151509913206218925),(1992,1139543211641364653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1bc1108503052d 0x1be003801f0466 0x13e282864d009d 0x54c003829700de) (w 0xa5c4d081190072 0x247201cc007035e 0x59c291406f92d2 0x732042c54b0942)) (q (w 0xe42a580851b2e 0x1ba042c007003e 0x7340b582df0caa 0x37e003801f0072) (w 0x3c411080a309ed 0x2142a080df022a 0x1c4d0801f052e 0x59c1888048810b))) (q (q (w 0x152c00481150942 0x126003801f052e 0x81a06fc1bb124d 0x1ec02081530236) (w 0x10d40a080f70146 0x7342a1806b02d6 0x6bc2a5804901be 0x268400f82970072)) (q (w 0xa2024c085000e 0x1cc0cc819d01ea 0xa428a84d88053 0x10406180c1082a) (w 0x10d408580a300f6 0x6bc2a5807300ce 0x1c4d0801f052e 0x10405040298cfa)))) (q (q (q (w 0xc2035c5410442 0x2d4035819b064e 0xa40e680f10942 0x7c14b8039035e) (w 0xa633e80071342 0xa40b581670399 0x1c00f80850092 0x2b5403d40298072)) (q (w 0xee400540318a96 0x152c5d240498776 0x21615484d080d7 0x1aa05ac1150305) (w 0xc8202ac11b00aa 0x73402083c900ce 0xb7c56d817d0442 0x152c0b682630282))) (q (q (w 0x7c14b8039035e 0x10601480071342 0x1ae07a83a5032d 0x6340e681690e95) (w 0xe40d7807f0752 0x268400f82970052 0x13c020407f800e 0x102027c007052e)) (q (w 0x46c6044041840e 0x268403f800b0082 0x13c0d78007052e 0xa5c00f816900d6) (w 0x10600381af0052 0x1ac006803f0111 0x6bc02081cd02ca 0x7c14b80290072))))) (q (q (q (q (w 0x10603f80071342 0x1ec006830301e5 0x45407884f7007e 0x73405180a102ca) (w 0x1fc02080730102 0x6bc14b801f1342 0x1e0148039000e 0x20c2006c0fd0ce1)) (q (w 0x92c2684029825e 0xfe32d823a8073 0xcea020c54b0fc2 0x152c210404f82e2) (w 0x5bc0b881fc80d7 0xa61c980291aba 0xc5405c885507fe 0x1394276848300a6))) (q (q (w 0x1ac020854b09de 0x152c01f89068083 0xe0c1e7403f8082 0x322435481628083) (w 0xad415b871b0ea6 0x264791896512c6 0x48a03fc387020a 0xb0c7c68429019a)) (q (w 0x28f4156841f083a 0x152c2418053059e 0x96459684d08113 0x83c0918127047e) (w 0x28f4066817f0686 0x23cc2418053059e 0x28f404480290a96 0x2262a5848300a6)))) (q (q (q (w 0x14c04480fd0851 0x226035854b0906 0x381c287842302b1 0xf9418a82ff170a) (w 0x3432050ca3d0a96 0x2b42be82f90796 0x247447d83c116a6 0xab401f854b084e)) (q (w 0x2d4c03840b9947a 0x152c15680b90142 0x108c03d4071947a 0xbfc7038677057a) (w 0x152c770831504fa 0x6fc6d040a1947a 0x61418b8d0d05ae 0x21841c3807f09a2))) (q (q (w 0x247445d88fb1252 0x196c082803f0a96 0x22c4422824e8173 0x1b2c5fb81ab006a) (w 0x2c343ae8723130a 0xd6256810503da 0x1cbc0f2824d0211 0x28f401584c70762)) (q (w 0x7542ae843f05a6 0x134451e801700d6 0x23ec43088bb00fe 0xfc48e80891252) (w 0xd54059839e802f 0xd406a816106b2 0x381423b875d161a 0xe1c03f80171a1a)))))) (q (q (q (q (q (w 0x22ec47d892910c2 0x2e40508267123a 0x41451e803f0a96 0x1c409a81d10cbe) (w 0x5e03580890cb6 0x13440dc873301b9 0x48c10c8231046a 0xd0c48e88fb02fe)) (q (w 0x152c34b80cd0142 0x196c0388a3d007e 0x1c400b8029059e 0x196c082806b147a) (w 0x2cc70240178112 0x152c00b8d1e8053 0x347a00bc2970bba 0x152c00b802b803a))) (q (q (w 0x152c05587e0802f 0x7a414d4017802e 0x146c049403583d6 0x1a5c732854701a2) (w 0x1d4c1a9403f80d6 0x2dbc0488963130a 0x34cc038cda108f2 0x165203fc54b00a6)) (q (w 0x8dc12d867706da 0xc5406c827d0a12 0x5c00a806b0406 0x7f416d86168113) (w 0x5c37b806b00fa 0xfc16b831680fb 0x5c00a808900fa 0x388c152833880fb)))) (q (q (q (w 0xfc16d81d503e2 0x1ac2258343068e 0xfe00b80150dee 0x3f42ee807f03cd) (w 0x22403e89a1007e 0x347c51e854b00a6 0x27d4113403f8a96 0x1a5c04d83f31e6e)) (q (w 0x132c23c8b6080fb 0x1f403887c10992 0x14c32d88fb0e5e 0x157421f840f0a96) (w 0x28f437b806b007e 0x152c68e8017002a 0x347c2a5805303ce 0x196c037403f8a96))) (q (q (w 0x152c029803f00df 0xbbc28e847a807f 0x1c603581f703e6 0x355c03881130851) (w 0x5403582cf13de 0x152c01f8d1f002e 0x5e32f8024802b 0x562a5802b0029)) (q (w 0x545da402b9bc6 0x11dc00c85f6807f 0x11bc29985548033 0x1c6139816280d7) (w 0x1f603583550d52 0x1ddc00c407f8e06 0x22600a86988033 0x62050c02b09a1))))) (q (q (q (q (w 0x4f200cc71b0082 0x540b58525001e 0x10603e8bf6801f 0x78a055c29d02c5) (w 0x139c2a6829d036a 0x5479c40b38992 0x286c29681468173 0x3744098d27026e)) (q (w 0x99423b8867125e 0x219a060c0150132 0xaa2061c1e9052a 0x18b41f740d1847e) (w 0x2f605e83cc81b3 0x265206ec5e909a1 0x256440b85430282 0x37e00a815d02ae))) (q (q (w 0x98c4a287d114c5 0x540ab89930c9e 0x37e1e98a9f01be 0x3c600a811f07dd) (w 0x2640a740f3861a 0x3d648189510576 0x11dc07a862d09a1 0x240c4a88943006e)) (q (w 0x36448e40f5802a 0x38ac33640d9802a 0x3de1db864f0576 0x3dc06cc0d909a1) (w 0x29b438d864f0d76 0x36207bc6df12c6 0x36632786bb0132 0x542e58b9d0779)))) (q (q (q (w 0x4142368274820b 0xa42082c015173a 0x4142ae81ad045e 0x2640d486db13a2) (w 0x13444ca86bb04c6 0x2492082c0151e72 0x3dc0d440f581ea 0x4144ca80f501b2)) (q (w 0x24c4d981f481b3 0x3640de40f5802a 0x266c06f83d3153e 0x37e00a81c281b3) (w 0xfd41a5842b10e1 0x37b456a84e30442 0x98c1f780f301e2 0x14b40a440f1802a))) (q (q (w 0x3de7028d9f09ca 0x211a082c6e10ce1 0xb7c098811f0872 0x10e40234109861a) (w 0x11e40b87750a7a 0x47c02380f30151 0xd0418682df0282 0x265400a815704c6)) (q (w 0x2a7c1e9867d02ba 0x9a403f404781b2 0xd9c5fc83190452 0x258c4e8871b0ea6) (w 0x69c20c84650db6 0x1fe4378937070e 0xd2c316842b010d 0x138c6f6822107ea))))))) (q (q (q (q (q (q (w 0x3f41868ccf15aa 0x54131833500fe 0x101a03fc9251206 0xfbc35d80f10c5a) (w 0x1fc327891d002a 0xf4c54f8047132a 0x6a2023c99b01b2 0xdb4166407f828e)) (q (w 0x241e180eb026e 0x261a004c01504c6 0x1c4ca4047808e 0xd400d4047808e) (w 0x4ac458401b93e6 0x301c18a88b8810f 0x17342c580008153 0x62f38f690c1a))) (q (q (w 0x26aa006c9c10019 0x1d4c51a875d130a 0x3cdc11340d9802a 0x1fc409405780ae) (w 0x24bc4338d270ef2 0x14042c5827e81e3 0x195445d40f3824a 0x233c13c82768217)) (q (w 0x1fa08ac9f11532 0x24a4430880f14c6 0x14b42a1865500ff 0x292410283e8824f) (w 0x86c1a2412b86fe 0x9ac770872f023e 0x4be0ee8209001e 0x203c5318ae51435)))) (q (q (q (w 0x4ac7c487c1025e 0x1a7412286550132 0x3ce426882e3022a 0x3e243e0412b802a) (w 0x176453a80cb1492 0x162c603887d1dc2 0x1a74122812b0a02 0xb8c08a84d10caa)) (q (w 0x4c409380151e72 0x3ce426880990216 0x32e2108015008e 0x45600a849716c9) (w 0x49e03f8537101d 0x312095c50117e5 0x47c1b183470d62 0xf14110800f0e5e))) (q (q (w 0x1f04159807b0102 0xe1c0938f89150e 0x195434e8945048a 0x45403d874f0262) (w 0x134404c82e30256 0x32c08580470172 0x24a405589448197 0x32e06584208157)) (q (w 0x456296854300fd 0x1fc06c8501001d 0x1fe08a84771b3e 0x258c139871b0105) (w 0x298c50d870115fa 0x3c21e8a49101e 0x4544308929032a 0x185419281ee8107))))) (q (q (q (q (w 0x4a41bf82c70582 0x1d439f8101025a 0x34c4209819f02b6 0x6c421580610892) (w 0x5740af8a630a4e 0x11dc32a892902ae 0x12e00a84ab0096 0x7240d880e71861)) (q (w 0x258c22089d10032 0x12c0d4886d0db6 0x3643138e050956 0xf9c204850115a2) (w 0x36c08a807f0106 0x9ac24b8e570fd2 0x198c33e84b104ca 0x2dd423b88611252))) (q (q (w 0x18b439783390d3a 0x12e00a82e30caa 0x8846cf850101b1 0x2f2030c4770a5a) (w 0x30c43f4862b06aa 0x1024280821300aa 0x184710800f801e 0xe1c2e1812710ba)) (q (w 0x2184494804b128a 0xce434e8b7508ee 0x4c432a862d0e5e 0x3402c404b85c6) (w 0x150c6cf8a4914c6 0xaa2006c4770a5a 0x67c03680490432 0x540b580730a4e)))) (q (q (q (w 0x2c424b80db03c2 0xfcc00589b31cae 0x2dd4258800d04d6 0x1954316872f0672) (w 0x2e00a80cf05c6 0x2174407852d001d 0xe1c2e1818f1c42 0x2443e0800b128a)) (q (w 0xce434e804b0116 0xb8c023862d0e5e 0x218449481310216 0x32c5ba84770caa) (w 0x58422084308017 0x267469887391b3e 0x28d4010875d0352 0x6400d896312ea))) (q (q (w 0x2c26880990576 0x19545ba892910c2 0x32c08580470cc6 0x1572005c4250842) (w 0xe52007c35b0056 0xc2c12883f30836 0x46c0a280e300f6 0xc340848adb023e)) (q (w 0x98c17f84a5042a 0x17ac02b4019802a 0x139411980f48037 0x98c5e78b0d0a5a) (w 0x12e07e8a268093 0x15600d855d0092 0x2443d8801902ae 0x85417f80df0116)))))) (q (q (q (q (q (w 0x21c32d805304c6 0x11c05c88bb117e 0x1543e04019802a 0x22c04b8091041a) (w 0x24fc330847701be 0x2e419a866310c2 0x98c17f82150986 0x2bcc1854055802a)) (q (w 0x5141f9809b072a 0x2b6c08f811b08ba 0x98c17f80b9061a 0x8740ba4057802a) (w 0x55c0b582bf08ba 0x11b404f838700ae 0x37c13280f112a6 0x98c00782150172))) (q (q (w 0x15e00a80470016 0x1662f580eb089d 0x2b6c2a48d710441 0x98c00784a50a4a) (w 0x17040574061802a 0x16404f87cb038a 0x17ac316801b089e 0x11dc409406d8116)) (q (w 0x3f40b581870092 0x55c1318ccf020e 0x542ae829105ea 0x244030806d169a) (w 0xbfc007805500ae 0x11c05c8263042a 0x3e00a800b0032 0x116470384670931)))) (q (q (q (w 0xffc568804d08c2 0xac006868f0aba 0x3605c82ad0962 0x189c0ab878f06cd) (w 0x24c142852505ea 0xa740eb4049802a 0x57c0d2820d01de 0x3a7a026c095012e)) (q (w 0xa7436d8c3113a2 0x15658681a70832 0x3f4264897d0ce1 0x12424a804d00aa) (w 0x2174296852f0a66 0x157449e85c31c42 0x340d183870056 0x291404580910f82))) (q (q (w 0x196c23b892910c2 0x6400780531a1a 0x36023800b0172 0x2b6c08f81450cf5) (w 0x54131830d04aa 0x2a418f8b32801f 0x154c33f84e50b82 0x2d3407a4019802a)) (q (w 0x1e5c3a980190a5a 0x55c0d486db12c6 0xd6c31388c5001e 0xb94000855d0716) (w 0x22fc23684790f62 0x85417f80df04ca 0x22ec07c801504c6 0xfd418540198132))))) (q (q (q (q (w 0x3f408f814500b6 0x14ac1868adb0856 0xdd2015c01504c6 0xbd41b3836b070e) (w 0xf8c01f855d0126 0x10ac779404d84c6 0x1562a083f50696 0xafc22e82b109c6)) (q (w 0x1cfc02680c102d6 0x6a436d86df13a2 0x129406f802b02ae 0x6404c8263042a) (w 0x162c1e0404d802a 0x2b408a844d0912 0xbac7704057802a 0x2ca02dc60d085e))) (q (q (w 0x189c5438bb7056e 0x35dc49e8285048a 0x8842c5805b0bce 0x2184494852d0a7a) (w 0x1b61c3846d0cb6 0x8a41b381430155 0x25944e887530482 0x1b6c4b18f470832)) (q (w 0x55c43881a90996 0x1b429085250856 0x11bc430892905fe 0x291423c87c108e6) (w 0x541c3865b0132 0x341c05d860c80db 0x1ce29682210b16 0x341c02d85ab0265)))) (q (q (q (w 0x149c219807b0b16 0x16e00a85e700e6 0x8341fe810d0999 0x3543a3875d0156) (w 0x2a1c15b82b50166 0x55c02d893d048a 0x11bc23688611252 0x291423c87c108e6)) (q (w 0x16e1c3865b0132 0x2ac12082b70285 0xd9c1b483cf079a 0x258c4e8871b0ea6) (w 0xaf402d81a90db6 0xe1c093806d092a 0x11bc68680570346 0x2914494886108ee))) (q (q (w 0x6404c83350cb6 0x34268804d00a6 0x3a006c00b008e 0x447e4019842a) (w 0xda41e782450566 0x1b6c4b189d10e36 0xd74183404d9162 0x2041a580c50866)) (q (w 0xc46f680230a82 0x3f40458ccf09c6 0xf1402681a70352 0x640ab808f0f6e) (w 0xf8c2688905070e 0xbfc25288b10172 0x1b8a00cc01504c6 0x214436d80eb0f2e)))))))) (q (q (q (q (q (q (q (w 0x3f408f852d0356 0x55c692830d0282 0x3b41f54023802a 0xbd415984d10522) (w 0xd9c1e78efd10a2 0x4144e8871b023e 0x8c0d486db12c6 0x22c4482838711fe)) (q (w 0x90c07588fc8047 0x18408f84d110a2 0x23dc0ab8d25061a 0xf8c48282151162) (w 0x3f44f38bce809b 0x6c6678059013e 0x22c10a82630c5a 0x1c541b3401b802a))) (q (q (w 0x189c17a852d0d06 0x12bc1c580930092 0xf8c48282630aba 0x1b8402581a680af) (w 0x15c00d84d11a32 0x24141c38023009a 0xbfc00c88ff07c6 0x22c40238263042a)) (q (w 0x3447d80f9002a 0x36145800b8016 0x247a00cc3e301f1 0x2fe412282b30002) (w 0xf144e8871b06d2 0x6a403c86db12c6 0x854252802b02ae 0x249c1c38efb11ea)))) (q (q (q (w 0x247405c84d10032 0x2c45a8047001a 0x6005891d01f2 0x4dc2a4803b19c1) (w 0x216407583eb038a 0x54131862d0bd6 0xcf404d80d08037 0x1eec06a811f1992)) (q (w 0xacc16582c1144e 0x14b434080b70f3e 0xe2c14880490c4e 0xcd400d855d0ee2) (w 0x85413189211232 0xf8c4938387094a 0x3bf200dc015116a 0x134477d802b0542))) (q (q (w 0xf8c49383870036 0x248447a88b5042a 0x3448e800101f2 0x31a000c0470016) (w 0x347a005c00105c6 0x545ac400d811a 0x3ec00e80168037 0x197c07d4017800e)) (q (w 0x260a011c025000e 0x74009800d003a 0xee00a8526804b 0x2ef2025c01515b5) (w 0x545b1404d802a 0x16600a823c80af 0xed202dc0151d05 0x54513406d802a))))) (q (q (q (q (w 0x1d600a83ee80e7 0x26ca01bc015006d 0x5403b4079802a 0x1fe00a813880ef) (w 0x35a040c0150979 0x541584083802a 0xb600a802c810f 0x922045c01507c1)) (q (w 0x5456a408f802a 0x24e00a80e08123 0x134200ac0150281 0x87426840958432) (w 0x26e12b84d0812f 0x134204fc28f014d 0xa3c19540a781da 0x2ae13084d08153))) (q (q (w 0x1ac2056cd6b09a1 0x54426840af851e 0x2ce13684d08163 0x1342040c28f0101) (w 0xa3c01740b793de 0x2ee58384d0805f 0x134205cc0b909a1 0x1c07d406180c2)) (q (w 0x30615d85f2817b 0x17044e080e505f1 0x31677e847d0e42 0xe9c29685c10eb1) (w 0x20a4062837f07f2 0x316412882d106e 0x94449800b1041 0x46d740c78026)))) (q (q (q (w 0x33e009800c8197 0x32a068c02510f1 0x31e06380d1004a 0x2914029826301bd) (w 0x232446680e91a6e 0x9446b88250197 0x319a068c0c70142 0x20ec01b857f0316)) (q (w 0x20cc41b882908ee 0x1c844e080f6806f 0x31441e8d1d17f2 0x20dc41682bb006e) (w 0x34400088231052 0x9405080c7019e 0x9400c88d2806f 0x47404b83468033))) (q (q (w 0x11c030816b1096 0x14c0128001042a 0x234c00c81770cb6 0x11c00088cd01d2) (w 0x31c0678037004a 0x3472029ceb90033 0xab404480a70716 0x98c2ae804880c3)) (q (w 0x38842968d1d070e 0x18441e8a93070e 0x20dc416883500a6 0x6441188251052) (w 0x660638037004a 0x9400080cb11ad 0x12600c80c7019e 0x4441e80c51075)))))) (q (q (q (q (q (w 0x20b441a84770486 0x20bc4128829106e 0x31c00c80491046 0x3ae2008c025006e) (w 0x2f200cc025008e 0x94037403780de 0x2f2008c011017a 0x2c00640478cae)) (q (w 0x600980250002 0x141402f802f068d 0x3605c80108017 0x47404380551d31) (w 0xbe131816b1096 0x5cc539800911a9 0x274439f802f1002 0x55c0d486db0dbe))) (q (q (w 0x34dc46488ad0056 0x4c4498215094a 0x234c32a83e311ba 0x3400080250022) (w 0x446980f90032 0x37472f4001804a 0x3aac005400d8022 0x15046f6402b8f9e)) (q (w 0x47c043830d0036 0x441f180090e5a 0x208410a8019094a 0x102004c2630026) (w 0x270438d82b5056e 0x55c389870d1362 0x91417a800f06ca 0x242ae88350522)))) (q (q (q (w 0xac414882f1036 0x4c4108215001a 0x19541f1883d070e 0x640088833105a) (w 0x9400088251046 0x1c2000c0011a3a 0xdc000400980d6 0x1d442c4001804a)) (q (w 0x3e1b08000801b 0x2008ce710001 0xa8c000401384ba 0x960b880008033) (w 0x2015c16f0001 0xdcc000402f82da 0x1261b780008083 0x2029c1690001))) (q (q (w 0xdec000405586ee 0x1861d6800080bf 0x2035c37d0001 0xe4000406f859e) (w 0x1c604d80008073 0x273a03ac3a30001 0x134000400f801e 0x26e0548000809b)) (q (w 0x2052c0a50001 0x15c00040a786ae 0x2a65e5800080af 0x205ecda90001) (w 0x16c00040c5853e 0x31e593800080b7 0x2065c3990001 0x33bc00040cf873a))))) (q (q (q (q (w 0x356214800081a3 0x206bc2530001 0x2c400040d988f6 0x1fe03f80008163) (w 0x206dc3db0001 0x20400040b38166 0x37618280008103 0x2041c0830001)) (q (w 0xbec00040b7816e 0x3960bf800081c3 0x2022c0450001 0x127c0004027804e) (w 0x3a67c8800081cf 0x2034c0690001 0xe4c00040eb88c6 0x2ee05d800081db))) (q (q (w 0x2077c2c90001 0x33400040f187be 0x3e60e98000819b 0x2047c08f0001) (w 0x24c00040fb8756 0x41608880008127 0x2002c0050001 0x13c00041078382)) (q (w 0x23c2a1826e8003 0x104071404f80c2 0x15740388d1f0522 0xf2020c9830142) (w 0x98c0198351005a 0x347c1f1899a805b 0x114c34a403d9306 0x244018812500b2)))) (q (q (q (w 0x192c18480788063 0xd441c58263005a 0x12c02483d6805b 0x4600880ab0116) (w 0x644185841b02a9 0xcb4045819300f6 0x5402580030242 0x98c02f80e3061a)) (q (w 0x234c11280288007 0x197454280431146 0x6411984e5069a 0x44001802f004a) (w 0xa441a8802d08be 0x1404682630066 0x1044c180a10aba 0x460118d1f007a))) (q (q (w 0xf4c03782911329 0x28400880298aba 0xce04a80e4805b 0x10fc1898bc30841) (w 0x157401c80f10176 0x4401680330142 0x1954056872e8073 0x1ac05b802b0842)) (q (w 0x251201ec0110072 0x17c07d837f1cee 0x10401280b08083 0x1954212869d101e) (w 0x28401e8045018a 0xe401980db0166 0xf61458011005a 0xa0404b80270109))))))) (q (q (q (q (q (q (w 0x103c05b83c703fa 0x1bc053843f0196 0xcc01c80db007a 0x74050855d005a) (w 0x4400e80370022 0x343ba40118172 0x9e02780bc801b 0xae01580250e5d)) (q (w 0xb60f580c31091 0xce21c801307d9 0x338201cc1890535 0x4c019805f0512) (w 0x21e2019c04d004a 0x1954397403d803a 0x10408780008083 0x2940c98bf1010e))) (q (q (w 0x64c1813105c6 0x19d40c9843301ad 0x33408f806d00ee 0xcc02080e101de) (w 0xf4c4c180010262 0xe4404440018842 0x600880010067 0x392019c0330021)) (q (w 0x1ac11f829b041e 0x19c04f4041808a 0x32401d80cd0097 0x8fc0f080f301f6) (w 0x125c14d8027078a 0x394039820f015e 0x104008800b003a 0x387c02540418022)))) (q (q (q (w 0x78407980c90076 0x1cc24b8027078a 0x1b840d580fd0016 0x26400e80410dfa) (w 0x1f0407280af0842 0xf432a82b30572 0xee00889830002 0x14c031805d0db1)) (q (w 0x7408f811b0e5e 0xac07480cc8083 0xec02080730a2e 0xae43e080e5015e) (w 0x108409886550566 0x444c18001007a 0xdfc11f80548057 0x3f402289650506))) (q (q (w 0x154c0bc81a88077 0x1bf4096880f0dc2 0xa644ef8a33004e 0x1fa4072820f0b12) (w 0x1dcc3ae803b0016 0x108432a891d0056 0x260c000803d0132 0xf32013c4250022)) (q (w 0xad415b807d15da 0xa9c1e7402b8012 0x24015803b87a2 0x1fa44b1871b0ea6) (w 0x26407e811b0356 0xaa020c92910c2 0xa6a022c71b0ea6 0x1bcc07f8217048e))))) (q (q (q (q (w 0x85c01c404b8202 0xe615b8c870de2 0x1c8c01c83551905 0xadc02580090eba) (w 0x6a46ec80d30202 0x25d404c804512c6 0x1c6c01d4039808a 0x1dcc3ae80090042)) (q (w 0x10400587e90072 0x21844948945123a 0x264210869d0caa 0xf4212803f066a) (w 0x44c18011004e 0x24ba000cdaf07a6 0x2e2b185650182 0x347a000c0470001))) (q (q (w 0x352013c00107c6 0x24c1f180cd0246 0x9e013800101d6 0x8ac05f40399336) (w 0x55c06c403b905a 0x2641cd843b047e 0xaec00080830076 0x2640ec403b8022)) (q (w 0xec0c080d5020e 0x404180110576 0xee14b8987076e 0x446ec80fd01a9) (w 0xea01ec0010106 0x9e0138039007e 0xe63ef834f112d 0xd3428880210011)))) (q (q (q (w 0x1c6c15d8a850086 0x264c487211382 0x2441480f71059 0x29b44e0802d0016) (w 0x1c6c38f872112ea 0x4401387091312 0x260008005052e 0x14b4333802f0029)) (q (w 0x224c46487db1512 0x140088825119a 0x1d4c07b400b8002 0x37642c489631a06) (w 0x280a00ac0010022 0x3f4131805101be 0x26415d8001002a 0xe400080050022))) (q (q (w 0x1f3c1a78820802b 0x9c004800b002a 0xac4554009852e 0x2e44e889b0fae) (w 0xd3428889290089 0xd4005865d0086 0x258c4ee871b0ea6 0x2645268dd90dbe)) (q (w 0x347c01f80088017 0x232c07b80048013 0x258c3a9865b007e 0x209446688d3007a) (w 0xa5c00480010106 0xa6c11f80f8802b 0x80c100820f078e 0x404d80cf020e)))))) (q (q (q (q (q (w 0x1b7c4ee80218022 0x40418099007a 0x8fc4b5402b8022 0x20dc1e382bb01f2) (w 0x80c100820f06fe 0x26c0678107007e 0x414b80150056 0x2601380090022)) (q (w 0x2c8a00ac00107c5 0x9e18680e300fe 0x2a015c0151335 0x1444046834f0206) (w 0xac54280010022 0x2d2c68f8709052e 0x41f189868017 0x83c067402b839e))) (q (q (w 0x400882bb0532 0x2246bb8290805b 0x40378005005f 0x2654037809c806b) (w 0x2774015802d006a 0x2401e80990dbe 0x400580830022 0x5475c402b852e)) (q (w 0x560158d1d0056 0xae2ae806f0521 0x8fc016c02501b1 0x26400a8020806b) (w 0x277400080830022 0x2c14b803d0dbe 0x11f41bf81068043 0x20c0088a93000a)))) (q (q (q (w 0x1bc01740398002 0x4082882d0072 0x5401088251a3a 0x260058009052e) (w 0x23ec48e809901bd 0x1432e80111066 0x2340008263007e 0x347c0008009003a)) (q (w 0x151a005c009003a 0x12406883d705d2 0x37400e80270522 0x404483910112) (w 0x2400580110aba 0x5c004801d1a3e 0x3bc442840098012 0x3f40fc852d0e5a))) (q (q (w 0x140a4805b0017 0x141413180510276 0x4004801107e2 0x45c22240159a3e) (w 0x1bc1a180e70126 0x5200bc0010012 0x52200ac017007e 0x4402882330016)) (q (w 0x4131805b0012 0x5e00a899a8017 0x39c04980ed0019 0x360008015002e) (w 0x2c051853f0035 0x41318005016a 0x8c00640058012 0x44c08b81f28017))))) (q (q (q (q (w 0x3e400983430012 0x7c005800100de 0x14240ef400d801a 0x4004835b07fe) (w 0x15c22885488027 0x4ec148801901ea 0x117c00483f104c6 0x5e68f80158002)) (q (w 0x3c00c83c30005 0xfc409d8291002a 0x42ae845f0012 0x157401980131a3e) (w 0x1112001c99b001a 0x45c107893b006a 0x241a180e501fa 0x20c008809900de))) (q (q (w 0x4015400f8002 0x20400780288027 0x3e001800d0022 0x1e9c159833305b9) (w 0x19413d8f8912d6 0x440048001047e 0x41c016837f041e 0x241a180e5094e)) (q (w 0x2094000808300de 0x440098a0e8023 0xdc0068003001e 0x941e180a88007) (w 0x3600180690002 0x1a4003803f0009 0x46400c40058006 0x98c00682910062)))) (q (w 0x418080750012 0x142ae800300d2 0xc00e800a8003 0x240638016800b) (w 0x142ae8001003a 0xc00e899b0006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h59 h79 h92 h95 h97 h103 h109 h112 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3946,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z906 82),Z1770,Z2897⟩,⟨⟨Z288,(R Z4025 u112 112),Z288,Z288⟩,(R u82 Z1113 82),Z2027,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z517,(R Z4111 u103 103),Z517,Z517⟩,Z1265,Z2257,Z3547⟩,⟨Z695,Z1501,Z2653,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3964 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z969 u115 115),(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4044 u115 115),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1161,(R u109 Z2103 109),Z3321⟩,⟨⟨(R Z559 u79 79),(R Z4137 u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u18 Z1303 18),(R (R u109 Z2323 109) u125 125),Z3618⟩,⟨Z723,Z1529,(R (R Z2724 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨Z185,Z3983,Z185,Z185⟩,Z1025,(R u34 Z1910 34),Z3010⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,Z1197,(R u98 Z2163 98),Z3397⟩,⟨⟨Z596,(R Z4155 u115 115),Z596,Z596⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u109 Z2364 109),Z3686⟩,⟨Z786,Z1549,Z2753,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4005 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1071,(R u98 Z1950 98),(R u59 Z3042 59)⟩,⟨⟨(R u65 Z447 65),Z4081,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,(R Z2221 u123 123),Z3465⟩,⟨Z632,Z1447,(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),Z2802,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3952 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z912 82),Z1799,(R Z2907 u128 128)⟩,⟨⟨(R Z298 u66 66),Z4030,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1120 82),Z2053,Z3221⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,Z1274,Z2269,Z3581⟩,⟨Z702,Z1506,Z2671,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3969 u79 79) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),Z1850,Z2966⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,(R Z1176 u95 95),Z2117,Z3328⟩,⟨⟨Z569,(R Z4141 u115 115),Z569,Z569⟩,(R u82 Z1322 82),(R (R u109 Z2327 109) u125 125),Z3633⟩,⟨(R (R Z748 u31 31) u47 47),Z1534,Z2730,Z3898⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3987,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1046,(R u34 Z1922 34),Z3016⟩,⟨⟨Z404,(R Z4067 u103 103),Z404,Z404⟩,Z1201,(R u59 Z2180 59),Z3434⟩,⟨⟨Z606,Z4159,Z606,Z606⟩,(R (R Z1393 u95 95) u123 123),(R Z2381 u112 112),Z3725⟩,⟨Z791,Z1606,Z2776,Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4010,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),(R (R Z1983 u47 47) u55 55),(R u59 Z3075 59)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1226,Z2228,Z3491⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R u127 Z2841 127),(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3956,Z88,Z88⟩,Z924,(R u34 Z1813 34),Z2912⟩,⟨⟨Z309,Z4034,Z309,Z309⟩,Z1132,(R (R Z2061 u103 103) u112 112),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z536,Z4120,Z536,Z536⟩,Z1285,(R u109 Z2304 109),Z3594⟩,⟨Z713,Z1512,Z2693,Z3866⟩⟩,⟨⟨⟨Z146,(R Z3974 u79 79),Z146,Z146⟩,(R u82 Z997 82),(R Z1877 u45 45),Z2992⟩,⟨⟨Z378,(R Z4053 u103 103),Z378,Z378⟩,(R Z1181 u95 95),(R u98 Z2145 98),Z3341⟩,⟨⟨Z585,Z4146,Z585,Z585⟩,(R u82 Z1334 82),Z2342,Z3641⟩,⟨Z778,Z1539,Z2738,Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3994 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,(R u98 Z1936 98),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u1 Z411 1),Z4072,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1211,Z2198,Z3446⟩,⟨⟨(R Z615 u92 92),Z4163,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1401,(R Z2457 u47 47),Z3756⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),Z2787,Z3920⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4014,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1089 18),Z2015,Z3091⟩,⟨⟨Z486,Z4101,Z486,Z486⟩,Z1230,Z2235,Z3498⟩,⟨(R u109 Z664 109),Z1481,(R u59 Z2596 59),Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),(R (R Z2880 u55 55) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,Z948,(R u98 Z1828 98),Z2947⟩,⟨⟨Z320,Z4039,Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),Z2093,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z547,(R Z4133 u112 112),Z547,Z547⟩,(R u18 Z1290 18),(R u109 Z2311 109),Z3613⟩,⟨Z719,Z1516,Z2700,Z3875⟩⟩,⟨⟨⟨Z172,(R Z3978 u79 79),Z172,Z172⟩,(R u82 Z1009 82),(R u109 Z1898 109),Z2998⟩,⟨⟨Z389,Z4058,Z389,Z389⟩,Z1190,(R u98 Z2157 98),Z3359⟩,⟨⟨Z591,Z4150,Z591,Z591⟩,(R u59 Z1351 59),(R Z2354 u45 45),Z3670⟩,⟨Z782,Z1545,(R Z2748 u125 125),Z3907⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4000 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,(R u98 Z1943 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,(R Z2217 u123 123),Z3460⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,Z1411,Z2488,Z3762⟩,⟨Z815,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2794,Z3924⟩⟩,⟨⟨⟨Z281,Z4019,Z281,Z281⟩,(R u82 Z1103 82),Z2020,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4107 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1242,Z2242,Z3538⟩,⟨Z681,(R (R Z1496 u95 95) u125 125),(R u59 Z2609 59),Z3827⟩,⟨(R u18 (R Z900 u2 2) 18),Z1752,Z2886,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),Z1781,Z2898⟩,⟨⟨Z289,Z4027,Z289,Z289⟩,(R u82 Z1114 82),Z2028,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z518,(R Z4112 u103 103),Z518,Z518⟩,Z1267,Z2258,Z3553⟩,⟨Z697,Z1502,Z2654,Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3965 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4045,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1162,Z2106,Z3323⟩,⟨⟨(R Z560 u79 79),(R Z4138 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u18 Z1305 18),(R u109 Z2324 109),Z3619⟩,⟨Z726,Z1530,(R (R Z2726 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,Z1027,(R u34 Z1916 34),Z3012⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,Z1198,Z2170,Z3399⟩,⟨⟨Z598,(R Z4156 u115 115),Z598,Z598⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u109 Z2365 109),Z3688⟩,⟨Z787,Z1550,Z2755,Z3913⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4006 u115 115),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1072,Z1955,Z3071⟩,⟨⟨(R u65 Z449 65),(R Z4085 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1223,(R Z2222 u123 123),Z3467⟩,⟨(R Z643 u45 45),Z1455,(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1669 1) 34),Z2804,(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3953,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z914 82),(R u34 Z1801 34),(R Z2909 u128 128)⟩,⟨⟨Z300,Z4031,Z300,Z300⟩,(R u82 Z1121 82),Z2056,Z3222⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,Z1277,(R Z2271 u112 112),Z3582⟩,⟨Z703,Z1507,Z2690,Z3855⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3970 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),Z1852,Z2972⟩,⟨⟨Z369,Z4049,Z369,Z369⟩,(R Z1177 u95 95),(R u34 Z2128 34),Z3335⟩,⟨⟨Z574,(R Z4142 u115 115),Z574,Z574⟩,(R u82 Z1323 82),(R (R u109 Z2328 109) u125 125),Z3635⟩,⟨(R (R Z749 u31 31) u47 47),Z1535,Z2732,Z3899⟩⟩,⟨⟨⟨Z194,Z3988,Z194,Z194⟩,Z1051,(R u34 Z1923 34),Z3017⟩,⟨⟨Z405,Z4068,Z405,Z405⟩,Z1202,(R u59 Z2190 59),Z3439⟩,⟨⟨(R Z612 u92 92),Z4160,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1395,(R u127 (R u109 Z2420 109) 127),Z3726⟩,⟨Z792,Z1617,Z2781,Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4011,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),(R (R Z1984 u47 47) u55 55),(R u59 Z3079 59)⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,Z1227,Z2229,Z3493⟩,⟨(R u109 Z653 109),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3806⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R u127 Z2847 127),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3957,(R u1 Z89 1),(R u1 Z89 1)⟩,Z935,(R u34 Z1814 34),(R u59 Z2914 59)⟩,⟨⟨Z310,Z4035,Z310,Z310⟩,(R Z1150 u31 31),(R (R Z2062 u103 103) u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,Z1286,(R u109 Z2306 109),Z3595⟩,⟨Z714,Z1513,(R Z2694 u115 115),Z3868⟩⟩,⟨⟨⟨Z159,(R (R Z3975 u79 79) u115 115),Z159,Z159⟩,(R u82 Z999 82),(R u109 Z1886 109),Z2994⟩,⟨⟨Z382,Z4054,Z382,Z382⟩,Z1182,(R u98 Z2148 98),Z3351⟩,⟨⟨Z587,Z4147,Z587,Z587⟩,(R Z1337 u92 92),Z2343,Z3651⟩,⟨Z779,Z1540,Z2739,Z3903⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3995,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u98 Z1937 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u1 Z417 1),(R Z4073 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1212,Z2200,Z3452⟩,⟨⟨(R Z616 u92 92),Z4164,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1404,(R (R Z2458 u47 47) u64 64),Z3758⟩,⟨Z796,Z1646,Z2788,Z3921⟩⟩,⟨⟨⟨Z275,Z4016,Z275,Z275⟩,(R u18 Z1093 18),Z2016,Z3111⟩,⟨⟨Z489,(R Z4103 u103 103),Z489,Z489⟩,Z1231,Z2236,Z3506⟩,⟨(R Z665 u79 79),Z1490,(R u59 Z2602 59),Z3816⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2881 u55 55) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3961 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R u98 Z1829 98),Z2948⟩,⟨⟨Z329,(R Z4041 u112 112),Z329,Z329⟩,(R (R Z1155 u31 31) u55 55),Z2094,Z3317⟩,⟨⟨Z548,(R Z4134 u112 112),Z548,Z548⟩,(R u18 Z1297 18),(R u109 Z2313 109),Z3614⟩,⟨Z720,Z1525,Z2710,Z3877⟩⟩,⟨⟨⟨Z175,(R Z3979 u79 79),Z175,Z175⟩,(R u82 Z1012 82),(R (R Z1901 u97 97) u103 103),Z3003⟩,⟨⟨Z391,(R Z4059 u115 115),Z391,Z391⟩,Z1191,(R u98 Z2158 98),Z3375⟩,⟨⟨Z592,Z4152,Z592,Z592⟩,(R u59 Z1361 59),(R u109 Z2361 109),Z3680⟩,⟨Z783,Z1546,(R Z2750 u125 125),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4002,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1065,(R u98 Z1944 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2218,Z3462⟩,⟨Z620,Z1412,Z2512,Z3763⟩,⟨Z817,(R (R Z1656 u95 95) u128 128),Z2795,Z3925⟩⟩,⟨⟨⟨Z282,Z4020,Z282,Z282⟩,(R u82 Z1107 82),Z2021,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),(R (R Z4108 u103 103) u115 115),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1259,Z2247,Z3540⟩,⟨Z690,(R (R Z1497 u95 95) u125 125),(R u59 Z2614 59),Z3829⟩,⟨(R u82 Z901 82),Z1763,Z2889,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3949 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z909 82),(R (R (R Z1795 u97 97) u103 103) u115 115),Z2904⟩,⟨⟨Z293,(R Z4028 u115 115),Z293,Z293⟩,(R u82 Z1115 82),Z2029,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z519,(R Z4113 u103 103),Z519,Z519⟩,Z1268,Z2259,Z3559⟩,⟨Z700,Z1503,Z2664,Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3966 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z972 18),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4046,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1168,(R u109 Z2109 109),Z3325⟩,⟨⟨(R Z564 u79 79),(R Z4139 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1311,(R (R u109 Z2325 109) u125 125),Z3620⟩,⟨Z735,Z1532,Z2727,Z3896⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3985,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1038,(R u34 Z1917 34),Z3013⟩,⟨⟨Z402,Z4064,Z402,Z402⟩,Z1199,(R u59 Z2178 59),Z3422⟩,⟨⟨Z600,(R Z4157 u115 115),Z600,Z600⟩,(R (R Z1391 u92 92) u123 123),Z2374,Z3716⟩,⟨Z788,Z1551,Z2756,Z3914⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4008,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1074,(R (R Z1979 u47 47) u55 55),(R u59 Z3073 59)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1224,Z2223,Z3488⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),Z2805,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1803 34),(R Z2910 u128 128)⟩,⟨⟨Z307,Z4032,Z307,Z307⟩,Z1126,(R (R Z2058 u103 103) u112 112),Z3223⟩,⟨⟨Z530,(R Z4118 u115 115),Z530,Z530⟩,Z1280,(R Z2275 u112 112),Z3589⟩,⟨Z710,Z1509,Z2691,Z3857⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3972 u79 79) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z984 18),Z1855,Z2978⟩,⟨⟨Z374,Z4050,Z374,Z374⟩,(R Z1179 u95 95),(R u34 Z2132 34),Z3337⟩,⟨⟨Z575,Z4144,Z575,Z575⟩,(R u82 Z1331 82),Z2329,Z3637⟩,⟨(R (R Z750 u31 31) u47 47),Z1536,Z2733,Z3900⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3991,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1052,(R u34 Z1924 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z406,(R Z4070 u112 112),Z406,Z406⟩,Z1205,(R Z2192 u47 47),Z3441⟩,⟨⟨Z613,Z4161,Z613,Z613⟩,Z1399,Z2446,Z3729⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),Z2782,Z3918⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1087 18),Z2011,(R u59 Z3080 59)⟩,⟨⟨Z460,Z4097,Z460,Z460⟩,Z1228,Z2230,Z3495⟩,⟨(R u109 Z654 109),Z1478,(R u98 (R u82 Z2586 82) 98),Z3808⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R (R Z2855 u103 103) u115 115),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3958,(R u1 Z92 1),(R u1 Z92 1)⟩,Z936,(R u98 Z1826 98),(R u59 Z2927 59)⟩,⟨⟨Z315,Z4036,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),Z2064,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z542,Z4122,Z542,Z542⟩,Z1287,(R u109 Z2307 109),Z3596⟩,⟨Z716,Z1514,(R Z2696 u115 115),Z3873⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3976 u79 79),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1000 82),(R u109 Z1887 109),Z2995⟩,⟨⟨Z386,(R Z4056 u112 112),Z386,Z386⟩,Z1184,(R u98 Z2151 98),Z3352⟩,⟨⟨Z588,Z4148,Z588,Z588⟩,Z1341,Z2344,Z3661⟩,⟨Z780,Z1541,Z2745,Z3904⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3996,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1059,(R u98 Z1938 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1213,Z2203,Z3456⟩,⟨⟨(R Z617 u92 92),Z4165,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1406,(R (R Z2459 u47 47) u64 64),Z3759⟩,⟨Z797,(R (R Z1653 u92 92) u95 95),Z2789,Z3922⟩⟩,⟨⟨⟨Z276,Z4017,Z276,Z276⟩,(R u18 Z1094 18),Z2018,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z497,(R (R Z4105 u103 103) u112 112),Z497,Z497⟩,Z1235,Z2240,Z3521⟩,⟨Z671,(R Z1494 u95 95),(R u59 Z2603 59),Z3823⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R (R Z2883 u55 55) u64 64),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3962 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z960,(R u98 Z1836 98),Z2958⟩,⟨⟨Z332,Z4042,Z332,Z332⟩,Z1156,(R u109 Z2096 109),Z3318⟩,⟨⟨Z554,(R (R Z4135 u112 112) u115 115),Z554,Z554⟩,(R u18 Z1299 18),(R u109 Z2315 109),Z3615⟩,⟨Z721,Z1527,(R (R Z2721 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨Z176,(R Z3980 u79 79),Z176,Z176⟩,(R Z1021 u92 92),Z1905,Z3004⟩,⟨⟨Z395,Z4060,Z395,Z395⟩,Z1192,(R u98 Z2160 98),Z3378⟩,⟨⟨Z593,(R Z4153 u115 115),Z593,Z593⟩,Z1381,(R u109 Z2362 109),Z3682⟩,⟨Z784,Z1547,(R Z2751 u125 125),Z3910⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4003,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,(R u98 Z1948 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,(R Z2219 u123 123),Z3463⟩,⟨Z621,Z1413,(R (R Z2537 u97 97) u115 115),Z3764⟩,⟨Z820,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2799,Z3926⟩⟩,⟨⟨⟨Z283,(R Z4022 u103 103),Z283,Z283⟩,(R u82 Z1108 82),Z2025,Z3177⟩,⟨⟨Z512,(R Z4109 u103 103),Z512,Z512⟩,Z1262,Z2252,Z3542⟩,⟨Z692,(R (R Z1499 u95 95) u125 125),Z2647,Z3830⟩,⟨(R u82 Z902 82),Z1764,Z2891,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),(R (R (R Z1798 u97 97) u103 103) u115 115),(R Z2906 u128 128)⟩,⟨⟨(R Z296 u66 66),Z4029,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1119 82),Z2031,Z3220⟩,⟨⟨Z524,(R Z4115 u112 112),Z524,Z524⟩,Z1273,Z2265,Z3568⟩,⟨Z701,Z1504,Z2665,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3967 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),(R u98 Z1841 98),Z2965⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4047,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1174,(R Z2114 u97 97),Z3327⟩,⟨⟨Z565,(R Z4140 u112 112),Z565,Z565⟩,(R u82 Z1319 82),(R (R u109 Z2326 109) u125 125),Z3632⟩,⟨(R (R Z747 u31 31) u47 47),Z1533,Z2729,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1039,(R u34 Z1918 34),Z3015⟩,⟨⟨Z403,Z4065,Z403,Z403⟩,Z1200,Z2179,Z3427⟩,⟨⟨Z604,Z4158,Z604,Z604⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2375,Z3724⟩,⟨Z790,Z1552,Z2762,Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4009,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,(R (R Z1982 u47 47) u55 55),(R u59 Z3074 59)⟩,⟨⟨(R u65 Z452 65),(R Z4091 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1225,Z2224,Z3489⟩,⟨(R u109 Z651 109),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z830,(R u98 Z1735 98),(R u127 Z2834 127),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3955 u115 115),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z917,(R u34 Z1810 34),(R Z2911 u128 128)⟩,⟨⟨Z308,Z4033,Z308,Z308⟩,Z1129,(R (R Z2059 u103 103) u112 112),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,Z1282,(R u109 Z2303 109),Z3591⟩,⟨Z711,Z1510,Z2692,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3973 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R Z1874 u45 45),Z2989⟩,⟨⟨Z377,Z4051,Z377,Z377⟩,(R Z1180 u95 95),(R u34 Z2137 34),Z3339⟩,⟨⟨Z581,Z4145,Z581,Z581⟩,(R u82 Z1332 82),Z2341,Z3639⟩,⟨Z777,Z1538,Z2736,Z3901⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3993 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1053,(R u98 Z1932 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u1 Z408 1),Z4071,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1210,Z2197,Z3445⟩,⟨⟨(R Z614 u92 92),Z4162,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1400,(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),Z2783,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z244,Z4013,Z244,Z244⟩,(R u18 Z1088 18),Z2013,(R u59 Z3081 59)⟩,⟨⟨Z472,Z4099,Z472,Z472⟩,Z1229,Z2233,Z3496⟩,⟨(R u109 Z663 109),Z1479,(R u98 (R u82 Z2587 82) 98),Z3809⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2859,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,Z941,(R u98 Z1827 98),Z2946⟩,⟨⟨Z318,(R Z4038 u103 103),Z318,Z318⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2091 109),(R u127 Z3260 127)⟩,⟨⟨Z546,Z4123,Z546,Z546⟩,Z1288,(R u109 Z2309 109),Z3602⟩,⟨Z718,Z1515,(R Z2697 u115 115),Z3874⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3977 u79 79),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1008 82),Z1888,Z2997⟩,⟨⟨Z388,Z4057,Z388,Z388⟩,Z1187,(R u98 Z2154 98),Z3357⟩,⟨⟨Z590,Z4149,Z590,Z590⟩,Z1349,Z2345,Z3665⟩,⟨Z781,Z1542,(R Z2747 u125 125),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3999 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,(R u98 Z1942 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2209,Z3458⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,Z1407,(R (R Z2460 u47 47) u64 64),Z3761⟩,⟨Z814,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2793,Z3923⟩⟩,⟨⟨⟨Z277,Z4018,Z277,Z277⟩,(R u18 Z1095 18),Z2019,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z498,(R Z4106 u103 103),Z498,Z498⟩,Z1241,Z2241,Z3536⟩,⟨Z679,(R (R Z1495 u95 95) u125 125),(R u59 Z2608 59),Z3826⟩,⟨(R u82 (R u65 Z866 65) 82),Z1751,(R (R Z2884 u55 55) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3963 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z966 u115 115),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z347 u79 79),Z4043,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1159,(R u109 Z2102 109),Z3319⟩,⟨⟨Z558,(R Z4136 u112 112),Z558,Z558⟩,(R u18 Z1302 18),(R u109 Z2317 109),Z3617⟩,⟨Z722,Z1528,(R (R Z2722 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨Z184,Z3982,Z184,Z184⟩,Z1023,(R u34 Z1906 34),Z3007⟩,⟨⟨Z399,Z4061,Z399,Z399⟩,Z1196,(R u98 Z2161 98),Z3395⟩,⟨⟨Z595,(R Z4154 u115 115),Z595,Z595⟩,(R (R Z1388 u92 92) u95 95),(R u109 Z2363 109),Z3684⟩,⟨Z785,Z1548,(R Z2752 u125 125),Z3911⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4004,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1070,(R u98 Z1949 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u65 Z446 65),(R Z4079 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,(R Z2220 u123 123),Z3464⟩,⟨Z630,Z1418,(R (R Z2538 u97 97) u115 115),Z3771⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),Z2801,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z287,Z4023,Z287,Z287⟩,(R u82 Z1109 82),Z2026,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z513,(R Z4110 u103 103),Z513,Z513⟩,Z1264,Z2253,Z3543⟩,⟨Z694,Z1500,Z2652,Z3831⟩,⟨(R u82 Z903 82),Z1765,Z2892,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
