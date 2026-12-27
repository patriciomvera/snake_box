import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (lf 90119) (lf 102815948431499) (lf 16309215443) (lf 3309861)) (node (lf 96216999387275) (lf 3825639475) (lf 120960373571738) (lf 3539303)) (node (lf 101715094462613) (lf 35738222026781) (lf 9150634525732254580904) (lf 126454307012636)) (node (lf 4362346525) (lf 5973286983) (lf 139104664330421) (lf 138550679928886))) (node (node (lf 11208302727) (lf 15906250925) (lf 16443449557) (lf 3350935)) (node (lf 7674638256168252833928) (lf 1499191) (lf 1135028616360984732) (lf 3449251)) (node (lf 10404224881745549475850) (lf 106115557138589) (lf 16175177901) (lf 15435874334)) (node (lf 1466531) (lf 1486229663507824650) (lf 136904768684216) (lf 15369502784))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 118761685926038) (lf 3293515)) (node (lf 10182981059645284720658) (lf 66524279136281) (lf 1908965) (lf 102264245534736)) (node (lf 103914654638235) (lf 1441187618913452080) (lf 132506990739664) (lf 15436374118)) (node (lf 56628540137479) (lf 14027432077) (lf 139104597410012) (lf 16241279054))) (node (node (lf 13624270987) (lf 32439284424723) (lf 136903762043093) (lf 3244381)) (node (lf 30238650327047) (lf 4094124059) (lf 1908841) (lf 10201096216)) (node (lf 1288047087694594062) (lf 1745101) (lf 134156727894194) (lf 15436464230)) (node (lf 3288670217) (lf 7583965257) (lf 3547567) (lf 16644874360)))) (node (node (node (lf 1335431) (lf 11745452171) (lf 1089988771796639890) (lf 3309863)) (node (lf 95667109314694) (lf 4094074901) (lf 6241820701) (lf 3342701)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 15906463915) (lf 138548935098396)) (node (lf 88521223381137) (lf 14564270279) (lf 9298276040562678857908) (lf 117660227125306))) (node (node (lf 13355835527) (lf 11879702699) (lf 9003002018649834406036) (lf 3473729)) (node (lf 3422773267) (lf 1396146124410372118) (lf 193520221159456) (lf 3187075)) (node (lf 10537361547) (lf 139101174472861) (lf 139104396091597) (lf 16912449566)) (node (lf 1384611) (lf 5436448843) (lf 207816020082746) (lf 136352327729216))) (node (node (lf 900812294115631238) (lf 132503030849681) (lf 5973401685) (lf 3457359)) (node (lf 117108525703317) (lf 136901614297257) (lf 57731273252903) (lf 117657408552976)) (node (lf 121506572230797) (lf 12953559217) (lf 132506722107568) (lf 16643981347)) (node (lf 96218610196615) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 15369683030))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 136903762043033) (lf 3440993)) (node (lf 100615582834823) (lf 12685107371) (lf 108807751456828358694338600) (lf 131951596797976)) (node (lf 18144022470681) (lf 47834058006599) (lf 68727597867123) (lf 16912859260)) (node (lf 11342766217) (lf 131955422757064) (lf 3522841) (lf 133056342933606)))) (node (node (node (lf 89070240874630) (lf 3020251149) (lf 7852433491) (lf 3326259)) (node (lf 114908697059465) (lf 16443154611) (lf 12839492372788570325020) (lf 3457393)) (node (lf 7969822190145161576584) (lf 95509714816837451367415836) (lf 15839346858) (lf 12214255646)) (node (lf 105563922071696) (lf 15638077641) (lf 1693419988130267192) (lf 131953878499386))) (node (node (lf 7305658333200028598407) (lf 11745452175) (lf 1540279456911474758) (lf 3178821)) (node (lf 14161191059) (lf 12282388647) (lf 13060808269526108487714) (lf 3416479)) (node (lf 837755303000948874) (lf 9298023808194401697964) (lf 1974385) (lf 12215148598)) (node (lf 1482921) (lf 5436448781) (lf 8389566525) (lf 15435874371))) (node (node (lf 1812062219) (lf 106114751733905) (lf 5973401625) (lf 3277139)) (node (lf 1237015) (lf 136901614280857) (lf 1612345298024710182) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 614467) (lf 7852679251) (lf 12215238710)) (node (lf 127005875364007) (lf 1504245711217672206) (lf 3227907) (lf 136353804124246))) (node (node (lf 112711552966797) (lf 133603213631667) (lf 1117012018828214424) (lf 3539297)) (node (lf 118209782145159) (lf 12550824107) (lf 132506789404841) (lf 10469228572)) (node (lf 35736342749209) (lf 98531217821732469624815622) (lf 139104933028083) (lf 12214452278)) (node (lf 15637815465) (lf 47834460741651) (lf 3408159) (lf 136355548954736)))) (node (node (node (lf 2617368583) (lf 11879686315) (lf 14564368595) (lf 3506487)) (node (lf 7674566190327676371080) (lf 12685058197) (lf 14832738461) (lf 3342709)) (node (lf 17044376608779) (lf 139100906021045) (lf 68727060930637) (lf 639006)) (node (lf 417827) (lf 15638012041) (lf 136905574121688) (lf 12885450816))) (node (node (lf 110510650499207) (lf 62126769446957) (lf 119311441748167) (lf 3342661)) (node (lf 12013756563) (lf 35737953558581) (lf 860261) (lf 9663922192)) (node (lf 85837127663781805736280084) (lf 1532087) (lf 1657386792527724592) (lf 12886237248)) (node (lf 1876149) (lf 15906480331) (lf 139104664527069) (lf 16912449603))) (node (node (lf 11476770955) (lf 7084346957107568115856) (lf 5973385241) (lf 3424599)) (node (lf 47830836387863) (lf 136901614182553) (lf 127558852821158) (lf 11678187544)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 134706483716275) (lf 1425486)) (node (lf 8486322021408760414342) (lf 5436465225) (lf 3350935) (lf 16108003440))) (node (node (lf 43432789811215) (lf 8929061901273753084066) (lf 14161633435) (lf 3359079)) (node (lf 31338296188951) (lf 846779546229620890) (lf 136905372803241) (lf 105563585773596)) (node (lf 35736342732825) (lf 127008023044231) (lf 139104664576181) (lf 126456051843126)) (node (lf 8560118009301034123400) (lf 133605092925651) (lf 3522847) (lf 138555109113976))))) (node (node (node (node (lf 9518817198302440800262) (lf 12550774955) (lf 14430134419) (lf 3326245)) (node (lf 96216999387271) (lf 4094107701) (lf 14094516378) (lf 3211625)) (node (lf 101715094446217) (lf 68723839311931) (lf 9150666052578913616040) (lf 131951865233436)) (node (lf 2214797329) (lf 5973352521) (lf 9298276040563618513108) (lf 105565599039546))) (node (node (lf 13355786375) (lf 12684992653) (lf 16443482325) (lf 3375425)) (node (lf 1204243) (lf 1396146674501828646) (lf 6241853473) (lf 3473785)) (node (lf 102814874558611) (lf 139101174472885) (lf 16980484301) (lf 16107044894)) (node (lf 1859747) (lf 1679563) (lf 1024115) (lf 126456722931776))) (node (node (lf 110511187435657) (lf 97318524493969) (lf 118761685827734) (lf 3342667)) (node (lf 86321931657363) (lf 66524816023577) (lf 1941733) (lf 105562780467216)) (node (lf 86322065875085) (lf 1441187618913452064) (lf 132506990739632) (lf 16107044899)) (node (lf 10846928731713944436742) (lf 15906611405) (lf 139104597409980) (lf 16643981390))) (node (node (lf 11476885643) (lf 63225878470707) (lf 119311441764505) (lf 3318163)) (node (lf 47830836371463) (lf 3959840795) (lf 66528037642343) (lf 10201186328)) (node (lf 1288047087694561294) (lf 1876181) (lf 134156727763122) (lf 16107552880)) (node (lf 7046897705) (lf 7583965201) (lf 3326217) (lf 16912449637)))) (node (node (node (lf 1204363) (lf 12550758539) (lf 1744981) (lf 3309867)) (node (lf 26940249612303) (lf 12416622771) (lf 8389369933) (lf 3285391)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 15235375275) (lf 286750)) (node (lf 106113677893785) (lf 15638012103) (lf 2039929) (lf 12483076154))) (node (node (lf 11208417415) (lf 11879702695) (lf 1761367) (lf 3506497)) (node (lf 5570453523) (lf 12416639155) (lf 193519952724000) (lf 3219847)) (node (lf 12550643867) (lf 139100905971869) (lf 139104396091565) (lf 1425443)) (node (lf 1417379) (lf 6241755211) (lf 2072701) (lf 138551351017536))) (node (node (lf 1138699) (lf 106114751766673) (lf 66526426882133) (lf 3490127)) (node (lf 117110136348821) (lf 136901614297241) (lf 1612345848116297798) (lf 15369109520)) (node (lf 103914654638229) (lf 12953526449) (lf 1085497268139327664) (lf 16644333688)) (node (lf 127005338443943) (lf 1504246261309063238) (lf 1139544861982818492) (lf 126458199326806))) (node (node (lf 112711552835723) (lf 102816485367955) (lf 136903762026649) (lf 3473761)) (node (lf 118207768879239) (lf 12685107355) (lf 108807751488355205353373736) (lf 133051108442136)) (node (lf 18144022470673) (lf 56630687948871) (lf 66528306159701) (lf 102266795671606)) (node (lf 15637749927) (lf 114912656949392) (lf 3244315) (lf 136354877866086)))) (node (node (node (lf 1105927) (lf 4094042157) (lf 6241853525) (lf 3359031)) (node (lf 114909770817679) (lf 12685090997) (lf 16980353237) (lf 3482023)) (node (lf 7969822190145161560200) (lf 106115557187741) (lf 129757540335786) (lf 12482723870)) (node (lf 105563922038928) (lf 14027399305) (lf 1693419988130136120) (lf 133053390143546))) (node (node (lf 9740205152083120300038) (lf 11745419407) (lf 1540279456911474710) (lf 3227973)) (node (lf 10403111059) (lf 100617327796375) (lf 16309346531) (lf 3383707)) (node (lf 1286173) (lf 1581243) (lf 62129454063665) (lf 12482723875)) (node (lf 1876137) (lf 7315628109) (lf 8389501021) (lf 16107044931))) (node (node (lf 2885804043) (lf 132504104607913) (lf 66526426882121) (lf 3293523)) (node (lf 17044108140563) (lf 106115288604825) (lf 128108608643271) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 680003) (lf 7852679219) (lf 12483674170)) (node (lf 127005338427527) (lf 1712209) (lf 3285391) (lf 138552827412566))) (node (node (lf 918828891648401546) (lf 133602945163411) (lf 14832787659) (lf 3162467)) (node (lf 819738705199775878) (lf 12550824091) (lf 136904835915977) (lf 11678220316)) (node (lf 2214846489) (lf 127008023060679) (lf 136905641320661) (lf 117659958689846)) (node (lf 12416524425) (lf 63227757748243) (lf 3440927) (lf 138554572243056)))) (node (node (node (lf 4764852231) (lf 12684992683) (lf 14832804051) (lf 3522871)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 16980353181) (lf 3252619)) (node (lf 32437673631771) (lf 103916399599773) (lf 13429788191944442740780) (lf 14362001438)) (node (lf 811043) (lf 8560262142083443769480) (lf 136905574121656) (lf 12885540928))) (node (node (lf 92919001325703) (lf 62126769446953) (lf 119311441748119) (lf 3162439)) (node (lf 14161240211) (lf 35737953558569) (lf 893029) (lf 10939924496)) (node (lf 85837127663781805736280076) (lf 1532079) (lf 1657386792259289136) (lf 1335374)) (node (lf 1026919682631073954) (lf 13758980237) (lf 139104664527037) (lf 14362001486))) (node (node (lf 13624254603) (lf 1466419) (lf 8120901705) (lf 3473751)) (node (lf 47832447000599) (lf 7084382990303170461848) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 1679561) (lf 134706483585203) (lf 14362722390)) (node (lf 1384489) (lf 7583965263) (lf 3449251) (lf 16241279077))) (node (node (lf 43432789794827) (lf 8929043885775664726162) (lf 14765670602) (lf 3424615)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 132506789159081) (lf 10469531676)) (node (lf 2214830105) (lf 117661167575174) (lf 134706483601589) (lf 131953610063926)) (node (lf 1400875) (lf 118211795902611) (lf 3178789) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 11611234443) (lf 133605092909203) (lf 3162407)) (node (lf 95667176464522) (lf 3825639445) (lf 1810525) (lf 3342697)) (node (lf 101715631349897) (lf 68723570860061) (lf 15906660555) (lf 133051376877596)) (node (lf 4362346521) (lf 7047159881) (lf 9298276040563618513076) (lf 12482797626))) (node (node (lf 10134610055) (lf 15906349229) (lf 14832803989) (lf 3408193)) (node (lf 1812111379) (lf 1396146674501828630) (lf 193520221225040) (lf 3506553)) (node (lf 10537361555) (lf 106115557073053) (lf 16980484269) (lf 16241279006)) (node (lf 434221) (lf 1663115) (lf 1024059) (lf 131954281152576))) (node (node (lf 110512261177481) (lf 132503030849705) (lf 118211594469526) (lf 3359055)) (node (lf 117108257235091) (lf 136901614297269) (lf 2007269) (lf 9664225296)) (node (lf 103914386186389) (lf 1441187618913386528) (lf 1085497268139327664) (lf 16241279011)) (node (lf 10847144904496058220550) (lf 14832738445) (lf 139104597278908) (lf 16912449614))) (node (node (lf 13624369291) (lf 63225610002451) (lf 136903762043081) (lf 3375457)) (node (lf 47832447049751) (lf 11584825526706189451290) (lf 62129454243913) (lf 117657945423896)) (node (lf 1288046537603203086) (lf 125358554317000) (lf 133605831098546) (lf 16241770610)) (node (lf 11879653543) (lf 132505178579089) (lf 3293455) (lf 16913309820)))) (node (node (node (lf 1335435) (lf 6862972516324592599178) (lf 5973385299) (lf 3277107)) (node (lf 97316511015053) (lf 12685058227) (lf 6241755165) (lf 3375473)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 15839543498) (lf 1335326)) (node (lf 106113677893777) (lf 13490512009) (lf 66528306077785) (lf 15369453626))) (node (node (lf 13355901063) (lf 11745452199) (lf 48934106587159) (lf 3522881)) (node (lf 10403094675) (lf 101717107957911) (lf 1585317652275527712) (lf 3244411)) (node (lf 12550627475) (lf 139100905906333) (lf 132507057627309) (lf 1425571)) (node (lf 1482915) (lf 7315497035) (lf 8389566573) (lf 639043))) (node (node (lf 1006739467) (lf 132504104607917) (lf 5973401673) (lf 3539279)) (node (lf 954862087250813074) (lf 106115288703129) (lf 1612345848116297766) (lf 131951059927056)) (node (lf 103914654638221) (lf 869298094524989600) (lf 1990771) (lf 16912449571)) (node (lf 127005875314855) (lf 1504246261309063182) (lf 3162371) (lf 131955757547606))) (node (node (lf 95118293082253) (lf 133603213615283) (lf 136903761928345) (lf 3490145)) (node (lf 118209782161559) (lf 103916399648939) (lf 136905372803303) (lf 136349643374616)) (node (lf 35736342749213) (lf 47834057990151) (lf 66528306159669) (lf 105565330604086)) (node (lf 12416589993) (lf 1728595) (lf 3391773) (lf 138553901154406)))) (node (node (node (lf 1006706695) (lf 3288702989) (lf 5973385237) (lf 3424567)) (node (lf 97316510998665) (lf 12416622741) (lf 14832803997) (lf 3506545)) (node (lf 1269787) (lf 139101174472891) (lf 15168258218) (lf 12885426206)) (node (lf 319523) (lf 15638143177) (lf 1693419987324829752) (lf 136351925076026))) (node (node (lf 84122371432583) (lf 792729753094504590) (lf 1540279456911376406) (lf 3260741)) (node (lf 12013723795) (lf 828762948696850582) (lf 1089997568963535010) (lf 83572547584016)) (node (lf 51131384569883) (lf 1581239) (lf 1657386792527921232) (lf 12483584058)) (node (lf 1482925) (lf 14027432139) (lf 8389369917) (lf 16241279043))) (node (node (lf 5033287691) (lf 132503030800529) (lf 66526426882073) (lf 3342675)) (node (lf 47830433718291) (lf 136902151184553) (lf 128108608643239) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 811075) (lf 7718199347) (lf 12886327360)) (node (lf 127005875298439) (lf 5436465229) (lf 3293443) (lf 15436914790))) (node (node (lf 918828892453707914) (lf 133603213598867) (lf 14832787611) (lf 3228003)) (node (lf 963870385950048390) (lf 12550758555) (lf 136904835915945) (lf 100066027552796)) (node (lf 2214846481) (lf 118210990497927) (lf 136905641320629) (lf 12214640694)) (node (lf 15637881001) (lf 12470512450370236071954) (lf 3473695) (lf 136355683172466)))) (node (node (node (lf 9597689991) (lf 15906218155) (lf 16443416787) (lf 3359035)) (node (lf 7674638256168252850316) (lf 16443154581) (lf 139103053717661) (lf 3375481)) (node (lf 32437673615379) (lf 139100906021037) (lf 16980517101) (lf 827422)) (node (lf 1368227) (lf 1663051) (lf 136905573990584) (lf 117660629778496))) (node (node (lf 110511187370119) (lf 62126769446929) (lf 118761685926086) (lf 3162443)) (node (lf 14161436819) (lf 35737953558553) (lf 958565) (lf 11678122000)) (node (lf 88521223397525) (lf 1499311) (lf 132507057856721) (lf 14362001443)) (node (lf 1368103) (lf 14832771277) (lf 139104664395965) (lf 1876046))) (node (node (lf 10403045515) (lf 32439284441139) (lf 5973286937) (lf 3490135)) (node (lf 30238650327059) (lf 9150449853405433594024) (lf 127558852591782) (lf 102264782405656)) (node (lf 17044242358287) (lf 1745097) (lf 133605898215603) (lf 1425509)) (node (lf 7046766631) (lf 5436465169) (lf 3482023) (lf 16242221170))) (node (node (lf 43432789794823) (lf 8929061900174174208146) (lf 14765670554) (lf 3457383)) (node (lf 84628054252200188107210760) (lf 35738222026805) (lf 136904835670185) (lf 10469621788)) (node (lf 35736342732817) (lf 126457260597382) (lf 139104933028053) (lf 133053121708086)) (node (lf 1342096881098178570) (lf 16309199059) (lf 3195173) (lf 1342096881098178570))))) (node (node (node (node (lf 1204359) (lf 12550791339) (lf 16309182611) (lf 3211559)) (node (lf 95667176464518) (lf 7852204085) (lf 8389369941) (lf 3244397)) (node (lf 119307817394313) (lf 35738221977629) (lf 15906660523) (lf 136349911810076)) (node (lf 4362346513) (lf 14027399367) (lf 9150688575524852891828) (lf 12482887738))) (node (node (lf 11208351879) (lf 15906218125) (lf 16443416725) (lf 3440961)) (node (lf 5570224147) (lf 1396146674501730326) (lf 193520221224992) (lf 3539321)) (node (lf 102814874558603) (lf 139101174472877) (lf 15906480301) (lf 16643981342)) (node (lf 10773348927599370633250) (lf 1679437) (lf 942139) (lf 133053792796736))) (node (node (lf 110512261243017) (lf 106114751783057) (lf 1777753) (lf 3440975)) (node (lf 99516339658901) (lf 101717107875993) (lf 1892455) (lf 9664315408)) (node (lf 103914386186381) (lf 1441187618644951072) (lf 132506990543024) (lf 16241680498)) (node (lf 100617059377319) (lf 15906480269) (lf 139104060407996) (lf 14362124374))) (node (node (lf 13624500363) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3408225)) (node (lf 118207768879251) (lf 12685107379) (lf 62129454243881) (lf 126454038577176)) (node (lf 1318945) (lf 1630279) (lf 2007157) (lf 16644423800)) (node (lf 12416524455) (lf 132505178546321) (lf 3178773) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 1417261) (lf 6241820755) (lf 3309875)) (node (lf 114908697059469) (lf 12148170901) (lf 8389369885) (lf 3441009)) (node (lf 7969822186296669536392) (lf 68723839311901) (lf 15839543466) (lf 1425438)) (node (lf 105563922071704) (lf 14564335817) (lf 1693419988130267224) (lf 126456320278586))) (node (node (lf 13356032135) (lf 96218744414351) (lf 48934106488855) (lf 3547567)) (node (lf 12013707411) (lf 12416639127) (lf 1859683) (lf 3391869)) (node (lf 12550627467) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 12214255651)) (node (lf 1417385) (lf 6241787981) (lf 8389566557) (lf 14362001475))) (node (node (lf 2885787659) (lf 132503030833297) (lf 8120901719) (lf 3162451)) (node (lf 954862087519248530) (lf 136902151184565) (lf 1612345848116068390) (lf 133050571571216)) (node (lf 103914386137229) (lf 581699) (lf 7852679267) (lf 16912769148)) (node (lf 127004935774343) (lf 1504246261309030414) (lf 3187075) (lf 133055269191766))) (node (node (lf 112710479126669) (lf 133602810945683) (lf 977398781112287384) (lf 3514795)) (node (lf 118209782145171) (lf 103916399583387) (lf 132506789404873) (lf 138548666662936)) (node (lf 2214846493) (lf 56630151012359) (lf 112434676543674628493180980) (lf 12214362166)) (node (lf 11879653513) (lf 63227757764691) (lf 3359007) (lf 133057014022256)))) (node (node (node (lf 1543626759) (lf 7315267629) (lf 6241820693) (lf 3473719)) (node (lf 6493974569610265067656) (lf 16443187381) (lf 16980353229) (lf 3539313)) (node (lf 17044376608787) (lf 103916399665309) (lf 1941613) (lf 548894)) (node (lf 352291) (lf 14564270217) (lf 136905641238713) (lf 138550948364346))) (node (node (lf 92918464454791) (lf 1450033) (lf 1540278906820018198) (lf 3293509)) (node (lf 14161207443) (lf 1515577) (lf 827491) (lf 85771570872336)) (node (lf 85835946946058649289785356) (lf 1581231) (lf 1657386792527921200) (lf 12885426211)) (node (lf 1876141) (lf 14832738507) (lf 14020088509751603462204) (lf 16643981379))) (node (node (lf 10403029131) (lf 132504104607889) (lf 8120901717) (lf 3359063)) (node (lf 30238650343447) (lf 136902151184537) (lf 127558852821190) (lf 10200793112)) (node (lf 8117414157133615939724) (lf 696397) (lf 134706483716307) (lf 1425475)) (node (lf 6715398561535624495238) (lf 62127843434573) (lf 3326211) (lf 16107044965))) (node (node (lf 1171471) (lf 6863008549520194945170) (lf 14832722075) (lf 3309923)) (node (lf 1253401) (lf 102816351084699) (lf 136905372803273) (lf 102265050841116)) (node (lf 4362346527) (lf 127007083520135) (lf 139104664576213) (lf 15369420854)) (node (lf 15637749897) (lf 14430150867) (lf 3490079) (lf 138554706460786)))) (node (node (node (lf 10134560903) (lf 12685025453) (lf 14832836821) (lf 3277117)) (node (lf 7674638256168252850312) (lf 9002857885867424759956) (lf 139103053652125) (lf 3424633)) (node (lf 32437673615371) (lf 139100906021021) (lf 16175177933) (lf 1875998)) (node (lf 1400995) (lf 43435877294091) (lf 1121530463204868280) (lf 12885729344))) (node (node (lf 110512261111943) (lf 97318524526737) (lf 972895731106496662) (lf 3244363)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 1876195) (lf 100065222246416)) (node (lf 88521223397517) (lf 105565600006318) (lf 132507057856689) (lf 14362632278)) (node (lf 56628540153895) (lf 15906513101) (lf 139104127525053) (lf 16107044942))) (node (node (lf 11476787339) (lf 63225610018867) (lf 8120901657) (lf 3539287)) (node (lf 47830836371475) (lf 4094124083) (lf 127008761233574) (lf 105563317338136)) (node (lf 1288047087694594070) (lf 1876169) (lf 134156727894226) (lf 1876142)) (node (lf 3825606697) (lf 62127843434513) (lf 3514795) (lf 16643981413))) (node (node (lf 9961376916589078724614) (lf 8929061901273685835922) (lf 14765605018) (lf 3506535)) (node (lf 84122774184073) (lf 35738222026797) (lf 8855486620552901755048) (lf 117658213859356)) (node (lf 2214830097) (lf 1646665) (lf 139104933028021) (lf 136351656640566)) (node (lf 11745468587) (lf 14295916691) (lf 3260709) (lf 11745468587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d523fdc4bb0a35 0xf2a3fec6bd047a 0xe3c1b247ff87b6 0x200e35986789003) (w 0x188c2f7c6b30bdd 0x1ba2403c15f100b 0x18b2404c7f108be 0x1a8434f462d8bc2)) (q (w 0x1644406c6271017 0x1a7c350868e901f 0x11c61c784709023 0xd92409c4b309ad) (w 0x1a84334481588ce 0x205e255869f8d3e 0x5dc25548198b26 0x2076271858e9037))) (q (q (w 0x58c40fc5ef0cc9 0x208e359869c9043 0x1a72412c6b30cc9 0x138c40e84cb1006) (w 0x1876359861c904f 0x20a639183e30d71 0x140a415c5dd0cf9 0xed4400482d83d6)) (q (w 0x20c6359868c905f 0x1a1a2f0c5e10bf1 0xd6428d86330d36 0x1a1e2ab850c8a37) (w 0x20ce38782070e25 0x4241ac0eb0885 0xa8a41bc1a104ea 0xe3c22142a3857e)))) (q (q (q (w 0x20c433c4839870e 0x20f61c3837c9077 0x20fe0b980d702c5 0x170a420c28b04ed) (w 0x1502421c21b043a 0x11a42d048458a3a 0x21262b88562908f 0x212e1a2880502c5)) (q (w 0x21363d583130f2d 0x2134194831f0f05 0x213e27b8598909b 0x19b2163c2c70211) (w 0x214e31588518cde 0x1a4c32448558952 0x192e337864a90af 0x12a22edc5db0c29))) (q (q (w 0x4a40084615903e 0x21660958735024a 0x4242dc74f0021 0x1cd400847398e72) (w 0x205623188148e6b 0xd1242ec4010879 0xcbc2e1485f90a6 0x6dc0dc84c3098a)) (q (w 0x184e359861290c3 0x188a431c80d0b25 0x177c30c48658c26 0x17022efc5f7054e) (w 0x19622fbc4c3098a 0x21a62f988678d42 0x1acc32b486b886a 0x17ca437c69d10db))))) (q (q (q (q (w 0x2cc07a48718bb6 0x1cc6398801090e7 0x1f4243ac8670c8d 0x21de3ce8773057e) (w 0x1dfa43cc49706c9 0x199243dc773089e 0x1ac4357487d90da 0x99c2e9860c8d5f)) (q (w 0x1cfc0dd45d38bfe 0x18c41ac460d8f92 0x130c26285c28e7f 0x1f943a781ba90ff) (w 0x69c2ec86028e9f 0xd6414286390bb3 0x180e2b8859c850b 0x220625f84c50ac1))) (q (q (w 0x1582441c0b90021 0x12cc28748858ae2 0x22263598644910f 0x15c42cc488b8cca) (w 0x223e42b85f4911b 0x20ac32d4891879e 0x225635086469127 0x1c4a44bc1d109b9)) (q (w 0x168c2d2872504e2 0xc0438448998e52 0xc043c9489b8606 0xc3c3b4489d8e0a) (w 0x1cb4008489f8de6 0x1cee39d80109143 0x157a451c49902a5 0x1522452c4bf098a)))) (q (q (q (w 0xfec220483d907a 0xe4428048a788c6 0x166a454c5470a86 0x1522455c4c1098a) (w 0x1a42456c38f072a 0x113c3b348af8bba 0x89428848b18eb6 0x1a7c25648b38436)) (q (w 0x22d60fa839a895b 0x17ec45bc6a90b99 0x164245cc1a70006 0x15ac2c948bb89c2) (w 0x22f622f85928ad7 0x17362e785cd0005 0x1bb22e7c41b0941 0x1d5245fc2bd057e))) (q (q (w 0x230e3a888c1857e 0x12b445ec2c11179 0x12fc25a44ad88be 0x19428a44b58346) (w 0xe441f548c580c6 0x1452463c5430a8e 0x1652464c05f00c2 0x147428748cb89c6)) (q (w 0x20c64188644919b 0x177634885dd0c51 0x1a462b382fb0b89 0x1c52467c51d0b81) (w 0x124c43c48d1857e 0xa92469c47b10f3 0x23561a1886590ca 0x235e40a80e7087d)))))) (q (q (q (q (q (w 0x170246cc5670b89 0x102246dc5c70536 0x94404b48dd883a 0x136e0e584da91bf) (w 0x1502470c2430135 0x108c2e348e389de 0x193e354864e91cb 0x18f2473c4e10995)) (q (w 0xb043d4463d8d52 0x23ae200848291d3 0x1be2476c6a10cf5 0xbc2224305860a) (w 0x107c1b248ef8056 0x208e411864491e3 0x15042a381f10a01 0x23ce21083648a03))) (q (q (w 0xcba47ac21f065d 0x11542c948f7851a 0x16740fa84fe88ab 0xe9424148f98b32) (w 0x23f62ed82a491f7 0xd6400188b70c61 0x97413088b8916f 0x16f414d858884c3)) (q (w 0x6a60d480108b7b 0x170247fc4e10b35 0x1141b249018842 0x217c25340458366) (w 0x240e1f184aa90bf 0x1102482c66f0d29 0xe8c23f49078802 0x205441a4909892e)))) (q (q (q (w 0x242e211855e906b 0x129a486c3fd08fa 0x11942cc490f88a2 0x7d42ce491189fa) (w 0xe2422049138b32 0x174c0d34915888a 0x57c43484328ba7 0x1704282855e922f)) (q (w 0x246e40f84a69233 0x247624183b708f9 0x137248fc0d902bd 0x157a490c391070e) (w 0x8942e049238966 0xa944388162924b 0x24a61878342924f 0x163a431c8630685))) (q (q (w 0x135c2af84e10ace 0x24b612985429257 0x12aa497c4ed0a91 0x70a498c43510fa) (w 0x139e26884cb09ce 0x584499c81f0955 0x24de03c83dd126b 0x165249cc11b02bd)) (q (w 0x205e271845f102e 0x247c06c845110d5 0x24f6291850c9277 0x14d2482c9050cd9) (w 0xf2a1f0c4e507c2 0x1bca272c4ab1116 0x24cc0af493f8192 0x25061ed85349267))))) (q (q (q (q (w 0x21ae072886b02bd 0x1c3a4a1c0e50e1d 0x13c426c494582e6 0x25261ec84aa928f) (w 0x1b624a5c16f0de5 0xc7c379494d82e6 0x254604d86bc929f 0xd624a9c9050a69)) (q (w 0x43436c46398c72 0x4ac4a5815e92ab 0x73c4a3494b822a 0x1b624a3c1bb0a5e) (w 0x614498495781da 0x20ec265495981b6 0x19bc32e483b8a6a 0x256e10588368cbb))) (q (q (w 0x10f249fc93f0851 0x16943a9495d86fa 0x2e4008812f12bf 0x108c3b485630e5a) (w 0x2586241847b0926 0x108c1d2888308f9 0x1414396855f0aca 0x204429a488392c2)) (q (w 0x1d843b184e3103a 0x19c4316892892c3 0x258e0b7870e9253 0x18bc30d49658de6) (w 0x10f401684408c37 0x14179813092cf 0x250c1524969800e 0x108c4b4856292d7)))) (q (q (q (w 0x220c241847b092a 0x1d8c1ed89609107 0x25a6179895e92c3 0x159448685770ed2) (w 0x220e44185050abe 0x25b629a89050949 0x25724b7c2f70419 0x27435e495d92ce)) (q (w 0x1dc0458167046e 0x25c616485a08117 0x11ea4b7c06312dd 0x220c1b283c30772) (w 0x5dc38748838ebe 0x25524bac4a912e7 0x22c1e740f981f2 0x1a3432384ab0a72))) (q (q (w 0x196435986a10cca 0x22e1ed84310cae 0x139c32bc0e502bd 0x19bc317867f0bf2) (w 0x5bc254866d0ce2 0x1c3c3798013091e 0x1d4c097812b0022 0x19dc30484b10b4a)) (q (w 0x11241ac86370cc6 0xf6c1b5808b089a 0x1cb439587570eb2 0xfb428b854d0eba) (w 0x10043ad8761080e 0x1d8c1e383bf074e 0xee423f81150a3e 0xd9429187690786))))))) (q (q (q (q (q (q (w 0x139e3af888307fa 0xd6433986a90c61 0x182627184ca8bf3 0x18c633488670865) (w 0x13d426c81e70b41 0xd9429381ba8cb3 0x1582336c41d0aea 0x73426c466f8556)) (q (w 0x9a42b0467389ea 0x25bc23f46a18aea 0xee41e185270a2a 0x255625983fd06ca) (w 0x42319c63306b1 0x13d403184d9039e 0xf0c336851508fe 0x25541b285610772))) (q (q (w 0x1d7c39683fd080e 0x19b627384b31106 0x255626c802f06f5 0x20b426f496f89ae) (w 0x22c3ac482d89ae 0x22c41b283bf078e 0x145c20083fd0eb6 0xd9c3b1888307da)) (q (w 0x139c259866d105a 0x13b42cc408b8ebe 0x147c1fe836489cf 0x22e441875f0116) (w 0x1c3a336c5710b81 0x440738883929a 0xe74288472d8e5a 0x144417a895e929b)))) (q (q (q (w 0xe8c23d88790ed2 0x1d7c1b2808b123a 0x25e619c895e92ef 0x25ee2ba82690ac5) (w 0x12924bec4af0995 0xd624bfc43510fa 0xa442c446378c6e 0x234a4c0c55f0aca)) (q (w 0x85c28d49838746 0x261e34f858e930b 0x170c2428567094a 0x5bc25349898b8e) (w 0x13440ee84ea9317 0x39c36c41dd8996 0x13ae223845f0882 0xf344c6c88b0951))) (q (q (w 0x11844ae498f80f2 0x264e1a287549323 0x11f24cac0d90e1d 0x265e20f896992d2) (w 0x19f4349861712d5 0xadc15584cb0ea2 0x265c2cc859d09c2 0x124c336467d84b6)) (q (w 0x1d641b5867c92d7 0x19f63b089910eb6 0x120c17bc2f712bd 0x19f43b4495f8a22) (w 0x12bc2b1808b12d6 0x19f64bb85730abe 0xa924b5c3270ea9 0x208c40e499181ca))))) (q (q (q (q (w 0x34407c48238ffe 0x196c2c98435056e 0x59c35986930d3a 0xf2c27286450c92) (w 0x208c3b1850107a6 0x25743ad88b106d6 0x1d7c23d839d0eb2 0x1d8433e87670116)) (q (w 0x108c21384210ace 0x25a42b140f992ee 0x25dc20f85c10ed2 0x209a324c08b01f2) (w 0x138c1ed883b0b5a 0x24fa349c7610ec6 0x19942528485091e 0x251432286d90d66))) (q (q (w 0x14041e984e50796 0xdac4af839d0d26 0x1d6c3b087670ebe 0x124c2e046459162) (w 0x257432287690d27 0x25dc04586490eb2 0x157c25785630cfa 0x24a425340f981f2)) (q (w 0x1d8430487628c8b 0x230c16189568c93 0x225433d467d8eaa 0x1d8c324867b8ffe) (w 0x19e641286788d67 0x2432412c36b0ffd 0x15dc3b4856505ee 0x22c25988870abe)))) (q (q (q (w 0xe8c1b242f781f2 0x14343af82f7104f 0x3e604580f90966 0x10c217bc4ed0a81) (w 0x1e40b0489590de 0x1e44488160921b 0x9f60d0827c9123 0x160a0ebc19d03ad)) (q (w 0x13142c34583898a 0x9ee0d0827a8b0f 0x762106c19f0419 0x68413f41d9833a) (w 0x1616262858484ff 0x9da13cc1a104f1 0x13142c442778342 0x13fe26084fe8b13))) (q (q (w 0x14ba281c4c10a05 0x684420452f8986 0x16f621185bc9083 0x15ba0cbc19703f9) (w 0xd3c1b841fd897a 0xe861a883a086e3 0x99a25ec4b909d1 0x6540e142678332)) (q (w 0xfd61a983f48387 0x12c20cac1950389 0x39c453419b8336 0x12c62288958838b) (w 0xa274c009128d 0x175c001456f8baa 0xe2e880028bab 0x69a2e8c5fb034d)))))) (q (q (q (q (q (w 0x17fc0d345d78bfa 0x69e30081a68bf7 0x16a21acc63506b1 0x1ac42f645a98d5a) (w 0x17a631785e88bdb 0x18122fec6a90c75 0x1aac2eb45ff8d52 0x180634d86748baf)) (q (w 0x18ca001c69b0005 0x1a2c2fd46058d36 0xd6634583588bf7 0x19022f2c6630bc9) (w 0x198c329462f8cc6 0x15be331856e8c67 0x178a31ac6630c6d 0x188430845e38c42))) (q (q (w 0x175631085d48c23 0x420cec19d0021 0x68c00841ad835a 0x67e0cf80108347) (w 0x420d0c1a10021 0x1c3400841ab8356 0x18de3a080108c43 0x4231dc7470021)) (q (w 0x1aec00846418e96 0x2600481ba8023 0x6ea006c00d0375 0xd540cd400f801e) (w 0x13142de419b896e 0x12de0ba89368377 0x13a22dec1731275 0x224c26544e98986)))) (q (q (q (w 0x198e44a881c8ca7 0x682156c2ad1081 0xd0a33ac00d0012 0xf0c2a3468b8602) (w 0x1aa631683448d37 0x1c3a307c56f0c1d 0x186c15246ab9122 0x1ac620d890a8d5b)) (q (w 0x1aee2b0841d0ac9 0xf44386c88f02c1 0xc0c2ee83448e83 0x1d2e40685948e8f) (w 0x150411b84e1068e 0x2445048938a8e 0x137244ac00d001e 0x1c341e648a7837a))) (q (q (w 0x242e03c83df0e1b 0x10cc08a83ed08f9 0x24de06c89169253 0x225249dc3670795) (w 0x24fe3af82cf05aa 0x17124a2c8050685 0x24ec21e4947883a 0x145410e852e9277)) (q (w 0x2566068844292af 0x164a4afc5170a69 0x1a744b4c3430d22 0x25de32f886d0c5a) (w 0x11044b380b31141 0x2cc03288a0932f 0x11044b3847b08fa 0x22824cdc3f71333))))) (q (q (q (q (w 0x225246bc8d701d6 0x17042e285250526 0x1d7c2be89130b3a 0x267e08a847c933b) (w 0x17024d0c11508fd 0xe7423d49a38afa 0x8324d3c3ed134b 0x177429d49a985de)) (q (w 0xa6c2e345dd868e 0x26b614d85869357 0x171a4d7c0290889 0x22524d6c5c1135a) (w 0x60442f48958ebe 0x26ce10f88949363 0x22da00dc01b06e1 0xd0c3aa49b580fa))) (q (q (w 0x127424f8364936f 0x1d5419485c7093f 0x1d7c0b781770de6 0x240620f89009373) (w 0x26b24ddc24f1129 0x6141a149bd9202 0x270640d870e937f 0xdcc4e1c4ef09ad)) (q (w 0x271e07681d6938b 0x27124e4c37309ad 0xe1c2a049c58966 0xe442a149cb8716) (w 0x6c1e549cd8a8e 0x1384409401b879a 0x274612b8548939f 0xf424e9c4b31301)))) (q (q (q (w 0xdb61b68435002e 0x11143aa867d068d 0x275e259850c93ab 0x7f62ca828703f9) (w 0x27662bb83f90abd 0x1d820fec1fd0b1d 0x15e42b049db9026 0x1b624efc26913bb)) (q (w 0xeac1e54995932a 0x5c2ea49e1875e 0x278e1e783cb00aa 0x10c421a80a707e9) (w 0xfd44f1865493cb 0x29e2188435014e 0x279e04584ef1025 0xd9427889cb1025))) (q (q (w 0xa6c2bb83a3112a 0x170444389d70436 0x27a63af851d0b8e 0x4a44f5c3a508fd) (w 0x3e41bf835893db 0x10c44f283ed0ca2 0x27be3b287570eba 0x1d7c1b283fd01f1)) (q (w 0x27ce1bb88a093e3 0x1a944fac8511381 0x27e61b3881293ef 0x124630286610921) (w 0xe941d18815132d 0x19863af847b08fa 0x147c4fdc3a30a19 0x26b4210899a93fb)))))))) (q (q (q (q (q (q (q (w 0x11124ffc51d119e 0x1541d04a0181d6 0x262501c3cf0796 0x3ac44143bb8776) (w 0xecc4c2472d8e5a 0x138c441c5350a76 0xe944d4847c930b 0x1434287841d0436)) (q (w 0x147446789ad0b8e 0x1d5c3ae89850ec6 0x12d43b484850ece 0x10044cc49a9898e) (w 0x281624d89649333 0x27c2503c5d90d09 0x13bc4eb8a098746 0x1af2505c81313ce))) (q (q (w 0x59c02c805f0132 0x129425388a107ba 0x19a41c6838706ee 0x275c28a88670116) (w 0xfb420384730862 0x233a02cc3670966 0x4a4250405f8ace 0x13bc43c438d91d6)) (q (w 0x129a506c8cf108a 0x28461a18a0f90a6 0x1d7c4e9835d01f1 0x204c1ca843c93a7) (w 0xe32509c0f906e6 0x3e41d2835b06ba 0x7944e3438d8802 0x273441a844309ba)))) (q (q (q (w 0x21e424b837309de 0x271e28e875f13fe 0xbbc50ac21b0419 0x10fa50bc47d0b8e) (w 0x21e44e588d791ae 0x26b250bc75f142e 0xe9450b83f708e6 0x12d4286850f0746)) (q (w 0x21e24e3c51d138e 0x1d7c21e866106e6 0x1ffc43c89a48cc3 0x269621e836706e6) (w 0x21b415285550865 0x12ac33886650c36 0x3940bb889307a6 0x1d5446187510e1e))) (q (q (w 0x1da428e83330672 0x285e2d387530b46 0x18e40b0807b0ba9 0x19c406f83690bc2) (w 0x4c255893309ca 0x2284244848d02de 0x4ac09686f30e1e 0x11f41ce83a5022a)) (q (w 0x1d5c3ae848508f6 0x4bc47d4a198e56 0x286e2d3875311f7 0x169c50ec3390ea5) (w 0x138445382a2943f 0x230c2c985950aa6 0x1d5450f85538ea2 0x202c338861b0666))))) (q (q (q (q (w 0x1d4c50c84a50cd2 0x285c3b183db0b4e 0x21e409689f2914f 0x1ffc1ce847b0906) (w 0x222450d88a706ce 0x1d7c50c84a50cca 0x169c3a985a30ed2 0x229e50b876307b6)) (q (w 0x1d524f5c12f13d5 0x1d9c19c85538aa6 0x1d942d387530666 0x219c33489c0943f) (w 0x186450f83670862 0x229c1f689f713ea 0x22c450b876307b6 0xccc3aa87670eb6))) (q (q (w 0x229e3b285a70ea6 0x202c21885511039 0x1546332866910da 0x196c2a7882b0c91) (w 0x28641f684310cc6 0x1d8c1ed8551094a 0x229c3b0836b142e 0x1d4c458875b0ece)) (q (w 0x26b22a8c7650b4e 0x93c43c88950b02 0x190a453c4ef09e2 0x229c2a349c193c6) (w 0x1af428e8a0d108a 0xf4c1ed83dd0ec6 0x252c38748a78ebe 0x250c21983ed08fa)))) (q (q (q (w 0x19c433285e110da 0x22c10589f29287 0x252e25989d70a2a 0xe8c1d289f313e1) (w 0x169420387531296 0x282c4f4876913a6 0x8741ad852e9297 0x12cc4eb85150116)) (q (w 0x10cc437858e93d3 0x1c3c25280e50b5e 0x13840ea87511286 0x22841bb881309be) (w 0x27a41d183a513e2 0x16941f684070ea6 0x1d6c3b3876913a6 0x1d8c1ed84b31162))) (q (q (w 0x137a4a1c5511296 0x228415889f386ee 0x2e414883a504ee 0x159423e847b0abe) (w 0x15824fac4b301f2 0x1384158858f0ace 0x10c41b3881309be 0x1994334886d1016)) (q (w 0xcd438787551036 0xddc4e742b18966 0x171c28b808b0a6a 0x12ac0b786f30652) (w 0x196c43388af0cd2 0x1c3c072833f0866 0x27d41f682b10ea2 0x273e03185148563)))))) (q (q (q (q (q (w 0xac445083a508fe 0xac625989f5080e 0x9cc45081d513e5 0xf6c15849f38966) (w 0xd9c1f6892a8563 0x19a421a84331016 0x5dc40d897701ca 0x1d443aa88c30e1e)) (q (w 0xac425983390666 0x252c3b1894307b6 0x1544458875b0ece 0x275c4f389e88563) (w 0x1d6c4e9847300b2 0x1362495c4851162 0x75a4a1c4df0716 0x9dc1068007035e))) (q (q (w 0x221c1d289f305e2 0x157c14885b913ae 0x1d7c43c89430aca 0xf6c4b6494b8966) (w 0x282c28b84e10ec6 0x11cc02c89d71026 0xac4242892b1296 0x1662a888b10eb6)) (q (w 0x195a158c2eb0b8d 0x454387816f1236 0x18c631884a685d7 0x27342bc84fb1375) (w 0x1d8c28e88cf108a 0x139435e83d307b6 0x1c3c3aa8177096e 0x159c411491b866a)))) (q (q (q (w 0x3e2411c7631232 0xcfa48cc39d1236 0x14742e389cd0692 0x11ec1ce80f91046) (w 0x11f423d81151232 0x13ec4d948238ec2 0x21142e389cd0af2 0xf6c3b1851d119e)) (q (w 0x208c3b444fb87a6 0x1d841b587530b4a 0xce443587509047 0x4ac379870f02de) (w 0x1d841b5847d022a 0x22c42a880591046 0x171a411c7670eb6 0xc0442f49198a3a))) (q (q (w 0x8dc387875502de 0x217e28e89cd066a 0x29c21884111039 0x19a4444886d1016) (w 0xdac1ed84a50cca 0x24ae4bc87689237 0x126c379885f1439 0x12143af892b10f2)) (q (w 0x224c1e984e490bf 0x1d54461870f02ee 0x1d7c4c085050666 0xe7407c835d0ece) (w 0x246c3b1885f06d6 0x153402c8761090a 0x1cac3b3875b1162 0x128409584830eae))))) (q (q (q (q (w 0x154407c835b06ba 0x1da42d287531046 0x26c618089b092f3 0x22542bc83230b85) (w 0x26c43aa824d04a6 0x26c628e89cd046e 0xf4c40188e71089 0x258c25384e50cca)) (q (w 0xdac2d486010336 0x1d5c395891b0ec6 0xbac241839d0b56 0x21e424d86f31362) (w 0x1d7c42f875112f2 0x208c242891b0ec6 0x15442a680590ec2 0x1cac3b3875b1162))) (q (q (w 0x123c4c542eb8eae 0x208e09586f30e1e 0x164c0bb85af094d 0xccc3aa88c30e1e) (w 0x21b434e88670cd2 0x27a42fc5a50ea6 0xd0c1a08167046e 0x1d5446185930b62)) (q (w 0x21b434e865f0c5a 0x14840c680749187 0x95c4e6809f0136 0xf7435e80391186) (w 0x27c43b1807707a6 0xe8c41283d10796 0x228423f8339073a 0x1544203876713d6)))) (q (q (q (w 0x1d4c411865b10ae 0x219c33487690b4a 0xdac17583ed0862 0x22c43ad80590ec2) (w 0x27c427d83ca8073 0xdac23f8909073a 0x147434388ce89f7 0x19dc3178a028d0f)) (q (w 0xf6c48d819b13c2 0x11e434387630c92 0x1534395875709f6 0x10c432d882b10ae) (w 0x13ee3b0836b07da 0xe2317c07b116d 0xbac2a8876709f6 0xe63ad80591162))) (q (q (w 0x16943a9833910bd 0x12142538a050ed2 0x10c443386690072 0x1d841b582eb07da) (w 0x22c43ad876700b2 0xd9c06884448073 0x1c3c0b784e51266 0x454095839d0de6)) (q (w 0x154a02cc47d08f6 0x19c4334861b1016 0x1d4c19c870f1036 0xbae19987550b4e) (w 0x13ee2d3875306f2 0x214418f89650955 0x14d42b386950b8a 0xf6c4d6851712c2))))))) (q (q (q (q (q (q (w 0x1d9c3b1876109c6 0x100c1fb88a109f6 0x1d8c1ed876700b2 0x169c3a989eb13fe) (w 0xe43b285a30ed2 0x1a344d484a889f7 0xf2c42b88890cd6 0x5bc075843f06ce)) (q (w 0x1d84379870f1142 0x1984095812d073a 0x1d8c1ed847d08f6 0x15463b489eb13fe) (w 0x110a2a9c3790885 0x1d7c291836506ea 0x228422385a30ed2 0x1d942d3875313d6))) (q (q (w 0xfdc45080eb135a 0x117c36c85510806 0x13ec223845b08ae 0x169c3b4875313d6) (w 0xe43b387650b46 0xf6c499870e89f7 0x2114068872d0ec6 0xe241c78395088a)) (q (w 0x111c2d2876901f2 0x19944114551822a 0x21140af87690bde 0xf6c222876301a2) (w 0x1641c4838f072a 0x4544cc844701f2 0x1c3c09586f302de 0x15443a9840108fa)))) (q (q (q (w 0x266423e847b00ca 0x16601c84fb0802 0x111c27dc9cb0879 0x16943b489b10a3a) (w 0x7f22a8c5a70eca 0x1a2434c87fb06ae 0x85c0ef82870bb2 0x202c29d881d0b2a)) (q (w 0x25b43358669115e 0x57a0fec4e3094a 0x46c0b782878c2a 0x111c22080d10e1e) (w 0x15443b183db03fa 0x21e424d87610de6 0x1d943b484011296 0x1d743af85a70b4a))) (q (q (w 0x224a2a8c4850e56 0x10fc3aa867d12c6 0x211435e839504ae 0x272c4e683d307ba) (w 0xccc4ea443f8a3a 0xe3c1ca88448c2b 0x18b44b186148cc3 0x272c21f84a50ce2)) (q (w 0x1da428e89cd046e 0xbaa21fc7650b46 0x11cc28684b5114e 0x15443a98485087e) (w 0x272c24d86f30ece 0x1d7c02c88790a3a 0xe43b285a30ed2 0x19844e386d908be))))) (q (q (q (q (w 0x1da443c80390ece 0x1d7c02c87650b46 0xc5446081c2887f 0xdbc2e889890bfe) (w 0x133410b851703be 0x14ec29a85950c92 0x2074271854f0ada 0x1cac3ae82eb0ec2)) (q (w 0x1d8c1ed85a30ed2 0x1d842a7881c8387 0x70c1b383730c92 0x19a440188af1016) (w 0x70e25286650cd6 0x235a10bc76307b6 0x13ac45042eb8ebe 0x117c36c82eb06ea))) (q (q (w 0x85e50d8217088e 0xf6c3b284850385 0x96c15241c38ec6 0x16fc33882f90c36) (w 0x1d440c085110952 0x3b433e87550416 0x110c19988a101a2 0x3b6242875f106a)) (q (w 0x82c271895f0a25 0xdcc4508761096a 0x19ac45780ed06ea 0x117c36c89630952) (w 0x11cc23a81c3088e 0x1d8c1ed82170806 0x125c24d86f3087e 0x1d942d1876910f2)))) (q (q (q (w 0x15443a984850ebe 0x3b63b3803900b2 0x10f41c783950a81 0x4ac47585051396) (w 0xd6c1ae89810942 0x70e200875f01f2 0x85e28e866109f5 0x9c43a882c10549)) (q (w 0x85c43c42eb84b6 0x70e200875f0386 0x1cb436c82c1102d 0xd9c21e844508ce) (w 0x4ac475839d0d66 0x1d844c084a1095e 0x284c1c6835b06ba 0x1d7c495875101f2))) (q (q (w 0x1d8c1ed84010ece 0x10fe19c875086df 0xbac2b18567095a 0x1b64338817b0c36) (w 0x111c23380d1094a 0xf6c242843d088a 0x1cac3ae81fc85d7 0x7f63b1876107b6)) (q (w 0x4bc256c3a511d5 0xdcc0fe84eb1142 0x126c37982eb06ea 0x1d8c1b785ab10f2) (w 0x3b42a684010386 0x16424285510ea6 0xe601c87670ebe 0x228202cc80f0685)))))) (q (q (q (q (q (w 0x1022076c0eb01ce 0x14d20e1c47f0176 0x11fa0fec3d70a32 0x13bc25a42eb873a) (w 0x1336277884486df 0xd92275c6910685 0x264a27dc499092a 0x13dc4e6892d046e)) (q (w 0xe8c10d8365112a 0x143c2be857f05f6 0x147446785c70a1a 0x18f439f454f8ebe) (w 0xeac2b6ca030aa3 0xf6c412844d06d6 0x253c10645ff8826 0x143c1d2821b12c6))) (q (q (w 0x185628e85c70a1a 0xf6c3b184f71089 0xbc0eb464987a6 0x166a33ec4d909ae) (w 0x10da343c347056e 0xd921f9c3f301be 0xf54317468989ee 0xf2c1e883ef07b2)) (q (w 0xdac1b683f30862 0x1194230836486db 0x1186031820c87df 0x18be28685150a4e) (w 0x10f2348c4f31391 0xd9445083730806 0x1a663af83a3074a 0x1ace24384490949)))) (q (q (q (w 0x1d9e26b838912dd 0x11b4235c46b06c9 0xfb44cf86568ff7 0x112403d89b4901f) (w 0xdac1f9836d07a2 0x20021b6c3d507b2 0x1182400c41f077a 0x11cc49d42f585ea)) (q (w 0x7b444a4461873a 0x15fc2d0821f10bf 0x233c27685c70a86 0x70c23d48938a3a) (w 0x13cc01584dc8387 0x1a641b2855306f2 0x225234cc75f0746 0x22cc2e348a78526))) (q (q (w 0xb6444a48b18a4a 0x13842cc85a10afe 0x114422686d91106 0x1d7425484ab0826) (w 0xd92441c5ab0eae 0x230e2e388c18a46 0x24b433886a90ea9 0x87c1e988950956)) (q (w 0x15fc4dc82fb046e 0x19842e385430a82 0x111c28e88cf09da 0x153e30a854e8d53) (w 0x11fc45882f50a29 0x185616b85a085eb 0xd1c44a824d0ea9 0xadc4e6823703da))))) (q (q (q (q (w 0x239e181834291af 0xf2a48dc12508f9 0xdac32e864b06da 0x15fc162859a86db) (w 0x24b61d1893c9257 0x24ee292831d0b8d 0xc662bf83190b89 0x27ac23f812d1141)) (q (w 0x12c43ad869906f2 0x1d4426e875506ce 0xb240f3893f0db2 0x225427a85a105b2) (w 0x1d8c1ed893b0632 0x652449c99d1126 0xa9c2eb807d0c0e 0x8ec11c830702c6))) (q (q (w 0x1d441a3834301ca 0x1d7419983390eaa 0x178415b84c70e56 0x18b446b87630c36) (w 0x121432484a90ce2 0x21e424d86f302de 0x3ca0cac0390ebe 0xce4105802b01da)) (q (w 0x144422184dd0806 0x1d6c34c8373134a 0x222446b8763032a 0x12a433886650c5a) (w 0x16640b782970b72 0x192427986f30b42 0x121424988790936 0x3b601c875f1126)))) (q (q (q (w 0x1434315839d06d9 0x1d5c3ae851d0a9e 0x220a079c0390e56 0xdb442b86950cd6) (w 0x1cac3ab875d104a 0x12c43a8419587b6 0xb6416487550db2 0xe740e1436d927e)) (q (w 0x1d6c3b2899d032a 0x1d9425a80f30ec6 0x24ec3ad80ed0ec2 0xccc3aa41958072) (w 0x1d4c0ca81770963 0xbbc28941958ed2 0xe8c48485230b8e 0xbe4201827a85df))) (q (q (w 0x11e44cb454f88fa 0x1d4c4f585090a9e 0x1da42dd87650b4e 0x143a2a7c7650b46) (w 0x153c2e382e985d2 0x1d4c2d1876905ea 0x1af217ac7650b4e 0x153e03b8079012e)) (q (w 0x13f42d082c905e9 0x266c48982ef06ca 0x24ec18c8895032a 0x3b425a80390ebe) (w 0x168c3b485a70ea6 0x14d43b141958eca 0x2252177c4e109ee 0x144c10182f586da))))))))) (q (q (q (q (q (q (q (q (w 0x16642d0857f0b72 0x190c50183ad05de 0xe7403d807d0baa 0xdac1e583cf07e6) (w 0x3b43b0872b0eae 0x22bc332886d1112 0x1bcc0b784a90cd6 0x1d7c43c86490936)) (q (w 0x254218cc4850072 0x82c03b807900ea 0x144c11b81630406 0x110c28b853b01a2) (w 0xe641c882ef0ec6 0xe427084f70716 0x1d442a7883e85df 0x7b40f986d9031e))) (q (q (w 0x24fc03a82d90592 0x144c101820b112a 0x16642d0857f0b72 0xc643ad846105de) (w 0x19ac2f08889115e 0x5bc25486710cca 0x125c24d86490de6 0x12d40ca848510f2)) (q (w 0x1d4c387875f01da 0x1d942d187690b4e 0x21b449440ed8072 0x206c07286651266) (w 0xce43aa875102ee 0x1aa43b183db0666 0x6563ad8039088e 0xbbe0b980d91261)))) (q (q (q (w 0x1b64236892d08d5 0x3cc3b183db05de 0x6543b084b506d6 0xe43b2875f0eb6) (w 0x148c15840f3888e 0x1d7c07983ef1212 0xaa421f40f38072 0x15543b084dd037a)) (q (w 0x186c436843306d6 0x19c433280d905de 0x119425286d90eb6 0x19241c4846d072a) (w 0x111c079848510f2 0x169c3b4875301da 0xe43af870f0b46 0x175432140ed8eca))) (q (q (w 0x65619685c681e7 0x7b42d042b18a4a 0xc6628e84f90a86 0x1d421b6c7470a75) (w 0xb2416c86d901b6 0xcac196889487e7 0x1d9c21c80f8887f 0x118640984b30712)) (q (w 0x3e4235c38b0879 0x181e32c867c8a9f 0x27a22a7c4010a9d 0x159234cc4f31412) (w 0x21e433646a9880e 0x220e3af808b0e8f 0x12a22a5c24f0a95 0x6043aa4893920a))))) (q (q (q (q (w 0x10fc44a86f3064e 0x35c0af443f8526 0x100423588789143 0x3e2235c75f1332) (w 0x3b401c840108ca 0x132c257850c8ebf 0xdac218865b1056 0xfb41d189d70ec2)) (q (w 0x235e07c808b13e2 0x3b422384e1072a 0x1c3a494c75f0eb6 0x3e423686d905de) (w 0xf842a8493b888e 0x1acc1d585b31406 0x22bc3348825094a 0x10c432d886710ae))) (q (q (w 0x1d741ed893b07da 0x1d841b584470eae 0x3b401c892908c2 0x26522a8c75f0eb6) (w 0x10d41f680f908da 0x158a49dc4470862 0xbaa49ec57504da 0x111c25283cb090a)) (q (w 0x15d40c28686927f 0x11b43aa88950db2 0x148411b89d104aa 0x15042a486bd0116) (w 0x208c49f83d307ba 0x215c33485a50ea6 0x197c32d88670c5a 0xdac2a887631276)))) (q (q (q (w 0x111c01c84610ec2 0x24a43af875b01da 0x1a1e35980a68aa3 0x280a2a8c5510ed1) (w 0x278c053864306ae 0x199406a888910da 0xbd206ac4a512fe 0x19b42e285250526)) (q (w 0x1d841b580d5090a 0x192436c859b08c2 0x1d6c441846d072a 0x153439587570ebe) (w 0x154401c8571088e 0xb4444a40d581da 0xd9c1b589da85eb 0x10c41f889c088c3))) (q (q (w 0x222443689ef1406 0x25fc4b686650a32 0xf6c3958757094a 0x61c0bb807e8aa3) (w 0x133c25485e50032 0x66c40188510cee 0x7f441d868d0d2a 0xf3c02a856d0a32)) (q (w 0xf6c3ab875d104a 0xdac2a88449089a 0x17962fc819a80ff 0x23b434684cb03fa) (w 0x12c22fcc6471112 0x113422485f900fe 0x1a643b0836b0aa2 0x15343ab875d0a62)))))) (q (q (q (q (q (w 0x153c3ad84e10ed2 0x80c17a859c80ff 0x114428885570db2 0x3e404589fd0746) (w 0x13e427b89f111ae 0x22e2a7875b09c2 0x21b442885ff0d0d 0x14d434686951112)) (q (w 0x1fc3b085b306d6 0x22c3b1869907b6 0x1d74270854f0eb6 0x1d4c2a6872b0eae) (w 0x1ffa03fc7690b4a 0x272c3b183db131a 0x23ac2b2839d0a0a 0x265c41b83670e5a))) (q (q (w 0x259c07c843d0882 0x22e4cc8401071a 0xd5c1f880f30741 0x29c2188055002e) (w 0x222443687ff079e 0xf6c252897f0cca 0x6240368096802f 0x1ff444a889f0086)) (q (w 0x8dc16b82d90eaa 0x159c2ba85b70b42 0x22bc35785390b32 0x12a43b4866b0cce) (w 0xe9c28c897313e2 0x1d741e7856d00ee 0x1d54224844d07b6 0x5c22886d90c2a)))) (q (q (q (w 0x1d5c395854d08c2 0x16943a9808b0eb6 0x3b406a807f0ed2 0x19ac4ba40f38072) (w 0x18543aa80f310ae 0xf6c00b84510db2 0x11842a6872b0eae 0x16943a9808b0eb6)) (q (w 0xe406a807f0ed2 0x80c4a6401781da 0x222444a83cb0a42 0x12944bf866507e6) (w 0x1524290885e81e7 0x61c35540f98a82 0x93c17c86bd022a 0x143c2a18559043e))) (q (q (w 0x1d5444a85210406 0x114436c861505b2 0x15d407c83d301e6 0x5c3b185990b42) (w 0x1d4c045875b08c2 0x35403f87690b4a 0x1d8200bc03901da 0x15b41ce83e113d2)) (q (w 0x1d7442b88af0ffe 0x22e1ed85310eae 0xd0c079c2b70b41 0x128c36c86150eaa) (w 0x18a432d89ef08a2 0x16cc2da854d0116 0x1d6c230848b090e 0x1da400b84851332))))) (q (q (q (q (w 0x3b401c80d500fe 0x215c17583ca8117 0x26da175c9ef0cb6 0x1b6432686150c5a) (w 0x113422884a30ada 0xadc07c83d305d6 0x1d8c2cc85a10aea 0x1d6c09584610116)) (q (w 0x121c24589990de6 0x5c24285b5091e 0x1da42d2875300fe 0x3b42a687570eba) (w 0x225200bc0d50072 0x10fc149834312d6 0x145c31685c305f6 0xadc252896d0ce2))) (q (q (w 0x10fc42a834280ff 0x224a045c2b705f6 0x145c37985350302 0x22c2e285c30936) (w 0x114436c82d70eaa 0xf6c235875b00fe 0x1664270859d1226 0x5c07680d50ae2)) (q (w 0x14ac2e1407f8072 0x166427b88828117 0x5c07680d50ae2 0x1fe03f87630072) (w 0x19b42e28225114d 0x244c2ce807f090a 0x3b406a80170ae2 0x12cc34840178072)))) (q (q (q (w 0x1fe10e820c8073 0xd9206ac41d06c9 0x2fa076c8791346 0x1a7c25340bf818a) (w 0x8e411d85d8818b 0xbae072816281f3 0x157a17ac3b711e1 0xff42af438d8ae6)) (q (w 0x1984480836487c3 0xa3413b43f38a3a 0x14d448284aa887f 0x11ae203891a88c3) (w 0x26b2245c9870955 0x1682251c3610a52 0x146627a84b185b2 0x14ea2a7c0b102a5))) (q (q (w 0xc840a8455189c6 0x5e00b87588b67 0x16622dbc57f0b39 0x17122ecc5c11002) (w 0xf0c2a045f98af2 0x1682324c3650bff 0x12cc2b0466785aa 0xe540f885028cd7)) (q (w 0x1a46259882c8d0f 0x1a6601580b70339 0x8541d884150509 0x77e09d813903be) (w 0x191210ac1770e21 0xb0c3bf4285891e 0x1a7e25985148c8b 0x2842355c5a50ed5))))))) (q (q (q (q (q (q (w 0x1752357c45f0586 0x1cc2359c11d023e 0x243bb800f001a 0x1b6611584dc8d7b) (w 0x1bce21084190abd 0x21f440d472b8966 0x11fc05d847a8e5b 0x1d7644583cc8ea7)) (q (w 0x171a35ec7770d79 0x20723afc21f0442 0x19a42d687619016 0x16b627184a512da) (w 0x255a3b1c3db0ee1 0xd923b4c9d70966 0x1cac3b387fd872a 0x20dc35447678966))) (q (q (w 0x15d42b048238e62 0x87c2a3483b84da 0x554111807290ab 0xeb429a485f82a6) (w 0x19fc32583d70796 0x11f21d6c8030d1a 0x1a6422143d790f2 0x9044544883887a)) (q (w 0xed41f54893835e 0xd9420f847c913f 0x235e05a81a0914f 0x15942af829104ed) (w 0xdf61c4837c9203 0x159248dc4450882 0xa442b249298802 0x159249dc4010abe)))) (q (q (q (w 0x24fe200893b04ee 0x75a453c91d114d 0x252e26b84df03d6 0x5f6180817d0689) (w 0x1fe28a807f0a19 0x229a4a6c39509b9 0xd924a7c441122a 0x22ac3f0495186e6)) (q (w 0x1104014837c9157 0xa426f437d888a 0xdcc4534957804e 0x110a453c4450882) (w 0xff41eb495f86e6 0x13b426c496186ca 0x259627b854092c7 0xbc428785250ce9))) (q (q (w 0x1664420828b0982 0x17124b5c59d1226 0xbc4173851508e6 0xb9e2b8855f0ac2) (w 0x21040dc87fd0b35 0x25ac17387fd84ee 0x15c42b0855f017a 0x144c176827685cf)) (q (w 0x17042e183b7051a 0xc742e1428d8a46 0xa2c26086750a4a 0x167448985991082) (w 0xbb437982e685db 0x15842af80bd051a 0x1524297428d8ae2 0x166c16d81af03da))))) (q (q (q (q (w 0x1fec1b2882f072a 0xccc28785150986 0xa343fe82f11076 0x1bcc2b0855f017a) (w 0x143c1dc851485cf 0x1e442d287f285db 0x22441b687288ffb 0x1f121b6c3df047a)) (q (w 0xf7c448483b8b4a 0x22463c386c10e26 0x11ba4b5c5a50f55 0x8340e984df06f2) (w 0xbc413b81b5033e 0x10e41bd4973817a 0x25d600282091296 0xdb44bcc5a50da5))) (q (q (w 0x1ff4448896b1076 0x21044b9810902ce 0x26c0168367051e 0x4544ab82290046) (w 0x67c0e984df08fe 0xbc413b81b5041a 0x25d41068337017a 0xee41e3851f09fe)) (q (w 0x6c41ad83c3077e 0xbb41788277036a 0x166c4fd84e1017a 0xb9c17682f11082) (w 0x15842af80bd051a 0xf6c23042e78de6 0xf6c3ae84aa86db 0x1d76072843288c3)))) (q (q (q (w 0x224638a81750d85 0x143a247c48f094d 0x39449349738a42 0x25d619d8016924f) (w 0x15842af80bd1082 0xf32173c2e70b3a 0x15bc305498787b6 0x34004863a9313)) (q (w 0x2439a498b8fba 0x324c6c78d001a 0x1c7c00449938e3e 0x26544c98620932b) (w 0x2636007898c9327 0x264e38f800f1325 0x24006800f0e71 0x3142c949958f42))) (q (q (w 0x265e4a1837a818b 0x1e724ccc4b309bd 0x13624cdc7a306d6 0x23942c3499d8966) (w 0x224e295889291cb 0x267e0ff85250a1d 0x1efa2c2c8e50b09 0xf32472c3dd07c6)) (q (w 0x14742a149a39112 0x246e202891a934b 0x1dc24d4c5710b85 0xf0403a49b186d6) (w 0x25fa4d9c097013e 0x14f41f4497f88a2 0x264a29ec3bf0722 0x9044c949b5843a)))))) (q (q (q (q (q (w 0x7fc4b949b7848a 0x26ee1b083ea9373 0x14da4e3c3db0951 0x9544c949c989c6) (w 0x10c08549d3849e 0x10c443a83ca93ab 0x9b435d836493b7 0x1694392871313fa)) (q (w 0x233a4f0c71f0b46 0x1ca44d5c51d1356 0x21e42e349e193c2 0x27a6276854293cf) (w 0x1c3a42ac52b10a9 0x27ae29589cd0482 0xfac44f83bd1161 0x19409848b193d6))) (q (q (w 0x71423d83d713df 0x113c22f871b0dae 0x1c7c2a184e10916 0x170420e85670e4e) (w 0xd940c080ed0926 0x1bc438a88b107ca 0xc74196821f064e 0x1c7c1e989eb13ce)) (q (w 0x14742e148b18a56 0x27c61f3836493d7 0x17124f9c12b08f9 0x19bc17349f58656) (w 0x1694394466f8966 0x27ee0c386b893ef 0x204a4ffc5a50e25 0x1fa502c3950712)))) (q (q (q (w 0x7340e582770016 0x15d44ad8993039b 0x2826259855f0aca 0x1362505c4f509b1) (w 0x256c4c984f1039a 0x275c28a8769043a 0x229c1bd41cd8966 0x8340e58943114f)) (q (w 0x19c259871f1326 0x19f41c588a6941b 0x2d450681af03fe 0x2f413782730172) (w 0x19f6259871f000e 0x15ec2bb889904ed 0xe8c1b283fd0abe 0x1c7c33e862106ee))) (q (q (w 0x19f617880670966 0x10161bc84050c41 0x209c1bb84070c41 0x19c33e85650d76) (w 0x188233ec4b30e3e 0x1c3a44cc407074a 0xa4429289930396 0x22642af85651302)) (q (w 0x1c7c1ae83771286 0x2836259867d0a1e 0x1c05c80b5114d 0x6bc4b98502914f) (w 0x18841bc84e912de 0x157c2bd8577114e 0x1aec28783a507fa 0x19f41768a0d06ca))))) (q (q (q (q (w 0x73233ec4b30e3e 0xfe44ec855f0af6 0x73625983610d76 0x10140e688c11301) (w 0x275c259871f06f2 0x15dc27441cd8cfa 0xd841fe855f0af6 0x112c229860489d3)) (q (w 0x21b450184310c7e 0xf7c29a868d1112 0x7c41f6809b0d72 0x148c39185031302) (w 0xe9c4fe83c7077e 0x255c01184e906ca 0x1c6c4b7837b09c2 0xd9c38e87170e3e))) (q (q (w 0x87428b87270e32 0x12cc33e851513ae 0x23ac03181cc86f7 0x12cc33e851506f6) (w 0xdee104870e839b 0xf7e259867d0a2a 0x260405c85b90901 0x1884203855f0aca)) (q (w 0x7341ae837707be 0x12cc38f867d13ae 0x87432c8992839b 0xddc44c89d70a2a) (w 0x7342ba84b30712 0x275c27a89b487bf 0xd94413896f05da 0x12cc38f840507be)))) (q (q (q (w 0xf7e0e685750ae6 0x13d426c802f1411 0x12cc4eb821d1326 0xd9417683a3039a) (w 0x7342ba85730e3e 0x20dc4ff402f8966 0xf7c2b2802f06ee 0xb9a017c7290966)) (q (w 0x12cc1efc56104d2 0x1fc3958826880b 0x9dc155833d0b3a 0x12cc2af8561017a) (w 0x112c13882e68897 0x2f43108377080a 0x1c7c017855f0ac2 0x221a017c1cd0966))) (q (q (w 0x19cc4c985251086 0x15c4146856104d2 0xe9428a42718966 0x9c4017820506ef) (w 0x19cc4c984b3039a 0x101625981cd04d2 0xe24279833b0c0d 0x9dc4ad82ed06ca)) (q (w 0x12cc38f85730aea 0x9c4017800b000a 0x10141738405039a 0x1452202c1cd0966) (w 0x9c401780051132 0x12cc2028565039a 0x734138802f06f6 0x147c2778364805f)))))))) (q (q (q (q (q (q (q (w 0x140c1ad8768839b 0x1aec2ba8579039a 0x252c4c982690ac2 0x19c104820513ae) (w 0x137c0f5871f000a 0x81601788130966 0x9b431081d30419 0x9a62af8561017a)) (q (w 0x15e439485a51065 0x12cc26f81b504d2 0x171a102c205005e 0x22c42a34269890a) (w 0x264c0ff870e84db 0x12cc26f81eb040a 0x2262102c02f1026 0x15e42af870f03a6))) (q (q (w 0x137c0f585251326 0x143c28a802f1026 0x9da138c4b3040a 0x1c3c0da81d10676) (w 0x140c1ae85890ac2 0xbc40984df03d6 0x9c4176852f036a 0x74625982050a1e)) (q (w 0x13cc1b2857307c1 0x814176802f1026 0x7460e8871f0966 0x7344c986b113c1) (w 0x1c7c0e884ef12e6 0xbc40984df03d6 0x74625982050a1e 0x7344c9826f0d75)))) (q (q (q (w 0x137c0f5871f12e6 0x814287802f1026 0x1a42138c1d10966 0xd921bdc35d0ae6) (w 0x14941bd898109e6 0x2f4137855f1326 0x204c26f81eb0e3e 0x814176850f005e)) (q (w 0x74613881d10966 0x9be4c985250b11 0x9bc0da85790a5d 0x158435d836509e6) (w 0x143c176827103a2 0x204c26f81eb040a 0xbe38f84b3005e 0x9f20e8c9f70e25))) (q (q (w 0x2f6148855b017a 0x81637184510f75 0x9be21e838b12b9 0x1ca138c44f0f51) (w 0x171c02b827d878e 0x1c9202bc15502b6 0x5a4450402f805e 0x10f41c585a082d3)) (q (w 0x1304237859886f7 0xf861af84c506c6 0x27d2202c17713f5 0x148c2e3444b8af2) (w 0x120619b875088a7 0x1d2274c7630ef5 0x169c3be405b80b6 0x92c12886bc8af7))))) (q (q (q (q (w 0x181e06381128c0b 0x12aa339c58113e9 0x16041b2467d87b6 0x17141df88f28d23) (w 0x1c3e1c7880113ce 0x1d8e3fd82d10c0d 0x20ce1ad836108dd 0x2242240c3350901)) (q (w 0x15dc3494405880a 0x19d600786748d27 0x73241bc1b71125 0x11941bd41cd8986) (w 0x2246452898086f7 0x1d8a177c45105dd 0x1404347638372 0x6143574085810a))) (q (q (w 0x1abe0b78708810f 0x1582449c78d1319 0x26ba2c4c6bb0b12 0x1c0984899804a) (w 0x121423e48a1800a 0x204c2598954914f 0x1f141ee86d29163 0x130426185429183)) (q (w 0x1f141b587ec91e7 0x255e1b5871892ab 0x256e26c89430a05 0x143c28680670419) (w 0x263650384bc9303 0x14ba4d7c29b0b35 0x1fd24dac50f05da 0x19024ecc7e909c6)))) (q (q (q (w 0x1f84004800d001e 0x265e4cb84de8fc3 0x1e1a136c52b04d9 0x161404549e186d6) (w 0x3c0d1408b8a56 0x161625f8009001a 0x1dc24fbc00f0339 0x17ec30f49fb80f2)) (q (w 0x187e27185908bf7 0x259a4ffc4010abd 0x4ac23f4a078802 0x11141c488f09413) (w 0xe7424148f18882 0x229e1f688a6941b 0x1612053c36b014d 0x23aa509c2c50592))) (q (q (w 0x1712033c06300ce 0x240cf4925924a 0x2439d4a17801e 0x1cee3de800f001a) (w 0x94e12984f91349 0x22ac2d0870f0a91 0x14a44f3470f8b16 0x13dc4f5857d06ca)) (q (w 0x14a62c588ab0e1e 0x34004819f1199 0x15fc387c585001e 0x93412989eb098a) (w 0x22ac38745298a52 0x14a419183270b16 0x15c42cd425384a6 0xc5618a85c28647)))))) (q (q (q (q (q (w 0xb5416783371129 0x165c4d2452984a6 0x39406b86e48b2f 0x94c2cb85c28e1f) (w 0x14742948327049a 0x5fc0bd86b484a7 0x1c4c06c878882ff 0x3643b945298dba)) (q (w 0x422cbc70f0db6 0x2431b4011801a 0x18de3ea800d001e 0x253a3eac00f1315) (w 0xe5442e48958802 0xe3c42e438b8716 0x134c137494f870e 0xd9417a86b110ba))) (q (q (w 0x11f448e88eb0716 0x394153498b8802 0x5a608d81689433 0xd0a50dc3a30a21) (w 0x171250ec2bd02e2 0x2440244a1f8936 0x13042cc40498726 0xb6439d4091898a)) (q (w 0xdac1e74a2185a2 0x28961ed87ba9447 0x5dc38d4a278a72 0x28ae31689be9453) (w 0x12a2516c2c3137d 0x116c4a44a2f930a 0x146e1d9851a9293 0x1732518c9410f75)))) (q (q (q (w 0x16943c44a33823e 0x282e0e58a0a946b 0x147c50d4a378966 0x15d4167859c8a3f) (w 0xaf44328a1c9437 0x21963b986e50b2e 0x8d251cc0e10b99 0xcb430641fb83f6)) (q (w 0x13e43e64a3b8656 0xadc43b823d0646 0x28f63ce8343068a 0x1242278c4f11349) (w 0x14e4209845b0766 0xf8c3e884a91206 0x1f3419188af10a2 0x7c40f686290c56))) (q (q (w 0xbec51d8345048a 0x4cc3e987c70f5e 0x15e44f54903846e 0x28fe12082450c1a) (w 0x14e4254851704d1 0x18a431588af10a2 0x17141e187fa84d3 0x21dc2b8859d1352)) (q (w 0xf8c1348347056e 0x8dc4818a3f0f9a 0x1e7451a87d30f92 0x22ee2b388ba947f) (w 0x17042a187d110ee 0xb407a4a418cda 0x44408980c309ba 0x218c27184470f96))))) (q (q (q (q (w 0x163440d40f58b22 0x214407a83e30a76 0x18a4315880b115e 0x1f4443b8a3d0c4e) (w 0x7bc3e683230d92 0x7c40f6824303ca 0x1e7417d8a3b048a 0x1b2207ac2370e36)) (q (w 0x7be12481e5947e 0x1b2445783e30a71 0x18341a382430c52 0x15e428b822110ee) (w 0x8dc2e285c70ae2 0x7bc3e6849b0f3a 0x3d651a87d301ea 0x1f2a0f7c1cb1339))) (q (q (w 0x289429a84e30cd6 0x21dc1a18629115e 0x1fea2c6c79d0fa2 0x12cc4a1466b8a46) (w 0x28c251ec7cb0396 0x138c2c886a3115e 0x1f242918365147a 0x28bc3e546a38a2e)) (q (w 0x22bc4288887144a 0x116c22b86290c56 0xcbc43183430436 0x15e42dd87d110ee) (w 0x1f1c3d785670ae2 0x1bfc1808a350fa6 0x21e2512c79d0f12 0x14943064a2f939a)))) (q (q (q (w 0x15e43e888770d46 0x171c2b385710aee 0x240c36445778b8a 0x1a8e3e98a3b0486) (w 0x159c2b888bd0fa1 0x24642bb87cc8d93 0x1a9c16f86ac8aef 0x159c2b887d1117a)) (q (w 0x57a356c6e50ee6 0x23f245ec5ef05c6 0x57c16fc5f305be 0x26fa481c2e111fb) (w 0xc0415e8169100a 0x3d40c481e482d3 0x1704282856081eb 0x11c0f3810883cb))) (q (q (w 0xd9411a8141028a 0x148c283847f07fa 0x57c0b080d100ee 0x188c2f785051342) (w 0x28ec17d87c90686 0x24662b185610b82 0x138427181ef0f95 0x202c52085910f9a)) (q (w 0x16ec3e883430c4e 0x1e7448c85670ae2 0x7be51d82fb0e36 0x15c42ce866b0cd9) (w 0x1f240f782b710ee 0x126c2bb41ef8936 0x28d43e980f503de 0x28ec2fc860c81eb))))))) (q (q (q (q (w 0x268436481e483df 0x189c2f7880b02be 0x1ab42e241e58c46 0x165c0f28a1d05f6) (w 0x7963b986e5057a 0x219450e88bd0c45 0x1b9415e85971206 0x7943e945f98ee6)) (q (w 0x126c3c48a350e36 0x28d43e9879d01ea 0x26ac51387cc81eb 0x236c3148517115e) (w 0x1f4c2bb832f068a 0x1bfc3ce8301146a 0x1f4c11b875f0f12 0x1eea0f2c0f5146a))) (q (q (w 0x1674270844706da 0x233c3e6858d0646 0x145c112832f0526 0x1e7418085770b82) (w 0x1e2451a87d30dfe 0xd0c4068a408b1b 0x28942dd88770f9a 0xc042bb858d0ae2)) (q (w 0x28d43e986ff0f3a 0x79607a81e50f12 0x22da2c6c60b032d 0x38402684150762) (w 0x4e425484a701ba 0x214449c81610276 0x189431585ef0bda 0x1672026c11b0c46)))) (q (q (q (w 0xd0c15b887708da 0x1ebc43c837f009a 0x1dcc39e87c90f8e 0x12143ce83010e36) (w 0x1f1c3d7804c8273 0x202c2c883850e7a 0x21dc43183430c4e 0x4e42b385710fa2)) (q (w 0x1f4c3b981e5090a 0x1bfc180871b146a 0x1363ce878901ea 0x1bfc02681690dc9) (w 0x1e743b9878901ea 0x169c3e7404d8e36 0x13409cc78901eb 0x1f4c351857682d3))) (q (q (w 0x3020f2c0f50f3a 0x84409d8137082e 0x179c3058197034a 0x38402985cd0ade) (w 0xb9449c816101ba 0x17b40f286ff0236 0x188c31285ef0c3a 0x1dcc39e87af068a)) (w 0x8dc07b871b0f3a 0x11ac13b405384b6 0x1f4c15881ef0362 0x3060b48139146a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(11,174),(13,827042477460455760500823244872),(23,15503081502),(28,1121529913381937353),(34,954875282531164297),(36,941344690694856838),(38,4929155430059472405827459687825440),(41,20098033954403259265151260271390225837260183920672),(43,626464157735231702525732356240),(44,36574286156377732552261664),(45,918845935957803149),(47,139104395952245),(51,133605092581515),(63,1017924578943811722),(66,11678122127),(67,544986136809275417),(69,76473708765689468830515373),(72,16711983320),(83,465561775529117575319551556915063255744546),(94,134704335896755),(95,64383048328715367900954771),(96,4462660009175483986075022432845856),(98,4464634533977927385120),(106,1103507267192979656),(118,9335174027361922941128),(121,136904768684089),(122,133055268962363),(124,123616834470152191827386402),(156,133055269781590),(180,529896372116492808277625323552),(190,11806208973588706598929),(191,83572547657757),(202,1139540462862180509),(203,163830185680906),(205,23757471843),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(221,136355885326525),(225,1089992070465749194),(226,118211795427475),(230,1085497817962438868),(232,16912957470),(235,819750800968704134),(236,1035927981128999046),(238,7302553858654636807934968194465862),(239,212523165492200682788326650029407069528578917757329434),(253,792729752825872427),(254,13577366650333038239821),(258,117657945448526),(262,837765199746654346),(266,100059920646177),(267,1139543211306008777),(297,139104932995265),(304,16616688732438838669006218255830958086),(307,11289920815357093109778),(308,97025631923314146025013280),(310,1139543208688459806),(311,1049465171511795922),(312,1116998266677551168),(315,837769598330101906),(316,1089973376620331187),(317,1089971177462849682),(318,1067447679351627914),(319,1089973376620322962),(322,4612082370932482768925),(323,3394561215127013769238),(326,1139547611231699126),(337,11437526296992653131814),(342,837771247530205330),(344,139102986281117),(355,55314591967526261657600136),(367,10588705850325903794198),(371,1121530463943147702),(372,129757540229307),(373,10551929453568162258958),(374,15168282794),(375,391857152744218649),(378,1026942225639629000),(379,1121528814205984976),(386,7084252354570109820987),(394,1139544861982597307),(396,1139547611097399465),(401,1139547611231748280),(428,14794739153262386675778),(438,4169450606598625550368),(439,1090003616613032137),(440,12027736550504451858438),(443,15167996043),(445,1121514518809747640),(446,1035946125889290383),(453,133606300901577),(454,1121529913046376658),(464,181424519471114),(470,13245271208861257801798),(477,62871706699349633019265160),(491,1139536064144801946),(495,1121530463943147701),(496,136904567341208),(503,1121521666105204940),(505,1139543212178481356),(506,1522279351851835410),(514,12886081569),(543,851282596369686674),(549,1139544311152943261),(553,139102986543292),(554,13872496542762007986201),(560,4169360520861242884110),(565,133605428011155),(568,1117012018828288152),(576,1581110),(581,4464634540574997348384),(583,1585335794216992797),(584,307039356319737415769300418588),(591,1139536064882999453),(593,9335169527061703000269),(598,133605092442251),(600,1121523865060974745),(602,16242229475),(603,396360199998488593),(606,13282196222757367775272),(614,1139543212379734217),(621,8560329705973257461929),(626,3246987288378746650656),(627,1121530463808970968),(628,131953609809974),(629,96723400612527874823880736),(632,1139543212379472041),(637,125359158263965),(639,1080992019110232232),(640,74962293209726508034818248),(641,1117024664621220008),(652,1121523315305160857),(653,307042076661126502511570075692),(655,16174915754),(660,963872585039691799),(663,1135039063399170220),(670,15906709713),(677,8892393620597372199057),(679,66498705325465972417650828),(680,13577348635934461657136),(681,1040450275608019079),(693,13872496542212319518776),(694,6774572421017909044438524787998786),(695,14942159955973048975366),(701,133053121257526),(705,1135043461982863572),(706,124806650757288),(707,1117027414004367540),(708,9298276039463032750258),(710,222104301953034),(715,963870386016215063),(724,217711624732730),(726,37783396483986388337492048),(729,58337349238422802915295372),(731,1139547609419415733),(734,391851652568793113),(742,14351864145614343323654),(743,1135028616293875868),(744,14315123789751604543522),(745,2312442300355490579888528234397714),(746,15089733908562725388294),(747,14499591230488700059682),(748,76473745668182069678473425),(749,3449143),(750,34155991687204313848217632),(751,1292563883072208918),(752,3547423),(753,3350793),(754,34458075653734221088358466),(756,3547417),(758,3416349),(759,3383583),(763,16980418780),(764,529893348547132766998019440671),(765,11695686131284848214050),(766,3187015),(767,1085495068377874637),(768,3252579),(769,1139547611231617208),(770,7121262966551994310710),(771,65288783476248604570755208),(772,13208413754460270772294),(774,963869287847886934),(775,11326598117525976858630),(776,3350835),(777,3383607),(778,1121523865061171353),(781,3547447),(782,3383611),(783,13872496542763753201720),(784,80273610948638),(790,3547457),(791,8338851670303486361755),(792,3394597274164025098262),(793,3318099),(794,14942313105852063088706),(795,1035926881885814886),(796,15052993570294320398402),(797,1089951383434608754),(798,3187019),(800,1116972981198831736),(802,9150404751430072582169),(804,72846340947973834312122568),(805,3514703),(807,3187027),(809,1544791853705740358),(811,10551929453568162258970),(812,1121523315976634537),(814,3514711),(816,139104395927753),(817,299616552525258930575983132742),(819,1121523865061171369),(822,1139547611231781084),(823,1121530463943188665),(825,1139531666299461789),(826,1026919683100868776),(828,2941281),(829,1616854393935183942),(830,1585329197147611168),(835,1117024664621359281),(836,9187564044325960188108),(837,11806208973589243494429),(840,9335156008563756302517),(841,139104530301141),(844,116009685147786),(845,1085489020191482032),(847,133606166577322),(848,1121529913046130869),(852,133605830836371),(853,102266796220470),(855,1134992876326101023),(856,133605831188693),(857,123615100291544634567647238),(861,133605831123122),(862,819754099772031030),(876,1044962120431968431),(889,133605831155925),(902,24181431311140196295327758),(903,963853886832238615),(917,133606166700245),(918,1544783056068943903),(920,819735405792378934),(922,837749804301860922),(924,864771402066083904),(925,98967590600782),(927,14315123807345938333762),(928,23879015370781403396653070),(931,9335174031210750705864),(933,1445722007819452472),(935,1135006073687965820),(937,14765605011),(942,12617969311018801094687),(944,15532703509397612847192),(945,75263159357832243644145800),(947,8966158076695654613196),(948,9298253519815964197066),(1002,8929251051358054056050),(1008,1116991675178483832),(1021,1121521666105114777),(1022,138554572750960),(1023,1504264403250921542),(1024,125359158403281),(1025,3383655),(1026,2629919),(1027,1445673074652561430),(1028,1117024659184681049),(1029,3449209),(1031,86446313061697219199238175),(1032,3088753),(1033,133606233923782),(1034,1026940026482163865),(1035,36574175471417936736157721),(1036,4464634531778367258656),(1037,1585315452715278367),(1038,13872496542763753201752),(1039,2892063),(1040,1589788262728384526),(1041,73450582312183234219262006),(1042,12322934004626561294410),(1043,125358554308808),(1044,131951059673118),(1045,3481959),(1046,74962256293719262832951494),(1047,1026940026280878283),(1048,3023183),(1049,119311374590104),(1050,8412683683694915035271),(1051,9335169526511208620205),(1052,118211527385238),(1053,16912072763),(1054,8892375605098747134086),(1055,1288059732078305294),(1056,837771247731761298),(1057,139104596893867),(1058,139104396050640),(1059,1121523864993988761),(1060,1139547611231568050),(1061,19647258394216945615552526),(1062,851266649557827642),(1063,1121530463808848073),(1064,3514721),(1065,2892097),(1066,1139543210836074669),(1067,3481935),(1068,86322065752122),(1069,1134987379708313724),(1070,133605160050886),(1071,544755278406032920444406988938),(1072,1139536612692541596),(1073,36574286084320138514333728),(1075,3449175),(1076,2810143),(1077,26599578080272879938953242),(1078,3383639),(1079,3088727),(1080,2547999),(1081,963870386218524806),(1082,2810191),(1083,9150548936445525671993),(1084,139103523545288),(1085,1117010367546597430),(1086,2892119),(1087,16980418748),(1088,16309330098),(1089,972895730300936330),(1090,1139547611231699122),(1091,133606502359210),(1092,3383631),(1093,2892111),(1094,1139547611231748312),(1095,2744607),(1096,9298276039463033012434),(1097,837768498281513018),(1098,1094500068206264470),(1099,1044962120432017583),(1100,118211594018951),(1101,1134992872366907451),(1102,8929061886975671803965),(1103,114912589840528),(1104,102265051635847),(1105,7563885732483294199948),(1106,16309330130),(1107,10335526995),(1108,74962293209726508034556072),(1109,15369437304),(1110,132505715417264),(1111,3481969),(1112,1094502268303753416),(1113,13557538989),(1114,65289669010057027776749704),(1115,2028448957264014187361744988487686),(1116,2028404384168011861222355525255174),(1117,1693488165703065656),(1118,15237276345301798739990),(1119,1116976274834137143),(1120,138548129792081),(1121,9335079442972581363900),(1122,15167873163),(1123,1085497266260017296),(1124,15167774859),(1125,13872496541113814548536),(1126,139104396001450),(1127,139104597450972),(1128,864757652734271518),(1129,1139536064144818376),(1130,19647258430258388293386262),(1131,98416425255046),(1132,139102986403957),(1133,139104060407989),(1134,1103514963975757970),(1135,58336906516558436010918024),(1136,62870599741574576577020040),(1137,1085497268072218825),(1138,16106790929),(1139,11806479192865622130720),(1140,9150449786876590481433),(1141,133605092835482),(1142,3449191),(1143,118211594215559),(1144,8412710711340798935190),(1145,16175112368),(1146,7084401006900703273116),(1147,7084401006900636123292),(1148,75264635363109006095352008),(1149,14094393483),(1150,151046518514938761147261861910),(1151,136905573728361),(1152,8966135548799832473746),(1154,3023201),(1155,133605160050838),(1156,16980222106),(1157,34155069322960886986653713),(1158,10551893412126692425745),(1159,1585317652208025625),(1160,1121530462063894697),(1161,136905573990569),(1162,118211594494102),(1163,26599578134303431016529942),(1165,8966153565944704819334),(1166,14094540954),(1167,10551929440923711389721),(1168,127007620407462),(1169,134156727935186),(1170,139104597278893),(1171,26296202859679909463449614),(1172,133605831139506),(1173,1139547610493149365),(1174,16980394189),(1175,1121528813870252208),(1176,3247018814125625311254),(1177,3246987262537337356310),(1178,3246987262537337356302),(1179,26599578134303431016529945),(1180,10551803340134145040406),(1181,133605831139509),(1182,1121529911972421813),(1183,8966135551548611543186),(1184,1657386792527921231),(1185,127008761258150),(1186,1292568831210225696),(1187,1139531666299707580),(1188,1585333594590093344),(1189,8523413684433464967302),(1190,1040450824424702118),(1191,133605092892873),(1192,8523422700980582056135),(1193,1589832798117363792),(1194,1135033558256771143),(1195,56630687883294),(1196,118761685827607),(1197,9150666051479267508390),(1198,1035946675981140168),(1199,1040450275608436886),(1200,9335147001364501561498),(1201,1121528813870399654),(1202,1121528814205796553),(1203,118761685926023),(1204,7626978369070845925781767211909152),(1205,138551350526011),(1206,4169450606598894059600),(1207,1044962122311319752),(1208,1121523865061089449),(1209,132506319167658),(1210,187),(1211,849303339624973870246088081440),(1212,138548129259536),(1213,1121529911972389045),(1214,1612413468148555846),(1215,3394592766715301666838),(1216,1062973769357050028),(1217,1139536064144842952),(1218,500916249596007452038377671161135122415682),(1219,1504264403250921486),(1220,11031450212346624032774),(1221,1094502817858248858),(1222,2434149150677748454006948261855266),(1223,27808245686013319186735121),(1224,11437373169657520209951),(1225,98967590600734),(1226,864790096045736000),(1227,1040455773099180166),(1228,133606166544550),(1229,8486466149785069477952),(1230,133606233923750),(1231,139103388950701),(1233,1860030631871332366),(1234,139104396050608),(1235,14764630091),(1236,1139547611231781052),(1237,139104395952309),(1238,9335169527061367455956),(1239,1121523863249158325),(1240,819711762869313590),(1241,435806883542358030672054009992),(1242,1135039062660710570),(1243,1085466478122491934),(1244,132506319184045),(1245,117112015749264),(1246,9335169527061367455961),(1248,6775144348107096136484854834585618),(1249,1085494518957547718),(1250,1094507216106086601),(1251,1585329197416046624),(1252,13577348635934797389872),(1253,132506990485703),(1254,132506990485680),(1255,124258371199115),(1256,1085495067505336465),(1257,1085466478122246174),(1258,65289410570967669760229521),(1259,133606502359242),(1260,9150675058121249792105),(1261,26599578134329822517215302),(1262,1139544311555596466),(1263,1139544311555612853),(1264,837726161378795578),(1265,8296332496021207130562548075782162),(1266,103375628089503363965288518),(1267,1139540463399272636),(1268,1121528814205984944),(1269,139104597450940),(1270,14765236363),(1271,914332989407846546),(1272,8892357580805304320145),(1273,120960373448861),(1274,1139544860908757149),(1275,68915413320611904489603206),(1276,133606233923655),(1277,819684821075894287),(1278,16175087821),(1279,134156727894231),(1280,968389381894381703),(1281,12323911273100780077126),(1282,133606166700233),(1283,133605160050823),(1284,120959836577949),(1285,1121523315976298665),(1286,14094123083),(1287,176477790994464),(1288,3394597262067920994336),(1289,1121521114201645228),(1290,851282595832750218),(1291,8412526040113959207050),(1292,11437373169657520111647),(1293,1121529912375124149),(1294,11806208974138932191257),(1295,139104597016733),(1296,1121498023584800846),(1297,12322888959833724805134),(1300,117653516066849),(1301,1950094376806318105),(1302,1441218405574606873),(1303,9335137998564904116400),(1305,963137300016918435382201303046),(1306,117660227444822),(1307,1121529913381609641),(1308,963137299869344482792256454666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9403b81bd03f5 0x184c30e81610546 0x21dc1a186230bde 0x46c3ce87730fa2) (w 0x171411288f681ef 0x3d407b85710cda 0x1c6c3e980c10dfe 0x28d40b4805304b6)) (q (w 0x62413e40538f12 0xa440aa81590b96 0x2c05c80af036a 0x9f2060c27f04f2) (w 0x5540ac8189044e 0x240400580b9015e 0x17142e38559017a 0xbec18086ff0182))) (q (q (w 0x1f4c3c4816900a6 0x1f3a029c79d146a 0x1e2412d8263009a 0x17e438d404d8ee6) (w 0x14e3c480530f3a 0x2622060c1d30469 0x24e40cb80dd01c2 0xb9409d8211009e)) (q (w 0x18942f7861d0bda 0x1fea027c11b0c46 0x1f242b8859d092e 0xd0c15b887701ea) (w 0x126c37f804f0f3a 0x1c6c3b9873d0f5e 0x126c37f404f890a 0x13e3ce804f0602)))) (q (q (q (w 0x126c37f830111a9 0x13c3728597057a 0x1dcc3c4804d00a6 0x1c6c3ce8a350fa6) (w 0x1363ce871b02ee 0x132027c5710b89 0x27344f3404d866e 0x22b41e1836480a7)) (q (w 0x47451940e18a8e 0x47606e8a3881ef 0xa32026c04d0eb5 0x248447141378966) (w 0x5a628e85468277 0x3820cbc5970e35 0x4742e840e1883e 0x8641108510834b))) (q (q (w 0x1524296868883cb 0xf944f841ef8a8e 0x1d6a108c1ef03f7 0x170a113c04d067a) (w 0x3b2131c2970526 0xe542ce427993fa 0xa8e25989de84fb 0x133a1d8c3e711c5)) (q (w 0x11b42d043e5837a 0x1bd220ac2cb09e6 0x183c13344cf857e 0x15de03c87c28a5b) (w 0x482057c0af021d 0x10da090c0030bd6 0x14b21a9c34f06a6 0xc42296c1990152))))) (q (q (q (q (w 0x1f409043118bf6 0x157417345cb80f6 0x87c4f442e78ab6 0xf64498455d844a) (w 0x1b321b4c369089a 0x179e47286c707b6 0x11ba27ac4f509b9 0x16742cd841f072a)) (q (w 0x17e612a85488bd7 0x17ee45f86450db5 0x182e45f88e90dbd 0x10ac2cb80db0dad) (w 0x189610189728c1f 0x1672322c00d142d 0x43a335c57f05a2 0x22943ee468985b2))) (q (q (w 0x1ab63ee87d48d47 0x2502364c3a50a21 0x18e2366c9c7120a 0x1682244c48d0912) (w 0x16bc43146e589da 0x10404b45af8b6a 0x2400780108b6b 0x1bfe14886748023)) (q (w 0x54a39ec5a70f81 0x14a24ac4950192 0x26a2029c8f30a3a 0x1d023afc525065a) (w 0x10a23b9c34f06a2 0x1a404c47c7888e 0x1f2e02081088f93 0x1ada3e8c9c70ef5)))) (q (q (q (w 0x16723e9c181030e 0x29a3eac2d10aea 0x1652406c88910da 0x1c1a432c2bf089e) (w 0xafc3e144cf899e 0xcac44948778ee2 0x60437e48a5865a 0x22b616e81108dfb)) (q (w 0x1be245fc5750b35 0x169c3c148e382de 0x23a62d2878291cb 0x22a47bc2190c89) (w 0x187c3ca4903864e 0x1ca230fc78f0f22 0x169c39246af8d5e 0x224c2d2874e920b))) (q (q (w 0x169c2d287f69233 0x1e5c2d1879292e7 0x6143d2498992e6 0x5cc36f49a18dd2) (w 0x61436b49bf82ee 0xdac3f349df82ee 0x285e22f879493e3 0x1372512c2c50b6d)) (q (w 0x1b2c0084a2786ce 0x1b540c186b68023 0x8744eb417f82fe 0x285c36e46b78d3e) (w 0x5d40c186d68d97 0x1ae40b986b48307 0x92c1a641838306 0xc8435646b9831a)))))) (q (q (q (q (q (w 0x221633a88848dab 0x180c37984fd08dd 0x6d448146f38646 0x285e28e89809207) (w 0x179a35cc3250d71 0x6341a64a31812e 0xf744d1418d8626 0x244fb49a38cca)) (q (w 0x168c3a749f7801a 0xc4c0c5834c8b47 0x1b7422887888627 0x12600e80488e9f) (w 0x183a4c5c4c11315 0xc7c452460f8542 0x240e1298902914b 0x2632454c8f31151))) (q (q (w 0x6d404544b98972 0x12ee25d851a8117 0x7ba0ccc19904c1 0x6dc10841ef836e) (w 0x38647980e08423 0xa12108c24f0421 0xf741e642618302 0x146e1ae89ba850b)) (q (w 0x1a424c6c21d0c89 0x6e443c85c50946 0x255e4ab87208d23 0x1b024ddc9e10f1d) (w 0x28ce36789e18b4e 0x28d637585a70db9 0x1e3a51cc3210699 0xd4c3d74a3b89ae)))) (q (q (q (w 0x2724408881c947b 0x1e2622787889023 0x11ea3b0c44f0ec1 0x113c3f049c98802) (w 0x241438947e18c1a 0x224c2d386ac920b 0x29062d38790947f 0x169c3ca4a438fde)) (q (w 0x3d43c44a458fea 0x1e5207aca45089e 0x9441a647898f12 0x12b609484ac948f) (w 0x1e1a4dac19f1369 0x277c38a4a4987b6 0x53404d49bf937e 0x61436e414d813e))) (q (q (w 0xcf400b49df8f06 0x266e4cd879a9497 0x1e6a526c17703a1 0x12143184a4f87b6) (w 0x18c6241847f07da 0x1e1a528c5a70f4d 0x624084473d8e7a 0x1c5252ac0c314a7)) (q (w 0x8241bb48e391c6 0x295e2d3878686ef 0x29660c081770de1 0x5dc31048e391c6) (w 0x296e24d847c8c43 0x1aa2310c6210e71 0x10404d427384e6 0x297603b80988d53))))) (q (q (q (q (w 0x285c466821b0115 0x684466858894bf 0x16260d1819f035a 0x2986466821b142d) (w 0x1aa636786a90dd5 0x26ea517c5bf145d 0x10c44aac9550b4a 0x15924ddc66510da)) (q (w 0x2572531c0b90176 0x61435a4a65883e 0x29443c14187830e 0x1c7c0bb87a08d6b) (w 0x3be07788948e3f 0x294626084c30a81 0x26d20cbc60f032d 0x2172307c1a30356))) (q (q (w 0xe1c21e495192a2 0x1b740bc86f6936b 0x182e305876c82f3 0x110e01480250885) (w 0x201e50e80d7100d 0x139a4d1c9a30951 0xef434d4a678aea 0x29a619b80168d37)) (q (w 0xede1db81e50d35 0xab2535c4f912e1 0x24447c42ad816a 0x20d61ba883491f3) (w 0x1592536c3bd0a81 0x29be2208901016a 0x42a2efc5df02bd 0x2732538c0c301ce)))) (q (q (q (w 0xf6c3914a738a3a 0x6c41974a758e32 0x29e62b8866e94ef 0x9de13b88410c0d) (w 0x268237ec6fd0f35 0xf744c749a187b6 0x93c12a8892931f 0x1e0c0bb871284ab)) (q (w 0x13d60e584f494f7 0x29f61bc81d309bd 0xc4a4c7c175131d 0x106c532431385a6) (w 0x299608081508837 0x8d2442c5851109 0xa9c11b8077037a 0x178430d834702c6))) (q (q (w 0x13e43334a7f8c5a 0x165c0cb87108ccf 0x165e3298430832f 0x7ba329c2ab1081) (w 0x21a421b41ef849a 0xa400e839a849b 0x1dc44938718803b 0x8f442548418f76)) (q (w 0x117431c492780f2 0xa5c16d445988b2 0x2a0642984aa88bb 0x46c0be880502c1) (w 0x20161cc85a082fb 0x352541c3db0f81 0x3562d0859d09ee 0x167415a83390179))))))) (q (q (q (q (q (q (w 0xad64478986817b 0xd1a542c49f02b5 0x46c0b0426984d2 0x2a260bb8724950f) (w 0x22da545c2490d9d 0x24ba20bc417014a 0x12e245bc2f70442 0x2940af41e383c6)) (q (w 0x1022052c0d301f6 0x125624d847d092a 0xc840a388df0d59 0x94435644b9864a) (w 0x40406380970d72 0xb3435640ff81fe 0x92c12881130203 0x26404b815b1002))) (q (q (w 0x1fa246fc7dd01fe 0x26f428b84dd1022 0xa7c2b384210b06 0x111c343812b04fe) (w 0xb343b181130fea 0x95c12887ef0d5a 0x1bc03684b9046e 0x52638281430292)) (q (w 0xd34080c2d30201 0x12e446f806d0292 0x3a4015801f005a 0x2cc094863b004a) (w 0x1c1436786eb0f4e 0xd341948988804b 0x636080818d0293 0x91c3b2425780da)))) (q (q (q (w 0x16d2123c70504ae 0xc9419086ad04a2 0x1c1412380ff02a2 0x1ab406385b281ff) (w 0x2360c6808d04a2 0x1b41928a650d71 0x1c1401280ff011a 0x5d40b786eb0d9e)) (q (w 0x1e9c0b3872502e6 0x12544c440259512 0xef419983651072 0x109408180c30142) (w 0xc9435c815702a2 0x2363ee824b00da 0x1ab412883130291 0x3fe0468101018e))) (q (q (w 0x4240a880410da9 0x3fe046810101fe 0x31c0a78a470d59 0x28e435641498202) (w 0x5240848041012a 0x1c14046810101fe 0x1c940ba816f0d9e 0x9454487a702ce)) (q (w 0xd3404a8108811b 0x1d9207fc1470286 0x25c02e863b0106 0x282081c1030186) (w 0x13ea0a1c10b1002 0x56c0a181498086 0xc9435c81030fba 0x1ab2081c24b00da))))) (q (q (q (q (w 0x40419081450f96 0x4240a4815a829f 0xd3412886ad018e 0x40c08080ff029e) (w 0x5d40b786cf0e0a 0x2a243d381670fba 0x96392808d004a 0x9437581730e49)) (q (w 0x2364f98988804b 0x1f3a080c3bf0a21 0x344012891f088a 0x20940e987e88207) (w 0x205401a87cf0062 0x178444481030dd6 0x19c433280d106ce 0x5c255893309ca))) (q (q (w 0x1b3c23083db00ee 0x233c3f787c11216 0xe7408a863b0e4a 0x1f744698a5b024a) (w 0xd841ae8447004a 0x23620c808d0842 0x2a02081c9d906d9 0x1bac3fa8a2d07b6)) (q (w 0x111c3ee881507de 0x1df4407875c8293 0x178443687e9112e 0x1394338866506d6) (w 0x1fbc1ed80170956 0xd941f98389072a 0x943ee83a30f82 0x1c94046839d088e)))) (q (q (q (w 0xcec3b2414f8f9e 0x53e0a7818d9312 0x1152123c5e102c5 0x17bc405862309d6) (w 0x40a125c2c30be6 0x5c31d87ef14fa 0x11f420183f30a0a 0x940af81150f82)) (q (w 0x1f741dc8517088e 0x202c31189688207 0x1d92128c5f30bde 0x35c12bc77d067a) (w 0x9416182510206 0x1bac3fa8725088e 0x1f744de83b9102a 0x14420b4103829e))) (q (q (w 0x57c07d80fd002a 0xebc2f085e9107e 0x164c40c80c50d4e 0x1df42b382c101ae) (w 0x1e9c19483350b8a 0x20541bf86eb0206 0x1fd44de83b906ca 0x1d143da87db0fba)) (q (w 0x1c940468447004a 0xe8c1f74103829e 0x53c3ee810304a3 0x28244c44103831a) (w 0x63619b8764829f 0xf6c17d88d91031 0x1fd416187c10292 0x20541f787ef0dd6)))))) (q (q (q (q (q (w 0x52622387dd07e6 0x7d40fb810908e1 0x51c35683c909ea 0x114c1958141028a) (w 0x24b425a81d309ba 0xac43b281490a46 0x10e431d818d0f4e 0x1d4c0e1847f0876)) (q (w 0x234081814f08f6 0xf3a046c9ed004a 0x5261ed84ab1116 0xf320a7c87507a1) (w 0xf744d1427f9062 0xb361268164853f 0xb4e10f82230141 0x19741e589a7086d))) (q (q (w 0xc4e30b861910ae 0x4541e5888f0cad 0xc8623d847d073a 0xc9616c82d10c89) (w 0x42a194c5fb0c15 0x45438643b9819e 0x105e23d83d7073a 0x215c21b89a707a1)) (q (w 0x3942f985f510ce 0x147413c442585d6 0x656295819484f3 0x14ac4f482410eb1) (w 0x139c2bf83190e76 0x10ee43c85c48633 0xa640d683ff0851 0x170427b88788533)))) (q (q (q (w 0x14ac3de84538b32 0x11c65358a250e76 0x169c3c382031199 0x11c42b884b50f82) (w 0xc645358a250e76 0x11c624284a88407 0x169c3c382070eb1 0x125614688cd0f82)) (q (w 0x125425a857108a5 0xc6410187bd0a3a 0x249423985128407 0x7d439d85251086) (w 0x15c42af828d058a 0x1d6218cc603111a 0x1f042d387870676 0x96c4c844538632))) (q (q (w 0x158c3dd87710e32 0x11cc309838b067a 0x16141a088b30c46 0x26a4336826305f6) (w 0xd060fa82b70ae2 0x13c24d86fd068d 0x161434b82930c5a 0xd0428b85250a6e)) (q (w 0x7d427082b70f36 0x1eec22886308683 0xe2c23a870f02e2 0x1b8c02785630e32) (w 0x2884149828b0ee2 0x149428285851426 0x12560fa84b50ae2 0xcf42b1825b1081))))) (q (q (q (q (w 0x26c239838b00ee 0x1d7c11188b30dfa 0x26a433682630b0a 0x8dc11e86c7092a) (w 0xe641c887590682 0x15c415b81f511f2 0x114c25a8603111a 0x80e10187bf0f36)) (q (w 0x1e1a18cc4b30631 0xc643e085a70676 0x201a101c2030eb2 0xe1c26b431982e2) (w 0x21dc3cd434192de 0xccc19a804c88a7 0xb1a24aca290f3a 0x12aa163c03b01d2))) (q (q (w 0x19942ca83470a66 0x17cc2f7880b0c46 0xd741c783b88973 0x13ae14989ae8773) (w 0x1682289c2cf117d 0xee222ec59908ba 0x11f20c8c3930322 0x2822179c55b05e6)) (q (w 0xcec3ad43b98746 0x18243d1404d809a 0x112422686388a67 0x1dfc4658778889b) (w 0xfc44e08a028a6f 0x21b4406843106ae 0xdac25586651112 0x10c04a8a8487e3)))) (q (q (q (w 0x84c14488b8812b 0x29407d81e1002a 0x560b180fd068e 0x29623d89ef08f9) (w 0x1e0a00ac0150685 0xbaa07dc795057e 0x7863be8725004a 0x84e0d7852b1151)) (q (w 0xfd2144c8170dd5 0x156e21a8437081a 0x2274181849b0fed 0xae44c843038f26) (w 0x1f407b81990ba2 0x1ed40f0865700f6 0x1c9401287450fb6 0x243454540f78efa))) (q (q (w 0xf5c2708115134a 0x233c2b3841d0b22 0x1c9401287dd10f2 0x189c40586230bde) (w 0x29cc27786d883c3 0x9e22c1c51d1396 0x14743ee89e9096a 0x126c382427994e6)) (q (w 0x1ab403c817d11b6 0x1d9412482410d9e 0x14743c98725004a 0x5a40f882370f82) (w 0x1a420bec989108a 0xd2452f86ad06de 0x1e9c19b82531206 0x5a442281f102fa)))))))) (q (q (q (q (q (q (q (w 0x8d43b2417d9312 0x107410d841700ee 0x233c4d589ad0d5a 0x13c426a887913ce) (w 0x1f7413c854314e6 0xf4c3e0851d004a 0x21e44d58a3e8693 0x1d942c182450482)) (q (w 0xdbe3c989730fba 0x297c4dc89ab0c89 0x13c41a48879119a 0x1f741b7827914e6) (w 0x5f4482879312e6 0xafc0f0834282fb 0xd9419e82fb0efa 0x29cc3fa8a5f13ce))) (q (q (w 0x1e9c01287dd04f2 0x24b43e0851d031a 0x1e4c4b9817d096a 0x8641148a1683c3) (w 0x5f425a88cd03c2 0x57a0bec79312e6 0xaec0d2c07b034a 0xf3417082ff05fa)) (q (w 0x17844448345068e 0x14e434b868d0c5a 0x145c3e083db03c3 0x1454287877d073a) (w 0x8dc3b28229067a 0x943ed87b50e8a 0x1fbc0c687a7120a 0x256210cc79302fa)))) (q (q (q (w 0xd9c3e782a708ca 0xf2c1b584c901da 0x184c44487e913b2 0xd1c270862309b2) (w 0x9e601287dd0bba 0x16dc2d084fd147d 0x1bac3fa87fb01da 0x9e415b82bd057e)) (q (w 0x145c28781ff045a 0x1f6c3da874503c2 0x24b40be87ef0fba 0x1d9419e877d12e6) (w 0x94482818d0f4e 0x1ec08e41e18f26 0xaec0d2816084f3 0xd1c17082ff05fa))) (q (q (w 0x1a5c31685e1068a 0xe7428685170a72 0xcf43be8a8303c2 0x1f6c3da87450eca) (w 0x6343d38905004a 0x1f043c9817d0fde 0x26c021818e834b 0x21e402d82bb813a)) (q (w 0x49452d43498936 0xdc02281a9083a 0x17041978a3f029a 0x8c41a485c711b6) (w 0x6343ee850f0a1a 0x267c1bb8219125a 0x27a1a4c79312e6 0x18ec01b809b027e))))) (q (q (q (q (w 0x4fe23f87530262 0x124c03a80450135 0x25cc496813f0936 0xaea09fc2190f26) (w 0x1d624d887900ea 0x20d415f82890fd1 0x23743fa895b06ca 0x18ec4fa857f0b02)) (q (w 0x11fc23d87530262 0x8c409f86ad00ea 0x943ee8509045a 0x5f43f7818d0f4e) (w 0x1df41bb8219125a 0x1e4c4b9899f067a 0xb8446a40758692 0x35c15e85df05c6))) (q (q (w 0x1ab43398364827f 0x62404f81e90086 0x8d40de813f0dd6 0x1df44b980250fba) (w 0x100c3e7413f867a 0x178430d847d01ee 0xf3431d864d024a 0xcf409f80770106)) (q (w 0x140c0e2896e827f 0x16dc0ce81d906ca 0x41401080430d5a 0x27404d86a9020e) (w 0x1bac3868077046a 0x227402d811b0632 0x86401287dd0e0a 0xe744cf83770f82)))) (q (q (q (w 0x1df454180750a2a 0x24144b9892d067a 0x1d9411e86cf0f26 0x1e9c0be87ef034a) (w 0x126c09f4021831a 0x1d428a839d0042 0x1d941bb8a83133e 0x8f411c823b0d9e)) (q (w 0x6343d38905034a 0x25cc496817d0fde 0x863e082190f26 0x18ec08a854f08f9) (w 0x23c04980830e1a 0x16e1e9802500ee 0xc4c32685e101ed 0x1f3c1b5882501ca))) (q (q (w 0x1fa402d82351106 0xfa429e838709ae 0xf4c3e087ef0206 0xaa202dc39d0542) (w 0x1f3c1b580e50626 0xe3c26b88830fd2 0xfa429e81bd070e 0x1ec03e82350332)) (q (w 0x1c1408d870d00ee 0x943ed87b500b6 0x1e4c4b9892d120a 0x8ec11c83770432) (w 0xe740f0823d0d9e 0x1fbc3e0802107a6 0xcfc28787a702fa 0x25b202dc18d0542)))))) (q (q (q (q (q (w 0x10f426b89d901ea 0x11cc29e83870b32 0x121440088790b72 0x1f74287851700b6) (w 0x5f43f7879312e6 0xa1a02dc02107a6 0x10f408d87cf01ca 0x21e42398705070e)) (q (w 0x1f7424288010936 0x235203ac3d3004a 0x1bac31180d7117a 0x7e415b83250686) (w 0xd741c88393135a 0x236c17d8a3f07d2 0x142411680750b8e 0x241401287dd00b6))) (q (q (w 0x864496817d0f4e 0xa8419f899f0042 0x16e3c98973031a 0x57c15e82df0631) (w 0xc441a80d10dd6 0xd741c383930386 0x11fc08a80250fba 0x1e4c3a9863b07d2)) (q (w 0x5f40c687a7120a 0x12a44ec895280eb 0x16e429e89210b32 0x1d4242880110f2) (w 0x143411682310a2e 0xcfc1bb805b0a2a 0x63401287dd0542 0x25cc496817d0fde)))) (q (q (q (w 0x95c01083d30f26 0x15bc2c682e48043 0x1ec03e80dd0332 0x17bc30e816102be) (w 0x13540ff823480b7 0x16dc28c85a10d5a 0xadc15f84470fea 0x188c33283430956)) (q (w 0xc6437583db00b6 0x943ed87b50e8a 0x8e411b8765096a 0x30431d40758476) (w 0x171c4f681250a0e 0x1d417d889d0606 0x8425a8973022a 0x1f043b2833d0efa))) (q (q (w 0x6343d3817d0fde 0x23e11b8793120a 0xc0c2e3850508fd 0x1e9c3c9897305f6) (w 0x28fa049c021031a 0x141411a88db0396 0x126c158847f0a16 0x24c03a811b0e0a)) (q (w 0x8425a8973011e 0x1f043b2833d0efa 0x6343d3817d0fde 0x1d611b8793120a) (w 0x26b421284f3144d 0x100c1ff87cf06ca 0x1f7423f847d0a0a 0x23e48484b5004a))))) (q (q (q (q (w 0x12a408d805b0cc9 0x121424d870507b6 0x1ed43a28093011e 0xcf43be89730fb6) (w 0x8cc03b823b0472 0x1d404080830346 0x1f043b2823d0d9e 0x6343d3817d0fde)) (q (w 0x843c98025120a 0xf3c1c0848880b7 0x3e41ed84a90956 0x188c33283430572) (w 0x22742fa85ef10ae 0x45409281610e0a 0x20404181a300b6 0x8f4367807500ee))) (q (q (w 0x843ed87b50e8a 0x1f043b2833d0efa 0x6343d3817d0fde 0x205202dc025120a) (w 0x1f3c22089151306 0x188c37585ef0cae 0x2ec44e83450632 0x25cc3ee81250166)) (q (w 0x1e9c3b2833d0efa 0x1e4c0128905031a 0x18e203ac11500b6 0x206c20983b3070a) (w 0xf6c25485390a76 0x1ec03e80dd0baa 0x22bc428816102be 0x188c314862b0bde)))) (q (q (q (w 0x1f6c3da8745068a 0x3440af408f804a 0x1a5c2a9809d8bc2 0xf6c23d853911ba) (w 0x23428b85050c76 0xc0c2e285c70252 0x1d404782fb113a 0x8425a8973022a)) (q (w 0x1f043b2833d0efa 0x6343d3817d0fde 0x16c3c98025120a 0x28fc0e584dc80eb) (w 0xf2c46d84e106ce 0xf6c1ce85050a76 0x1c1424d82b108fe 0x18a408d8889115e))) (q (q (w 0x24c1a2808f0c46 0xcf43be805b00ea 0x8425a87c10eca 0x6343d3817d0fde) (w 0x1e4c0128973120a 0x16e13f85388043 0x43a03ac3b50775 0x6244ea408d807a)) (q (w 0x5a40f88844811f 0x1b2c16188188127 0x32c3e340bb946a 0x1e0c51f881b0b02) (w 0x28cc00b83370486 0x16c34a807910a2 0xe743c383db0a72 0x8dc3c6849b11a6))))))) (q (q (q (q (q (q (w 0x14743c885250a2e 0x126c482894700b7 0x126c2e380210b4e 0x1e3424d88c28183) (w 0x37624d85c68197 0x3de04181c90469 0x3d425b8a33002e 0x21642848967120a)) (q (w 0x234c3c38a3f022a 0x15f42c0842108fa 0x14943c6849b083a 0x32c06080dd0b8a) (w 0x30601085a70936 0xd9c1b5882d0f1d 0x3d43c383db13b6 0xe7428289130272))) (q (q (w 0x11fc1f6841907ee 0x1e443c6849b14b6 0xdc05040cb8a3a 0x16c25b83e91466) (w 0x111c3c3851d06c2 0x45424d84790852 0x16e065890510b2 0x28d4068803b0215)) (q (w 0x3d40bb8937122e 0xfdc48980dd8272 0x16c23d83ed0832 0x5140a08147120a) (w 0x16ec065811510b2 0x22942d5884d0936 0x10641fb80dc80b7 0x44c51a40cb87da)))) (q (q (q (w 0x159c43182b70586 0x297423040dd8852 0x3741f9879107d2 0x1e3425b8a33006e) (w 0xde0bb878706c2 0xdc223896701e9 0x1e34469839d148a 0x5040a389050196)) (q (w 0xbec08a8859028a 0x3b445285ab109a 0xd843c6849b00b6 0x296c20e85c0806f) (w 0x30424d805b006e 0x42201bc0210b4e 0x28d40fb81f501d6 0x12d418c837909ba))) (q (q (w 0xcf40e4892d0ed6 0x70c2888905041a 0x45442c81450282 0xd9429189090746) (w 0xcb442688a5006e 0x126c2d580c105f6 0xde01085a70f1a 0x111410684790a21)) (q (w 0xc643b580f1067a 0x1e3441a8375146a 0x28c202dc11506b6 0x8a4118832114e6) (w 0x1e3c3b5850f06d6 0x5c27a833d096a 0x5dc01f835d135a 0x28d2060c787120a))))) (q (q (q (q (w 0xe242de80cb8216 0x10240608367005a 0x4541ae805b0272 0x28d201fc905007e) (w 0xfa02dc76b0632 0x4940a28141028e 0x126c01b82b110b2 0x22942d5884d05f6)) (q (w 0x1daa01fc0210b4e 0xcf402d40c18632 0x1e340038409106a 0x32a02dc35d06b6) (w 0x5343b5838f0632 0xf6c3868077067a 0x1141218a730f22 0x6a405b80b110be))) (q (q (w 0xd741ad801700b6 0xe7452d88a505f6 0x5dc01f847f0f0e 0x16ac426849b006e) (w 0x302022c0210b4e 0xb2405e40c1867a 0x24dc3b58447038e 0x1a22065c3ed0632)) (q (w 0x32c51a80470ff6 0x6a420180b70272 0x52c4d6801700b6 0xd6c3c6804502ce) (w 0x213417d803706ba 0xfc52d88a50b56 0x11601085a70936 0x102405b80b1021d)))) (q (q (q (w 0x11c3fd82d9108e 0x11e27e835d06b6 0x17bc13285cb02c5 0x35c15e862311aa) (w 0x16e0b885a7143a 0x1e4405185cb08c1 0x111c23286610812 0x5c402d876b12e2)) (q (w 0x26b427e8047146a 0x169c39987850f1a 0x214c40d40b186ba 0x291451a86cb145a) (w 0x1cd441a8408816f 0x32e1ae835b0f1a 0xdc09980b10089 0x22942d5884d05f6))) (q (q (w 0x11fc3c3839d14b6 0x842d3849b007e 0xf6c05d403f920a 0x55403987870312) (w 0x24140bb8a4502b2 0x1ce05d8a44808b 0xfe24d803f0b8d 0x24cc51980d114a5)) (q (w 0x3ac08740b1896e 0x1e1a05dc44701ea 0x2ec524803d0162 0x11408a8859007a) (w 0x1161ad890502ee 0x20441ca84dd0f1d 0x2ec303802d0056 0x8dc04a885901fe)))))) (q (q (q (q (q (w 0xd340aa805702b6 0x1e3402287830316 0x1e4428b849b0562 0x159c01085a70a3a) (w 0xa5c522803f0b76 0xdc1ae8587053a 0x1e0c5248072808b 0x1e4451a817314d2)) (q (w 0x159c01085a70a3a 0x116022803f120a 0xc442ed825f0549 0x169c0af83190be6) (w 0x3dc39a405781ae 0x296c23f84030a12 0x8e400b8057022a 0x7b43c1819304d2))) (q (q (w 0x4cc2d082b705aa 0x1ccc3c5849b0b56 0x5cc0ed851d0f22 0x1ce2d389710ed6) (w 0x14141b586590f1d 0x25609c81c305de 0xf6c51a84fd00e6 0xd74158857f147e)) (q (w 0xdc2dd80450936 0x169c01f851d0f22 0xdac51d40738042 0x4e40e182ef0a0a) (w 0x1cc058c4650712 0x15fc51f84fd07b6 0x11424d835d0562 0xdc01f851d0f22)))) (q (q (q (w 0x1ce51a80210b4e 0x296c0aa84030199 0x9a411c8057022a 0x168415b82d50f06) (w 0x1e2c24d85ab0266 0x1dac0b981db0e66 0x28fc04a85a712e2 0x1e441ed849b0562)) (q (w 0x2c451a85a70a3a 0x1e1c1ed84fd00e6 0xd74158857f147e 0xdc2dd80450936) (w 0x169c01f851d0f22 0x15e4828a350042 0x13f402b87fb0961 0x1e34022857f147e))) (q (q (w 0x126c01b82b106b6 0x287c022c0210b4e 0x1ce1ad883480af 0x8e415f82b903c5) (w 0x20944a083450686 0x1e1c45788570c46 0x195c1ce85f50bde 0x1dac03981390386)) (q (w 0x21640a28141058e 0xd74399878d022a 0x5dc45282fb06fe 0x2562d5884d0936) (w 0x138c1b384db0f1d 0xf6c1b684e509c2 0x3d420180ca8163 0x29143c380170162))))) (q (q (q (q (w 0x11fc023839d0a0a 0x22940bb809514b6 0x126c2d58057109a 0x1e4428b80370f1a) (w 0x842d3803f0a3a 0x15ac1d78490808f 0x1e2c3658087016e 0x189c40585a70f0a)) (q (w 0x5c452282c30686 0xdfc0998911146a 0x247c02d876a80af 0x188c00b85ef067a) (w 0x5c43998785068a 0x30202dc5a70f0e 0x25639987850b96 0x13f422389710ed5))) (q (q (w 0x188c5228433143a 0x17cc2f7824b10ce 0x296c1f6809502c6 0x3dc0d488590146) (w 0x28cc02d8237002e 0x14a42848787124e 0x5c402b81390386 0x4cc17d884d114a)) (q (w 0xdc1ae849b0b56 0x169c01f851d0f22 0x11c51a80450042 0x2414022849b0b8a) (w 0xfe0918150806f 0xbaa022c3db102d 0x132a023c0e5049a 0xf3c1ec83d50bca)))) (q (q (q (w 0x120a02bc8571056 0x38202dc47f0b9e 0x90433a40959002 0x2de1da81008163) (w 0x2ee0b380970809 0x1e1a060c2070a1d 0x16943f640cb938e 0x12cc53140cd8f1e)) (q (w 0x114406d843481bb 0x3c605c819e81c3 0xd0c3d484550dbd 0x17cc2f7880b0c46) (w 0x1b7c49b879c81eb 0x1fec04640ff8e2a 0x74c4a1408d8596 0x40e402810e8203))) (q (q (w 0x4161ae857d0875 0x1522083c44f094d 0x113c25541098492 0x26442aa875c8253) (w 0x5061b58424827f 0x26320a2c4f90a91 0x296c471414b8986 0x1c540b586c2829b)) (q (w 0x157a0aac7d30df2 0x125c25141598ae2 0x3de12180f682b7 0x252082c3630209) (w 0x2944280409591e6 0x5f61ae841a82e3 0x105a0c5c29b0531 0xd7c039418d90f2))))))))) (q (q (q (q (q (q (q (q (w 0x236074808c80e7 0x10ca0c9c469140d 0x4f4067419992ee 0x67615a8162819f) (w 0x41a0d2c8d10e21 0x6429641c390a6 0x28644c8830700a2 0x186c1a182eb0cae)) (q (w 0x43a00cc62d0bc2 0xb04062413d827a 0x4403c8992838f 0x200c4aa84ca8023) (w 0x78622884e483b7 0x2402042c2110109 0x69439341e98146 0x3ee07d876a834b))) (q (q (w 0x1dec3d282bf0fe1 0x13c112866c83e3 0x8660738a54840f 0x9a2112c81514e1) (w 0xb04022422d847a 0x1bdc1878796808b 0x91405842339136 0x8f61b584308163)) (q (w 0x52e286814b0a29 0x1c82125c9f10f7d 0xcba12bc77901ca 0x97e1498a3f05aa) (w 0x28fa132c57b0ed5 0x9a60dc81b3036e 0x18c10d8037065d 0x242428885c711b6)))) (q (q (q (w 0x26241d18523092e 0x21b409f890484ff 0xaf433886650c36 0x1e4451a89df0cfa) (w 0xfbc1f987fb0272 0x9a44c4878304fe 0x99401085a7088e 0x27b401b413f9496)) (q (w 0x144201bc9890936 0xe8c29185c7142a 0x1cf4534813e8513 0x18c19b8288827f) (w 0x144424b890904fe 0x9fe1d189890a46 0x1b3401285a713bd 0x145c242873d1486))) (q (q (w 0xb3c27085c513d6 0x16dc2cc829304c6 0x26242bf813f0cd6 0x149412f859c8513) (w 0xd94076857d020a 0x9fc09f82691312 0x267c00b4105806e 0x13f425a8a3f0533)) (q (w 0xa244c4810509e6 0xa6e06d897e820b 0x28fc0ffc1ff002d 0x4d44e3429d8512) (w 0x184c33886230686 0x39450c8a7f0bbe 0x13740de88830272 0x19343ff42b182da))))) (q (q (q (q (w 0xdcc09c80e514fe 0x1e0c0b682b106ce 0x1bdc00b8337120a 0xdc09f80210b4e) (w 0x9fc07681051486 0x1cf41d2839d04d2 0x28fc292829d0a22 0x4e613289890512)) (q (w 0x28fc09c84b50531 0x292c15b89890512 0x4e6082813f0b42 0x222411a8077130d) (w 0x1cf44e380170cca 0x5b62428511073a 0x26ca116c3e30459 0x5c1188209031e))) (q (q (w 0x6141168a33006e 0x5b44c486b5146a 0x28d44c485c7030a 0x18c098416d8d6a) (w 0x8c6284875308fe 0x1cf43a9839d0339 0x1dc04080d70352 0x5c11a80f7120a)) (q (w 0x3de4c4822d1466 0xdc01285a702f1 0x171c11880f6804b 0x4fc4b882651486) (w 0x7b40f382b7020a 0xdc0d7825f146a 0xb5435a80251312 0x5b2012c13905b2)))) (q (q (q (w 0x290c09f85990b72 0xb640f382b7020a 0x97c0f981ed05aa 0x262401b8139035e) (w 0x4fc08285a1004a 0x18b40798346804b 0x171c24284a90ce2 0x7ec11b87d311ea)) (q (w 0x13dc4b289cd07a6 0x147435a80ed06ba 0xdc144802504a6 0x2624134813f04fe) (w 0x941f9888c804b 0x3ce27b835f06b6 0x1e6a07bc5211231 0x18b444483470796))) (q (q (w 0x41625486710cca 0x41209cc6ab0f01 0x253c1138955080a 0x221c2a0839d07a6) (w 0x23dc127822103ca 0x9415b81ed1232 0x41611b84f706be 0x4fe0c3896b13bd)) (q (w 0x3320b6c07903a1 0x5b451183cf13f2 0x5e625486651112 0x1b4c01288c10f8a) (w 0x10f4082883c830f 0xfbc4b3803906f6 0xd7c1ad80250802 0x17e448c403989ee)))))) (q (q (q (q (q (w 0x13dc1ae821107ce 0x1e1c1ee817883e7 0x940c385a50d82 0xb6407b89cc82f3) (w 0x4fc3fd85a1020a 0xd6c01c822702f2 0xe60f984f706be 0x161207bc7fb0c29)) (q (w 0x253c537866703de 0x5e4026840107de 0xe419a80f70306 0xd741ad848503e6) (w 0x9407984f706be 0x19944df84a68073 0x25541f6843110da 0x119414582270ac6))) (q (q (w 0x166c337844708da 0xe42ba85130b32 0x121401284f701e6 0x107c2ff84a08073) (w 0x15d42cc84fb1002 0xbd40f240f38372 0x2540f68919036e 0x3ce01280f30b36)) (q (w 0x131420f88010c91 0xf0c53640f381e6 0x166427d85730942 0x24601280f30122) (w 0x15d41b283b71231 0x13e426080250ae6 0x8a419f40f38122 0x27f428f834b1426)))) (q (q (q (w 0x1bf207bc69b076e 0x12941e5820505ae 0x2c400b41058952 0x192c08283d30a8e) (w 0xe7426586650cfe 0x13402d895503b6 0x19d422080b90a42 0xab414582ab0ca6)) (q (w 0xff41c68563095e 0x12142ce80f706ca 0x33427d84f909c2 0x3cc04884c109da) (w 0x165a02dc039004a 0x89c058c0cd12aa 0x19c031891d07da 0x147c2578229041a))) (q (q (w 0xbd41b281e513fa 0x16c223841f012a 0x24427084c109da 0x27fa02dc039004a) (w 0x21e2048c879097e 0x16c129849b10c2 0xb5c19740398072 0x6dc1f0887f1156)) (q (w 0x126c43c80910372 0x4da02dc5710b16 0x6c427584ff0546 0x16e02d80248123) (w 0x564424828b0b09 0x19740cb8436812b 0x3ce1b584cb0cfe 0x1e8c38081810d99))))) (q (q (q (q (w 0xa3425780f30fce 0x286c16282d10406 0x25411383ed110a 0x244c270838b09e6) (w 0x942b8888d0c06 0x36c31840f386be 0x3de37e87710dc6 0x41625389a10949)) (q (w 0x1b9a09fc86d0cca 0x8f4219877901b6 0x3de23a80f7027e 0x24ac04a83ed08e6) (w 0x121401281b10a26 0x2e432940958072 0x3da09fc8490906 0xa34282813f07da))) (q (q (w 0x25444282c905aa 0x11941ca82270bd6 0x3cc2238a0508da 0x15c401c84850a4a) (w 0x145c02d835f004a 0x3ce20088f0812b 0x126c01280951351 0x3de24d832e812b)) (q (w 0x98c012888505aa 0x111c507413f8b7e 0xf6c1f8843482b3 0x21b43d1879b1336) (w 0x1e6439b866514f2 0x5641a1890f0f4a 0x111c15b80250a9a 0x5fa0acc465044e)))) (q (q (q (w 0x1b7a0bcc16705a6 0xc9c0bc81591422 0xe3c1cb813f065a 0xe4242844708da) (w 0xadc17d805b06be 0x292c16d413f812a 0x15c44898885064e 0x2541af85bf04c6)) (q (w 0x566012813f00b6 0x266c4e386790995 0x1e8c14684af0406 0x223427084850f4a) (w 0x1dc02b4179804a 0x1f5c3d987e70496 0x80c2f383db0136 0x214425384a90892))) (q (q (w 0x5e41a186290c56 0x223427084850a9a 0x55202bc025044e 0xb2c02b816705a6) (w 0xbec01c838b02b2 0xe641c884f3056e 0x88c10f832d111a 0x4fc4898885064e)) (q (w 0xd7c2df82630ae2 0x15e04a802500b6 0xc8c04ac3950c05 0x15e012805b00ae) (w 0x16e37785a50db9 0x179c35c81050f35 0x114448784a5030a 0x55606c81d0827f))))))) (q (q (q (q (q (q (w 0x566332886d086a 0x121422884a1027e 0x25541ae835b0072 0x2464279838b044e) (w 0x13f4012827d0aea 0x7a209fc05700b6 0x153421b855b07da 0xeb44be4179804a)) (q (w 0x5e6319863502f2 0x1fcc3e283ad06b1 0x184413385a50fc6 0x2ac2ad86510caa) (w 0x186c50c82a90502 0x10dc21a840d0d02 0x2ae072867f0cba 0x69c15c825d0549))) (q (q (w 0x1fcc3e287ab02f2 0x10d420681390b4a 0xf6c2b6417f886e 0x1e5c3c8878703fa) (w 0x10d4206837f02fe 0x16943c5417f886e 0x6fc0bf41838fc6 0x2ac346861b0c96)) (q (w 0x132c0ed86810cfe 0x2ae0bc86770336 0x15343a687f30f8a 0x3341bf8183004a) (w 0x255421b8435081a 0x1e1a0bcc13901ca 0x169439987910156 0x28f421a840d02f2)))) (q (q (q (w 0x60c012854d086e 0x3944aa80cd06fe 0x2ba055c2270272 0x11cc4808565016a) (w 0x20ac26584af0296 0x5c19b80ab0cb6 0x83c09f8a4b03a2 0x255413e85751232)) (q (w 0x13f41c580cd044e 0x13841ca84f30732 0x2ae02b8039004a 0x12bc25984cb0199) (w 0x277c0c2896a815f 0x293c3d2413f80b6 0x89c232885c8297 0x941b3881312aa))) (q (q (w 0x5fe41d878682f3 0x1ff20c2c0ab0b41 0x89c14d818787b6 0x614236846500b6) (w 0x2ac0bc8039090a 0x89a0c2c05702fe 0x1194082805b02b2 0x168419a844708da)) (q (w 0x2ac0bc8039090a 0x15c0c2813902fe 0x13444aa82268157 0x41606681bd11de) (w 0x89c20084690881 0xc6406880e500b6 0x1eac08d8233050e 0xcdc09c81d111c6))))) (q (q (q (q (w 0xf6c0128017067a 0x1694384817f0ffa 0x12142d287e509f6 0x56602b80390156) (w 0x4742b7807d02c5 0x5820c2c119022e 0x17440c2828704f2 0xcf409c82b9034e)) (q (w 0xd0c11d8239002e 0x29a43c18233068a 0x1e1439983db0306 0x19c42f0862d0dee) (w 0x6160e8817f138e 0x5bc0e841db8ffa 0x1e3427d86f703b6 0x15c01c848502b2))) (q (q (w 0x29a43d541598156 0x19c4316868b03b7 0x7a615b85a5138e 0x1eac0f7c2d700b5) (w 0x5fc0f4818102f6 0x121427d870902b2 0x16943f280390ffa 0x5cc0e8417b80ae)) (q (w 0x1eaa0f4c2d700b6 0x16a0f4c1e9149a 0x4e406981fd8596 0x1ec03e811d0ade) (w 0x17440e88161050e 0xbf417f823b034e 0x60c1a1834705c2 0xadc2d2874d0f72)))) (q (q (q (w 0x19c42f0862d07b6 0x1ff40f481db138e 0x2ac01c84850b4a 0x2ae02b817f02f6) (w 0xd9c4aa885d044d 0x5cc0f7878281a7 0x2084487417b82ee 0x6720d3c2270a52)) (q (w 0x259c0bf8859141a 0x34423280250802 0x940d3840111e2 0x5ec01c87fd090a) (w 0x13ec24c815903a2 0x15c02d80ab0f1a 0x28c0908286834f 0x3441ed807b00fa))) (q (q (w 0x23c44b3817f0e6a 0x942328401095a 0x1ccc01c87fd090a 0x5640e8817b0f0a) (w 0x1e3427d84990266 0x52090c0570156 0x17842f4891f00a2 0x1d3c48786710c5a)) (q (w 0x69c09082270a52 0x1e14399818300b6 0x1e0c0e8817b056e 0x121402b815914d2) (w 0x2a42e940158156 0xd1c15283090476 0x57c316861b0686 0x39406586710bc2)))))) (q (q (q (q (q (w 0x942a68121044e 0xadc3cb87330306 0x29a43c181d102f6 0x2ac24280390ffa) (w 0x246410782cb0272 0x54168805705b2 0x344079405182b2 0x2a61758163044e)) (q (w 0x2a42f786650195 0x54165813900a2 0x1ff424280250932 0x7440bd878d0072) (w 0x61402b80ab02b2 0x12140ac81d102f6 0x15c05580390ffa 0x7cc2ba8598802b))) (q (q (w 0x246201cc02509ee 0x1460dc81b3036e 0x245c0bd817712d5 0xb5c165813901ca) (w 0x1abc35c86d280af 0x1ae436040a98f56 0x2a42d287830dee 0x2a60b7817702ea)) (q (w 0x4c2055c9bb0955 0xf4c1e4807100d6 0x1adc02b80a90156 0xfb43a98527004a) (w 0x5423f811508f6 0x89c22381d10746 0x15e02887fb08d2 0x1ff447183db0155)))) (q (q (q (w 0x8240bf851f066e 0x11ec1f6822713da 0x9451b83a3002a 0x90c202406b9232) (w 0x2c427081f9066e 0x12ac31f86010336 0x21b442b86651406 0x5fc4aa823d0cb6)) (q (w 0x153401d81c9019a 0x11ec1f682d9074e 0x9451b80150746 0x2a6122814480e3) (w 0xf4c0bf83db0ffa 0x89c03581a900e2 0x541d187531232 0x1c647f80b080d7))) (q (q (w 0x111c02b806b002d 0x15e02887fb08d2 0x138427f80af13f9 0x8f432d882b0b36) (w 0x15d40d880cd12aa 0xe8c23d83ed004a 0xb9a035c17f002a 0x1ac25985610d42)) (q (w 0x11ec012857508da 0x11a4113805705a2 0x1443fd83a3088e 0x15d41ef4057802a) (w 0x15c215883280d7 0x7742f186848157 0x3f41b483dd0066 0xadc09f867d0956))))) (q (q (q (q (w 0x6fc0e0859b0a26 0x199405784d109c2 0x196c43685e91056 0x162c06d80e10cbe) (w 0x15d402d84470306 0x1d9c4aa80cd02fe 0x14405580570856 0xce012806b095e)) (q (w 0x25ec50983ed00e1 0x1ac25780330272 0x2ac3b38575088e 0x10ac0288025036a) (w 0x4542de81d08067 0xff402d847d00d7 0x10ac237872b12aa 0x1c6012801500ae))) (q (q (w 0x742055c9790d81 0x16c1ed80b185de 0x15c1ca817902fe 0x90448c405780e2) (w 0x15c3fe80a90a92 0x1c41ca838f002e 0x9444e440338066 0x540128033044e)) (q (w 0x68c2b2403380a2 0x110423e88d70166 0x27242008967074a 0x744202814080af) (w 0xabc1a5816d0272 0x7cc4e685a10156 0xcc02b822709ee 0x5ea038c025002a)))) (q (q (q (w 0x74432b81e90b4a 0x89c2d082af0272 0x454012803300ae 0x19342f0801508fa) (w 0xe741cd83d30796 0x7c016803301a6 0xe8c1b283a50346 0x12cc2b1857300a2)) (q (w 0x209200fc17f004a 0x1384057867f0c96 0x1c43fe801f0153 0x5fc1ce8057044e) (w 0x34c0668505002a 0xd942ba80330966 0xe8c01285630ae6 0x2a4113401f80a2))) (q (q (w 0x5fc1ce801500ae 0xcc25980d3019a 0x8fc2024071804a 0xb640e889190cae) (w 0x5c02d8337046a 0xcc02b822701c2 0x16a054c025002a 0x2a409c82cb0162)) (q (w 0x178443388ed020a 0xf6c412864d0c8e 0xe7402b8227003a 0x5423e811502fe) (w 0xd942ba80d3019a 0x168402883a30ae6 0x4e200ec033004a 0x59407280d903fa)))))))) (q (q (q (q (q (w 0x414018807703a2 0x193432385e111da 0xf4c1c983870796 0x15c11385a1003a) (w 0x11f408a817f073a 0xd9401980d3002a 0x1441d180250ae6 0xf40678110803b)) (q (w 0x12bc038801c807b 0x12cc1d281a30a16 0x7600f80250ac6 0x23b408280850061) (w 0x24641e582410c8e 0x16840f683d30726 0x13dc4e589cd12ca 0xd9400f801d0ffa))) (q (q (w 0x1442b185730aea 0x12bc0bf83a3073a 0x34c1d281a30a0a 0x7601280330966) (w 0x7e02d813f03c1 0x742ac86530b39 0x61a00ec033004a 0x5b4018c0ab0072)) (q (w 0xe7401983cb07a2 0xe7400f403982fe 0xb2c01e401f82fe 0xc201ec08d01d2) (w 0x15c113801f07ba 0x5fc01280150066 0x13cc0bc401f866a 0xcc02b822712aa)))) (q (q (q (w 0x7c018c025002a 0xd942ba81a1007a 0xe342af85651202 0x940198051003a) (w 0x5423e83a50746 0x89c2de805a803b 0x34c0e8811500ae 0x11f400e8a630966)) (q (w 0x7e0128033002a 0xcc00f82cb0205 0x15cc1b280ad0166 0x11f400e80b90ac6) (w 0x1441d18025002a 0x6f4054810c807b 0x594268816700ee 0x178443388ed0cae))) (q (q (w 0x45401c864d0c8e 0x142c25780ad0166 0x12cc06980cd0aea 0x158c2b9836514c6) (w 0x39402883a30172 0x740e8803d0272 0xcc02b822708fa 0x7600f8025002a)) (q (w 0x191c4338155086d 0xcc02b82270072 0xd9401883ed002a 0xe8c012801d07fa) (w 0xf9200fc05b00a2 0x168405e80cd09c2 0xf601982cb082a 0x4e4038c0e503a1))))) (q (q (q (q (w 0x23b421b80d1007a 0x7c01c864710ce 0xfb41fe83650062 0x15c1138051003a) (w 0xe8c01280150066 0x7e035847e803b 0xc637b85a50e11 0x15c113801d003d)) (q (w 0x16c01280150066 0x137c0e9819e803f 0x1a7c3b488c50c5e 0xe6259881309da) (w 0xf623f875301a6 0xcc00f8367003a 0xf200fc025002a 0x9400a803306ce))) (q (q (w 0x6b448c403d803a 0x15d4147856080d7 0x8c016810f1232 0x1fc0cf83251416) (w 0x1adc34f8039118a 0xcc02880250966 0x743a9847f003e 0x354297402d802a)) (q (w 0x167a01cc21d064a 0x9448c84ff0aea 0x238405540858066 0x442046c07700f2) (w 0x23416680d1027a 0x21401d81d10262 0xd6c1df89fd078e 0x1fc10e8039064a)))) (q (q (q (w 0x15c11380510a1a 0xf400f80250066 0xfb423f81150ea6 0x5fc00a801d08f6) (w 0xcc2ce4039805a 0x5400e847b0aae 0x7fc192403b804a 0x7c02880390076)) (q (w 0xeac1a8856c8073 0x1c421b40858796 0xcc02b82270cba 0x7423d83ed007a) (w 0xb2c09c8025002a 0x13842cc4071803e 0xec038867f015e 0x11ec2ab803d0066))) (w 0x14540128015003a 0x1cc01d0072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,6641602578039987363855),(10,16711917754),(11,174),(12,589388002770738417019819339684221330645021),(13,827042477460455760500823244872),(14,138555176870074),(15,138555176730776),(16,16241868914),(18,16712089786),(22,138555177099450),(23,15503081502),(24,138550948626460),(25,138555176984762),(27,16241868957),(28,1135044007778402439),(29,1135044010530259128),(31,56826413324833400558870668),(34,36574175471417386913234969),(35,26297162157928485549760526),(36,114910240563337),(38,14362787926),(39,1139547611231649980),(40,16913309882),(41,139104395690160),(43,133605428494551),(44,36574286156377732552261664),(45,138550948593688),(47,139104395952245),(51,133605092581515),(53,76169189599228562643173510),(57,118210990121095),(58,7564079388915934544008),(63,1017924578943811722),(66,826974172819597133426425659462),(67,544986136809275417),(69,9335169527061702738093),(71,65289410557456870878118033),(72,76473745663680666926555317),(73,139104395853993),(74,9335174031210549158072),(78,1950141653927059482),(82,990907379225952402),(83,465561775529117575319551556915063255744546),(91,14027432106),(93,7084342435913606955041),(95,64383048328715367900954771),(96,129757540212911),(98,4464634533977927385120),(110,133606166192275),(118,9335174027361922941128),(119,8966144558747664728211),(120,806238351946498182),(122,5821665632541562634455208732065824),(123,76472712416300919709663404),(124,123616834470152191827386402),(125,9150449853955188408377),(127,529896370861690820116395327514),(128,1040455772226838663),(131,1585333595462623264),(132,1085495067505189009),(142,117570471175457090184601610),(148,1585333595127021600),(155,1139547611231740086),(156,138550948839478),(157,1085497268072161446),(160,544724750335511681091605094414),(161,37887480728195765903539943364824760456),(164,4169360520860974448654),(165,131954280898624),(166,1139526167331815457),(167,1544778107864006670),(173,1139547061408899277),(180,139104395854000),(184,9150670557827942711496),(190,126458670014677),(191,16912957518),(197,66498890031615083761713286),(198,5132014193857771338392927115403278),(200,4239521317094072713489885368041616),(201,1121529912307687559),(202,1139543211641249949),(203,117659959230487),(204,42041297796418856933272514776873041942),(206,34155069322960886986620942),(209,124804368777350),(210,1116998272918429726),(212,92918531571846),(213,95117554827398),(221,136355885326525),(225,1445722007014137888),(226,118211795427475),(227,36574286102347181071794201),(230,1085497817962438868),(232,16912957470),(235,819750800968704134),(236,1035927981128999046),(239,212523165492200682788326650029407069528578917757329434),(241,297137347494716231541116469282),(242,13557440685),(248,9150666030035837517881),(253,1085492868750647441),(259,1139547611231649965),(264,1121528812594897041),(265,9335169526511208628397),(266,100059920646177),(267,1139543211306008777),(268,64986551913254707258335368),(274,564565645203929936007949082760),(275,14362820694),(281,1135009371148263485),(286,12618036865563303231567),(291,1950076232918024206),(293,1080990361923018823),(294,1292580927314640918),(298,8892168412026620747834),(299,1035927976699158551),(304,562998336295469085),(306,133053390700598),(308,16242221242),(310,1139543208688459806),(311,1049465171511795922),(312,1116998266677551168),(313,133605830877331),(315,4381461043096104420541146531512456),(317,1089971177462849682),(319,16242024634),(322,1504245711217238030),(323,3394561215127013769238),(326,1139547611231699126),(335,3394556734617197617166),(358,26297162157915291007500302),(372,129757540229307),(373,10551929453568162258958),(374,15168282794),(377,1103515514134028467),(379,1121528814205984976),(386,7084252354570109820987),(394,1139544861982597307),(396,2398346975798534291481),(401,1139547611231748280),(404,1116998272919207993),(416,1044962122311319761),(425,188022327369750),(436,391856603189739542),(438,4169450606598625550368),(440,12027736550504451858438),(443,15168037003),(446,1035946125889290383),(464,181424519471114),(472,1085497268072161425),(476,120960037904541),(491,1139536064144801946),(503,1121521666105204940),(504,18943588246027971313571336192929300503),(505,1139543212178481356),(506,1522279351851835410),(514,12886081569),(543,851282596369686674),(545,118761685377159),(549,1139544311152943261),(550,15052993573043837698114),(553,1116998272918601785),(556,15052993573043099418649),(558,75264192533143952200892568),(565,133605428011155),(568,193528878202912),(576,1581110),(580,15052993575241854238749),(581,4464634540574997348384),(583,1585335794216992797),(586,14362001441),(591,1139536064882999453),(598,133605092466827),(602,16242229475),(604,86744892178370621763682336),(605,37480722217142522764345388),(606,13282196222757367775272),(614,1139543212379734217),(615,9150404801458388541468),(626,3246987288378746650656),(627,1121530463808970968),(628,131953609809974),(629,136904768463029),(632,1139543212379472041),(637,125359158263965),(640,74962293209726508034818248),(641,1117024664621220008),(653,14295900304),(663,1135039063399170220),(665,886434588447054839993682411584),(667,931005871429744064899861381174),(677,8892393620597372199057),(680,13577348635934461657136),(685,103375628089502813068115986),(686,1121528813870096557),(694,6774572421017909044438524787998786),(699,1116958680366063631),(706,124806650757288),(708,9150679567770338803846),(721,1135006073687965811),(724,217711624732730),(726,37783396483986388337492048),(727,37783396393906147640672288),(742,14351864145614343323654),(744,14315123789751604543522),(745,2312442300355490579888528234397714),(746,15089733908562725388294),(747,14499591230488700059682),(748,76473745668182069678473425),(749,3449143),(751,16926990787607296603275286),(752,3547423),(758,3416349),(759,3383583),(763,16980418780),(766,3187015),(770,7121262966551994310710),(772,13208413754460270772294),(774,963869287847886934),(775,1135039057291722886),(781,3547447),(783,931005871798895159290219675704),(784,864771402066083873),(786,132506319282349),(790,3547457),(795,1035926881885814886),(796,15052993570294320398402),(798,3187019),(800,1116972981198831736),(807,3187027),(811,10551929453568162258970),(816,139104395927753),(817,299616552525258930575983132742),(822,1139547611231781084),(829,1616854393935183942),(830,1585329197147611168),(835,1117024664621359281),(837,11806208973589243494429),(841,139104530301141),(844,116009685147786),(849,15369650290),(855,138548935098401),(856,133605831188693),(857,123615100291544634567647238),(861,133605831123122),(862,819754099772031030),(868,15839084683),(869,1116994972370542650),(882,1121528813870317752),(889,626472924476808980763803721880),(895,1103507265045233832),(902,24181431311140196295327758),(911,15369502753),(917,133606166700245),(918,1544783056068943903),(920,819735405792378934),(924,864771402066083904),(925,98967590600782),(927,14315123807345938333762),(928,23879015370781403396653070),(931,9335174031210750705864),(933,1445722007819452472),(937,14765605011),(942,12617969311018801094687),(944,15532703509397612847191),(947,8966158076695654613196),(948,9298253519815964197066),(953,2914887322415409610766),(964,1117010367815032890),(996,62870046285209169762017416),(1000,106394327382948462977269792),(1002,1121529912375025817),(1008,9150548929847785488473),(1021,1121521666105114777),(1022,138554572750960),(1023,1504264403250921542),(1024,125359158403281),(1025,3383655),(1028,1117024659184681049),(1029,3449209),(1030,68623707732133345900019043124610875426),(1033,133606233923782),(1034,1026940026482163865),(1038,13872496542763753201752),(1039,2892063),(1041,73450582312183234219262006),(1042,12322934004626561294410),(1043,125358554308808),(1044,131951059673118),(1045,3481959),(1047,1026940026280878283),(1051,9335169526511208620205),(1058,139104396050640),(1061,19647258394216945615552526),(1063,1121530463808848073),(1064,3514721),(1066,1139543210836074669),(1067,3481935),(1069,1134987379708313724),(1070,133605160050886),(1074,13872496536164938293303),(1075,3449175),(1076,2810143),(1077,26599578080272879938953242),(1078,3383639),(1079,3088727),(1080,2547999),(1081,963870386218524806),(1084,139103523545288),(1085,1117010367546597430),(1086,2892119),(1087,16980418748),(1088,16309330098),(1090,76473745663674068514472104),(1091,133606502359210),(1092,3383631),(1096,9298276039463033012434),(1097,837768498281513018),(1098,1094500068206264470),(1100,118211594018951),(1103,114912589840528),(1104,102265051635847),(1105,7563885732483294199948),(1107,10335526995),(1108,9150670557827942449320),(1110,41210449345230768672792641907717226632),(1111,3481969),(1112,1094502268303753416),(1114,65289669010057027776749704),(1115,1121528813870252205),(1117,1693488165703065656),(1118,15237276345301798739990),(1122,15167873163),(1123,1085497266260017296),(1124,15167774859),(1126,139104396001450),(1127,139104597450972),(1129,1139536064144818376),(1130,19647258430258388293386262),(1131,98416425255046),(1137,12886179873),(1138,105565599457344),(1139,11806479192865622130720),(1140,105565599539264),(1141,133605092835482),(1144,8412710711340798935190),(1147,1026919682966642856),(1149,14094393483),(1150,151046518514938761147261861910),(1152,8966135548799832473746),(1153,1139543762806513837),(1154,16241868830),(1155,133605160050838),(1156,16980222106),(1161,136905573990569),(1162,118211594494102),(1163,26599578134303431016529942),(1165,8966153565944704819334),(1166,14094540954),(1169,134156727935186),(1172,133605831139506),(1174,16980394189),(1175,1121528813870252208),(1176,3247018814125625311254),(1177,3246987262537337356310),(1178,3246987262537337356302),(1180,10551803340134145040406),(1181,133605831139509),(1182,1121529911972421813),(1183,8966135551548611543186),(1184,1657386792527921231),(1185,127008761258150),(1186,1292568831210225696),(1188,1585333594590093344),(1189,8523413684433464967302),(1190,1040450824424702118),(1191,133605092892873),(1192,73450766964290252902662348),(1195,126449676247070),(1197,9150666051479267508390),(1198,1035946675981140168),(1199,1040450275608436886),(1200,9335147001364501561498),(1201,1121528813870399654),(1205,138551350526011),(1210,187),(1216,1062973769357050028),(1218,500916249596007452038377671161135122415682),(1219,1504264403250921486),(1220,16913416378),(1221,133606300901530),(1223,414374601393692689),(1226,864790096045736000),(1227,1040455773099180166),(1228,133606166544550),(1229,1035945574924869696),(1230,133606233923750),(1236,1139547611231781052),(1237,139104395952309),(1238,9335169527061367455956),(1240,819711762869313590),(1242,972895731106586825),(1243,1085466478122491934),(1244,132506319184045),(1247,12886147105),(1249,1085494518957547718),(1250,1094507216106086601),(1251,1585329197416046624),(1252,133605428486346),(1253,132506990485703),(1254,132506990485680),(1255,124258371199115),(1256,1085495067505336465),(1257,1085466478122246174),(1259,133606502359242),(1262,1139544311555596466),(1264,102264246001680),(1265,8296332496021207130562548075782162),(1266,103375628089503363965288518),(1268,1121528814205984944),(1269,139104597450940),(1270,14765236363),(1275,1026919682631073959),(1277,819684821075894287),(1278,16175087821),(1279,134156727894231),(1280,968389381894381703),(1282,133606166700233),(1283,133605160050823),(1284,120959836577949),(1297,12322888959833724805134),(1301,1950094376806318105),(1303,9335137994166387581104),(1310,188030850195478),(1311,1089973376486047912),(1312,131953878524016),(1317,183),(1323,12483190862),(1324,10469515297),(1325,139102315061402),(1327,76473708765689471380701358),(1328,9335137993064728445102),(1329,133605830647955),(1331,9187573055923462799541),(1332,193),(1337,139104395796656),(1338,16106790942),(1339,7084401006900166336668),(1341,105565598990369),(1347,10551803340134145040398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe40d481ab00d5 0xe600a801d0ea6 0x7c01987d50049 0x11fc4e78038807b) (w 0x8d2035c01d002a 0xb2c0ec801703ca 0xf4006806b0076 0x14016801f00a2)) (q (w 0x11fc01c805d00c6 0x244a006c01d002a 0x18c00685150aae 0xcc23f847b0072) (w 0x3600e8025002a 0x3fc32f8a2b0dad 0x4541f68433122e 0x11fc23d89bf032e))) (q (q (w 0xb54164828d0a0a 0x111c02782fb056e 0x244c1f782270ff6 0x942b8866d0a46) (w 0x7600680150bee 0x14141b2841908f5 0x7419186f3072a 0x17dc48987fb07de)) (q (w 0x3433685230ae2 0x24200ec015004a 0x221414984eb012a 0x13c2fb851d003a) (w 0x5400682070cda 0x26c412b400d804a 0x255c21984310eba 0x21f411e40158862)))) (q (q (q (w 0xe0c0ef401d8cfa 0x96061803e803f 0x1e943d185510f51 0x44414a810a805b) (w 0x46008873a8067 0xe644285711225 0x129a01dc24509e1 0xd141a184a9003e)) (q (w 0x17bc2f686230cca 0x246a00fc3010be2 0x56c1f9403d800e 0x39c0758738807f) (w 0x5a40498258809f 0x266c28e83b080c7 0x1ae4c383d10f4a 0x3449e82110071))) (q (q (w 0x41c223814b0f52 0x222433284a70952 0x1e8414f86c300d6 0x21743ce40398856) (w 0x215c49a8a23088e 0x2262035c1610bea 0x20c00b40718802 0x1ac1ee86c3011b)) (q (w 0x1e6c3d1871500ee 0x1ae01380291332 0x11341d0814f0479 0x3413840918c86) (w 0x288c3238867047a 0x1acc08f809107aa 0x11c3b683390f06 0x24639b87990f3e))))) (q (q (q (q (w 0x19940b1842d094d 0xf4432688890bc2 0x120c23e839d090a 0x1ac08a809107da) (w 0x1e7438a801300ee 0x1c44cd879b0f46 0x4e01380291332 0x4e009808d0809)) (q (w 0x1ae02e81250e71 0x4c044833b11d1 0x18452d87ab011b 0x1ae009806b0906) (w 0x11c2028081002d 0x292c3b6408180ee 0x10ac38a899b0102 0xfb42038739098e))) (q (q (w 0x288a035c01300d6 0x17d41d088570752 0x238c08d8a870e82 0x37c07185d50c86) (w 0x1cdc3cc811b059a 0x11a040c6f90e2a 0x1e0c19c876d11c6 0xfb43cd899b0102)) (q (w 0x1dc02580610906 0x1ac263842b0e2a 0x21e44718038808f 0xe7404687ab0926) (w 0x11f4241879b090a 0x1dc0238739080e 0xe603580130f42 0x3424281070f51)))) (q (q (q (w 0x17bc1ce86650ea6 0x238c3c18a870e82 0x1c5403b879b1336 0x1ce437c84c70856) (w 0x45402e8739025a 0xe6009806b0072 0x221c4ca852512d5 0x9d411781cb0f06)) (q (w 0x15944cb80890522 0x232439c84071246 0x10ac01c87a30966 0x37444a40398026) (w 0x23244948739016a 0x1e7400987a10966 0x2cc1be40478072 0x1004009805d0e72))) (q (q (w 0x11e02380390f3a 0xca422f89bf0189 0x158c00685670f52 0x235c19d80ef0dbe) (w 0x12140448739009e 0x2254475847d00c2 0xe43ce8401008e 0xd92009c0130f42)) (q (w 0x11ea01cc72b140a 0x10041f5889f077a 0x21b42184047929e 0xe640fb85028097) (w 0x10fc0dd856280d7 0x27dc2c289628103 0x2364da895c8113 0x123a010c33b0041)))))) (q (q (q (q (q (w 0x113c21a4091889e 0x2154045409586d6 0x843b2406380c6 0x2a651788ce8043) (w 0x2ae45b84ed0681 0xdc400d80010741 0x1cfc2b685fd0c7a 0x252422b848d130a)) (q (w 0x22bc42884ab0952 0x188c314862b1112 0x19542ad400187b6 0xcd419e87548037) (w 0x12cc4fe8766815b 0x2c64cc8020815f 0x8205ec28d0041 0xe402b40cb9252))) (q (q (w 0x33e4fd86be819b 0x1bfa069c5770da1 0xccc4c040d5898a 0xf601e802081b3) (w 0x1ac28181f50225 0x36e29987a480d7 0x82070c8870041 0x15e401040e98802)) (q (w 0x3ce2b0802081df 0x8207ec5630041 0x155c01040ff8966 0x4162a6827a8207) (w 0x82086c5710041 0xff4010411387f2 0x4862038020823f 0x82098c2750041)))) (q (q (q (w 0x153425a413d91d6 0x5164488020827f 0x820a7c54d1359 0x204c0104155938a) (w 0x58e358802082b3 0x820b2c6bb0041 0x275c010416d8d26 0x5ee42e802082f3)) (q (w 0x820c1c46b0041 0x24ec0104185927e 0x65e3b48020830f 0x820cdc9610041) (w 0x22c4010419f9046 0x69e50380208343 0x22a0d4c9ff0041 0x26a4010408b8a9a))) (q (q (w 0x6b64ee80208357 0x820d8c9010041 0x1d1c010406780ce 0x7064c580208377) (w 0x820e4c94f0041 0x4dc01041cb912a 0x74e4918020826f 0x240a0ecc54d1311)) (q (w 0x9cc01041db8a9a 0x77e2a68a3e83bb 0x56a0f0c54d14bd 0x1624010415b8a9a) (w 0x7a62a6890483cb 0x820f7ca630041 0x299c01041f39392 0x7de4a8802083eb))))) (q (q (q (q (w 0x820fcc99d0041 0x64c01041fd85e6 0x7fe44080208327 0x82101c54d04fd) (w 0x15c0104205840e 0x81e225802080af 0xda106c54d04c9 0x12b401040378a9a)) (q (w 0x8462a68268841f 0x8206ec0dd0041 0x4c01040398072 0x20604080208027) (w 0x82031c54d00c5 0x11c010421d920e 0xfe2a6803e808f 0x82038c0710041))) (q (q (w 0x33401040af815e 0x3360c488a28043 0xed402b83f307d1 0x1db20c4c1f30392) (w 0xcc210ac2150902 0xca44734221843e 0x5a111c2150eda 0x21e429589cd0482)) (q (w 0x87c109422d836e 0x384295822d0b8e 0x14ac11685c70436 0x13dc2ec85448427) (w 0x6ac24b821f01da 0x6dc1098205021a 0x4fc46640ed8a56 0x8161f3854a8357)))) (q (q (q (w 0x3b409f86250019 0x1c01581908427 0x2004120845d03ae 0x84c17b89e90276) (w 0x8140d781b50542 0x14ac0db887909ee 0x4ee07681db0936 0x171c2ae821b0355)) (q (w 0x4ee076852b0276 0xc7409f883703c1 0x646076813b0116 0xbac087832901e9) (w 0x1244508873009a 0xf5c21e826d00ee 0x6d416e88e3046a 0xbec0ed81af0542))) (q (q (w 0xfc42a832d063a 0x86c28784d509a6 0x107421385670a86 0x2a44e6815b06ca) (w 0x87c0db81910a56 0x126076813b0116 0x4ec045831d067d 0x3b40ed82a10092)) (q (w 0x22e0c086f68093 0x162076c9cb1385 0xe244a64059857e 0x12bc2b381a881eb) (w 0xd9c3bc8609103a 0x43e3bb817b03ee 0xc542e180b50101 0xdb42b3851701fa))))))) (q (q (q (q (q (q (w 0x1dc419484e3103a 0xe440a87790a6e 0x23c410b877b021e 0x21e4249849701d2) (w 0x202c33288030eee 0x85424284a70cd2 0x104411e40818efe 0x43e43683db101a)) (q (w 0x32c0f780b50395 0x7f40d4413b830a 0x6063bb813b0196 0x69c0c2c8fb0e61) (w 0x4c4074891d07de 0x6463bb813b0196 0x26404d8605031d 0x1dc2228023019e))) (q (q (w 0x8540af816101a2 0x129c33285ef0e22 0xf140d38193088e 0x4bc250819f077a) (w 0x5140c881150256 0x4ec0c380e9042a 0x8e0b184850eee 0x125c338809d11e1)) (q (w 0x69c2238023094e 0x854097819f0e22 0x12143bb813b01d2 0x69c22380808047) (w 0x3a40b18191028a 0x32c09880e9030a 0x8a03bc7770276 0x8e0c08077022a)))) (q (q (q (w 0x1dea03bc33b0ea1 0x13941e983db0a02 0x1dc41d1850507de 0x11141b3837506f2) (w 0x8c0748777042a 0x69c22381f3073a 0x1dec1f981388137 0x1ddc1d187710cfa)) (q (w 0x19940d3844703e6 0x1dc388815f0bde 0x45404d80d1042a 0x209a04dc0e908fa) (w 0x87407e83890842 0x1cc405980b9088a 0x7cc23e80650136 0x4e2032c0e90eee))) (q (q (w 0x1ddc032887900ee 0x4cc04084a08137 0xd6c2328447083e 0x1de2040c0650136) (w 0x126c3c080390b5a 0xf6c24280810dea 0x1941ad84470ee2 0x26c232877f0eee)) (q (w 0x125c09c40818ef6 0x1c440af80d111e2 0x19c42f080e9022a 0x111c10a8777094e) (w 0x1e0204dc065090a 0x1afc24d89d10446 0x85449c898f0dea 0xfbc40a8711090a))))) (q (q (q (q (w 0x4f448e80d1073a 0x1dac04d81c10396 0x1784316880101d2 0x8543bb84a70ce2) (w 0x1dc40328485088e 0x1f4203bc0770102 0x19942d28781108a 0x1c4437a89390bde)) (q (w 0x1cc447d820f0ed6 0x19424282150166 0x1dc410e80d1034e 0x8c07f808d04de) (w 0x1162040c0e900ee 0xf5403e807b0baa 0x19941e583d1094e 0x2362fa85ef10ae))) (q (q (w 0x24e437a849b0271 0x2343a8833b0ed6 0x8543b7872f0eea 0x3441b38065090a) (w 0x28c1ce817b0ee2 0x68c38880e70db6 0x20409e83a50046 0x8e03b81a7043a)) (q (w 0xfc4032c00d10f5 0x13410a876f0e5e 0x12a03bc3db0046 0x271c05e866510f6) (w 0xd5c1d5819707ea 0x190c32a83a1074e 0xf3c4f1839d00aa 0x8543b7872f0ffe)))) (q (q (q (w 0xf6c2988023009a 0x19433e404b81fe 0x1de402588890cca 0x12e011821500ee) (w 0x2ac37281e70d79 0x58202ac1f512c6 0x193c03d89e510d2 0x18e439f86b30baa)) (q (w 0x1e02032c0df01c6 0x102c2438365099a 0x12ac1d783d300ca 0x1cbc3ba81071292) (w 0x1343bb82150ede 0x19607f89fd0046 0x14740b680ed06c9 0x68203bc0ff13fa))) (q (q (w 0x163c0a284e106ba 0xfb40e9856700ee 0x19a4436880b0862 0x1dfc43d80650cca) (w 0x1ddc07f80af00aa 0x8f202ac023009a 0x19844274065881e 0x20628e81bb021a)) (q (w 0x5a435f82490ea1 0x21ec1f883d307ba 0x1543bc81390102 0x1dbc397804b0ef6) (w 0x37c3b58777042a 0x1722025c023009a 0x3cc2398121087e 0x145c2b3817903a6)))))) (q (q (q (q (q (w 0x1dfc1ed836d0916 0x8543bd8139026e 0x56427080ff085e 0x8c026836b0ef2) (w 0x252a02ac04b06ce 0x6c406a80071372 0xd9408f816503a6 0x7ac02a89fd09de)) (q (w 0x1de407f80b102b2 0x1ddc025836706d6 0x222003c023009a 0x90437284e7052e) (w 0xafc1a1404b848a 0x8cc18287aa80ab 0x2260e180548103 0x130c25f80c1002d))) (q (q (w 0x18dc38f801c811b 0x1f841f687bd0342 0x8440d486a30c1a 0xd7c25f808d001a) (w 0x6e40d984c1098a 0x27aa00ec7d9036e 0x6e40ef85a305d2 0x6dc26281b3097e)) (q (w 0x25d407b408d8986 0x6dc0dc887f0bee 0x144178850e8137 0x7404681ff0136) (w 0x36200ec4c3097e 0x6dc26184bf066e 0x21bc2ca401d803a 0x8cc3c140518866)))) (q (q (q (w 0x1cb421940818102 0x26e00e8364811b 0x205204ec01d105d 0x7443c40ab803a) (w 0x3e00e800e815f 0x2002004c01d0011 0x7427d40b9803a 0x30600e849e817b)) (q (w 0x234a067c01d0335 0x741eb40d5803a 0x37e00e88f081b3 0x7ea071c01d0395) (w 0x740a140ed803a 0x43600e818c81ef 0xe208fc01d11ed 0x740544039803a))) (q (q (w 0xfe00e803e8153 0x622010c01d0041 0x74112412f803a 0x4ce00e813a8263) (w 0x12a03bc01d00ed 0x26dc0b4401d803a 0xf4c41484851356 0x24425584a70e52)) (q (w 0x39451e404b889e 0xcec3c240918f5e 0x197c2f08939026f 0x1dca09dc0e506a6) (w 0x5ac19d87850236 0x15a40e9414380f2 0x1ee402c83f70ace 0x5a43db84e1039a))))) (q (q (q (q (w 0x51649785490a8e 0x2940688485050d 0x118c1fb81c50882 0x1b840a283d301da) (w 0xcdc3cc83010632 0x1e1408d824902de 0x50c36286fb0676 0x5bc09d87af0df6)) (q (w 0xcdc3cc413b8df6 0xcec2d287848287 0x2dc07a83ea828b 0x924114822b003a) (w 0x7628e89e905ee 0x15411b82fb00a5 0x16205bc2bf068e 0x138417d80c100be))) (q (q (w 0x14742a1805314e6 0x8a401b80e080b3 0x1e6400e87b700b2 0x5143dc851d066e) (w 0x50a00ec13b0676 0x763d6801d02ee 0x6a404d84230041 0x8607f815513fa)) (q (w 0x7638b801d0ead 0x138402fc1090d89 0xf2c265807907a6 0x196c42b882b07a2) (w 0xd441a780e5147a 0x743d887af06aa 0x1012060c7ad0e2e 0x2dc0b6884501da)))) (q (q (q (w 0x16943db87b90a3a 0x1e143cc8629001a 0x1e41e9805e81c3 0x215c3d683d10796) (w 0x1c5c1a8834f01c2 0x138402fc33b066e 0x3d600687b681c3 0x200c223869d0b2a)) (q (w 0x3a402f84cb04de 0xd3c060833b01c2 0x169c00e87b106aa 0x1d5a00ec757026e) (w 0xafc07a405f8676 0x1d5c02f801d0286 0x2460488716803b 0x343db867b0c11))) (q (q (w 0x1ec41aa8351069e 0x17c3d6801d0f66 0x1d5c2d3813680bf 0xd441a787fe8183) (w 0x24432d88570f5a 0xa8407f833b0266 0x3043ab801d0f66 0xcec099401d80be)) (q (w 0xcf43ab405f81fe 0x68200ec01d0ede 0x24629781af0a06 0x151a00dc5d50035) (w 0x12742e440c181da 0x25140af40e18842 0x4264ba81d881eb 0x4de1fb817d08f9)))))))) (q (q (q (q (q (q (q (w 0x1ca205fc3fb017d 0x22ec079413b82e6 0x96c0de80ff03f2 0x176c40582a5054e) (w 0x26c01c895e81e7 0xde407484448287 0x50c0898440828b 0x3c406541138072)) (q (w 0x44c176806701c6 0x832033c0ff028a 0x21c40af40f1867a 0x12140834113854a) (w 0xac1bc80b08287 0x5bc391402b828a 0x4b452041458e06 0x566059803c82ab))) (q (q (w 0x92c03d807d0035 0x195c2f988670f7e 0x28c0ac87cd01ca 0x1dec39181150e86) (w 0x6e00e81551496 0x58e07280950f7d 0x1fc40b1803d0f99 0x5842f98867001a)) (q (w 0x4b405981150036 0x292c3bd87e70e46 0x374092814502aa 0x31200dc12d1482) (w 0xb0424287f11012 0x1c8a059c6e90fe2 0x3405940dd82e6 0x1ba407e856701ba)))) (q (q (q (w 0x11f407180e7016a 0x1ff2059c1210036 0x2d6090801b14b6 0x51449c881f020d) (w 0x11f424280b50e06 0x1fc43c881210036 0x2cc3e6872301ca 0x25d4525877b001a)) (q (w 0x37a00dc9751482 0x7400140b381ce 0x2d600e89848007 0x173206ec01d0c71) (w 0x7405340df803a 0x3f600e811c814f 0x122208ec01d0975 0x741f84121803a))) (q (q (w 0x6600e8018825b 0x200fc01d003d 0x740874001803a 0x43e1d180d4803b) (w 0x516072824d0cad 0x1aba0aac0e908f9 0x17444c885b024a 0x1d202ec0e901c6)) (q (w 0x7cc42d8163806a 0x5d405e81250da6 0x87448a80ab0d5e 0x59c074805d01c6) (w 0x42409d86ef0e52 0x10cc45384a680bb 0x188c315886d10a2 0x59607f81b08277))))) (q (q (q (q (w 0x5ae39481770f55 0x78a0b7c2090d91 0xd1c33e8283070a 0x5ce3118665068a) (w 0x1e5436581c70db9 0x12f408e894082eb 0xca08ec23b0472 0x26a019c0eb006a)) (q (w 0xdc09941798192 0x5f60de82a882f7 0x25e04f83c1012d 0x26fc20281630155) (w 0x69c534816703e6 0x119c4df407180e2 0x238c0d38071017a 0x1cc05e407194d2))) (q (q (w 0x27e53489bf11c6 0x1426e813f00fd 0x226423c8029004e 0x264041812b00e2) (w 0x59c47180ab00de 0x29a420289bf006a 0x1429f8686800b 0x27c44c84790792)) (q (w 0x1bc04c80a108d2 0xd40b388e30156 0x165348405137e 0x9e53483b911c5) (w 0x31c01389090441 0x28400280cd02ae 0x27c0b380ab00de 0x26fc202803511c6)))) (q (q (q (w 0xdd445a400594d2 0x1bc036809b0012 0x2422180988013 0xcc08581110192) (w 0x10140758035000a 0x29a40b389bf11c6 0x265348404800b 0x29a40048035137d)) (q (w 0xefc03a85108013 0xcc08881ed023e 0x110c039809b012e 0x24075810b0192) (w 0x101400288e3137e 0x11ea004c16714d2 0x118c04e80b90872 0x29a400289bf0012))) (q (q (w 0x29a450089be804f 0x2ac10180e88053 0xa453489bf0012 0x2e44718a09004e) (w 0x26fc0048463013a 0x172002ca69000a 0x39c2018125029a 0x29a447189bf0016)) (q (w 0x9e48a809a8013 0x2392014c0e70079 0xce01b85a70116 0x1694004820f0c41) (w 0x29a401988e314f6 0x1843e44009800a 0x2f431080430392 0x55409e891d0166)))))) (q (q (q (q (q (w 0x140b3812b01d2 0x29a420288e3137e 0xc5c0a8403d8012 0x41417c4043818e) (w 0x49c100805d8672 0x1b418d80250c42 0x240028167036a 0x29a420288e3137e)) (q (w 0x10c02e4025807a 0x42202ec1670012 0x2c01e805d063e 0x29a44df88e3024e) (w 0x2e004820b0012 0x10410c81ed01ed 0x30c0218153001e 0x2c310812301ce))) (q (q (w 0x26fc004800502ce 0x94534840511c6 0x3c13580be8017 0x30c04780410136) (w 0x2ac098812301ce 0x2c034806f0c42 0x26fc4718405004a 0x240028a6902ce)) (q (w 0x260d1817a800b 0xd12005c0b5138d 0x3cc334400f85fe 0x186c45e82a4804b) (w 0x41a01ec6710cca 0xcac4f540418cd2 0x924060404381de 0x394003877080bb)))) (q (q (q (w 0x271c08387c280c3 0x1b622b80dc80d3 0x3440728067044d 0x1f0c05b877080df) (w 0x5cc29d40718f36 0xb8402a407387b6 0x12e4079815f0c4e 0x250c0bc806a80eb)) (q (w 0x1ae01c80ff03f2 0x26c054841d01b1 0x20e0ad805314e6 0x146c2548485029d) (w 0x295c4f0806307ba 0x26aa031c1d90a3a 0x18ac449885108e2 0xee05b803b0092))) (q (q (w 0xec315885100c5 0x1b041ee81d9016e 0x292c3c387950ed6 0x13c4449403b8b4e) (w 0xec405789ab04aa 0x1dac0ec851d0092 0xee2d3803b1496 0x18ac00088510251)) (q (w 0x1f4123400187b6 0x271c07e80df0ce2 0x18e09a8119022e 0xa1c499845b0241) (w 0xe7c22d806c8117 0x3f403d870d126a 0x3e42e880630116 0xd1c18583070476))))) (q (q (q (q (w 0xdc37b800100aa 0x16ac525876b01f6 0xf6c3ca87330f16 0xec000c7910f0e) (w 0x1a34039403b83b2 0xee2d3803a80c7 0x1842d780f30081 0x1e5c525876b01f6)) (q (w 0x8403b82270f12 0x4a2020c7950076 0x3ec113806f004a 0x5c19e805f0ed6) (w 0x1e54020879107b6 0x16943fc40258076 0x15417086568083 0xafc07986270be6))) (q (q (w 0x292c03080410272 0xec03b8021044e 0x60c3204021804a 0x33c38381010936) (w 0x18a02fc1150236 0x2352007c623001e 0x175c17e825d0572 0x47411c823b0d06)) (q (w 0x17bc22488af001e 0x195c49982870bea 0x24b400b837700be 0x1fc402083db0b56) (w 0x131c3ef87490efe 0x662007c36901fe 0x59401e83ed0286 0x113c00d877b03e2)))) (q (q (q (w 0x6e07f8133044e 0x18b452d80550de9 0xfb408a811b05c2 0x19f404689330ce2) (w 0x3c227801b07b6 0x6e07f8133044e 0x1ff415f803d0cf9 0x3c227801b0272)) (q (w 0x292c099822700c2 0x9401d80ff0042 0x6e03b817e801f 0x235c0fc88c50381) (w 0x19c01580cb0566 0x113c03a402181fe 0x114c099806f044e 0x6c3df8a4b0ee2))) (q (q (w 0x3fc00787870f86 0x6e472800f8076 0x6c012c07712d5 0x2b2015c00f0f06) (w 0x5f4058403b801e 0x19c41b382e30c36 0x113c09489311266 0x1db4099806f044e)) (q (w 0x52c00d80ff0076 0x3c3d487830056 0x2440d78980801f 0xe8c0ea894312b6) (w 0x774010807f0c1e 0x3a00dc33d01fe 0x24b403540218066 0x6e07f801b03aa))))))) (q (q (q (q (q (q (w 0x1a640e781ad1159 0x24b401c806b04ee 0x6e00d816501fe 0x25aa015c177001d) (w 0x943c140398936 0x25aa012c0210056 0x188401a80250036 0x59c01c89ed0306)) (q (w 0x10144df88e30f06 0x3e010802b001e 0x6e08380690fe1 0x782010c0e3044d) (w 0x96007813f01e2 0x11dc450818b065d 0x20c02988c701da 0xae01f851d02d2))) (q (q (w 0x92436080790509 0x188c44480370056 0x24b43c38795016e 0x7840b780250092) (w 0x4fc28e850d073a 0x169c00085a7001e 0x9144ca400183b2 0x600088e4804b)) (q (w 0x672015c0b70045 0x1e1c3c8800300fa 0x46408b82170b52 0x364068839d0dee) (w 0x3a4071813d14b6 0xe3cb8733022a 0xf6c0a4815d1261 0x4ec05b4037889e)))) (q (q (q (w 0x89c3ca80e5089e 0x296c37b40398ed6 0x14435383ed0032 0x138c072844f10ca) (w 0x1dac07d80390f22 0x1e3c00182271496 0x400787950f2e 0x29cc0674003822a)) (q (w 0x40c53040199212 0xe628e88cf0b8e 0x8201dc74b0685 0x8646a80d101ca) (w 0x212a01ec4cf0dea 0x8dc12282490022 0x89c00c803900c2 0x296c1038155032a))) (q (q (w 0xafc01040118936 0x2092010c7f90272 0xdac21b865b10ae 0x1fc43bf80e50f86) (w 0x4a201fc39d0fd6 0x18b4332805509d2 0x113c00a865f10da 0x5541f68227007e)) (q (w 0x126c52d801108fe 0xb84525803d0042 0x454001811b05c6 0x2a001c001001e) (w 0x115c22d88af10a2 0x15401d86290c56 0x29da005c3db09c6 0x92402988a900b2))))) (q (q (q (q (w 0x3d2008c0490a3a 0x85c0b8401591fa 0xf4c08640218a3a 0x5c201dc2170042) (w 0x2454057812f0a3a 0x384013403d81d2 0xbec05283a30a0a 0x56402a80af01aa)) (q (w 0x4cc071821d122a 0xea013c0e90046 0x7c383403b81d2 0x89c0a084850936) (w 0x400181610076 0x3c3f587490fbe 0x7e525877f0f2a 0x7c069805d002d))) (q (q (w 0x7e000851d02da 0x2dc03080950ef1 0xac11385f310ce 0x3c00085ef0c46) (w 0x3a402380208057 0x1c11380110043 0x5c000800f00c2 0xc00f802b02be)) (q (w 0x18411340079496 0x57c00fc0d1007a 0x1c03886230bde 0x292c0018001001e) (w 0x111c2428056800f 0x2aa015c67d138e 0x2454376803b821e 0x57c06880d7043a)))) (q (q (q (w 0x1fc401586710bc2 0xac3c8403d81d2 0x199401380d1002a 0x9e01182bf0c46) (w 0xe8c282816d0135 0x57c068891501aa 0x4cc01e80270bde 0x212013c0e90046)) (q (w 0x103400d836907b6 0x1dfc1b5814510d6 0x3c3ef87eb0fe2 0x17d442b80071496) (w 0xc0af85ef0cca 0x25433e87e68037 0x219c332801b089e 0x1840af85f30bde))) (q (q (w 0xc0078027044e 0x1e00380011496 0x87448a803b0dc5 0x1e1c00a80d101ae) (w 0x6e0748023057e 0x1e1c22980610029 0x6c11380010ee2 0x292c00180070f86)) (q (w 0x18b434540078002 0x126425380310ce2 0x2ac1d181f3090a 0x89c377821d088e) (w 0x5406880e501ae 0x1e5c3fc8781057e 0x40018a4b000e 0x3ac01480088007)))))) (q (q (q (q (q (w 0x5d42d88086800f 0x16ac250800700b6 0x4dc242876b0f2a 0x4f40aa891d074a) (w 0xc00780e901c6 0x1e08a8a4b0002 0x16bc06285b10111 0x2611387950f12)) (q (w 0x3ec3b58003000e 0x69c0f240079496 0x164c30f80a3088e 0x6fc405820f0ba6) (w 0x204184830d0b62 0x3d42ef81130be6 0x1e2c00185ab02be 0x1dac3c787950e66))) (q (q (w 0x292c000800701f6 0x126437b4007801e 0x2ac1d1826103e6 0x35c10e86dd088e) (w 0xc000800701a2 0x2452580fb0ed6 0x292c001876b01f6 0x92001c0030b4a)) (q (w 0x296c24d8039032a 0x46c37c80430032 0xcfa003c783022a 0x254113802100ba) (w 0x7c0af85f310ce 0x14740b680071496 0x1ea43c185a50f56 0x1e6c000800f0f46)))) (q (q (q (w 0x266c01b40078006 0x16a004c79b044e 0x296c3b6804f008a 0x3a452580e3041e) (w 0x45408d86f90012 0x263cd87a30f06 0x1114257836701b5 0x57c19e80d10266)) (q (w 0x19942f08803002e 0x24074802b0ce2 0x3c3cd87a50002 0x24ca00ac0030f52) (w 0x89a00cc44f025a 0x52c0048019002a 0x43cd80070f4a 0x3c3d187a90e6e))) (q (q (w 0x5b407640018006 0x2001c51d0126 0xc4ca400782ee 0xe24d8195040e) (w 0x1a34347801d0ec1 0xfb40a64009889e 0x171c2b381470cc6 0x126c00284950b82)) (q (w 0x14d411b85170176 0x52c2718009005a 0x1ce401a80030f4a 0x5ac24d818313da) (w 0x266c01985a50026 0x238c3c187370f36 0x10144df800f0f46 0x125400387a9089e))))) (q (q (q (w 0x5a000c001000a 0x12c00b4003936e 0x260088016800f 0x29a002c0050929) (w 0x19f4252800500ca 0x1a94444886d10a2 0x4627185950d3a 0x15c180849b0de1)) (q (w 0x113c002871b0016 0x1c6453a8011088e 0x1c2c389872303d2 0x1c5439087270e3a) (w 0xa845348001034a 0x40f440058b56 0xc02c400b94d2 0x274c06040038086))) (q (q (w 0x1c5452c84050086 0x1c02640118a3a 0x18ac42880090042 0x4400186f1016e) (w 0x14005851d02da 0x439387150542 0x29a400081d114d2 0x3c0f44003801a)) (q (w 0x3c0178a690006 0xe006800314d2 0x29a40008a4b0e21 0x4ba800d0006) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112 h117 h125
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1057,(R u109 Z2102 109),Z3495⟩,⟨Z329,(R u18 Z1290 18),(R (R u109 Z2327 109) u125 125),Z3792⟩,⟨Z594,Z1503,Z2697,Z3955⟩,⟨(R u48 Z793 48),(R u34 Z1801 34),Z3010,Z4049⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1115 82),(R u98 Z2157 98),Z3613⟩,⟨Z405,Z1341,(R Z2381 u112 112),Z3861⟩,⟨(R Z643 u45 45),Z1538,(R u117 Z2783 117),(R Z3975 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1877 u45 45) u53 53),(R (R Z3122 u123 123) u128 128),Z4072⟩⟩,⟨⟨Z184,Z1212,(R (R Z2219 u111 111) u123 123),Z3668⟩,⟨(R Z483 u2 2),Z1404,(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨Z700,(R (R Z1628 u31 31) u64 64),(R (R Z2906 u119 119) u128 128),Z4006⟩,⟨Z937,(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z1247,Z2252,Z3745⟩,⟨Z529,(R u61 Z1457 61),Z2647,Z3926⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),(R Z4028 u23 23)⟩,⟨(R u18 Z982 18),(R u48 Z2028 48),Z3339,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u117 Z1065 117),(R Z2114 u97 97),Z3505⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1305 18),(R u48 Z2342 48),Z3817⟩,⟨Z612,Z1513,(R u117 Z2736 117),Z3960⟩,⟨Z814,(R u98 Z1827 98),Z3017,Z4054⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1157 95),Z2166,Z3617⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3866⟩,⟨(R u109 Z653 109),Z1542,Z2793,(R Z3980 u79 79)⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4077⟩⟩,⟨⟨(R Z190 u66 66),Z1218,(R u48 Z2224 48),Z3684⟩,⟨Z498,Z1429,Z2604,Z3907⟩,⟨Z706,(R u95 Z1634 95),(R (R Z2910 u119 119) u128 128),Z4013⟩,⟨Z949,Z1955,(R Z3228 u125 125),Z4117⟩⟩,⟨⟨Z275,Z1265,Z2259,Z3760⟩,⟨Z546,(R u95 Z1475 95),Z2671,Z3936⟩,⟨Z778,Z1751,Z2966,(R Z4033 u23 23)⟩,⟨(R u82 Z999 82),(R (R Z2058 u103 103) u112 112),Z3439,Z4155⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1082 18),(R u34 Z2125 34),Z3561⟩,⟨Z386,(R u82 Z1323 82),(R Z2354 u45 45),Z3829⟩,⟨Z616,Z1525,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3964 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),Z4061⟩⟩,⟨⟨Z139,(R u95 Z1169 95),(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨(R u65 Z441 65),(R u95 Z1378 95),(R Z2513 u53 53),Z3875⟩,⟨(R Z665 u79 79),Z1548,Z2859,Z3984⟩,⟨(R u82 Z907 82),(R u34 Z1918 34),(R u61 Z3184 61),Z4091⟩⟩,⟨⟨(R u1 Z205 1),Z1225,(R u48 Z2230 48),Z3703⟩,⟨Z512,Z1436,(R (R Z2620 u55 55) u59 59),Z3916⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),(R u61 Z2918 61),(R Z4017 u23 23)⟩,⟨Z961,(R (R Z1984 u47 47) u55 55),Z3321,Z4122⟩⟩,⟨⟨Z293,Z1274,(R Z2275 u112 112),Z3764⟩,⟨Z558,(R u95 Z1484 95),Z2680,(R Z3940 u79 79)⟩,⟨Z783,Z1770,Z2992,(R Z4038 u103 103)⟩,⟨(R u82 Z1009 82),Z2068,Z3462,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1103 82),(R u98 Z2145 98),Z3578⟩,⟨Z401,(R u82 Z1331 82),(R u109 Z2364 109),Z3849⟩,⟨Z620,Z1533,Z2767,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),(R (R Z3118 u123 123) u128 128),Z4065⟩⟩,⟨⟨Z174,Z1197,Z2198,Z3641⟩,⟨(R u65 Z449 65),Z1395,(R u34 (R u18 Z2557 18) 34),(R Z3897 u79 79)⟩,⟨Z694,(R u127 (R u95 Z1592 95) 127),(R (R Z2883 u55 55) u64 64),Z3988⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3220,Z4101⟩⟩,⟨⟨(R u65 Z226 65),Z1229,(R u48 Z2236 48),Z3719⟩,⟨Z519,Z1440,(R (R Z2642 u119 119) u123 123),(R Z3922 u23 23)⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),Z2947,(R (R Z4022 u23 23) u103 103)⟩,⟨Z967,(R u48 Z2016 48),Z3328,Z4146⟩⟩,⟨⟨Z309,Z1283,(R u109 Z2320 109),Z3784⟩,⟨Z571,(R Z1498 u125 125),Z2691,Z3946⟩,⟨Z789,Z1792,Z2998,Z4044⟩,⟨Z1021,Z2093,Z3467,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u117 Z1058 117),(R u109 Z2103 109),Z3496⟩,⟨Z332,(R u18 Z1299 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3794⟩,⟨Z605,Z1504,Z2699,Z3957⟩,⟨(R u48 Z795 48),(R u34 Z1810 34),Z3012,Z4050⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1119 82),(R u98 Z2160 98),Z3614⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),(R u48 Z2448 48),Z3862⟩,⟨Z650,Z1539,(R u117 Z2787 117),(R Z3977 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 (R u109 Z1886 109) 117),(R u63 (R u61 Z3125 61) 63),Z4073⟩⟩,⟨⟨Z185,Z1214,(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨Z486,Z1413,(R u98 (R u82 Z2586 82) 98),Z3903⟩,⟨Z702,(R (R Z1629 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z4009⟩,⟨(R Z938 u23 23),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),Z1248,Z2253,Z3756⟩,⟨Z530,(R u61 Z1466 61),Z2652,(R Z3928 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1742 98),(R (R Z2961 u123 123) u125 125),(R Z4030 u23 23)⟩,⟨(R u18 Z985 18),(R u48 Z2031 48),Z3359,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u117 Z1069 117),Z2117,Z3524⟩,⟨Z361,(R u82 Z1316 82),(R u48 Z2343 48),Z3823⟩,⟨Z613,Z1514,(R u117 Z2745 117),(R Z3961 u79 79)⟩,⟨Z815,(R u98 Z1828 98),Z3071,Z4057⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1160 95),Z2170,Z3618⟩,⟨(R u1 Z426 1),(R u95 Z1368 95),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3868⟩,⟨(R u109 Z654 109),Z1545,Z2794,(R Z3981 u23 23)⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),Z3177,Z4078⟩⟩,⟨⟨Z194,Z1222,Z2226,Z3686⟩,⟨Z504,Z1430,(R (R Z2615 u55 55) u59 59),Z3911⟩,⟨Z709,(R u95 Z1637 95),(R Z2911 u128 128),Z4014⟩,⟨Z950,(R (R Z1979 u47 47) u55 55),(R Z3229 u128 128),Z4118⟩⟩,⟨⟨Z283,Z1267,Z2265,Z3761⟩,⟨Z547,(R u95 Z1476 95),Z2673,Z3937⟩,⟨Z779,Z1763,Z2968,Z4034⟩,⟨(R u82 Z1000 82),(R (R Z2059 u103 103) u112 112),Z3445,Z4156⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1087 18),(R u34 Z2128 34),Z3572⟩,⟨Z388,(R u82 Z1325 82),(R u109 Z2361 109),Z3830⟩,⟨Z617,Z1529,(R (R u117 Z2751 117) u125 125),(R Z3965 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),Z4062⟩⟩,⟨⟨(R Z164 u2 2),(R u95 Z1172 95),(R (R Z2193 u47 47) u59 59),Z3635⟩,⟨(R u65 Z443 65),Z1381,(R u117 Z2525 117),Z3881⟩,⟨Z671,(R u127 (R u95 Z1583 95) 127),Z2878,Z3985⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),(R u61 Z3185 61),Z4095⟩⟩,⟨⟨(R u1 Z206 1),Z1226,Z2231,Z3704⟩,⟨Z513,Z1437,Z2623,Z3917⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R u61 Z2919 61),(R Z4018 u23 23)⟩,⟨Z962,Z2011,Z3324,Z4123⟩⟩,⟨⟨(R Z296 u66 66),Z1277,(R u109 Z2307 109),Z3765⟩,⟨(R Z559 u79 79),(R u95 Z1485 95),Z2681,(R Z3943 u23 23)⟩,⟨(R u48 Z784 48),Z1780,Z2994,Z4039⟩,⟨(R u82 Z1010 82),Z2080,Z3463,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1107 82),(R u98 Z2148 98),Z3579⟩,⟨Z402,(R u82 Z1332 82),(R u109 Z2365 109),Z3854⟩,⟨Z621,Z1534,(R Z2778 u53 53),(R Z3970 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,(R (R Z3119 u123 123) u128 128),(R Z4067 u103 103)⟩⟩,⟨⟨Z175,Z1200,Z2200,Z3642⟩,⟨(R u65 Z450 65),Z1399,(R u34 (R u18 Z2560 18) 34),Z3899⟩,⟨Z695,(R u127 (R u95 Z1594 95) 127),(R (R Z2884 u55 55) u64 64),(R Z3994 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),Z3221,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z227 65),Z1235,(R u48 Z2240 48),Z3721⟩,⟨Z522,Z1441,(R Z2643 u119 119),Z3923⟩,⟨Z723,(R u98 Z1735 98),Z2948,(R Z4023 u23 23)⟩,⟨Z970,(R u48 Z2019 48),Z3333,Z4147⟩⟩,⟨⟨Z315,Z1285,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3787⟩,⟨Z588,Z1500,Z2692,Z3947⟩,⟨(R u48 Z790 48),(R (R Z1794 u97 97) u103 103),Z3001,Z4046⟩,⟨Z1023,Z2094,Z3488,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u117 Z1059 117),Z2106,Z3498⟩,⟨(R (R Z350 u79 79) u103 103),(R u18 Z1302 18),Z2329,Z3800⟩,⟨Z608,Z1510,(R u117 Z2732 117),Z3958⟩,⟨(R u48 Z796 48),(R u34 Z1813 34),Z3013,Z4051⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1120 82),(R u98 Z2161 98),Z3615⟩,⟨(R u1 Z411 1),(R (R Z1364 u31 31) u59 59),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3863⟩,⟨(R u109 Z651 109),Z1540,(R u117 Z2788 117),(R Z3978 u79 79)⟩,⟨(R u18 Z894 18),(R u117 (R u109 Z1898 109) 117),(R u63 (R u61 Z3128 61) 63),Z4075⟩⟩,⟨⟨Z186,Z1215,(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨Z489,Z1424,(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨Z703,(R (R Z1630 u31 31) u64 64),(R Z2908 u119 119),Z4011⟩,⟨(R Z940 u23 23),(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),Z1251,Z2257,Z3758⟩,⟨Z531,(R Z1468 u31 31),Z2653,Z3929⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2964 u123 123) u125 125),(R Z4031 u23 23)⟩,⟨(R u82 Z997 82),Z2053,Z3388,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1070,(R u34 Z2119 34),Z3559⟩,⟨Z382,(R u82 Z1319 82),(R u48 Z2344 48),Z3826⟩,⟨Z614,Z1515,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3962 u79 79)⟩,⟨Z817,(R u98 Z1829 98),Z3085,Z4058⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1166 95),Z2174,Z3619⟩,⟨(R u65 Z437 65),Z1370,(R (R u48 Z2461 48) u64 64),Z3869⟩,⟨(R u109 Z663 109),Z1546,Z2795,(R Z3982 u23 23)⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),(R u61 Z3182 61),(R Z4079 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),Z1223,(R u48 Z2228 48),Z3688⟩,⟨(R Z509 u66 66),Z1432,(R (R Z2616 u55 55) u59 59),Z3914⟩,⟨Z711,(R Z1658 u128 128),Z2912,Z4015⟩,⟨Z952,(R (R Z1982 u47 47) u55 55),Z3317,Z4120⟩⟩,⟨⟨Z287,Z1268,Z2269,Z3762⟩,⟨Z548,Z1478,Z2678,Z3938⟩,⟨Z780,Z1764,Z2969,Z4035⟩,⟨(R u82 Z1007 82),Z2064,Z3452,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1088 18),(R u34 Z2132 34),Z3575⟩,⟨Z391,(R u82 Z1328 82),(R u109 Z2362 109),Z3831⟩,⟨Z618,Z1530,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3966 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4063⟩⟩,⟨⟨Z172,(R Z1178 u119 119),(R (R Z2195 u47 47) u59 59),Z3637⟩,⟨(R u65 Z446 65),(R Z1391 u123 123),(R Z2538 u97 97),Z3895⟩,⟨Z681,(R u127 (R u95 Z1586 95) 127),(R (R Z2880 u55 55) u64 64),Z3986⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R u61 Z3187 61),Z4097⟩⟩,⟨⟨(R u1 Z207 1),Z1227,Z2233,Z3706⟩,⟨Z516,Z1438,Z2624,Z3918⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R u61 Z2931 61),(R Z4019 u23 23)⟩,⟨Z963,(R u48 Z2013 48),Z3325,Z4142⟩⟩,⟨⟨(R Z298 u66 66),Z1280,(R u109 Z2309 109),Z3769⟩,⟨(R Z564 u79 79),(R u95 Z1487 95),Z2682,Z3944⟩,⟨(R u48 Z786 48),Z1781,Z2995,Z4042⟩,⟨(R u82 Z1011 82),(R Z2089 u45 45),Z3464,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1109 82),(R u98 Z2151 98),Z3589⟩,⟨Z403,(R u82 Z1334 82),Z2374,Z3858⟩,⟨Z630,Z1535,(R u117 Z2781 117),(R Z3973 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R (R Z3120 u123 123) u128 128),Z4068⟩⟩,⟨⟨Z176,Z1202,(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨(R u65 Z452 65),Z1400,(R u34 (R u18 Z2561 18) 34),(R Z3900 u23 23)⟩,⟨Z698,(R u127 (R u95 Z1597 95) 127),Z2897,Z3995⟩,⟨Z917,(R u98 Z1942 98),Z3222,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1236,(R u48 Z2241 48),Z3722⟩,⟨Z524,Z1442,(R (R Z2645 u119 119) u123 123),Z3924⟩,⟨Z735,(R u98 Z1736 98),Z2958,(R Z4026 u23 23)⟩,⟨(R u18 Z974 18),(R u48 Z2020 48),Z3335,Z4148⟩⟩,⟨⟨Z318,Z1286,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3789⟩,⟨Z590,Z1501,Z2693,(R Z3949 u103 103)⟩,⟨Z791,(R (R Z1795 u97 97) u103 103),Z3003,Z4047⟩,⟨(R (R Z1046 u23 23) u53 53),(R u109 Z2096 109),Z3489,(R (R Z1046 u23 23) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z1064 117),(R u109 Z2109 109),Z3500⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1303 18),(R u48 Z2341 48),Z3813⟩,⟨Z609,Z1512,(R u117 Z2733 117),Z3959⟩,⟨(R u48 Z797 48),(R u98 Z1826 98),Z3015,(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1121 82),(R u98 Z2163 98),Z3616⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3864⟩,⟨Z652,Z1541,(R u117 Z2789 117),(R Z3979 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R u63 (R u61 Z3137 61) 63),Z4076⟩⟩,⟨⟨Z187,Z1216,Z2223,Z3683⟩,⟨Z497,Z1428,Z2594,(R Z3906 u103 103)⟩,⟨Z705,(R (R Z1631 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z4012⟩,⟨Z948,(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),Z4116⟩⟩,⟨⟨(R u65 Z239 65),Z1260,Z2258,Z3759⟩,⟨Z542,(R u95 Z1474 95),Z2654,Z3934⟩,⟨Z777,Z1746,Z2965,(R Z4032 u23 23)⟩,⟨(R u82 Z998 82),Z2056,Z3412,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1076,(R u34 Z2122 34),Z3560⟩,⟨Z383,(R u82 Z1322 82),(R u48 Z2345 48),Z3828⟩,⟨Z615,Z1516,(R (R (R u117 Z2748 117) u119 119) u125 125),(R (R Z3963 u23 23) u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),Z4059⟩⟩,⟨⟨(R u65 Z130 65),Z1167,Z2179,Z3620⟩,⟨(R u65 Z440 65),(R u95 Z1373 95),Z2488,Z3874⟩,⟨(R u109 Z664 109),Z1547,Z2805,Z3983⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R u61 Z3183 61),Z4081⟩⟩,⟨⟨(R u1 Z200 1),Z1224,(R u48 Z2229 48),Z3697⟩,⟨(R Z510 u66 66),Z1433,(R (R Z2619 u55 55) u59 59),Z3915⟩,⟨Z714,(R u34 (R u1 Z1663 1) 34),(R u61 Z2917 61),Z4016⟩,⟨Z953,(R (R Z1983 u47 47) u55 55),Z3318,Z4121⟩⟩,⟨⟨Z288,Z1271,(R Z2271 u112 112),Z3763⟩,⟨Z554,Z1481,Z2679,Z3939⟩,⟨(R u48 Z781 48),Z1765,Z2990,Z4036⟩,⟨(R u82 Z1008 82),Z2067,Z3460,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1089 18),(R u34 Z2135 34),Z3577⟩,⟨Z400,(R u82 Z1329 82),(R u109 Z2363 109),Z3832⟩,⟨Z619,Z1532,Z2753,(R Z3967 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z3112,Z4064⟩⟩,⟨⟨Z173,Z1182,(R (R Z2196 u47 47) u59 59),Z3639⟩,⟨(R u65 Z447 65),Z1394,(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨Z692,(R u127 (R u95 Z1588 95) 127),(R (R Z2881 u55 55) u64 64),Z3987⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),(R Z3203 u64 64),Z4099⟩⟩,⟨⟨(R u65 Z225 65),Z1228,(R u48 Z2235 48),Z3716⟩,⟨Z518,Z1439,(R (R Z2641 u119 119) u123 123),(R Z3919 u79 79)⟩,⟨Z721,(R u34 Z1723 34),Z2946,(R Z4020 u23 23)⟩,⟨Z964,Z2014,Z3327,Z4145⟩⟩,⟨⟨Z300,Z1282,(R u109 Z2311 109),Z3773⟩,⟨Z565,Z1490,Z2690,Z3945⟩,⟨(R u48 Z787 48),Z1782,Z2997,Z4043⟩,⟨(R u82 Z1012 82),(R u109 Z2091 109),Z3465,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1113 82),(R u98 Z2154 98),Z3602⟩,⟨Z404,Z1337,Z2375,Z3860⟩,⟨Z632,Z1536,(R u117 Z2782 117),(R Z3974 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1856,(R Z3121 u123 123),Z4071⟩⟩,⟨⟨Z177,Z1211,(R Z2218 u111 111),Z3665⟩,⟨Z455,Z1401,(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨Z699,(R u95 (R Z1600 u79 79) 95),Z2898,Z3996⟩,⟨Z926,(R u98 Z1943 98),Z3223,(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1239,(R u48 Z2242 48),Z3724⟩,⟨Z525,(R u61 Z1454 61),(R (R Z2646 u119 119) u123 123),Z3925⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1737 98),(R (R Z2959 u123 123) u125 125),(R Z4027 u23 23)⟩,⟨(R u18 Z981 18),Z2021,Z3337,Z4149⟩⟩,⟨⟨(R Z321 u23 23),Z1287,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3791⟩,⟨Z593,Z1502,Z2696,Z3950⟩,⟨(R u48 Z792 48),Z1799,Z3004,Z4048⟩,⟨(R u117 Z1053 117),(R u109 Z2097 109),Z3493,(R u117 Z1053 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
