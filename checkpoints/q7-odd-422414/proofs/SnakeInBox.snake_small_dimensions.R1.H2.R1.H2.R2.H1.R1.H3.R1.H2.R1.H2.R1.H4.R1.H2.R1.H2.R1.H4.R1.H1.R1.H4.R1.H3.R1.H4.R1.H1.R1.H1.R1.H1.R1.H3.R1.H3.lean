import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3288703019) (lf 663629) (lf 3309863)) (node (lf 5570256915) (lf 1089973376486105234) (lf 729161) (lf 3195235)) (node (lf 50031738724379) (lf 102816351084699) (lf 1612345848116297766) (lf 100066027552796)) (node (lf 1482921) (lf 7047094345) (lf 2007157) (lf 1482921))) (node (node (lf 11208351879) (lf 1433647) (lf 133604958691475) (lf 3359035)) (node (lf 954862087519248530) (lf 16443220149) (lf 990912328639266970) (lf 3539313)) (node (lf 120407194820755) (lf 12685107357) (lf 15638249672) (lf 100067235512366)) (node (lf 127005338443943) (lf 58829174300683) (lf 1693417238545760312) (lf 127005338443943))) (node (node (lf 11476770955) (lf 96218677297294) (lf 14564368595) (lf 3162439)) (node (lf 100615582834835) (lf 101167352037526) (lf 14832853149) (lf 3359103)) (node (lf 121508719763613) (lf 1441185969377509408) (lf 129758144315562) (lf 119860592590926)) (node (lf 12416524455) (lf 1053962173263995018) (lf 3285391) (lf 12416524455))) (node (node (lf 9961593105863866925062) (lf 63225610002451) (lf 119311441649815) (lf 3408215)) (node (lf 7895918115861830975622) (lf 101717040857256) (lf 1585318752055656528) (lf 1884262)) (node (lf 87971601760398) (lf 113812943986823) (lf 202317119488048) (lf 87971601760398)) (node (lf 58827026554891) (lf 8707854109071898132620) (lf 3277079) (lf 58827026554891)))) (node (node (node (lf 9799024774) (lf 3288702989) (lf 14027423944) (lf 3440943)) (node (lf 10403111059) (lf 4094107701) (lf 119311374647496) (lf 3457383)) (node (lf 50029859659787) (lf 103366643761306) (lf 127558852821190) (lf 119857237147676)) (node (lf 30239724216359) (lf 13490512009) (lf 1675403390463148084) (lf 30239724216359))) (node (node (lf 13356032135) (lf 11142112670088899674150) (lf 133605361344659) (lf 3350935)) (node (lf 47830836387863) (lf 30239992635415) (lf 1810525) (lf 3309941)) (node (lf 120409073868947) (lf 516143) (lf 59930565173323) (lf 102266795671606)) (node (lf 127005875364007) (lf 120410416455883) (lf 1941725) (lf 127005875364007))) (node (node (lf 13624270987) (lf 401455) (lf 16443449557) (lf 3342663)) (node (lf 118208171548823) (lf 3825655849) (lf 778331) (lf 3473791)) (node (lf 8117414157133615890572) (lf 1745101) (lf 7315742765) (lf 119861129461846)) (node (lf 11879653513) (lf 7315497035) (lf 3350935) (lf 11879653513))) (node (node (lf 96217938911367) (lf 102816619602099) (lf 972895731106496662) (lf 3391835)) (node (lf 101715631349911) (lf 1531963) (lf 1859683) (lf 86871619387416)) (node (lf 2214846493) (lf 118211393151111) (lf 1666395641519816786) (lf 2214846493)) (node (lf 102816082665643) (lf 12322848423588720590862) (lf 3440927) (lf 102816082665643)))) (node (node (node (lf 4764852231) (lf 12684992683) (lf 63228026216531) (lf 3277107)) (node (lf 14161240211) (lf 93091568025198314593337364) (lf 51133398212635) (lf 3244397)) (node (lf 102815008792731) (lf 4094124077) (lf 1908841) (lf 100066161770526)) (node (lf 56628540203047) (lf 14564270217) (lf 7852597337) (lf 56628540203047))) (node (node (lf 109962438312073) (lf 97318524510375) (lf 1089990970954113170) (lf 3506497)) (node (lf 47832446984211) (lf 11437260579116744491030) (lf 51133398294557) (lf 3424633)) (node (lf 8043618171440365453450) (lf 4228309023) (lf 1630362445917274154) (lf 126456051843126)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 134156258083004) (lf 1035923583082487942))) (node (node (lf 1171471) (lf 11879694504) (lf 48934106587159) (lf 3293515)) (node (lf 100615985488019) (lf 3825639449) (lf 6376087639) (lf 1277980)) (node (lf 86441664369572614550798350) (lf 56630687948871) (lf 130307833036972) (lf 126458467762266)) (node (lf 15637749897) (lf 7315628109) (lf 3514795) (lf 15637749897))) (node (node (lf 783713206178758790) (lf 133603213615283) (lf 5973401685) (lf 3244381)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 194621209395299) (lf 113259898847256)) (node (lf 270365) (lf 963883583378350214) (lf 134706483716307) (lf 270365)) (node (lf 102816082649227) (lf 936862535504150670) (lf 3178789) (lf 102816082649227)))) (node (node (node (lf 9597689991) (lf 11879686285) (lf 12470512451469814947858) (lf 3408183)) (node (lf 86321931657363) (lf 16443154611) (lf 12765570287405265141786) (lf 3441009)) (node (lf 102814874558603) (lf 11658617006051033448476) (lf 7047274537) (lf 119857371365406)) (node (lf 10847144907794660253702) (lf 50033081294923) (lf 206715971502168) (lf 10847144907794660253702))) (node (node (lf 5033287691) (lf 792729753094504590) (lf 6241853525) (lf 3195205)) (node (lf 47832446984199) (lf 100617327796375) (lf 14832853205) (lf 3539321)) (node (lf 85837127663781805736280076) (lf 4094042145) (lf 130307900137643) (lf 119859250413626)) (node (lf 3825541159) (lf 129206509461643) (lf 3195139) (lf 3825541159))) (node (node (lf 25840603750407) (lf 63225610018867) (lf 12617996333166656897046) (lf 3490127)) (node (lf 118208171532423) (lf 466969) (lf 6376054815) (lf 1523770)) (node (lf 88521357615247) (lf 12027736546106405347334) (lf 7047094321) (lf 133056342933606)) (node (lf 58827026571307) (lf 13758980237) (lf 3211535) (lf 58827026571307))) (node (node (lf 1812127763) (lf 133602945163411) (lf 5973401625) (lf 3490145)) (node (lf 7969822190145161576584) (lf 11584834533905444192282) (lf 16242262243) (lf 128653061865496)) (node (lf 10805805208) (lf 5436416071) (lf 134156727894226) (lf 10805805208)) (node (lf 837765199746654346) (lf 1712209) (lf 3309861) (lf 837765199746654346))))) (node (node (node (node (lf 1138823) (lf 4094009387) (lf 663625) (lf 3244331)) (node (lf 10403094675) (lf 3825639475) (lf 729113) (lf 3342691)) (node (lf 32437673615379) (lf 846779546229620890) (lf 1612345848116068390) (lf 102265050841116)) (node (lf 1482925) (lf 14027399367) (lf 7852679253) (lf 1482925))) (node (node (lf 13355835527) (lf 26941189349391) (lf 133605361377491) (lf 3391803)) (node (lf 1237015) (lf 1499191) (lf 120960977617050) (lf 3391859)) (node (lf 102815008776331) (lf 12684992669) (lf 15638249640) (lf 113261375242286)) (node (lf 100616656707719) (lf 58829979607051) (lf 2007277) (lf 100616656707719))) (node (node (lf 13624254603) (lf 1450033) (lf 14832804051) (lf 3211591)) (node (lf 118207768879251) (lf 100617260679318) (lf 14832803997) (lf 3383707)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 129207784521898) (lf 126457662455886)) (node (lf 11342766217) (lf 1679437) (lf 3293443) (lf 11342766217))) (node (node (lf 96217938911371) (lf 63225878437907) (lf 118211661586583) (lf 3424599)) (node (lf 7896026202252887867526) (lf 101717040857240) (lf 1585318752055656480) (lf 1917034)) (node (lf 87421510402190) (lf 127008023060679) (lf 1990771) (lf 87421510402190)) (node (lf 58827831861259) (lf 1695823) (lf 3490077) (lf 58827831861259)))) (node (node (node (lf 1105927) (lf 7315267629) (lf 1728595) (lf 3457327)) (node (lf 12013723795) (lf 3825639445) (lf 119311240331416) (lf 3391851)) (node (lf 50031738740763) (lf 102816283967642) (lf 127558852821158) (lf 126454307012636)) (node (lf 56628003282983) (lf 14564335817) (lf 16443662549) (lf 56628003282983))) (node (node (lf 7305658333200028598407) (lf 11142112670088899674126) (lf 981902380739747986) (lf 3375425)) (node (lf 47832447000599) (lf 11437260579666835947558) (lf 6241869909) (lf 3342709)) (node (lf 120409073868939) (lf 516127) (lf 58830516477995) (lf 113261912113206)) (node (lf 127005338427527) (lf 129206509478091) (lf 1941693) (lf 127005338427527))) (node (node (lf 11476885643) (lf 401453) (lf 14564368533) (lf 3162443)) (node (lf 100615582834823) (lf 3825655833) (lf 778327) (lf 3506559)) (node (lf 1302559) (lf 14228750536) (lf 1639370194860736556) (lf 126458199326806)) (node (lf 15637815465) (lf 6241787981) (lf 3416479) (lf 15637815465))) (node (node (lf 113810124955783) (lf 100617462112403) (lf 118761685827734) (lf 3440987)) (node (lf 119307817394325) (lf 33539064487979) (lf 63229100089443) (lf 95667712540696)) (node (lf 2214846489) (lf 127007486173319) (lf 1666395641519816754) (lf 2214846489)) (node (lf 129204361732267) (lf 12322848423038629232654) (lf 3473695) (lf 129204361732267)))) (node (node (node (lf 2617434119) (lf 11611234445) (lf 50033618214931) (lf 3309875)) (node (lf 14161436819) (lf 12416622771) (lf 12765570287955625001034) (lf 3342701)) (node (lf 120407194837147) (lf 4094124061) (lf 860263) (lf 102265185058846)) (node (lf 56628003266567) (lf 15638012041) (lf 7852597305) (lf 56628003266567))) (node (node (lf 1138699) (lf 97318524510351) (lf 5973385299) (lf 3522881)) (node (lf 30238650327047) (lf 101717107957927) (lf 6241820701) (lf 3449251)) (node (lf 1286173) (lf 4228243487) (lf 1630361895557480490) (lf 128655075131446)) (node (lf 1035927981128999046) (lf 129206375243915) (lf 25636356158) (lf 1035927981128999046))) (node (node (lf 25840603750411) (lf 11879678120) (lf 47834326425623) (lf 3342667)) (node (lf 118208171532435) (lf 466997) (lf 6376087631) (lf 1294366)) (node (lf 86441664369572614550765582) (lf 56630151012359) (lf 7315726417) (lf 128657491050586)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 3547567) (lf 8560118009301034123400))) (node (node (lf 927828394254614662) (lf 133602810945683) (lf 5973401685) (lf 3318163)) (node (lf 7969714099905612644488) (lf 11584834534455804051498) (lf 133606435250403) (lf 117657945423896)) (node (lf 270361) (lf 1035941177416278150) (lf 134706483716275) (lf 270361)) (node (lf 129205167055019) (lf 114363102478478) (lf 3195173) (lf 129205167055019)))) (node (node (node (lf 10134560903) (lf 15906250925) (lf 120410953392339) (lf 3424567)) (node (lf 99516339658901) (lf 12685090997) (lf 121510733439131) (lf 3457393)) (node (lf 120407060603019) (lf 12685107381) (lf 860233) (lf 126454441230366)) (node (lf 10847144912192706764806) (lf 58829174317131) (lf 206715971502136) (lf 10847144912192706764806))) (node (node (lf 2885902347) (lf 96768768688294) (lf 7852466261) (lf 3227973)) (node (lf 84022336846697872777953286) (lf 828762948696850582) (lf 121510733455517) (lf 3187075)) (node (lf 103914386186389) (lf 1441185969646010416) (lf 129207851638955) (lf 126456320278586)) (node (lf 3825606697) (lf 129207314768011) (lf 3219847) (lf 3825606697))) (node (node (lf 43432789794823) (lf 32439150206995) (lf 12617996333166656798742) (lf 3539279)) (node (lf 118209782210711) (lf 101717107974297) (lf 6375989279) (lf 1687630)) (node (lf 88521357582479) (lf 12027736550504451858438) (lf 202317388120144) (lf 88521357582479)) (node (lf 58827831877675) (lf 14832771277) (lf 3244303) (lf 58827831877675))) (node (node (lf 3422740499) (lf 133603213598867) (lf 5973401673) (lf 3514795)) (node (lf 1269787) (lf 103916399648939) (lf 1892455) (lf 133051108442136)) (node (lf 368681) (lf 5973286983) (lf 134156727894194) (lf 368681)) (node (lf 1053937981860438154) (lf 5436465229) (lf 3326245) (lf 1053937981860438154))))) (node (node (node (node (lf 1204359) (lf 7315234859) (lf 14027440332) (lf 3309867)) (node (lf 12013707411) (lf 4094074931) (lf 119311441764505) (lf 3359079)) (node (lf 50029859659795) (lf 103366643826858) (lf 1612345298024710182) (lf 113260167282716)) (node (lf 12081004712) (lf 14564270279) (lf 7852679221) (lf 12081004712))) (node (node (lf 11208417415) (lf 26941189316623) (lf 120410953375891) (lf 3522875)) (node (lf 47830433718291) (lf 31339772796951) (lf 120960977551514) (lf 3424627)) (node (lf 120407194820747) (lf 516155) (lf 15638003880) (lf 117659421818926)) (node (lf 127005875314855) (lf 12175256455500821782538) (lf 2007261) (lf 127005875314855))) (node (node (lf 10403045515) (lf 3288719405) (lf 16443416787) (lf 3260743)) (node (lf 87421443301511) (lf 1515577) (lf 14832738461) (lf 3408255)) (node (lf 8117414157133615939724) (lf 1679561) (lf 1941613) (lf 128656685744206)) (node (lf 15637749927) (lf 5436448843) (lf 3318163) (lf 15637749927))) (node (node (lf 113810124955787) (lf 11289668611578937106450) (lf 118761685926086) (lf 3490135)) (node (lf 7896026205551422750854) (lf 101717040758936) (lf 1585318752055590944) (lf 1982578)) (node (lf 1318945) (lf 118210990497927) (lf 64329148424243) (lf 1318945)) (node (lf 10994520702001000833034) (lf 12322848423588720623686) (lf 3359007) (lf 10994520702001000833034)))) (node (node (node (lf 1543626759) (lf 7315365933) (lf 50033618231379) (lf 3506479)) (node (lf 14161207443) (lf 7852204085) (lf 1794139) (lf 3457387)) (node (lf 87421711769747) (lf 1548349) (lf 127558852591782) (lf 128653330300956)) (node (lf 56628540153895) (lf 15638077641) (lf 16443662517) (lf 56628540153895))) (node (node (lf 110511187370119) (lf 11142112670088899641358) (lf 1089988771796639890) (lf 3440961)) (node (lf 30238650327059) (lf 11437260579666835947542) (lf 6241869901) (lf 3252619)) (node (lf 6862900449933387776138) (lf 4228341791) (lf 1630362445917470794) (lf 117659958689846)) (node (lf 127005875298439) (lf 113813212455051) (lf 1810621) (lf 127005875298439))) (node (node (lf 13624369291) (lf 401449) (lf 16443482325) (lf 3195211)) (node (lf 118207768879239) (lf 466999) (lf 778319) (lf 3539327)) (node (lf 17044242358287) (lf 1630279) (lf 15906726093) (lf 128657222615126)) (node (lf 12416524425) (lf 7315529805) (lf 3449251) (lf 12416524425))) (node (node (lf 113811198697607) (lf 133602945179827) (lf 118211594469526) (lf 3473755)) (node (lf 119309428007061) (lf 33539064487963) (lf 194620672491619) (lf 100065759117336)) (node (lf 270367) (lf 127008023044231) (lf 1666395641519685682) (lf 270367)) (node (lf 102815948431499) (lf 113813078204559) (lf 3490079) (lf 102815948431499)))) (node (node (node (lf 4764917767) (lf 15906218155) (lf 63227757748243) (lf 3391797)) (node (lf 7748434236364146507923) (lf 12685058227) (lf 12765570287955625000986) (lf 3285391)) (node (lf 102814874558611) (lf 4094074909) (lf 7047274537) (lf 113260301500446)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 7852466233) (lf 56628540137479))) (node (node (lf 1812062219) (lf 97318524477583) (lf 6241820755) (lf 3547567)) (node (lf 47830836371463) (lf 101717107957911) (lf 6241755165) (lf 3473785)) (node (lf 51131384569883) (lf 4094107697) (lf 130307900334283) (lf 113262180548666)) (node (lf 1384489) (lf 129207314800843) (lf 3162371) (lf 1384489))) (node (node (lf 43432789794827) (lf 1466419) (lf 12617996333166656897094) (lf 3359055)) (node (lf 118209782145171) (lf 3825541145) (lf 6376087583) (lf 1425454)) (node (lf 86441664369572064459407374) (lf 56630687883271) (lf 7315726385) (lf 133055537627226)) (node (lf 1400875) (lf 14832738507) (lf 3383707) (lf 1400875))) (node (node (lf 927837190347636870) (lf 102816619585683) (lf 5973401673) (lf 3375457)) (node (lf 7969822190145161576596) (lf 11584834534455804051482) (lf 15705358563) (lf 119856968712216)) (node (lf 88521357631641) (lf 1035945575462789254) (lf 134706483585203) (lf 88521357631641)) (node (lf 129204361715851) (lf 114363102445710) (lf 3227941) (lf 129204361715851)))) (node (node (node (lf 11208302727) (lf 15906218125) (lf 133605092925651) (lf 3506487)) (node (lf 117108525703317) (lf 12416622741) (lf 120410684874907) (lf 3482023)) (node (lf 120409073885339) (lf 103916399599773) (lf 860201) (lf 128653464518686)) (node (lf 100617059377319) (lf 58829979639883) (lf 206715971371064) (lf 100617059377319))) (node (node (lf 5033385995) (lf 96768768688270) (lf 5973385237) (lf 3293509)) (node (lf 84023517546404981246148614) (lf 101167352135846) (lf 14832853197) (lf 3219847)) (node (lf 121506572230797) (lf 1441185969646010400) (lf 129758144512202) (lf 128655343566906)) (node (lf 7046897705) (lf 981897982156300426) (lf 3227907) (lf 7046897705))) (node (node (lf 43433863536647) (lf 32439284424723) (lf 12617996332616565440534) (lf 3162451)) (node (lf 118209782145159) (lf 101717107875993) (lf 6241853521) (lf 1753174)) (node (lf 87971601793174) (lf 118211393167559) (lf 202317388120112) (lf 87971601793174)) (node (lf 32438747488267) (lf 15906611405) (lf 3162391) (lf 32438747488267))) (node (node (lf 5570224147) (lf 837769598330101906) (lf 5973401625) (lf 3539297)) (node (lf 32437673631771) (lf 103916399648923) (lf 57731273252903) (lf 86871887822876)) (node (lf 160532187676712) (lf 7047028807) (lf 134156727763122) (lf 160532187676712)) (node (lf 1053944578930204810) (lf 5436465225) (lf 3162407) (lf 1053944578930204810))))) (node (node (node (node (lf 1204363) (lf 4094042157) (lf 14027440328) (lf 3359023)) (node (lf 14161191059) (lf 7852171315) (lf 119311441666201) (lf 3424615)) (node (lf 32437673615371) (lf 103366643826842) (lf 127008828350631) (lf 117658213859356)) (node (lf 1368103) (lf 15638012103) (lf 7852433461) (lf 1368103))) (node (node (lf 13355901063) (lf 25841409253391) (lf 133605092909203) (lf 3277117)) (node (lf 30238650343447) (lf 31339772698647) (lf 120410617757850) (lf 3277173)) (node (lf 120409073901723) (lf 516151) (lf 1925227) (lf 126455514972206)) (node (lf 100617059360903) (lf 12175328513094859710474) (lf 2007229) (lf 100617059360903))) (node (node (lf 11476787339) (lf 3288719401) (lf 14832836821) (lf 3293511)) (node (lf 100615985504407) (lf 3825655861) (lf 995415378645057692) (lf 3441023)) (node (lf 8117414155484147122316) (lf 1745097) (lf 7315742797) (lf 133054732320846)) (node (lf 12416589993) (lf 6241755211) (lf 3326211) (lf 12416589993))) (node (node (lf 113811198697611) (lf 11289920815357093109778) (lf 118761685926038) (lf 3539287)) (node (lf 1253401) (lf 101716906541208) (lf 1585318751787155488) (lf 85772107743256)) (node (lf 2214846493) (lf 127008023109831) (lf 63228563054643) (lf 2214846493)) (node (lf 10994736881380184383498) (lf 12322848423588720623630) (lf 3408159) (lf 10994736881380184383498)))) (node (node (node (lf 2617368583) (lf 11879686315) (lf 63227757764691) (lf 3522863)) (node (lf 12013756563) (lf 7852236853) (lf 51133398278219) (lf 3178861)) (node (lf 87421711769739) (lf 4094124085) (lf 127008761233574) (lf 95668115193886)) (node (lf 30239724199943) (lf 15638143177) (lf 134706416484532) (lf 30239724199943))) (node (node (lf 109962438189190) (lf 11142112669538808283150) (lf 1089990970819895442) (lf 3473729)) (node (lf 47830836371475) (lf 11437260579666835849238) (lf 6241869853) (lf 3375481)) (node (lf 8043492070650799079562) (lf 4228309039) (lf 1630362445917470762) (lf 119858981978166)) (node (lf 819750800968704134) (lf 129207314784459) (lf 16443482301) (lf 819750800968704134))) (node (node (lf 13624500363) (lf 11879694508) (lf 1761367) (lf 3244363)) (node (lf 118209782161559) (lf 3825655849) (lf 778271) (lf 1245208)) (node (lf 86441664369572614550798358) (lf 56630687899719) (lf 15906726061) (lf 133055269191766)) (node (lf 15637881001) (lf 5436448781) (lf 3482023) (lf 15637881001))) (node (node (lf 113811198828687) (lf 102816485367955) (lf 1777753) (lf 3490139)) (node (lf 119309428072601) (lf 33539064422427) (lf 194621209362531) (lf 102264782405656)) (node (lf 2214830105) (lf 1035945575865450695) (lf 1666395090623021106) (lf 2214830105)) (node (lf 129205167038635) (lf 114363102478534) (lf 3522847) (lf 129205167038635)))) (node (node (node (lf 4765048839) (lf 12685025453) (lf 63228026183699) (lf 3359031)) (node (lf 46732801122323) (lf 12148170901) (lf 12765570287955624935450) (lf 3375473)) (node (lf 120407060603027) (lf 4094009373) (lf 7047274569) (lf 117658348077086)) (node (lf 10846928735012546469894) (lf 1663051) (lf 7047159865) (lf 10846928735012546469894))) (node (node (lf 2885804043) (lf 96218744414351) (lf 7852433491) (lf 3178821)) (node (lf 47832447049751) (lf 101717107859607) (lf 12839352759550854397980) (lf 3506553)) (node (lf 85837127663781805736280084) (lf 4094107681) (lf 130307900334251) (lf 117660227125306)) (node (lf 3288670247) (lf 120410416439435) (lf 3187075) (lf 3288670247))) (node (node (lf 43433863536651) (lf 32439284441139) (lf 103366625961301253300994070) (lf 3457359)) (node (lf 100615985488007) (lf 466985) (lf 6376054863) (lf 1490998)) (node (lf 88521357615255) (lf 12027664488512367419398) (lf 7315529777) (lf 128658296356966)) (node (lf 32438747504683) (lf 15906480331) (lf 3162383) (lf 32438747504683))) (node (node (lf 1204243) (lf 133603213631667) (lf 729175) (lf 3440993)) (node (lf 7969822186296669536392) (lf 11584834534455803985946) (lf 16242229475) (lf 126454038577176)) (node (lf 10805821596) (lf 1646665) (lf 133605898215603) (lf 10805821596)) (node (lf 129205167022219) (lf 113813011087502) (lf 3260709) (lf 129205167022219)))) (node (node (node (lf 10134610055) (lf 8707709976289488486540) (lf 120410819158163) (lf 3522871)) (node (lf 954862087250813074) (lf 16443187381) (lf 120960977617098) (lf 3506545)) (node (lf 102815008776339) (lf 12685107373) (lf 128108608430249) (lf 133051511095326)) (node (lf 96218610196615) (lf 50033081278475) (lf 206715166064696) (lf 96218610196615))) (node (node (lf 10403029131) (lf 96768768655502) (lf 7852499029) (lf 3342661)) (node (lf 87421443301523) (lf 101167352135830) (lf 121510733389981) (lf 3416479)) (node (lf 103914654638229) (lf 1441185969645944864) (lf 129758144512170) (lf 117661569302606)) (node (lf 11879653543) (lf 1053955576194228362) (lf 3260675) (lf 11879653543))) (node (node (lf 43433863667727) (lf 63225878470707) (lf 119311441748119) (lf 3359063)) (node (lf 6715326495144419672198) (lf 833265998702641304) (lf 5973352481) (lf 1785946)) (node (lf 87971601793166) (lf 127007486189767) (lf 202317387923504) (lf 87971601793166)) (node (lf 58827831894059) (lf 15906480269) (lf 3211543) (lf 58827831894059))) (node (node (lf 3422773267) (lf 1089971177462849682) (lf 729173) (lf 3162467)) (node (lf 50029859676187) (lf 103916399583387) (lf 1612345848116297798) (lf 95667980976156)) (node (lf 1417385) (lf 5973352521) (lf 133605831098546) (lf 1417385)) (node (lf 1417261) (lf 663631) (lf 3211559) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15842ae83cd0a95 0x1d7612486d48eb7 0xffc3afc4cd07c9 0x5ec0db875a8ec3) (w 0x1d6e1c5834a82f7 0x1d8e1fb83f50756 0xfca3b2c3f907e5 0x223b3c3f70706)) (q (w 0x11942358427019a 0xee41d5834b06ba 0x1a1427f86e08ed3 0x1d742b086970baa) (w 0x1db636186848ed7 0x18ac3b7c6c30bc9 0x42c1a0814f0ee3 0x1cec264832702da))) (q (q (w 0x144c3a887310e36 0x1acc30447738b2e 0x1d743b946098d0e 0x7dc1f983f90ed6) (w 0x324004804703ea 0xd9c1a680cf0186 0x127c274854106d2 0x15c423380a30b4a)) (q (w 0xd741a583ab0a7a 0x1dae23785a30b16 0x18aa3b9c4830ded 0x1dc419f47758d86) (w 0x166c2e786b48ee3 0x174c31946b58d12 0x1dde24186ce8c67 0x3ec183476b8ed6)))) (q (q (q (w 0x1dee35986b08ef3 0x1da43bb477d8c5a 0x1dac23285710a7a 0x1dae2c585a308de) (w 0x15c4232838b0915 0x162c2d1853d07de 0x1e062e986b88eff 0x223c1c4f30a11)) (q (w 0x1194235801f084e 0x1e161c6838f07ea 0x241d580470a81 0x1d8c06180cd0696) (w 0x1e1e232846d090e 0x1da43c4c4870695 0x1e1c2b8853d0756 0x181a3b4c58b0b46))) (q (q (w 0x8ac35787878d86 0x1bac289832b0b32 0x1c9a375c6f70dd2 0x1ac411585a10a26) (w 0x18b42ea85cd0c0e 0x1c823c5c3410c56 0x1e2a3c6c329064e 0x1bae375817305b2)) (q (w 0x1aba3c5c78d0eba 0xb0c3c5478f8ede 0x144036806b0042 0x1e2e2c0876308be) (w 0x1e4635886b30ced 0x1e4e0b684cf09cd 0x16823cac6770da6 0x1c6c374851305b2))))) (q (q (q (q (w 0x1e6628985988f2f 0x1e643a8810b0e75 0x17940a780fb060e 0xcac3c986750baa) (w 0x1ac43cb816d099e 0xe541fc87950b9a 0x11ac051801b01b2 0x109c2ba80090f16)) (q (w 0xed43b585a70b02 0xeac1a587850a12 0x1da43bf83b90b16 0xe562d1853f03aa) (w 0x22c3c2c01f0011 0x11b42bf87630f17 0xee42c5839508ca 0x19d21cac7690efe))) (q (q (w 0x1b2c2d947938ede 0x54c2f685d10f2b 0x1e76267832b0f37 0x1b042d9479f82da) (w 0x1e8e35787a18baa 0x1c443cb84c9064e 0x1aba3cbc79f0e32 0x3543cb479f8d86)) (q (w 0x14400f800901a6 0x119423687630146 0xed41ca84f30ae2 0x16043b4877f0772) (w 0x19d21cac76b0b16 0x1b0c36047638d86 0x139c3b4c5b30cea 0x13fc3b686ae8eff)))) (q (q (q (w 0x18823b6c5130f32 0x16043b646218d86 0x13a41b3834d0dc2 0xd2c1d585a30a7a) (w 0x173c344479786ba 0x6c23d2c5050d13 0xafc0e0818503d6 0x1db437047a78586)) (q (w 0x1dac3cb83948f53 0xc9c2d943958b16 0x1c923b5c2790e5a 0x1cb413e819103e6) (w 0x65c19485b28f2f 0x5ee0bd87970546 0x16dc2dd868f0bfe 0x140c278867f0d02))) (q (q (w 0x1a1428985630eda 0x1dac35885cd0d32 0x1e6435785d50d82 0x13c40bd85008edb) (w 0x171434786810c02 0x190c32385b70b76 0x2c3b683570c82 0x1b0434c876b0012)) (q (w 0x1ac42ea85cd0d0a 0x158c28987990d5e 0x6bc13c800882f7 0x6141fa81eb0042) (w 0x143c28481c5071a 0x5ec3a584f186be 0x14fc2c683e30b02 0xed43a484c90772)))))) (q (q (q (q (q (w 0xeac1a58377072a 0x5ee2c585a30a7a 0xb1430787810b41 0x1c940d782bf045e) (w 0x6141fa81eb00a2 0x61c0e28511071a 0x16041af850f0a12 0x1e8c3cc45a183aa)) (q (w 0xc942d0874b0b77 0x1404683070e6e 0x5ec2bf842b0122 0x14fc2c685a70b02) (w 0x13242c583ab0696 0xe5429e83b50e92 0x1abc2cd417b8b46 0x1cb436082cd0baa))) (q (q (w 0x144c3d385b30b43 0x181a2e2c58109f6 0x92411783410eea 0x1440b282c50e4a) (w 0xfd407980f703d6 0x7141c68393030a 0xd7c2878509030e 0x1cdc19285c50e96)) (q (w 0x244002808d060e 0x169c2158575010e 0xd2c29f81d50b1a 0x1d24264858b0756) (w 0x168c1ca853d076a 0x9e42d0876a8b8b 0x166c3cf86168b43 0x1e5c19382cd0556)))) (q (q (q (w 0x1c5a303c2550e5a 0x42c07c870702ea 0xbcc17c82c50626 0x172c35786230b36) (w 0x16cc36086c50baa 0x9dc0658737064a 0x1684004802d0c0e 0x954278874b0a26)) (q (w 0x120c37985c50afe 0xd2c264817b08de 0xed41d581d50e92 0x160429e853f0772) (w 0x168c1ca858d0b16 0x53c0858736805b 0x17342a085e903ee 0x1a1c0b6832b0772))) (q (q (w 0x32c28087170012 0xafc0c380a3018e 0x120c16286f3057a 0x5ee28987990b36) (w 0x14ec1fb80470f09 0x1cdc19285b28b43 0x61c16185a1060a 0x1b0427f8501069a)) (q (w 0x5ec35785d50d0a 0x127a0bdc51309d2 0x1e8c2cd45a1876a 0x53a2e2c327059a) (w 0xcac085859b0f1e 0x1c5c0b982d90e6e 0x22406886f3060e 0x172e26480a30182))))) (q (q (q (q (w 0x61c16286b50a01 0x5ec2e582c3057e 0x1d2426485c50e5a 0x15cc3a585130b42) (w 0xb427484f30ae2 0x169c2d28581072a 0xe34292402d8b46 0xe560e2852482f7)) (q (w 0xfd2016c02d0dc5 0x12400445c5803e 0x181e1e9875a8b97 0x1b0c34b464787ea) (w 0xb0a342c6c10d03 0x1a3e13c857f0a0e 0x1a661fb876706e9 0x150429e804709e6))) (q (q (w 0x1ea235ac0030772 0xeac29e84e908ee 0xd341b583610696 0x1ad4004858b0b02) (w 0x17ba392c5a3089e 0x1ab434845ef8ba6 0x1dae2a585f50d23 0xd0c2a586910c75)) (q (w 0x1db60f982408d23 0x14f23c0c1910451 0x168c1da849f0ae2 0x9dc18245718b4a) (w 0x1b6436b81f30f1f 0xca419283270daa 0x1abc2ea86c10b66 0x132c23b85130b32)))) (q (q (q (w 0xb42d385810dc2 0x13c429247978dc6 0x143c29f857f038a 0x10ac3cb84f30a12) (w 0x15c42c6858b0e4a 0xb422786e30d6a 0x92437f45718b46 0x5441a0833d026a)) (q (w 0x17042f080bb0656 0x138c00a83590c8a 0x132c23b845508b2 0x4d612483408177) (w 0x197c31686770175 0x1ac42ea85cd0bca 0x3cc0b2859b0d5e 0xafc16282e701ce))) (q (q (w 0x1440d781470546 0x6141fa81eb0426 0x102c04680870122 0x7141c68393071e) (w 0x1424287857f0a22 0xd2c1bb835f09e2 0x13ec279853d0756 0x169c2d283e30b02)) (q (w 0x113c35a858d0b16 0x2ee03b80050b46 0x1bac29d80510d31 0x23406080d10afe) (w 0x142c082790f4e 0x1e8c2ce40e783aa 0x39c39882cd0427 0x160439383290492))))))) (q (q (q (q (q (q (w 0x9e43d340e78b1a 0xb3437b87310182 0x1cec192821305b2 0x132c23b80e703e6) (w 0x14227858d0b02 0x16042dd40e78176 0x39e26580e708ee 0x13c6305869d0bd5)) (q (w 0x17060b0808902bd 0x175613d811f060d 0x178638781f30e25 0x1ca413c80d10f4d) (w 0xc9419385e10baa 0x2ec07383290656 0x2ee002858d0b4e 0x8f412081bf0365))) (q (q (w 0x1cc406082be81cf 0xb1416c82cd0dee 0x11dc3d187990b3a 0xc1436c84cb064a) (w 0x2ec29f84f30ae6 0xb42d385810ae2 0x11aa016c6e30b46 0x48425140bb819a)) (q (w 0x15c608581508367 0xaf22b9c64707ed 0x168e0d2850d039e 0x1dfa2f0c1df0455) (w 0x15822f2c73708ee 0xd0427385eb8b2e 0x191631586750d2e 0x1b82323c1ab0a19)))) (q (q (q (w 0x22358c6dd06ce 0x36c0b146b584f6 0x1bfe16682aa8dd7 0x1c961c1838b08d5) (w 0x18aa393c30d0ef1 0x110430347798c42 0x1e5e0d4850a8c0f 0x5823cfc321060d)) (q (w 0x1bc0af47a38192 0x1c8403180088f4f 0x1eae192833e8f53 0x18c43d6c67b0cf1) (w 0x195e34e86568f5f 0x186a32cc67b0cb1 0x1e4c27245cd8b9a 0x45c08d80088c37))) (q (q (w 0x45408c80088f63 0x188e35f86228f67 0x18fa3dac10f0011 0x1ede2fd83430b92) (w 0x16ca3dcc36707dd 0xea425246c78d8e 0x12143c447bb897a 0x1ef621184648f13)) (q (w 0x223dfc5cf0c15 0x49400447c180ca 0x185a3e2c1210f87 0x174430e47c78d86) (w 0x198a3e4c5ed055e 0x116c2f486638d66 0x197e361865e8f97 0x3923e6c5cd0bd1))))) (q (q (q (q (w 0x1a7436447cf8112 0x182e11685b30c16 0xb0a307c5d30c1d 0x12f41a547d18352) (w 0x1f5623b872c8fa7 0x17b23ebc65f0ce9 0x19e427245ed8ba2 0x1940af45d18ba2)) (q (w 0x8f23edc1230fb3 0x18dc1a147dd80de 0x5f42e485fa8fbf 0xd0c145863f0b93) (w 0x17ee031815e8517 0x47c3f0c0bf02b9 0x129c23183f68fc7 0xc1c02583048fcb))) (q (q (w 0x1fa6023830a8fcf 0x223f5c4cb0e6d 0x47c00447ed83e2 0x8ea3f8c1230fdf) (w 0x18c0b147f383e6 0x7cc2a047f58246 0x1fe603781628fef 0x223b5c76b02f9)) (q (w 0x13cc29f47fb876e 0x1ffe090815c8ffb 0x1952400c1210011 0x19a2361c6750d86) (w 0x201633088038d7e 0x1240384807892a 0x127a404c3f507de 0x6a4120480b876e)))) (q (q (q (w 0x203e2088750901b 0x16cc19f87750d81 0x20460f882408eeb 0x204e19583290e1d) (w 0x1c7240ac5130a05 0xa5c050481789d6 0x19c0f8823c9033 0x8b427881529037)) (q (w 0x19ec36544f18666 0x207613a82be8d97 0x173c34d481f8182 0xd1c1a484089043) (w 0x209610782529047 0xb8a413c36b07e9 0x9fa171c2e50302 0xb961828309011e))) (q (q (w 0xf02352c6b30d49 0x20a61fa83f707a6 0xb82415c17502b9 0xefa416c17f0306) (w 0x20be25184a707aa 0x1b7a418c275060d 0x132c36e48338992 0x20de26786d2906b)) (q (w 0x167a3e0c06b0f81 0x34c00448398d5e 0x1f0e06c87c29077 0x20f6149829b060d) (w 0x5840af80d90fe1 0x21061078184907f 0x9040f481c70309 0x8440fd4843847e)))))) (q (q (q (q (q (w 0x16d2422c3070616 0x42f888478d76 0x7640f0884982fa 0x78635f86a283b3) (w 0x22351c1df045d 0x2136036884b80ce 0x213e400804500e1 0xba225c44b0141)) (q (w 0x95415d48518722 0x16d40004853830e 0x34400445b58b6e 0x9c1fa45b781ae) (w 0x8fc10781fc90ab 0x5040bc41fd8482 0x1de63bc82f68283 0x2242bc29504fd))) (q (q (w 0x174c31248598112 0x14160c885048ba7 0x150a312c06b02c1 0xfda42dc04b009a) (w 0x1242a1485d876a 0xb341a0485f808e 0x1956340865490c3 0x173e34d85cf0c5d)) (q (w 0x1a4004462f8682 0x1a6e25c87d28d03 0x133436d47d3893e 0x2196046815c90c7) (w 0x128a433c4490b1d 0x1a7434648698252 0x84410b823c8d1b 0x21ae0df823c8d3b)))) (q (q (q (w 0xbd2436c2990b1d 0x77c298486f84be 0x1a2e35f868a90e3 0x22439c29904fd) (w 0xbca43ac0c5017e 0x1aec32e48778ba6 0x1bc36a465d8c6e 0x192e35d864a90f3)) (q (w 0x119c43dc38506e5 0x1acc343487d88da 0x1ace14082be8d0f 0xd2a43fc36707ed) (w 0xa4236488186ba 0x111c1a54883804a 0xf6c3928467110b 0x222603783f2910f))) (q (q (w 0x11aa445c18304a5 0xda423646078c0e 0x223e0bf82e6911b 0x93a1aac35503b1) (w 0x1a5a127c25102fe 0x7d412042518f8e 0x224e03783f69123 0xafc44ac1c10361)) (q (w 0x18da44cc2c3112f 0x18de1a18001108e 0x95e12b825d1091 0xb0a12ec4e90af5) (w 0x9dc185484784ee 0x1ede3db817c9137 0xfda44ec38506e1 0x19ec34f489f809a))))) (q (q (q (q (w 0x22860e081848d3f 0x2ea451c42308cd 0x8400440bb8f12 0xfba453c045114b) (w 0xe1423348a9876a 0x37400448ab88da 0x8f43ae48ad81aa 0xf5425148af8486)) (q (w 0x2a40a748b1894e 0x9dc2bf48b389b2 0x22de28384f6916b 0x138a2f3c6bf0bcd) (w 0x200c36248b98ed2 0x22f62d984931177 0xe661cc839f0c6d 0xe7e1c683830a19))) (q (q (w 0x128c24f804d077d 0xa642ba858e917f 0x230e09383069183 0xbc629982f10add) (w 0x231622d87d709cd 0x231e085832d029d 0x18da2f3c5e70cd1 0x125a206c413081a)) (q (w 0x139a209c39d01fe 0x3f40a746698f26 0x106c1de4793865a 0xd9c23648c98696) (w 0x2336016857c9197 0xfca435c86b0481 0x194a467c04d008a 0x41d385c70c52)))) (q (q (q (w 0x23462a6853c8ca7 0x1a7c33c48d38756 0x1a7e13b857a8cf3 0xab246ac11302bd) (w 0x19a40a747cd8f9a 0x235e1ff855a8cd3 0x226a3e5c7cb029d 0xff427348d983ee)) (q (w 0x16cc365866491b7 0x16ca46ec45b0d97 0x8540fc46c58d8a 0x68c16e82c091bf) (w 0x18fe31f834291c3 0x185a390c3310e41 0x1d8c27046178ec6 0x19ec33246c18d82))) (q (q (w 0x2dc19888dc8ccb 0x23762e986cc8ec7 0x22471c5b305f2 0x5940af48e58772) (w 0x187e31a861e91cf 0x18d62d982ad0d9a 0x23a6232802708cd 0xfba475c1731171)) (q (w 0x1192476c3f30046 0xdd21b9c8e906e6 0x157a477c3ef11da 0x940d848f187fe) (w 0x53a479c2bd057e 0x1a142d948f5816e 0x23de28984fe8d0b 0x116247cc1c70581)))))))) (q (q (q (q (q (q (q (w 0xb0a47dc6770cc6 0xa4c0c248fd804e 0x24060d2850a91ff 0x143a31dc63b0685) (w 0xe54287490386d6 0x42c17c43958a12 0x11a61a6846885f3 0x125a477c3ab11dd)) (q (w 0x18f41a149058216 0x82e10586908c7b 0x16ca3c8c7910b31 0x19741a146c18d82) (w 0x19be33d866e8cbb 0x16ca483c12b094d 0x2dc15648dd91ba 0x14f402783bc9213))) (q (q (w 0x237417a490b8a7e 0x1c3e390870e91bb 0x1c862d988bb0929 0x2245dc35107c9) (w 0xd9c232490d8116 0x20660428818921f 0x2242463c4d5118d 0x32c470489180c6)) (q (w 0x1bfe19386fe91c3 0x231247ac33111e9 0x133c33448c58996 0x170e2e180008cd3) (w 0x22e3c5c70001 0x16f400045b98b72 0x62df80008b7b 0x5f22dfc5f102f9)))) (q (q (q (w 0x17d40be45f18be6 0x17d62fb817c8be7 0xa420bec5f902f9 0x18e41a142918c2a) (w 0x17de36685b28687 0xa422d9c6c90b65 0x19ec2f142918d7e 0x17e635d867e8bc7)) (q (w 0x175a30ac6bb0c81 0x1aec2ee45d78d76 0x17f635d85fc8bbb 0x16e231cc6bd0c99) (w 0x1af42f845b98d7a 0xd0e35e83428be3 0x17ca2dec6ad0b79 0x1ab431d45f38d5a))) (q (q (w 0x634a80008c77 0x19422fac6950be9 0x19cc2e146418ce6 0x18f6339863c8b87) (w 0x23022e3c6290b8d 0x136447a4629888a 0x194626c87628c9b 0x18f22f2c7eb0bc9)) (q (w 0x22239c47b08e6 0xe7445d447b8052 0x19ee189833c8ce7 0x226233fc04b03f5) (w 0x18aa34ac005011a 0x170c30946ad8f42 0x1aee0c382c08c27 0x1af62bd84450afd))))) (q (q (q (q (w 0xf0235fc8050931 0x1b261fa83ef0092 0x1b3605a80af0b8d 0x223b1c1230011) (w 0x200c36247eb835a 0x22ee049842a900b 0xd02460c04703f5 0x1df42cf48f58d5a)) (q (w 0xb5c424477d8682 0x244e00281309223 0x128a12ec25504b9 0xdb423649158816) (w 0x1e542f6814e922f 0x246e356833c9233 0x127446788ed0011 0x171c3248358923b))) (q (q (w 0x248607d84a4923f 0x173e1a085cf0ac1 0x11b234ac0930d29 0x197420c49238046) (w 0x124e1ce84928833 0xd6a32ec39d1179 0xffc36048bd8022 0x249606484668d83)) (q (w 0x249e26184c50695 0x11ac232808d085d 0x24ae16e81849253 0xf92496c0c908d5) (w 0x14f245ec3e7117a 0xa342c4492f89e6 0x10742bc49318b3e 0x24c42cc49338b16)))) (q (q (q (w 0x24d6067846a9263 0x15ea49bc3630a19 0xf1c1f249398b1a 0xf5c1df493b8796) (w 0x24fe0468008927b 0x12de31d8671096d 0x82a338c0dd122d 0x144c2ad856107a2)) (q (w 0xf441e3852c922f 0x250e1b184649283 0x251628783870a15 0x251e2be85af060d) (w 0xc1a47dc8fb09c5 0xf544854949823a 0x11aa485c4f3125e 0x215c184494b86da))) (q (q (w 0x186c0a748578616 0x253631583408c37 0x7dc4a7c1190611 0x334061800892a3) (w 0x26604c809492a7 0x11524aac08f057d 0xd8c494495786a2 0xe5c2524959868e)) (q (w 0xefe1df84a492b7 0xaf24aec29b1141 0xc7c0c2495f84ee 0x7c49f49618636) (w 0x12fc25d834a92c7 0x259606c846a8977 0x1e522b6c2630ad9 0x259e1ff85d18ba2)))))) (q (q (q (q (q (w 0x142c2848029035d 0xb04149828092d3 0x35c0d6896b8586 0x111c1ed875a92db) (w 0x25be08b84a28eb7 0x22468c3af11a1 0x1a942b449718252 0x144428449738d8e)) (q (w 0x20c6418800892eb 0x224bbc2750585 0x9a40c2497984ea 0x255e208895692f7) (w 0xd2a4bec4290afd 0x9dc183497f87b6 0x15e445d857a9303 0x260e1b385089177))) (q (q (w 0x11aa4c2c4410b41 0xe9a2e2c3690b8a 0xc1a325c7df0c96 0x12ec25242a18542) (w 0x115400a83588977 0x11c1f9401588b2 0x26162238984930f 0x24724c4c6290b61)) (q (w 0xed42d084a50122 0x5c3218356923b 0x131a4c5c5010686 0x9342e4498d868e) (w 0x634280498f8496 0x2dc0a9418d8a32 0x4a409580088a33 0x264e1dc83f29323)))) (q (q (q (w 0x265621380d508cd 0x23ba4cbc42708cd 0xd2424448ef868a 0x1340af4489868a) (w 0x2dc463499987ee 0x267613d830a9337 0x182132c61104c9 0x15ba2dec5bd0bb6)) (q (w 0x18f435445db84aa 0x267e1c084fe8c23 0x128a4d0c36b07ed 0x78c299441f883e) (w 0x26960d689029347 0x14324b7c42912dd 0x10ba4d3c1ad06d6 0x23448749a98882))) (q (q (w 0x232a4d5c36708d6 0xe524d6c0910112 0x139a4d7c509071e 0xb4c2e447918f22) (w 0x167c2ac83409363 0x1eb43bd862b09ce 0x15663ca86c70f42 0x116233cc6790ac1)) (q (w 0x1e2449649b38822 0x26d62088454925b 0x5724dbc6b5060d 0xd7423249b981a2) (w 0x174c17b49bb8846 0x26fe0638160937b 0x27060c384e90a01 0x270e1c781cb0a49))))) (q (q (q (q (w 0xe524e2c1010929 0x9449f49c789e6 0x8fc0d584f49393 0xda423549cb83e6) (w 0x12bc1908700939b 0xf3c21e828a939f 0x4e409b81bb0412 0x11b41f684a6826f)) (q (w 0x7cc1854139884a 0x82627985428377 0x22341b4849d07ed 0x11ac22085728517) (w 0x10964468369079f 0x16fa21ec1f70615 0x11aa4e8c245048e 0x91c0be48819102))) (q (q (w 0xa541854245848a 0x17224eac30913a7 0x47418449d785ae 0x1124220857893b3) (w 0x27760f9830893b7 0x58a4edc4f313b5 0xfda4efc121017e 0x110421549e180ce)) (q (w 0x26d4208880693c7 0x27960d08184900f 0x22da4f3c0390ca5 0x24424f48b78ac6) (w 0x68428549e9894a 0x27b603783f493d7 0x1afe20886bf12ad 0x150c29f83d70779)))) (q (q (q (w 0x1846308893092af 0x1e52498c27b060d 0x144c3be49ef8656 0x68411d477d8492) (w 0xc24047830493e3 0x3fc26a815093e7 0x1eec1af834a93eb 0xc60e6803086bf)) (q (w 0x193a0e6c69b0945 0x216423345f38be6 0x11944e4846a8c9f 0x34c090816293ef) (w 0x1de63bc87aa93f3 0x25fa3d5c9a908d5 0x25fe25384a50886 0x15fc2bc829904f9))) (q (q (w 0x27f602581fc93f7 0x57a303c60707e9 0x1ffa3e1c1610f86 0x108c2bf47ff81a6) (w 0x15e414c857e93ff 0x80c42442998846 0xa6413e857e9403 0x7c442b42998846)) (q (w 0x28160d482c09407 0x26621c1c38312fd 0x7140d7499980ca 0x11b2284c5090a1e) (w 0x5cc37a43cf879e 0x2234220846a940f 0x237c29e444186d2 0x1f0443148df8a86))))))) (q (q (q (q (q (q (w 0x282e069815c9413 0x1bca506c38f0a19 0xd9c287483b9076 0xfdc1c183f2941f) (w 0x2846092815e8707 0x1422509c3630695 0x1ffc3e04a1586ce 0x1b6c41b8833106a)) (q (w 0x20d43ff87c3099a 0x15ba3e0c8371066 0x70435947c38816 0x1ace4b581b10302) (w 0x1ffe41b87c51065 0x62e0c9818b1091 0x55c3ff828b1065 0x10220c9c7c1106e))) (q (q (w 0x183c114428b87b6 0x20d612f82aa8fff 0xd9c43f86071195 0x285e1b3850c8c0f) (w 0x27e406c87fb0fc9 0x20cc41b819302c6 0xe3c1c3846a8327 0x64e0c98862870f)) (q (w 0x11b4233802310f5 0x84011850e8fcb 0x27e61b1846a90f7 0x282641b8a090325) (w 0x56450481391065 0x64c43187c102b6 0x1eec1a54139906e 0x56e26084a482b3)))) (q (q (q (w 0x1b720c9c0270a1d 0x129209cc4cb0272 0x132e483842d0886 0x1f06001800701c5) (w 0xb0415e80d71219 0x20de221842c9067 0x209a431c08d0af9 0xe141ba4a0980d6)) (q (w 0x1d5627587549433 0xf5e29f83d70a85 0x286e36d805f0da5 0x1c4250ec35107d1) (w 0x1e6a50fc333065e 0x3f43824a2180be 0xf9a511c7350e2a 0x21dc2fb4a2587fe))) (q (q (w 0x289e2e1860490ef 0x49c1854a2983ca 0x28b603481609457 0x4843f04a2f818a) (w 0x8f4453823a9463 0x1b4c19886d6914f 0x28d603186809467 0x1b52387ca1f0e1d)) (q (w 0x7a40c24a1f945e 0x28e63f68308946f 0x28ee18489f3114d 0x126e24d8443085d) (w 0xb0a51ec32b0da5 0xdc251fc1a70196 0x13cc2874a41928a 0x2916279850a9487))))) (q (q (q (q (w 0x8ea523c29b0609 0x614524c1c70382 0x27f64fe82409497 0x10aa526c31f05c9) (w 0xc9436c4a4f8886 0xc2a529c27514a3 0x294c1614a55946e 0x295e19486d494a7)) (q (w 0x7ac2a7c54f0a7d 0x295c52a8a5094b3 0xb7416d8a530566 0x7a434e830894a7) (w 0x58a52dc18514ab 0x295c5298a3d146a 0x297619386d694a7 0x1ea40af4a5394a6))) (q (q (w 0x31c06280bf01d2 0xc9c1948a3d14a6 0x1ea61498a4681d3 0x291e0e381c10471) (w 0x294e52e81a70481 0xc9452fc11f0db1 0x29843b18a5094c3 0x28f40748a5314c3)) (q (w 0xc9452f80e894a7 0x1a40318009147a 0x3a652b8a3d14a6 0xca4529c1e90da9) (w 0xb6c16e80e9030a 0x3a619286d914ba 0x1bd252fc4830dcd 0xe741f24a638906)))) (q (q (q (w 0x29960868a0a87cb 0x2942533c42710f9 0x47c505483f907e 0x282c51a883e9417) (w 0xa6c181483f94a2 0x7c452382df0526 0x36406d81570012 0x28d441f8a5101d2)) (q (w 0xb0c180824082af 0x297400481a705bf 0x28d40ab81630246 0x8dc185415794a2) (w 0x297413a82c3107f 0x55c08f80d302c6 0x1a40b1415794a2 0x69c1614a6981b2))) (q (q (w 0x55e0ab8a5694d7 0x612536c1270611 0xe743714a6f907a 0x57c023830894e3) (w 0x1e2c1834a738246 0x71c420478b82be 0x29d627587309083 0x3c23c5ca730f15)) (q (w 0xc12225c0f90896 0xcc43694a738636 0x29e63f8815e94ef 0x5824abc1f312ad) (w 0x21944174a7b804a 0x6ac11f4865800e 0x7c012823e94fb 0xeec08d84a494ff)))))) (q (q (q (q (q (w 0x14fc027853c9503 0x10141a284069507 0x101e1ff84e4880b 0x924542c5130ab9) (w 0x276619089d8950f 0x4b2544c6150b7d 0xc9c4754a8b809a 0xe7424b4a8d8272)) (q (w 0x2a461c78524951f 0x1e0a549c1df0a5d 0x25a254ac38f070a 0x7ae0bf81eb0a4a) (w 0x16ca54bc3b507e5 0xaa3d2c4eb0f4a 0x2a6603480d7034e 0x1ba254dc4830de5))) (q (q (w 0x11dc54d4a9d8906 0x2a7e06a80089537 0xa02550c0470475 0x2a8e16082bd0116) (w 0x1c5a552c19d0309 0x2a8411f4aa7819e 0x72c0e2823e9543 0x2aae3f886ea9553)) (q (w 0x2ab61a283c10ecd 0x58a40ec0d11039 0x7c44864aaf8fe2 0x1b4a558c3070612) (w 0x14c2e34ab382da 0x24424d45c78c7e 0x241626a89048937 0x29aa4d9c4d11365)))) (q (q (q (w 0x134c2094a6b81ba 0x19ce26986728827 0x14622b8c4d50ae1 0x133c4f744d989b2) (w 0x25b6002896c8a33 0x1afa432c12110c9 0xca43be46bf89a6 0xcb619685708efb)) (q (w 0x13622b8c4d11369 0x133451244d98662 0x101e2668406936b 0x1b024f7c0071405) (w 0x134c32e46c1899a 0x201e26888068cbb 0x1542501c3130ee9 0x7c4914215842a))) (q (q (w 0x28960d3896a9247 0x2ad600180050259 0x1eda55bc4a90945 0x13ac2804ab9841a) (w 0x58c00189129577 0x1440c3823e9227 0x2afe08689b8957b 0x2b0606882790585)) (q (w 0x1b52561caad06e9 0x12c4534ac5847a 0x142c4a28524958f 0x2b2e51a81609593) (w 0x2472566c4af0dbd 0x31c0ae4acf87f2 0x14f402781f895a3 0x69c00441f98a7e))))) (q (q (q (q (w 0x1b442a4ad39066 0x2b5e289875695ab 0x2b660d380d70575 0x2552520ca410a1d) (w 0xee434c495581a2 0x15dc2534adb8006 0x3440b14add89f2 0x2b861ce853295bf)) (q (w 0x119a571c157057d 0x2240974445888a 0x2b9e04480de95cb 0x1ca574caa10011) (w 0x4540044aeb808a 0x2bbe0ce82ba95db 0x1b4a578c089060d 0x33c15f4af38666))) (q (q (w 0x2a9e55386e895eb 0x4ba313c5f50c4d 0x2bde4f98309009a 0x268257cc5130b35) (w 0x7cc51d49a180da 0x2bf6211857895f7 0x129257fc42311d1 0x9c1604b01823a)) (q (w 0x257c01282be9607 0x25ec15f4b0584ee 0x18fa583c0250346 0x29fc0044b09931e) (w 0x11b41c288849617 0x29ac54f488588ce 0x8400f82c0953f 0xc2c022869c961b)))) (q (q (q (w 0x217c3b64b0f860a 0x2c4e1cb84a69623 0xaf258ac0d5057d 0x102c55b4b178352) (w 0x1b2e36589b2956f 0xab258cc129114d 0x1ea45254b1b84be 0x2c7618d83069497)) (q (w 0x22150c2a10d3d 0x36441d49ab9356 0x7a44f9483b889e 0x1d0c0c8872a963f) (w 0x182630485009643 0x2c8e36b81910dc1 0x1c22135c26b0579 0x77c3714b2581fa))) (q (q (w 0x2c960858b24964f 0x2ca605b80a70de5 0x20d20b7c16f0d9d 0x42c37e4835864a) (w 0x2a43964b2b8202 0x17da376cb290dda 0x2214251472d8ffe 0xaba442c4231162)) (q (w 0xdc50048b1816e 0x2372594c22d0452 0x18bc54348dd864a 0x160412e462f8492) (w 0x1a1c2cd86ff0a02 0x24e212ec77b0b9a 0x7bc2a74b2d84e2 0x7be0f7878e8a9f))))))))) (q (q (q (q (q (q (q (q (w 0xb02597c249067d 0x218c15f4b07960e 0x24344314b3184f2 0x6e4146817c90c7) (w 0xd441ce8756851b 0x1c6a599c3e907ce 0x23d259ac6f702d6 0x9dc2be48f5859a)) (q (w 0x24c0458466966f 0x223e0c1888e9673 0x1aaa3c5c78b02b9 0xdc0f34b3b931e) (w 0x2cfe1dd8542967b 0x2cf61148b3d0459 0x2a8a46dc48111b5 0x6ac4814b418ac6))) (q (q (w 0x6a453f8ae89207 0x3c0cd4ae9940a 0xaf25a1c2290456 0x2ba65748a050116) (w 0x6a456481cb039e 0x4c0cc47978f2e 0xc4418789d6968b 0x142c5548ac893af)) (q (w 0x2c3e0f88b0e968f 0x1f825a4c9450695 0x17f45a147e1821a 0x17f40cc4b438b7e) (w 0xf443484b4b8b7e 0x2d360fa823c8d23 0x1a342974b4f90be 0x2d4e43d8a4096a3)))) (q (q (q (w 0x8fa5aac06d03f9 0x27225abc06d034e 0x41c2da4b59876e 0x26f64de85f696b7) (w 0x246e267816d1235 0x1af62bf86bd0855 0x8e25aec051047d 0x2cc2da4b5f830e)) (q (w 0x2d8e20c849496c3 0x1e825b2c4011611 0x12bc4e24b67864a 0x2dae2fe85be96d3) (w 0xfca437c32510dd 0x1742145c7670516 0xaaa1f9c325095e 0x21225b6c2cf0312))) (q (q (w 0x40c5ad4b6f8312 0x2d825b8c5bf16b7 0x12042704b61815a 0xc940ef887696e7) (w 0x16402985c290ef 0x13cc2c58b4896eb 0x2dde37687169693 0xe0a5bccb7502f9)) (q (w 0x217e2a1885f0096 0x15ba574c1a915d1 0x120448b4b7b89d6 0x2dfe060800896fb) (w 0x24025c0c2d70ed5 0x15345a44901839e 0x167c21d85889693 0xe5c1f84b838b36))))) (q (q (q (q (w 0x1b143458532970b 0xa6c15e4b8789d6 0x83c47f42bd852a 0x9165ba8244841f) (w 0x2a8a438c39d10e1 0x12a44ad48ff833a 0x2e26166870092b7 0x253a133c61304cd)) (q (w 0xc343ba461383e2 0x2e2e036823e929f 0x1b525c6c1f30da9 0x61c1128b8f847e) (w 0x99a112c24300a2 0x7cc371407f80fe 0x29f60368a7c84cf 0xfc25c8c0b70dad))) (q (q (w 0x8ec36a4b93869a 0x2dc3e6864c972b 0xc6631383188f9b 0x19c4354627850a) (w 0x2e6616385be972f 0x9025cdca550da9 0x193436b4b9d80da 0x2e861ff86da973f)) (q (w 0x1b525d1c2710dc9 0xb2c36747ed8fda 0x2ac37442cb8dae 0x1b52055c44f0dda) (w 0x17c0a94ba5901a 0x2ea61248774974f 0x114633784510929 0x194a342c6850ac1)))) (q (q (q (w 0x6443054653878e 0xf1402c85c68c17 0x125c4fa84170866 0x200c1bf85ef092a) (w 0x1b142e885f71172 0x177a2e3c0ff095e 0x24622efc0bd0b72 0x114645c879508a2)) (q (w 0x24f25d5c2cd0dad 0x23c229cc04f0a72 0x19e420348f18492 0x544369467987fe) (w 0x4be022812e927b 0x1ebe20387af0269 0x12d625a84b30c7d 0x11425d6c47f0fbd))) (q (q (w 0x42c48c44518216 0x2ec618986d0975f 0x2742551c1a51545 0x26c419e49d196b6) (w 0xb1416049b1896a 0x8b41a081871767 0x1d2405b872e976b 0x200c1e28496976f)) (q (w 0xf1625686c50ba2 0x1d3a356c6ad0269 0x1d3e3a487070b8e 0x2c723ffc2490ffd) (w 0x1b5a5dcc18512f6 0x42c36c4bbb89b2 0x2efe0858728977b 0xb0204dc09b01e1)))))) (q (q (q (q (q (w 0x9b457a4bc18386 0x92447a4bc385b6 0x3c41c88926978b 0x97c46e439181ea) (w 0x9540518634978f 0x2f2e0b886d09793 0x13d25e6c0cb16fd 0xff45b947eb8fd6)) (q (w 0xb3423b859e96e7 0x2f3e166872a8b3f 0x1c1204ec09d01e9 0x5c45014bd182e2) (w 0x2f065e080f897a7 0x25d61a6897511ad 0xbe25eac40f0c6d 0x258418442f983be))) (q (q (w 0x104e257841297af 0x2f6608483a30931 0x1c0e39e84130e05 0x1b4a5edc1911575) (w 0x1cea5eec6d709b2 0x2c9c36c4bdf95f2 0x1b4c0b486d0964f 0x2f8e06786dc97c3)) (q (w 0x24f25f2c1690f25 0x1836115860d0bda 0x1ba249ec79b0da5 0x1bc25f3c16d02e6) (w 0x2b343684be98906 0x5be0b786d0959b 0x2fa25f5c4830ddd 0x2fb627184e507fe)))) (q (q (q (w 0x44418447698ed2 0x1dec21f861097df 0x144c2dd84030796 0x2fc63bf88b90d8e) (w 0x21f25f9c01f108d 0x2fd6160846d0052 0x54c0a7805f1445 0x2fe61ff877e97ef)) (q (w 0x297e5f58be514bd 0x1b7a5fdc9af08d5 0x2ff60a78bbd977a 0x2fda5ffc3490915) (w 0xd9c5fd4af395e6 0x2fee0bd83f497ef 0x243c4ac8b590f71 0x260c4d7839502f6))) (q (q (w 0x2a8a1cacac906ce 0xd9c23549598302 0x20e63d088389547 0x11142c74b598a26) (w 0xa40d8444590ce 0x1a1628986848b1f 0x1e4e3c988c70e11 0x219e0d281cb0a15)) (q (w 0x1cda3ecc10f0fb1 0x20ca23cc6ef08f2 0x58a377c009035a 0x36c571483380ca) (w 0x20ee064883a95c7 0x2aa3f0c1750fc1 0xc9417a40ab8546 0xbde19282f685eb))))) (q (q (q (q (w 0x1782179c32505e5 0x135c50e45e1864a 0xf9626983e489af 0x2f9250ec4c916d1) (w 0x13545ec4b69899e 0x2bc60458af089ab 0x236a150c2690541 0x1443148db899a)) (q (w 0x1f3619887cc90c7 0x2f12305c32f0c15 0xc944714bc5865e 0x133e267861a91c7) (w 0x23d2268c4d11665 0x136c510461b864e 0x23d619289bc89b7 0x171a4dec3251405))) (q (q (w 0x13cc2bc44c98992 0x22c619888b08b8f 0x4d2501c3251635 0xcbc5b641358652) (w 0x13362668b729443 0x2a3a484c3311211 0xc9417c44d389a6 0x18be194862e85f3)) (q (w 0x1eba48dc32b1235 0xccc26d47af8652 0x5a60b484c889b7 0x10b42218349077d) (w 0x8c3d543bf905e 0x2a143a8442d9246 0x1eae56688b88993 0x21f2547c1870575)))) (q (q (q (w 0x1b62489c7e51226 0x35c3124b1b81fa 0x2cce1a887508c4b 0x2db63a6847d0df1) (w 0x2b223f9c19d0fe5 0x11dc39b4b738352 0x600082648e6f 0x1b52132cb730da9)) (q (w 0x19c56d4ae995d2 0x69c0318aaa97b3 0x55c13a82c115a6 0x23fa571c0db15c6) (w 0x7141ca48ff8302 0x7164c18a0f17ee 0xbd21cac423093d 0x1ed40ae4be581fa))) (q (q (w 0x250e4a1834a8f6b 0x24f2552caa50581 0x205249ec23900a2 0x2c525fbc34d030e) (w 0x1f140af4b1584ea 0x300e16c877c9803 0x29e2602c11f1371 0x30145f38165146a)) (q (w 0x211a53cc16517ce 0x2262602c277112e 0x2d62603c27501aa 0x1bd63a886f505b2) (w 0x31c40e87f50011 0x31c565481d81d2 0x22544bb4acb82ca 0x2b2a40fc0c1103e))))))) (q (q (q (q (q (q (w 0x1b723f1c1650fc6 0x302605180cf08b6 0x25aa605c3b513d1 0x1b82606c2c30126) (w 0x303e12484df0d0a 0x129244bc89712ed 0x13c34f86bd0b5e 0x2364183830b09ea)) (q (w 0xc2418f8bb88b5f 0x304e19081789823 0x48c0318ab102be 0x304c0ae4c158fea) (w 0x9d4068811f060e 0x1b4c40e8c150012 0x1f8c53c481d8656 0x674523895e9827))) (q (q (w 0xc6c18f8045030a 0x9dc0f8878f0616 0x294440e8a56948f 0x16be13b85ae903b) (w 0x7b660881ed1771 0x1b843be82d90d9d 0x16be00385ae8efb 0x1b525dcc3b70e85)) (q (w 0x15142d8477d8efa 0x5a43ac4c11950e 0x5a638d870b0ea2 0x1df20acc35d02b1) (w 0x4443c547598eee 0x1b9c3bec3210eef 0x5940b8817317ce 0x1b2c36f47598eb2)))) (q (q (q (w 0x1c623c5c6e50dba 0x1b2e38f87170d96 0x16bc051881d0f15 0x2ea23c5c759019e) (w 0x13c1848c15861a 0x207436a878b0996 0x1d6406785af000e 0x75435d872c8b5f)) (q (w 0x1dd418686bb8612 0x1b5412481ed05ba 0x7b640e87590b5e 0x2413a894f060d) (w 0x222d7c6d50492 0x7b42d7478b903e 0x246436541ed903a 0x207e1ff87148b5f))) (q (q (w 0x1dbc3d6814f09ce 0xcfc56d862b0c62 0x1e3c35e830d09ea 0x28c06785af04ee) (w 0x30422d7c0070492 0x22e434b85810952 0x1b544a7c7a10b76 0x16bc6028169182a)) (q (w 0x46409580450096 0x1d6440e86d50246 0x253a0f6c1ed01f6 0x7b43c545af861a) (w 0xb1435641ed8eb2 0x2f8c60a82490d76 0x11dc3ac881d0daa 0x5dc5e046ad83da))))) (q (q (q (q (w 0x1d3c38b46bb85ba 0x6c45d9862e8e9f 0x18a42d886bb0a8a 0x226423382fd0936) (w 0x2f8c60281690e9e 0x1b5409181190256 0x45408f874e82d3 0x30140048c070252)) (q (w 0x11dc356816916fe 0x207436a81ed08de 0x1b0438a41698eb2 0x12a44938767181e) (w 0x13c0208047028a 0x1bf419083091062 0x1d6440e86d515a2 0x5a40b6817102ca))) (q (q (w 0x48c08c86fc828b 0x1fbc57686fc8363 0x5c40b681450362 0x2ebc3a8414582d2) (w 0x2ea20b4c73b0e36 0x12a447d41ed8b5e 0x16be25384a50816 0x100416b82d31571)) (q (w 0x1a5c3228135150e 0x9243d08ba90c56 0x1b840f6847f0902 0x1b3a0f6c81d0daa) (w 0x5940b98ab315a2 0xed446f462f83da 0x156c29489168d5b 0x144c24c849509ba)))) (q (q (q (w 0x1b72294c48108fe 0x1aee237847708ce 0x1b9e08780c70dcd 0x199438a8b931811) (w 0x1a143ca83f907fe 0x1343738be70e36 0x5845594685808a 0x59436a82490d0a)) (q (w 0x7b40b9816d02e2 0x1a163178045103a 0x1a14373cc0f0da9 0xbd2342c81d03da) (w 0x174c36c822d10a6 0x17dc16283370c1e 0x1bf6028824916b2 0x1bf4004810d0e15))) (q (q (w 0x5c40b280fb02c2 0x1b9c34286d310b2 0x18bc0f6816d0daa 0x1d0a0a2c81d028a) (w 0x26cc1a68bf113da 0x2fe433283f908b6 0x11620f6c7950efe 0x199425486f5122a)) (q (w 0x1b743ca88b903da 0x1bac05180c71536 0x51440e806302c6 0x28c15c893c83db) (w 0x1c1c25784068c5f 0x12d2342c73f0e92 0xb1455246e7931e 0x90c315862f067a)))))) (q (q (q (q (q (w 0xc7c0f887750f42 0xc24185830d0636 0x175c3ef462f83e2 0x22e403084030956) (w 0x2a122ebcbf90efe 0x263c2e48775041a 0xb5c169843f0c7e 0x1e8434b8b590b76)) (q (w 0x175c00681688deb 0x1cec38d8751065a 0x22e420084030dea 0x175e3ca85ed0efe) (w 0x28c0678a5f0dd1 0x2fac4638a628dfb 0x1d3e05180cf0dd2 0xd041478b3b1705))) (q (q (w 0x158c162859b067a 0x20540c3896b0582 0xc3c17a47598a26 0x16d4322807b131e) (w 0x12543ef863f09ba 0xcb4085800d078a 0x1cec38d875102d2 0x11ac205834d0eb2)) (q (w 0x120436e874f0d76 0x11bc23b848308fe 0x18ac01980070bae 0x19bc2f687a10d5e) (w 0x1a1c2fb85d30f2a 0x2ee425241698d8e 0x100420184a90dea 0x175e5fc877f1172)))) (q (q (q (w 0x1be437d84eb05e1 0xe5c1dd840b0846 0x130448c84a50946 0x33c37e86e917d6) (w 0x1a2c3ca85ed0146 0x1d62178c6c503c2 0x1c178846b069a 0x1a1c3d086af0c56)) (q (w 0x1b74241846f0d8e 0x256c3b042f188ee 0xd340ac8743080e 0x33c35d846b0836) (w 0x11dc36e82f10ee6 0x19640b485d708de 0x8843d087950cea 0x7d459f41698c5e))) (q (q (w 0x20740f6816885e3 0x1a1c3ac4169828a 0x1e84363862b0d5e 0x11ac1a686e103db) (w 0x11bc23b86dd01b6 0x48c08781250f56 0x100c37a45d7800e 0x18be3bf88b90802)) (q (w 0x1bd60518919154d 0x1d4a342c6990d09 0x14a458888470eaa 0x205447b818709d2) (w 0x119c235840b069a 0x11dc24186f50d0a 0x19bc343862f08de 0x1e5436386750d2e))))) (q (q (q (q (w 0x233c3a145298f42 0x12bc2e883f907fe 0x4ac294870b0ea2 0x11402680fb0232) (w 0x11ac1a681ec8a53 0x11dc24186dd0dea 0x14a4370862f08de 0x1c0a2881d0bae)) (q (w 0x2bba0b4c16901f6 0xc7c19e8185058a 0x20c45bf8b1d061a 0x7b600486f304ea) (w 0xcf41628b150011 0x120c0f68831061a 0x1e84315862f08ee 0x92c20189b083db))) (q (q (w 0x1dd43bf88b90c56 0xb7457a45298f42 0x14a423b87730e96 0xc7c0c2870b036a) (w 0x20c458e830d0642 0x6d60f6800904ea 0x1aec2358bf71819 0x1b7400480d5132a)) (q (w 0x1a1c317846f08ee 0x6d40f6c6e10d8e 0x6d60b48145103a 0x7cc294c2750615) (w 0x342ee80bc8baf 0xf144fa89190fbe 0x17b43a487070e2e 0x11fc24084670f2a)))) (q (q (q (w 0x18bc23784770906 0x11dc45c40bd8546 0x11bc45c45dd8e96 0x1c2c25785dd08ce) (w 0x45408f80bd0ea2 0x22403b80fb0252 0x20740b480090122 0x20740b481ed036a)) (q (w 0x11dc0b686ca817b 0x6d60b6871482d3 0x245a0f6c4c10945 0x100427484e11282) (w 0x102c21b86110af2 0x28c6048459069e 0x158c2c084770a26 0x22ec4f1809c8bbb))) (q (q (w 0x17ec559409d8af2 0x5b438d462f82ca 0x18be31780088d0b 0x18bc0b289b91565) (w 0x2f82317c0bd028a 0x1b2e53c87e30232 0x1c565810f02dd 0x28c2ee81688de7)) (q (w 0x1abc34b867517ce 0x1a2c3ca86650f42 0x1b7423b85bb0d8a 0xa5c1c8814882d3) (w 0x59415f8281052a 0xa565f08be7000e 0xa5416089c10139 0x16ec162858102d2)))))))) (q (q (q (q (q (q (q (w 0x59436e847716b2 0x144c5f08be7000e 0x1c4a04ec6c70d0e 0x9540b6833711ba) (w 0x5a65f382c515ea 0xd341218b5f0a05 0x11bc26f846b0ac2 0x274067816916b2)) (q (w 0x1e8436386970d0e 0x46c3428be70a26 0x12c36586f317c2 0xfe07d803f008a) (w 0x27607a885101e1 0x2afc15d819d02de 0x2404780890106 0x59423b8b59058a))) (q (q (w 0x51405e862f007e 0x1bc48940f5903a 0x20040b08091157e 0x5a636e85b70012) (w 0x240b88abf0e15 0x594609816901ea 0x51405e862f007e 0x2bb45f0403f903a)) (q (w 0x2f401f8ab281eb 0x10cc1418b08807f 0x22e41e288dd0806 0x4041f98a1d067a) (w 0x18ac18984af17a6 0xc943ca866f0f42 0x40618885c8817b 0x2b420a2c27912f9)))) (q (q (q (w 0x13c4c3416982ea 0xe4613a8896852b 0x221f9c41116f5 0x2bc42444338bae) (w 0x13c00384ca89bf 0x3da281ca6d1062 0x15fa07bc3850712 0x1b3a2eec08f0122)) (q (w 0x574063862f82e6 0x46407a46cb82ca 0x4345e540f597c2 0x2a3a379c009021b) (w 0x11c37546f5858a 0x2f52281c50314da 0x69c5aa46fb882a 0x1d2e014846a8dfb))) (q (q (w 0x14220842f1119 0x10b6002842c8883 0xc2a3a7c1251065 0x90436a475583e2) (w 0x9e4213857e8eb3 0x1c09584ca8f17 0xec61d8849e8997 0x22fa090c121083d)) (q (w 0x9242ae43b18762 0x9dc09187e8883f 0x24044ac47ab9556 0x193e32784a28fc7) (w 0x2dda265c3b70995 0x34c4cb40ab8156 0x1fbe50480088fd3 0x1ef20d9c4290365))))) (q (q (q (q (w 0xda44b248019426 0x21460f880e6903b 0x58a043c087013d 0xa74050485380d6) (w 0x1e82050c0f301f2 0x7c23548598272 0x197438e48978046 0x125245fc7190e2a)) (q (w 0x174224ac1390216 0x5b438c48df9742 0x5ce0b986f891f7 0x1d2489c65d0dc5) (w 0x28bc3da4075912e 0x43c03a47b58192 0x18bc064815d02c2 0x125445f407582ca))) (q (q (w 0x245609c8b66917f 0x1ed249eca6b0da9 0x1ed636a87e102ea 0x1d02249c4930e39) (w 0x2714386494f87fe 0x256609c83250cba 0x1fa423380db13f5 0x1b14401895892b7)) (q (w 0x1e4a4acc139064a 0x102c38e84670146 0x200c595895909a6 0xc943ca85ed0d8a) (w 0xd9405d47938272 0x4e453188b886cb 0x23ae47586f092fb 0x12a4489498797d2)))) (q (q (q (w 0x1c140b880bc9227 0x259a4cac1390e82 0x265e09c8995064a 0x102c232834d0ec1) (w 0xc943ca89590cb2 0x5ca4d8c139073a 0x25644d8840b124a 0x25660b88708924b)) (q (w 0x24964ca8997124a 0x26563a08a1d0e09 0x261a492c4a91249 0x12a44938363125a) (w 0x5ca4c3c139098a 0x249c2038363125a 0x12a43ca865d0f5a 0x250c2058139098a))) (q (q (w 0xc944c384c50986 0x24b4503897c82e7 0x12a40b9892706c6 0x5ce49284c5064a) (w 0x102c19289130db5 0xba40b984f512b6 0x2f843c941738dbe 0x1c140da80bc8f27)) (q (w 0x1d0205ec7930272 0x12a45f080bd12ce 0x2f609c8173064a 0x119c4fd808b0afd) (w 0x22fe19288be8f27 0x102c23380cf0f25 0x33c27a87929227 0x22fc20584671286)))))) (q (q (q (q (q (w 0x1e5440187ad17da 0x4e417483250d8a 0x4e424a84928f27 0x131425487928927) (w 0x201424944958986 0xc9425489430816 0x124e09c84c3098a 0x200c45f891317cd)) (q (w 0x4e417483250d8a 0x12540da849309ea 0x2f605e81730952 0x2f43a088fb12cd) (w 0x4e419284a902e6 0x4e43e4814e817b 0x124e2d4890a82e7 0x13cc1ee8933098d))) (q (q (w 0xd144c644959216 0x4e425488de8f27 0x82c2b047c9864a 0x1b04289847f11ae) (w 0x265438584cd07fe 0x19d434b866f138a 0x4e419287a10f2a 0x110c26383c312b2)) (q (w 0x124c3c983730816 0x2f43e485270952 0x82e124833a817b 0x1d451a87a30c5d) (w 0x1f2405e87e902ca 0x1bc203ac7c91566 0x2f4205ec72b151a 0xf0e09c88b90d82)))) (q (q (q (w 0x1d423783250952 0x1e2436088ea8927 0xc94254813908de 0x1d624984c500ea) (w 0x1b62249c1390ee9 0x1d2c602407580ea 0xca459744cd908e 0x9c61388a368e97)) (q (w 0x26da3baca7f1295 0x2fa405e47a18c26 0xc241388306817b 0x11a6205846884e3) (w 0x1e8e0d680dd108d 0x1e863098aed0f41 0x143a3e4c36d0c8d 0xfa2402c36d0356))) (q (q (w 0x183245fc13907fe 0x18361248ab31436 0x1b3a33cc2490cf1 0x44453440a7814e) (w 0x90c1868a3a91d7 0xb3430d890b867a 0xf543fb49138272 0x111c1b943dd87ba)) (q (w 0x2f1436b43738886 0xb3412e44478272 0x1826274860884bb 0x1136221844d166d) (w 0x2d8a363c1390d8d 0xdfc23f8803015a 0x22e43628919078a 0x237a492c1390ba2))))) (q (q (q (q (w 0x2f1246fc13917a2 0xb343d7492d8272 0x244c0ea8ae08f5f 0x15e4319868d09d2) (w 0x197420585f70b66 0x1b542d286e30272 0x572489c4a90f5e 0x134c07d89471792)) (q (w 0x197420586c51006 0x1c324a1c1390952 0x244c0b2894302e2 0x12a446f86df059a) (w 0x3fc49248df80ea 0x244e3a087050e2a 0x244c5f0813912cd 0x12a422788df17c2))) (q (q (w 0x237e52e86d70ac6 0x2c8409a825d0c59 0x2f3c3a185130e56 0x18b625487ae84bb) (w 0x144c33c47af84ba 0x19e612e87af0e62 0x19e23d7c90b0681 0xf7436a8bcb0952)) (q (w 0x12543c98373098e 0x1e821b9c07511be 0x97405e872306ca 0x4e42548768817b) (w 0x1dd4412824084bb 0x1f241c7851f112e 0x1b521c7c7a10356 0xc84493838f125a)))) (q (q (q (w 0xe3e1b980750dae 0xd943d0862d0da9 0xe3c49380bd04ba 0x1d41b984c50642) (w 0x1974399425d8952 0x102c05e825d0e5e 0x12a427a8579124e 0xdcc03a8321098a)) (q (w 0x1b5205ec38f0b4a 0x25441de87f70cf2 0x1314254838f017a 0x16a41b980750642) (w 0x5943bb8ab2817b 0xdcc03a8321017a 0x16a41de87f6817b 0x97619084c50c26))) (q (q (w 0x1e3451988eb0f41 0x1d41b98321017a 0xd9609c8720817b 0x1e3a1b9c17902b9) (w 0x221c7c9810096 0x2cdc27a84270f46 0x16b42d287e70d3e 0xef605e807504ee)) (q (w 0x122c26680dd007d 0xc7c0f7448b8272 0x2f0c4958af4898b 0x125426383dd0916) (w 0x131422682770f26 0xf7605e8075077a 0x754409860d0da9 0x26043c780fb0222))))))) (q (q (q (q (q (q (w 0x1d41ee832104ba 0x1d609c80bd077a 0x53a05eca9f0585 0x4e40a9414f8272) (w 0x97609c845482a7 0x138a1dec13909cd 0x4e40a843dd8272 0x55609c815482a3)) (q (w 0x1392226c139092d 0x4e427044558272 0x116e09c845a8917 0x116222ec13908b9) (w 0x4e424c44598272 0x115e09c8456892b 0xf9a24bc1390c89 0x4e41f443e78272))) (q (q (w 0xfae09c83ea87d3 0x13c224cc1390f35 0x4e445c44c78272 0x138609c8634899b) (w 0x17da109c1390425 0x4e436244e38272 0x139e09c879489cb 0x22f2278c1390b65)) (q (w 0x4e4471451f8272 0x16ce09c89188b53 0x522fbc1391275 0x4e43bf40158272) (w 0x184e09c87a48c1b 0x1e42316c13912e5 0x4e44de46358272 0x174609c85d08c8b)))) (q (q (q (w 0x23722ddc1390b75 0x4e430d465d8272 0x19e609c88768c37 0x1cb2362c139170d) (w 0x4e422847218272 0x182e09c860a88a3 0x23d21e2c1390789 0x4e45e947238272)) (q (w 0x1da609c8ba88e5b 0x2fc23bac139178d 0x4e45ac47778272 0x1e3609c8bfc8eff) (w 0x2bca3c8c1391071 0x4e401f47938272 0x1e5609c8bf8807f 0x1f2a2acc1390ab1))) (q (q (w 0x4e45d7479b8272 0x1e9609c8ba68f47 0x90209cc1390b5d 0x9d415c8009003e) (w 0x1f2e332845a8b5f 0x2ae37680ab0e21 0x1d323f3c0291605 0x150a268c39d09a2)) (q (w 0x10b2409c1f315ee 0x90c574442d803e 0xcfc3a5833d058a 0x11541e8855e904b) (w 0x20e620086750d2e 0x115243bc0dd1399 0x54245cc3fb095a 0x1c07048bd81fa))))) (q (q (q (q (w 0x20431b40e18006 0x6e41144081886a 0x4c0dc8a00886b 0x8b411580790076) (w 0x17bc307815302a2 0x1b0c22a40798512 0x1434a887c8c6f 0x152e0ef854a8d2b)) (q (w 0xcfa21ac4351685 0x1e6319834100f2 0x2376319860f1769 0x5f4163830f0675) (w 0x63c0eb81dd0b86 0x183c116822b0312 0x122a0ebc3270c66 0x77623b84e70f5a))) (q (q (w 0x138a22dc34d08b5 0x238e0aa88df8bde 0x2b1a21ec1230879 0x21b42d848eb800e) (w 0x1da6194876890db 0xfa247ac1df0b51 0x1b0e1ff83bd0d86 0x242e1c583851151)) (q (w 0x244e0c2897b14e5 0x1db248cc1270949 0x2e744254925834e 0xafc0d389789097) (w 0x21ac0c2493b8582 0x143a4a1c1f114aa 0x8444ae49478352 0x211c44d8981057e)))) (q (q (q (w 0x10441b2495184ee 0x256e16d82be86cb 0x12524aec6650ae1 0x179c24a49678822) (w 0x25ce56986d48bcf 0x196e32d85ef02a1 0x1b5a4bec8a70da9 0x1db436a49878c36)) (q (w 0x265651a81fc931b 0x253232dc65b07cd 0x1784371494d90b2 0x26c63df86d9132f) (w 0x11724dbcb250db1 0x1a6c09049b98822 0x1445dd41218696 0x270642c862a937b))) (q (q (w 0x12a422a49c5867a 0x278e16c86f0939b 0x17aa4f6c82109e1 0x17ae278894d1042) (w 0x1172410c16b1165 0x13441f348b38cca 0x27d61da84a689a3 0x9fa500c68d09e1)) (q (w 0x7cc3d74a078126 0x284e1ff83bc9413 0x222a50ec1ab1739 0x212c120488b8302) (w 0x28ce32c84e69097 0x19fe183867f0609 0x104451bc39d0929 0x1cbc395873314ab)))))) (q (q (q (q (q (w 0x1c7452a871e94bf 0x229238fc7150e32 0x25fc253839f0852 0x213e1f783f7109e) (w 0x213c010839f0811 0x213e1f783db07ee 0x8ba452c7bf09e1 0xc2c452822f964e)) (q (w 0x2b7436a839f030e 0x1424104870f12fe 0xc0238065008a 0xfdc02883ef109e) (w 0x213e5ce86d48e1f 0xdc00681db1091 0x17b42d9815105ee 0xc94272862309ce))) (q (q (w 0x11c423a863e83b7 0x11c6519867285ef 0xd44311c7cb09cd 0x1036206825c8ce7) (w 0x1f2e24f8a8b0945 0x52c51e81670cf5 0x22961298aa082cf 0xae412080450b5d)) (q (w 0x25fe51e84e48b5f 0x16a2500ca010a65 0x9241144a5584be 0x17bc0a986d28453) (w 0x29ce187898e94db 0xb241888b7102a1 0x124c2f780b3058e 0xb1e2718499129a)))) (q (q (q (w 0x2d8417a830f0b7d 0x2d6c5cc42f5829a 0x95c17a85b309c2 0x16c12bc4e30ba6) (w 0xb1c18882c900aa 0x2164315833f0682 0xbd61da885e858f 0x300a42fc3b50ecd)) (q (w 0x6fc3b64a7988fa 0x2fba545c1f3047a 0x23c0974a8d8642 0xfe41a688c4825f) (w 0x90c1248b8e918b 0x1d0c1f9873e951f 0x1d1e3a087470e8a 0x198c2668ab708b1))) (q (q (w 0xd444dc4a9f8d8e 0x27b64f685609373 0x139a408c0651021 0x18c1204aa18652) (w 0xee427c4aa583e2 0x14fa553ca0f10fe 0x237c1964aab83e6 0x2ade3198134865b)) (q (w 0x238a537c1c114dd 0x2c2a471c14b14ee 0x2240b0481b9036 0x94a53bc06f0f4e) (w 0x203255cc3030d3a 0x36c2db8bd903ea 0xae455c4ac780de 0x48c0f8881110d6))))) (q (q (q (q (w 0x1c03787f51036 0x295c3698a5d0b6e 0x224c46288889023 0x13c406803e9037) (w 0x204436e84791036 0x36c06385b70c5e 0x297419280a301ae 0x11e652b86d300de)) (q (w 0x2e74074830115b1 0x4440048179034e 0x58452887f5023e 0x1bc52e84790ff2) (w 0x11e636d8a570da6 0x28f2408c1a90da9 0xfd223cc4790296 0x9721e9c3f707a6))) (q (q (w 0x233c185481b8816 0x29bc1614893852a 0x84413b88631662 0x2cdc04889811136) (w 0xa40138846918b 0x14341cf85249573 0x169c4c04acb8b46 0x13d445a857b093a)) (q (w 0x2b4600182770782 0x1e3c185832115c9 0x2b4442e86bd0a76 0xfd41e983f71596) (w 0x9406e80d7003e 0x2ae4002800304ee 0x2b6626281849597 0x68c582853b0f52)))) (q (q (q (w 0x15ea56ec2770586 0x2b442938add005a 0x840d683d307ee 0x2ae413b8acb0586) (w 0xcee4e0833a9597 0x19fa4e0c02117e5 0x16342d3888f1086 0x1e4233fc2770af6)) (q (w 0x13d4286851108fa 0x1cfc16284790cfe 0x29e43a1447d8de2 0x20f410881850b46) (w 0x208407d889b1302 0x1b5409a862b0ede 0x1c540b5847d0eda 0x37406b86f10e7e))) (q (q (w 0x9dc23c88470196 0x270458282c51572 0x1a7c304822882d7 0x2b643d4829f03aa) (w 0x2c143a184790a26 0x69c36a81a3030e 0x11f6565816b035a 0x166c0ea87ff0d71)) (q (w 0x16042d3878f0a26 0x1d0c23e84f50af6 0x61c0d381ad0daa 0x2c141628acb02d6) (w 0x220b5c27708f2 0x18cc412447d95e2 0x2cdc20584570cce 0x1b7418684770b4e)))))))))) (q (q (q (q (q (q (w 0x28c33f84f510fe 0x38222bc95f071e 0x13d443f845711ce 0xfdc1a6892b0cfe) (w 0x8440fb8047009e 0xe3c15e895f05fe 0xc7c495845681c3 0x9242af85450a82)) (q (w 0x1a841a6804d057a 0x90436a838f156e 0xb1413b830b008a 0x1141fb8be112be) (w 0xc2c08c8123009a 0x9dc44983f901c2 0x12c457833e81c3 0x115e31582bd808a))) (q (q (w 0x18c43d684af08a9 0x53c0d88719057a 0xc345f084570ede 0x46407d83f9071e) (w 0x9dc449812b0246 0x118c45a414f8146 0x6c61fb869909ea 0x69428382a10309)) (q (w 0x11c02783f70362 0x53c44d88d90422 0x29ba070c38f01c2 0x15ea0a7c89b0422) (w 0x22520d8c2770b4e 0x6c42838185161e 0x53c026804507ee 0xb0c15f81c10536)))) (q (q (q (w 0x38613b838f01c2 0x2312038c7d100e1 0x3840a7c0090b4e 0x141c03888288537) (w 0x17540f78129180a 0x61414d8981163e 0x38400488c5053e 0x9dc16182bf0382)) (q (w 0x26042ee800880e3 0x1c607080710362 0x384038814f08f9 0x1c623c816b0db6) (w 0x1e62070c1831499 0x3842a8414f88ee 0xea41fb416b842a 0xf720d8c06d06d2))) (q (q (w 0x11dc1de421588ee 0xd1c20d81cc8537 0x1a406b81628543 0x1b5222bc127057b) (w 0x2bc40b14551834e 0x175619089488b47 0x1e92304c00710c5 0xcbc3c046678666)) (q (w 0x19fe19288bc865f 0xe4223ec38f08f9 0x202c1d84391800a 0x1a7e00187aa8763) (w 0x8a233dc3250cf5 0x1fc451e42298652 0x1ae6192872c8d43 0x1e4a199c3330f19))))) (q (q (q (q (w 0xc943d147198296 0x5ce19881728e5b 0x1142198c3010b5d 0x48c2814451864a) (w 0x16be09189428a07 0x1e22a5c2050a95 0xca446e40798656 0xcac3b881528f03)) (q (w 0x1dc60f9823c8657 0x16ba34ac0d50d29 0x6c0e945af80c6 0x1e4e23b84588f1b) (w 0x2fea3d1c1131055 0x191c53e81cb00da 0xb3438847a586d6 0x16b62d683068f53))) (q (q (w 0x1fa1acc4fd06b1 0x242418a8035001e 0xcf426c864d1162 0x13f631985ef0c3e) (w 0x1ee23d5c24316b9 0xec4004475b8eb6 0x202e1cd84b68fff 0x1d22410ca710929)) (q (w 0x134626883e91666 0x2a82415c5ed0665 0xc843d048638bda 0x27ac0e589f0911f) (w 0x1d0408587349127 0x42c51b48958e2a 0x109c13d857e9137 0x22f60df88f89163)))) (q (q (q (w 0x1ce002800700e5 0x1fa462c8df02a1 0x1fe15882af0506 0x1ca2141c39b0fbd) (w 0x71c4af439b859a 0x25320cec19d0fe6 0x5dc22541c785b2 0x1fce1a8825c8897)) (q (w 0x20de2528837094d 0x237639880b70e35 0x108c47483bb0c9d 0x1d74249464f872a) (w 0x36c16c86e88ebb 0x1ba616282bf15ea 0x1b7209bc37f026d 0xdfe237847715fe))) (q (q (w 0x1582409c8130da9 0x135e28984d70caa 0x1cca32ac0031051 0x13ac47b486190c2) (w 0xa7407948e786a2 0x4bc18240f381f2 0xc4c382412f8612 0x23e65c885b2853b)) (q (w 0x1b52484c1df0e45 0x2efc397492b93e2 0x252655486d49287 0x14324f8cafb0da9) (w 0x29360d2895f039e 0x157a537ca8b0da9 0x239c3a84a718492 0x26aa53cc7530e92)))))) (q (q (q (q (w 0x17143dc83f50092 0x262e4c584fe8f73 0x1402533c00514cd 0x1f420dec1bd0372) (w 0x1772280c2790112 0x24045644a7d89e6 0x2a544fb89449203 0x1cea4a2c4f306c6)) (q (w 0x1cca554c73d09d6 0x11dc3064a7594ea 0x39c0148654956f 0xcba32ac06f0482) (w 0x242c1a54acb83be 0x8cc36a4985930a 0x2b4646788328467 0x1b5256cc65907d5))) (q (q (w 0x108c4914add80da 0x2f2c46a8ab295db 0xee44f04aef82ca 0xd2a579c9ab06ce) (w 0x1b524edc9db152a 0x42c24a46478c8e 0x35c4294a958822 0x2496036892495eb)) (q (w 0x20f408e8be11299 0x8fc12182c51086 0xc0401382ba95f7 0xf8c038883707ee) (w 0xaee0d38b9d00da 0x1b1437b8b35038d 0x2b541fc856115ae 0x216434b8b070196)))) (q (q (q (w 0x2e740f481d508f2 0x2694036823f0486 0xf8c038892509f2 0xaec1cb86e5034e) (w 0x69c22b847915f6 0x71e1f1807100da 0xf2410685f30749 0x10d418b870a8577)) (q (w 0x6e415d852f09d6 0x183c11587210072 0x11e4278868d09c6 0x6f437041b98512) (w 0x9542b7841503b2 0x6e40ea852b060a 0x13940f084f10d12 0x124c186894d0512))) (q (w 0x6e65f086e508f2 0x76418284150bb5 0x13ac36281bd03aa 0x13940f084f10d12) (w 0x1b7437286e1037b 0x124c186894d0512 0x49c36e8be10372 0x6e623c848d023a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(10,846849518089030855946956030024),(22,134706483552362),(24,109963579162761),(31,15436537990),(56,133603213631566),(57,113260302065807),(58,1094496220117393614),(60,15975096566455256473614),(63,51509897184882402690535419521808809990),(64,28110587807869520008265734),(67,954879131560116373),(76,63475173277808086433841299),(77,55617266144289887205113992),(78,55616786528941771532173446),(80,534854175943384603354314457224),(83,83566574952471),(85,963870386419859479),(93,968386083359498375),(94,7932924208295196278922),(112,1089973926376087722),(115,8486322025257252274310),(116,12416393279),(121,7969808679346279465096),(122,842260002139848737),(123,7416487435122425118868),(128,1842005786659029032),(134,87421577486369),(144,986400482003247251),(151,65893393987035604224016527),(154,175925618925600),(155,47189460052425859396275059923991371802),(156,66196141802109452939427862),(160,121508719763608),(162,1094498968963309715),(167,206715971493975),(168,10551816850933027127310),(169,10551816850933027094542),(170,10551816850382935736334),(171,118209916428351),(172,8080642294766793973914),(173,120410080518298),(179,1441184320109928477),(180,824246153520562329),(181,8929291613443661979830),(183,10470228001),(185,16926990787607296603275286),(189,15638077608),(190,222104838832168),(197,31131758528153741401669642),(198,1612345298024587305),(201,1040455769877831815),(206,8966176068551893704873),(216,8080642292017880490119),(217,1094495670428229779),(218,113260301500449),(220,2698703265191729946815886210038563883534639110),(221,1058448728716075162),(222,2096524598982158349552729483325226030853382150),(226,1089998118585032911),(227,542282422376140263329795031175),(230,120410617741466),(235,130868396936808676827742222),(236,32340684347767820887670790),(237,2170366398229017461856369264246802),(238,50583374004286),(240,3416435),(245,71032915316044996990574763),(246,120410617389210),(247,8966176069101918019757),(252,8707921672960638042284),(254,8633913992245169733770),(260,1094503917571096746),(261,1441185969646010415),(263,833264349233897640),(265,63777580499000),(266,193520221216800),(274,3288653839),(276,166029410254886),(279,91282533294834617466273806),(281,97318255845422),(290,1918682085888138297359),(295,1450158),(296,3023159),(299,10302713765686417444850766893100908550),(302,1540279456911474758),(306,1040455771018821678),(307,102816082649194),(309,828762948898177171),(312,8965964399368870363290),(321,14315155332543531278408),(325,121509928059022),(326,1819518574713471015),(328,126034796609696959604080660),(330,114363102224523),(332,73450582456316567458594962),(333,193519885615136),(334,927827290380279867),(336,120410953392282),(349,269898132273184108093777444874),(350,824254949747802247),(355,23878572599396683990958111),(357,12215058489),(367,56524034363536096271450254),(369,12416630936),(370,8929070911221921120426),(376,1058470171944280203),(377,1414163272303001642),(378,1058470171944542347),(379,224306345467980),(380,94904624852840169098043423),(396,2250764014361208225820),(405,2213825479221526577166),(406,3357586677029776121870),(407,11142297321521979711530),(408,6899906540717217112215),(409,86446239720557494717898774),(413,34088887451696),(417,216059672625224),(426,2170472869535577772188658445910034),(428,98531328466168114862940166),(431,8523382166934332694682),(434,4243165518152533000218),(441,716158112994885782),(447,133605360722009),(449,986402131404865678),(451,128107534688406),(455,1094478076094898315),(456,8486344547653704138899),(458,1094495670428688586),(460,27506161805062804009533446),(461,102266795671609),(463,127007620407462),(472,1053963273782313099),(478,193519952724000),(479,599233709255209296722970951818),(481,927827291320025150),(482,409869901449396250),(487,968387732626915470),(489,113813212414094),(491,129207784546474),(494,193520221224992),(498,12322906976431257542726),(499,1504246261309063182),(500,1504246261309030414),(501,1504245711217672206),(505,111829881547431942942285874),(514,1712334),(515,193520221151264),(518,6936809416135599331503817682403334),(521,12765628834200219279389),(524,34457559077345613054541842),(527,202317388120111),(530,968387729405624455),(534,1089990971020664967),(537,71031291808897980798419078),(538,50180425800181940729301195231133532202),(542,1058448728715944075),(544,8929206034605582499975),(546,1103514964042612886),(547,12214198304),(549,455616341948776372432534651016),(550,1558296054712582170),(552,3394610784961363705887),(554,193520221159456),(555,8080516178032161185927),(556,1540279456911474710),(557,1540340479873966102),(558,1540278906820018198),(564,972895727079022663),(568,32342566113845914806902846),(569,222657078026316),(572,639039),(573,109412615340170),(574,8965964399369407094918),(580,14564376781),(581,193520221225040),(585,34088887386144),(586,1558295504352788506),(587,1855527031102898208),(588,279240771163570190),(589,133055739748507),(602,224306613780509),(603,3431499767861029175324),(605,986399382491603098),(610,1094503914618151085),(611,14508844000472858901004302),(612,13577839586018541125680),(613,8929210537655454359691),(614,50583440965664),(615,27808245609429035710103574),(616,827014676889565655717609332750),(617,12765628834750780792858),(618,12765628834200420605963),(619,3800421136337515970574),(620,10551929453568162258958),(621,355810211233259542),(623,215417284494804797527227973638),(624,279253966913945622),(625,3539006),(626,3407934),(627,3506238),(632,3473470),(638,71946777681973695237281626077134053405),(640,8966158051953823932563),(641,599229174639565999459586367622),(642,13208332681418425950255),(644,8523413684433464967302),(652,3506207),(655,827042477460455760500823244872),(660,842273747041992851),(668,130305953980587),(677,13429720619805338624043),(679,129207784399021),(680,100616522227758),(684,48382672830496),(694,13651113095329265180691),(696,12618090910408166268998),(697,977397681265098894),(711,1035937327380496551),(719,206715166056503),(720,1058466873409683663),(721,6936818032266620067982),(724,32438948806682),(726,121508585685146),(727,842272098110136459),(729,279240771163602966),(730,213856219643910),(731,100615985488010),(732,216055242899462),(733,63778587344958),(734,2877899250978160459782),(735,213308745809960),(736,87971601735822),(737,222652312666118),(738,972895730972352647),(739,1099011915513651410),(740,224853617901608),(741,111610229284998),(742,3449143),(743,3837283089390395326496),(744,50582904094752),(745,3547451),(746,120409074057373),(747,8670811988390866796691),(750,133605830647955),(751,25993897478173524536410118),(752,11142315338119512449038),(753,3514653),(754,7896044177063005339680),(755,1292583126337929242),(757,400864351462228000),(758,3514655),(759,3547423),(760,216057524879400),(762,220455571390504),(763,1504253408134668358),(764,3187043),(765,788217906391629963),(766,3186983),(771,1040449725315334286),(772,134156727279763),(773,463901001410535438),(774,48383880839200),(775,3547439),(776,113643233369846693596069960),(777,4243233078742872473638),(778,3187015),(779,2892087),(781,3691380768),(783,3547447),(784,3383611),(785,396364600662540310),(786,932345738918355079),(787,2250764013811452411932),(788,16443400371),(790,522480785270915134),(791,1245217),(793,3547457),(794,522474737285857312),(795,184174372323360),(796,3219787),(797,218258695880776),(798,222656742391880),(799,224306009833544),(800,3318091),(802,32438814507037),(803,1044962120431624238),(805,32039633624114613744893962),(806,10551929453568162258970),(807,8966176086696251818199),(808,396364600662482975),(809,32039965665507386935296006),(810,579425459663898571157869510815),(811,3481935),(812,3514703),(813,198094285300995596590237564942),(814,32989308665882),(815,3383639),(817,3449175),(818,3514711),(819,10551893420373096783894),(820,26599319789814406535397398),(823,3514715),(824,1040449725516931207),(825,3800425643785434152982),(828,481918149437308975),(829,1441184320109936669),(831,10551803340134145040398),(832,788217355763310730),(834,126454441230369),(835,3449191),(836,3481959),(837,3416427),(838,3481963),(839,73450766883216111613165715),(840,4021867640762111950892),(842,8486470661088258408595),(844,8486466158039661658246),(845,14832853192),(846,103915594293390),(847,8966085996559346163851),(848,102814740168767),(849,91277847263391892178780174),(850,3449203),(854,71032730817082911062605962),(856,113812808974422),(857,599232499111764944048062873734),(858,1094477525801844870),(860,3959816221),(861,14094090329),(862,8966135553199758000274),(863,284757342233196325944452268058),(864,50583441104958),(865,396360202615783438),(866,4243233078743140909098),(867,3440702),(868,8634058125577939419334),(869,100615985512481),(870,1842020078430904330),(883,418874351254118429),(884,968374537144442910),(885,968374535870169230),(886,963870386016215063),(887,8523224525001234464906),(889,716157562165182497),(890,824256598410469415),(893,34759827421229969580310534),(894,70729798237272470224715911),(895,170427993702438),(897,856725236208822013031818412063),(903,4929197528786737898674918973161646),(908,708163969013839053447290413078),(911,7018312956572696246439134701535258),(912,279249568330498086),(913,32989308600346),(914,118211527385238),(915,102816283074587),(918,409860003831472150),(923,117660227149882),(931,7505090787060779112545627602010162),(933,175925887361056),(935,986402128519151755),(938,842270998598467723),(940,93469629595694),(941,8523391176882903441610),(942,95661672857632),(943,1504246261309063238),(944,183623744045126),(945,842260551895761030),(946,113813010628689),(947,113813011112078),(948,4026916896),(949,4021867631414115401768),(950,1058448728514674830),(951,3383583),(952,1058448728581857422),(953,126454038577241),(954,517946946456313882),(955,513466988275154976),(956,18740564079054366466899994),(957,3449209),(958,102815075917981),(959,56630754918456),(960,130872972157180921396854798),(961,1094503917638443206),(962,83022926962826),(963,3383599),(964,119311441690777),(965,1094498968694874259),(966,70124486732194071539015815),(967,1094478076094898346),(968,57180510732344),(969,188022327492630),(970,48383813730336),(971,127008761110703),(972,206715971493976),(973,217903743633626957657296551958),(974,17594266599438),(975,102816283861146),(976,8965964399368870273158),(977,986375740105891990),(978,127007485976711),(979,932341340871843994),(980,100066161795102),(981,96218407903247),(982,3514721),(983,96720965439677298788204576),(984,120407060603014),(985,102814874558598),(986,968361341596409902),(987,3099395317540793450536),(988,8523368657784785199302),(989,120410416455834),(990,1094495120471548102),(991,3481903),(992,963870386017198219),(993,1666447868322136114),(994,120407194820742),(995,3383607),(996,1044962121572802695),(997,66499000698567076326113426),(998,26296202859679909463449626),(999,7896026205551691227270),(1000,1040432131183337622),(1001,120410617757896),(1002,117659958714422),(1003,2892119),(1004,932333094467510411),(1005,932347937941610635),(1006,932341891634380959),(1007,213310893555784),(1008,87421711753363),(1009,8929264587446643253417),(1010,8486470663288824971407),(1011,109413756493959),(1012,1094493471136538771),(1013,8634098644228005576842),(1014,842267148361449518),(1015,8523332624586430890122),(1016,102815008776326),(1017,12618036865563303231567),(1018,842269348257251467),(1019,1062978718233223343),(1020,932341340804694166),(1021,986402131471908998),(1022,1094504467595583658),(1023,8634067138824708964486),(1024,73450766923757856256327884),(1025,3416411),(1026,1040455773166362759),(1027,34760011924706101771681818),(1028,7674777888649368551558),(1029,264947279253169698028885966876),(1030,1040432130981970062),(1031,8486484121853924925523),(1032,127005875298350),(1033,581900130816564151433211117614),(1034,196819494158374),(1035,8633787858466026315806),(1036,116560246309013),(1037,1540347076943732806),(1038,972895730904850567),(1039,113260301525022),(1040,12766200791353097052186),(1041,1745105),(1042,11806956639297510801440),(1043,1040445877024571527),(1044,8634058125027579117706),(1045,129665337771780487713644566),(1046,12416630957),(1047,8634062630277010899082),(1048,6936818045460759527558),(1049,932332544376094859),(1050,11437499272096421175334),(1051,8929210537655118545042),(1052,226504563097632),(1053,968361341193633816),(1054,102816753819802),(1055,6899884020519520125071),(1056,101716906614955),(1057,6899915548466227757198),(1058,8633918497494601515146),(1059,1094477526070509718),(1060,1918659564040838266886),(1061,932341341542989970),(1062,113811198722191),(1063,932338592495231022),(1064,69520134529876093897367686),(1065,932332544376094855),(1066,936862532081139847),(1067,8929066404872709161106),(1068,3383358),(1069,129207784136843),(1070,1058466322848465038),(1071,1058466322848489614),(1072,96722699465110240505495584),(1073,2351151),(1074,8634062628074900676755),(1075,1040455771018895529),(1076,990912328639144083),(1077,96218677321870),(1078,8929287102147990094003),(1079,11585073225236054728730),(1080,109411771653779054783848495),(1081,1103514961828012178),(1082,87421443301514),(1083,972895730905047175),(1084,113810124955694),(1085,127008760782983),(1086,8486470663288824971398),(1087,1040449725315760270),(1088,7969961830324536705174),(1089,118211594215559),(1090,1094495120403939478),(1091,995413729243439254),(1092,936862535503962271),(1093,1482929),(1094,968389382498336903),(1095,1094477525533565062),(1096,1058442130840871051),(1097,1040455770481967273),(1098,8043708259925788049435),(1099,118761685377159),(1100,8486326530506415587462),(1101,104576031409769848825667615),(1102,977398780709625990),(1103,932353984919879819),(1104,101716906573991),(1105,1094495120471548054),(1106,788224504065474699),(1107,792729753094414482),(1108,1058466322915647686),(1109,118211594494102),(1110,118209782145162),(1111,11409670193),(1112,1094498968694907027),(1113,1932092074401251350),(1114,1094498968359362743),(1115,124807925784691),(1116,1585317101915709472),(1117,9003105606939157643476),(1118,100617193595030),(1119,183623744012302),(1120,1053937981860438159),(1121,986391685037965471),(1122,279240771163602958),(1123,10551947470165694996502),(1124,64987548258139110620332170),(1125,1040449725517127830),(1126,1094490172064940138),(1127,114363102093451),(1128,129207784661197),(1129,129207784562893),(1130,986376289995956366),(1131,202317388120143),(1132,8966176068551893532811),(1133,193519348686880),(1134,8486322015906839584791),(1135,2351166),(1136,100616656593031),(1137,247715023680618510),(1138,1058459725509836934),(1139,13208386729563971575887),(1140,118761685926023),(1141,96768768565387),(1142,114363102478471),(1143,8671005660219488985293),(1144,202317387915311),(1145,8486331036855090659496),(1146,481917599077490714),(1147,196819494387782),(1148,6715006690084866220058),(1149,119857371365409),(1150,896316943107408007),(1151,8929061902373466005673),(1152,1040455771153162406),(1153,1040455772629491847),(1154,12765561280205473407007),(1155,986403780672577675),(1156,481918149437284378),(1157,1058466323519627465),(1158,98416425255046),(1159,1040450275608510671),(1160,2103163035773976002566),(1161,842273747176341672),(1162,3383355),(1163,111225086578211405045563464),(1164,990912328102273183),(1165,4026990623),(1166,1058466873409667279),(1167,30830486416546749686562822),(1168,120960977551387),(1169,118211594018951),(1170,8670902062582974505095),(1171,14832697501),(1172,8929206035155875692742),(1173,1040428282355720238),(1174,3691372576),(1175,1094504467595583690),(1176,1094478076094660755),(1177,133605831139541),(1178,972895730301067417),(1179,1044962121573015718),(1180,133605830860978),(1181,6899911046515867697290),(1182,968374537145081902),(1183,116008611299462),(1184,1630361895557636173),(1185,8043618185727237677083),(1186,8966176092743297212554),(1187,1040455772025577647),(1188,128104447197230),(1189,1040450275608019079),(1190,34088618950688),(1191,119860592590929),(1192,1094477526070411414),(1193,118207768879242),(1194,828762947421692051),(1195,71032730812578761746538634),(1196,119857237147681),(1197,824258249557745814),(1198,15827824379233628250182),(1199,1094477526137757862),(1200,12685107368),(1201,116008611340426),(1202,972895730300870791),(1203,12765664862997775466522),(1204,8560329705972183711912),(1205,8929061901822569136274),(1206,8929264565456209174663),(1207,1094495670428213395),(1208,986391133134340230),(1209,6789226065277897228334),(1210,13577844094016214917191),(1211,842273746773524627),(1212,842273747645841542),(1213,842273747646120104),(1214,792727003308638254),(1215,3408030),(1216,1094478076094898330),(1217,1044962122311327951),(1218,1058466323519627468),(1219,12214206496),(1220,1062970472500002995),(1221,7261360160768925175141195976376392),(1222,1058448727910498350),(1223,27447951409),(1224,120409073868934),(1225,1058460275534053515),(1226,70729023424472431599960202),(1227,11142887295272188502030),(1228,932353985255563403),(1229,86441553801713007995387935),(1230,1094477525197996179),(1231,13208332681419164295238),(1232,1040445326933483655),(1233,13355924648406880313355),(1234,1040455772629557383),(1235,1044962121035997319),(1236,1089990971155439762),(1237,8523368657784717525126),(1238,1040449725315375251),(1239,127008761389254),(1240,15680786407223726563342),(1241,12618090910408166268950),(1242,183623744045070),(1243,981886983817388059),(1244,103367400792108542871592982),(1245,8966104026902922125513),(1246,10552357343914965073951),(1247,824246703410585742),(1248,1094477526070321287),(1249,15638143153),(1250,34088887451680),(1251,1094503917571080390),(1252,116009685147786),(1253,68613440138143526198296711),(1254,193528878202912),(1255,6973711533054328791094),(1256,17833574521401668465287174),(1257,851283146058317978),(1258,102816485294234),(1259,224854222004281),(1260,120409073991837),(1261,1094503917571219660),(1262,1058449279075868826),(1263,986375739837407374),(1264,932356186829086859),(1265,113259898847289),(1266,1040430481714544807),(1267,32039412254177976394047494),(1268,120960977551507),(1269,1044962122311000233),(1270,57179973861424),(1271,8929066404873044705419),(1272,1058449279075876910),(1273,103366643761299),(1274,1058466323049865370),(1275,972895730300936330),(1276,1040450275608436886),(1277,8966135548799832473746),(1278,8633913992245169840270),(1279,1094498968963571890),(1280,481939041164967978),(1281,11437499272096421175318),(1282,1040432681274695830),(1283,1089987120515678387),(1284,96722736381154319212675104),(1285,968376734960574611),(1286,1040450824424702118),(1287,1040455773166624934),(1288,986376289995833483),(1289,193519952715808),(1290,69823804979453883109982342),(1291,1044962121573064870),(1292,1035947225669755014),(1293,113260301246479),(1294,1040445325121503367),(1295,720663361822449710),(1296,1396146124410445865),(1297,7600896314770914394139),(1298,73146875099735434166681735),(1299,164378196393990),(1300,17531121683048928624328710),(1301,986391134678106271),(1302,788217906391597191),(1303,788217906391621767),(1304,986376289995923603),(1305,2744382),(1306,96217938935951),(1307,12765628834200420999194),(1308,6936818041062713081990),(1309,846779546095444138),(1310,1294399),(1311,824256600088977543),(1312,8523413693231168536710),(1313,1094503917571063974),(1314,1094503917638443174),(1315,1094477526070583435),(1316,101716571013289),(1317,842274846889312426),(1318,8966158060200966676649),(1319,995415378779332754),(1320,1523775),(1321,102815948431406),(1322,517946396431958042),(1323,1425471),(1324,129207784300717),(1325,6899893027718841974926),(1326,1491007),(1327,7018293144695921571928420030791706),(1328,87421577379903),(1329,119856968712281),(1330,968361891486474387),(1331,8966153565948462940307),(1332,968370137823658119),(1333,968374537145409671),(1334,15975591970660604362766),(1335,1058448728111824942),(1336,202317387923503),(1337,224854222004273),(1338,8634112154473641828406),(1339,932341340871843987),(1340,886435798775263908915116195919),(1341,752189109372567687),(1342,1094503917570711699),(1343,96768768532615),(1344,1058466873409249419),(1345,129758144512139),(1346,202317388111920),(1347,202317388111919),(1348,179773641162792),(1349,1058448728514699406),(1350,102815747006621),(1351,11141234737),(1352,15638143144),(1353,13355929156955920621615),(1354,104576326557677776622018591),(1355,1058466322915647630),(1356,7305734908138730094727),(1357,14362542169),(1358,86871619870750),(1359,66194370617440249982484502),(1360,3506223),(1361,1040450275608486038),(1362,842269348727087243),(1363,73148535450834849361936523),(1364,8634112156672665083962),(1365,1062978719843836079),(1366,8634058125027780444298),(1367,842260551560183942),(1368,6936818041062713122950),(1369,1294369),(1370,837756402579759239),(1371,47834125025312),(1372,1094484123408851079),(1373,13208386729564038815782),(1374,96768767614991),(1375,824246703410618515),(1376,1094475325906346131),(1377,4746653365566915461945481910894726),(1378,96768432914478),(1379,8670902060383414247575),(1380,127008760987814),(1381,91277847448039477437923375),(1382,14631010397),(1383,1058466873409658961),(1384,936862532618076299),(1385,6789226074074862731402),(1388,1932087675817869326),(1389,8671005660219421343883),(1390,113809051148334),(1391,824246153319178382),(1392,13355924648408021327914),(1393,7932942225442484772927),(1394,8043492070650799120522),(1395,6715326496793754263686),(1396,1040432681274703918),(1397,927828395059961990),(1398,1094495120403849351),(1399,14698004513),(1400,103366643605651),(1401,71032915271017248731816070),(1402,932345738851205255),(1403,65893947393870761792094364),(1404,206715971493944),(1406,1099011914909573335),(1407,1094495120471548039),(1408,990912328102273181),(1410,1094477526137757831),(1411,6899911046515666370695),(1414,101167351849095),(1415,842270998598623371),(1417,120410617364555),(1418,968376736571383955),(1419,1040432681274720431),(1420,8080516174183870578843),(1421,102256661995547),(1422,102816485359770),(1423,846779546028318867),(1425,126456051392551),(1428,50179614501320403205255507223513284614),(1430,133605830910133),(1436,118761685672083),(1438,6126025544605040431963892701560870),(1440,6863017558368784269427),(1441,50180425800181033961131493015947657256),(1442,10847144907794660253719),(1443,1040455770481934478),(1444,9039999101135031689382),(1445,30829527068746484547903494),(1446,1058442681200525451),(1447,1058470169058599051),(1448,1914089222441812010),(1449,8523413693231168536719),(1451,932345739992227975),(1453,1751932692720738310),(1456,1751930493697449994),(1458,378346903752310833),(1460,1288061931101593622),(1461,162181455118376),(1462,1053959970750283865),(1463,136189122091238943172161781766),(1464,17833574498879822037737478),(1465,1040455771018879144),(1466,1823983689688825871),(1468,15717769847113483886411791),(1470,111225086578211405381140560),(1472,4021867631414451011628),(1473,13873626945170107203636),(1474,936862535235256395),(1476,100066027577372),(1477,932341891634348167),(1478,129205167022126),(1479,96768164479022),(1480,100061396852759),(1482,96768433111086),(1483,932341341543014539),(1485,842268248410013742),(1486,932341341542989959),(1487,10552357313124948500506),(1488,1687633),(1489,102816485367922),(1490,1040432130646196270),(1493,1491001),(1494,213311229100104),(1496,10469482555),(1499,8043744286519219970071),(1502,119859249930267),(1509,1277985),(1510,100615582834826),(1511,113261912113209),(1515,102815747080346),(1517,108203104088588605979025455),(1518,10552357352161302282254),(1519,13872987473606244515896),(1520,10604478497),(1522,11584825526706189361181),(1523,10604445729),(1524,113259898937422),(1525,102264782659642),(1530,69521167673662056447795350),(1535,119310770569368),(1536,986376289995833478),(1541,1058466873409659027),(1542,8929174493463661822102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7421a81bd0dc9 0xc240ea81fb03fe 0x25342498289061a 0x138c30786d50546) (w 0x20dc57a83971566 0x269400582a30372 0x11e40e386d509f2 0x1b5412483e300e2)) (q (w 0x49c57a41b9838e 0x6e60dc86e2837b 0x1b8418a818b1679 0x1d7412483170c0a) (w 0x217436885c306d6 0x544057805100a6 0x16cc2f6860f0dba 0x2c1748aa109c6))) (q (q (w 0x149c1f184790daa 0x20dc08e8be101f6 0x71c0dc86d3076a 0xc0de83e300e2) (w 0x4f443641b9800a 0xd1c0978309043e 0x73c4bd852512c2 0x7c586853b0586)) (q (w 0xc41387ef11da 0x13e44d381ad000a 0x4f61f18071134a 0x10240e78b0d07a5) (w 0xdac0d6839f02f6 0x14d409e417b934e 0x2494127817b11da 0xf8c03889a509f2)))) (q (q (q (w 0x73c291413d8372 0x1ec000417b827a 0xe342904001850e 0x5ec58687e707ea) (w 0x153c4bd417b827a 0x1c409e84f711e6 0xf4c1e0892507c6 0x2c343f383f70372)) (q (w 0x1e34583413d8006 0x93c09e817f0346 0xf4c1e0892502f6 0x2c343f383f70372) (w 0x9a447e413d8006 0x69c49288431052 0x2aca0bdc00300da 0x25340dec1650c4a))) (q (q (w 0x1b541f184790492 0x6e409e82c502f6 0x5ee0028a24827b 0x10920dcc01f10a9) (w 0xb6c04d41c781ba 0x52410e85b08137 0xc37e41498646 0x7fe5ab86d483f7)) (q (w 0x254210ec0dd1119 0x22d435e8091011a 0x4a4294421f84ee 0x2244fa42698012) (w 0x19c42842db811a 0x29fc36a43238006 0xe96124894c86d7 0x8242d5804d0611))))) (q (q (q (q (w 0x17ac30642098ffa 0x1b721e0c2490652 0x940c943c991d2 0x21ec0d58b468327) (w 0x6b448082c0882b 0x142c0e78ac88a43 0xe4c0e885248a47 0x109c347846c8727)) (q (w 0x11bc23b83c88a53 0x69c16f81628793 0x32c0bd42df80d2 0x16bc0f889d28197) (w 0xf4c1a5452b9562 0x176e487841d06ce 0x175c44886810ed9 0xb0c45e820e8baf))) (q (q (w 0x16dc51e420f95a6 0xb0c0d386a08be7 0x83e118820e8c0b 0x2c02340c2f50d59) (w 0xb544a6468f8982 0x1f424a4247848e 0x139c33781050b66 0x12a431b83e685ab)) (q (w 0x18de25384a3072e 0xe5c33a89cd093d 0x3ec0a8865b0ede 0x178c09b46378c6e) (w 0x178e1e6876a826f 0x196e012801f0ed9 0x1d7a350c07b144d 0xa4c3e8448f891e)))) (q (q (q (w 0xfdc02788288d5b 0x1a640278aac8dfb 0xb344e2437586ea 0x69c0d4803e8ebb) (w 0xb6e16d80088ed7 0x6fe0e581bf0a19 0x13823b7c2171495 0xbb62d989c505da)) (q (w 0xc123c6c30d0b61 0x6a411d8b170ede 0x2aec2aa87208edf 0x1b523f3c4f10d12) (w 0x7f436a4235846a 0x209e1b387b88ffb 0x14aa1f2ca3307c9 0x98c2ef48438246))) (q (q (w 0x214632d86d48bbf 0x1f7a42aca430dc9 0x122a43dc4ab095a 0x27fc372448b891e) (w 0x223656683dc891f 0x22d63688b1b0b65 0xf922bfc57f0dc9 0x180c1a9863b133e)) (q (w 0xe7450081e51452 0x296a0f2c6c70d0e 0xd4e0f989d51516 0x1b92301c99d0dc9) (w 0x169c498463b94ce 0x23a613d85dd0af6 0x16f21eec6bb07b9 0x6ec36a48f38072)))))) (q (q (q (q (q (w 0x231602f88c491fb 0x1b92480c8f70e75 0x158c14044238846 0x9b613686e48503) (w 0x1b92139c2730dc9 0x15ec372458d8b1a 0x15e62bc86e48af7 0x1b922bec57d0dc9)) (q (w 0x1ad437244f389e6 0x13e62b184f88d6b 0x9fa2bbc5770dc9 0x158c217427f8ac6) (w 0x162e2c586e4885f 0x1b92016c02d0dc9 0x1084372441d883a 0x10c62b184308843))) (q (q (w 0x1b92214c4290dc9 0x15d43724427884e 0x9de13b86e48aeb 0x1b9213dc27b0dc9) (w 0x158c27b427984f2 0x236646c86e489ef 0x1b92423c8470dc9 0x158c49448cd919a)) (q (w 0x24a649986e4924b 0x1b923c1c7830dc9 0x1ef4372492f925e 0x24ce2b1896c8f7b) (w 0x1b9245dc8bb0dc9 0x26ec372496d938e 0x25be4b786e4933b 0x1aca14cc2990dc9)))) (q (q (q (w 0x158c4b546b38ac6 0x267e2b189ee92d7 0x1b9224dc5630935 0x2bfc37249319262) (w 0x26ee57e86e4934f 0x1b924e3cb050dc9 0x257c372478f8f1e 0x24e649c86e492bf)) (q (w 0x1b924e6c9fb0dc9 0x221437241ef83de 0x274e59686e4910b 0x1b92304c6090dc9) (w 0x2d2437246bd8d7a 0x7162b181c493df 0x1b92222c5630889 0x158c47f45c78b8e))) (q (q (w 0x1e2e3c586e491ff 0x10b20a2c1450dc9 0x158c606442d8ac6 0x11062b1844093f7) (w 0x140a4ffca470dc9 0x158c3f145038ac6 0x1a7e34f86e48fc7 0x1b92265c5630995)) (q (w 0x1d437245dd8bba 0x1e863d086e480eb 0x1b921cac3950dc9 0x9c4372438f871e) (w 0x131626286e484e3 0x1b92400c8010dc9 0x6cc37247e98fd2 0xefe2b183be8367))))) (q (q (q (q (w 0x21b2172c56305c9 0x158c439486d8ac6 0x289652286e490e7 0x1b92387c70f0dc9) (w 0x158c38f49819302 0x5ae2b1816a8e3f 0x1d1a038c0710dc9 0x254437247478ac6)) (q (w 0x11f623e86e492a3 0x26a242bc56310ad 0x158c55349a98ac6 0x27064e086e4944f) (w 0x382519cab90dc9 0x158c41b40e18ac6 0x290e52686e4906f 0x1b92447c88f0dc9))) (q (q (w 0xdfc372464f8c9e 0x22c645886e486ff 0x1b920cec19d0dc9 0x251437242098412) (w 0x291653e86e4928b 0x1b92294c5290dc9 0x158c0bd49db93b6 0x32e2b180ca82f7)) (q (w 0x1b922edc5db0dc9 0x140437248a39146 0x158e2b18a068a03 0x1b9210fc21f0dc9) (w 0x2bb43724a079582 0x1b9647486e4948f 0x1ce43a981df0451 0x436086815c91d3)))) (q (q (q (w 0x612526c0d905bd 0x229c27a81e913a6 0x258418241e98ee2 0x59419384cc8ee3) (w 0x5842378a4d0dae 0xa44fb806901b2 0x86c2d848a78006 0xbf45d18629030a)) (q (w 0x12a40f482310ee2 0x27dc44189a9114e 0xc0d58029033e 0x1a45348127000a) (w 0x8fc121861a83d3 0x5840b286d703d2 0x7a6526806901b2 0x220a118c4eb15c1))) (q (q (w 0x24c451c42fd9352 0x47c0f487629107 0x229e0f480088ec7 0x1d72498c423105d) (w 0xc345058165064e 0x1d7251cc8a713e6 0x99c51c475d861a 0x119c075817884cf)) (q (w 0xc1a04ac095027e 0x3ae19380930eba 0x1eba04ac095060d 0x1bfc16687c70c56) (w 0x13e42858187046e 0x1f9404a825504f6 0x5943fc832701d6 0x58c13385271416))))))) (q (q (q (q (q (q (w 0x2563b188a701a6 0x1d8c505816501d5 0x11bc166879081d7 0x3ac288832708ce) (w 0x25645380d3012a 0x8dc181830d1389 0x2b8c13a8977058a 0x58c0b286d7162a)) (q (w 0x25400480d31416 0x14aa04ac76303d2 0x2543fa876303d2 0x18c0fa80e6812b) (w 0x13c3ee40eb8006 0x4fe037887f0012 0x2d420f4c2cb1299 0x2eda0fac4f109d6))) (q (q (w 0x1cea133c0a30fa2 0x2aea13dc73d0c26 0x23a436a450b8a26 0x1ca2295c1870352) (w 0x1d7639e873b17b6 0x12ac3b1c40316c9 0x271430684cd061e 0x1e5439a47dd929a)) (q (w 0x229e12f84e08fcb 0x2ffa474c25f11e9 0x1a436a4a0b868a 0x26cc33186c69473) (w 0x54401c89669367 0xde443d85b50212 0x2bc05a860d099a 0x139c33785ed1366)))) (q (q (q (w 0x296e12a857c949b 0xaaa533c5810b35 0x1c42534c2ad168a 0x29f6394872f065a) (w 0x283253fc4770efd 0x28d45a64385870a 0x6be0048181035e 0x22120b8c1710e15)) (q (w 0xa6424785dd0116 0x1c2e2c08a5a8533 0x2836207843f0c59 0xd3e1c0834f09fd) (w 0x9fa1c0c4110029 0xc1c0a18297010a 0x1f44180880c8287 0x296e091899e852f))) (q (q (w 0x9023ebc7d70779 0x2b4a545c0690356 0x175c4488a4b023e 0x6a43cb84f903e6) (w 0x7cc54580088baf 0x13e420a8008954f 0x1bc5204aa7954e 0x292c07b4ab9968e)) (q (w 0x25840df837306e2 0x2a34037890d010a 0x1db40dd89dd0476 0x47c55c84f903e6) (w 0x175c52d8aa7000a 0x47c5eb40f78daa 0x8dc4b085a28377 0x6ac004811f0376))))) (q (q (q (q (w 0x175c52d80f70342 0xb3419e40f78daa 0x8de45984e68377 0x16c211dc7e10011) (w 0x7ec01f43718952 0xb3423b855886e7 0x5ee06e817a8b47 0x11022ebc7630ba1)) (q (w 0x1943c2444181ba 0x1c426584308edb 0x14424c478587c6 0x28c5f383e308f2) (w 0x1f861fb86d3019e 0xccc2f3c10b0bcd 0xd02459c6df0db2 0x18ac0ec822305a2))) (q (q (w 0x91c16a8a0100b2 0x1c4275849910b2 0xee436f88b30dc6 0x1b3c00486e1076e) (w 0x102c1cb83e308f2 0x289c1cf85da8447 0xae418588b2848f 0xedc027804d048e)) (q (w 0xe5c20582231356 0x33c3f083f517ce 0x234369845f10ee 0x11e424942238146) (w 0xe7e2f388c685a3 0xb4418683030db2 0x90c12082b90dbe 0xedc027804d047a)))) (q (q (q (w 0x23422f88770012 0x33c5f382230daa 0x102c36987e1072e 0x2342e583e30146) (w 0x88e3f0845f10ee 0x1b1c3318a9b08b1 0x28c1f184790dba 0x8f65e682230816)) (q (w 0x1af2168c82b09cd 0x203412084f50572 0xee404682230862 0xc0e11e8049009e) (w 0xe5c18188b30da9 0x1b4c559840b0146 0x234111823d0f0a 0xb4616886d48607))) (q (q (w 0xc0c1f1847913c2 0x2341118ab30f0a 0xc0e05186d3047a 0x10c61f184791169) (w 0x28c218811b02b5 0x2343c286d31566 0x8f418183b70446 0x11e449085b28447)) (q (w 0x117436e423d87c6 0xf8c23c82368607 0xd3405186dd0816 0x88e111843188c6) (w 0x1b7427386650f25 0x102c05183e308f2 0x1b5c30586e088bb 0x19c36a824900a2)))))) (q (q (q (q (q (w 0x13cc28445cb8012 0x2342e545e795e6 0x117c23180cd0bce 0xfda2e5c22308ba) (w 0x23406685cb11ca 0x1b7a2e5c45d08c6 0x1b4c5f386d90e5a 0x74c2a781848bcf)) (q (w 0x179c4e9824f05c6 0xb8c0e987708f0b 0x179c29d8577049e 0x9400d80a30f0a) (w 0xf4c1a5838d07ee 0x171420e8463003e 0x23411185cb01be 0x2e7200dc45d08be))) (q (q (w 0xb42bd41d38a76 0x2e2c293888b04fa 0x7c1fb802503a6 0x6c32d845d08c6) (w 0x23411185cb01be 0x37c41185c48037 0x6c492808d0446 0x9622e845f08c6)) (q (w 0x208c1fa884d1011 0x24940468025019a 0x117422f84630036 0x1154536867c8037) (w 0x129425484c117c2 0xed41f18479008a 0x22a41fc885d00a2 0x6c42e801f0012)))) (q (q (q (w 0x1174231808d0146 0x8f425485d08037 0x2f9c36983e308f2 0xfc41fc8009019a) (w 0x118c04680a312c6 0x142c371402588ba 0x1b5c0c886c70d0e 0x1b5450a80df8dc2)) (q (w 0x11e4012800313c2 0x13e4231822307c6 0x9600d845d0846 0x28a206fc0df0da9) (w 0x884299852d040a 0x15bc130825f0dc6 0x139434586c70d4a 0x81624186f883a7))) (q (q (w 0xef410284eb0ee5 0x12642d9803503a6 0x28c00580cd17ce 0x13e450788590cea) (w 0x1b5c00483e308f2 0x258c06f83f507f2 0x23420583e308f2 0x2724507839708c6)) (q (w 0x6c27c8025076e 0x33622e84230446 0x97c0ea88570e25 0x1a94345856f0a66) (w 0x1c6c36384e5102e 0x283c06687110e3a 0xe5c24e83b71392 0x11e421184f9004a))))) (q (q (q (q (w 0x88c046840b07c6 0x1ca2012c01b08ba 0x39a066c72f073e 0x208c36440df8dfa) (w 0x118c49283490036 0x74e012845d08be 0x1fa102c045113d 0x1b5436b80591646)) (q (w 0xcc1f184790646 0x16cc24c861f05d2 0x1fe1f1847909c6 0x260c11ec5770615) (w 0xfdc2ed804f071a 0x8f450a424f8f72 0x93c0018067008e 0x117c051807f040a))) (q (q (w 0x117423181d30da6 0x1441fa40478446 0x28c1f184790932 0xccc06f86d480ff) (w 0x139c24c85ed00a2 0x37e00183e308f2 0x138c30f82cd055d 0x91c1cb8187019a)) (q (w 0xf8c23c806713c2 0x1fc16880df0816 0x28c1f18479008e 0x1b4c00d802508be) (w 0x2acc111845d08c6 0x2400f8828808f 0x11c012801b08c6 0x8da00dc08d08ba)))) (q (q (q (w 0x118c4cc4025869a 0x6c06d86dc808f 0x3361db838280ff 0x208c21581250856) (w 0x37e00d80db011a 0x37a0e9c5b70035 0x37e00d81d300ca 0x102c051802507e9)) (q (w 0x1941f1847900fe 0x6c2db801b01be 0x11641fc87d6804b 0x1b740718a9b0372) (w 0x94046840b0146 0x6c06c893e80ff 0x38e16583a481bf 0x11e407180e70da9))) (q (q (w 0x19406c802507c6 0x10220dcc01b01be 0x11520e9c983071a 0xb3425482af0c2e) (w 0x1b5c043869d028e 0x17ec445825302f2 0xf8c23c813f10d6 0x21e20e83f900ca)) (q (w 0x13e404380e30da9 0x209c123818703a6 0x28c1f184790372 0x117c06c8025011a) (w 0x13c00d80df00ca 0xee402683ad0086 0x10aa021c07f01be 0x1fea03fc3490752)))))))) (q (q (q (q (q (q (q (w 0xee443a4087811a 0x2ada06fc01b0086 0xfe42e840e389ba 0xd3422c86c901c6) (w 0x11e427382370cca 0x1b74051840b07c6 0x6c02180c900fe 0x31404380df011a)) (q (w 0xc0a021c01b0086 0x102c051834d08c6 0x2343b683f680ff 0x10e00d80430862) (w 0x2a6a03fc66500fd 0x21e00d80c501b2 0x57c07d84950dbd 0x21c22c86611006))) (q (q (w 0x1ac0b2840b0146 0x6c06c80430dba 0x12740af4087872e 0x1ac01383f7010e) (w 0x10c0b2801b127e 0x9402387c0810f 0x6c043804302ca 0x234411842a804b)) (q (w 0x9600d80250192 0x19402181651421 0x233c0af40478036 0x21c0328047004a) (w 0x6e02181650036 0x9623084850ae5 0x1b52021c01b08c9 0x10bc03a40478472)))) (q (q (q (w 0x2532043c349097e 0x6c551408d854e 0x28c26740df921e 0x144453340e3910e) (w 0x6e62798680827f 0xed43e9890b1339 0xda42b941d38846 0x1b4212420580da)) (q (w 0x153c449818480db 0x7ce27981f313a6 0x38e25483f901c5 0x128a111c31317c9) (w 0x37a11ec3af1192 0x1eac0a942478eb6 0x54e31985ef0682 0x69c17889710865))) (q (q (w 0xb462138008849f 0x42602a810902a1 0xb8e22484c30b61 0xbc627f84690add) (w 0x4b2181c3fb08a9 0x1092096c4a513d2 0x20422c433380d6 0xd2619c85d68103)) (q (w 0x92c1268319095e 0x4fe09f857a8633 0x13cc45188d113b5 0xd2c4ed89f8871b) (w 0x119c4a582d0873f 0xdb44a2896c85a3 0x27940fc43a98006 0x12bc4a743ad83d6))))) (q (q (q (q (w 0x7aa1e9c4cd0c1a 0x12bc1ee41eb868a 0x18d435b894f0f5a 0x169c0a386d10b32) (w 0x7440e780f102ca 0x289428881eb030a 0x9cc0428581075a 0x22c43c5857f0b8e)) (q (w 0x282c23785dd084e 0xecc1ea82d10012 0x153449783ab07b2 0xe341cf834507ae) (w 0x73e1d484f31252 0xdb44d7857708d9 0x2f3c1d241d19296 0x17402b85b483d7))) (q (q (w 0x11341fc8b8480af 0x414008891e80bb 0x16cc11b8475006a 0x8de20889b30932) (w 0x145c27f837b0b31 0xb4604a86d484e7 0x294452b87f51275 0xe362f98345947a)) (q (w 0xae452b8a510eaa 0x35c52887f1068a 0x1fc215cca3d068a 0x2a941c6434581ae) (w 0x28f452b8a510572 0x28f41a28a508573 0xe365308a3c868b 0xfac2b480370001)))) (q (q (q (w 0xe742758ae107e6 0x11e41a88327064a 0x55c5b640018822 0xc9615c80e9147a) (w 0x195c34686a50001 0xe744b3866d0cd6 0xc454c400188f2 0x12c41cc837706de)) (q (w 0xc9405288070d7e 0x55c00086f90e1a 0x2c1a8811101f6 0x13ec27b8957071a) (w 0x294451e81270246 0xae4074847907c6 0x198440188208003 0x3ec20880011372))) (q (q (w 0x48c27d84f712ae 0xf8c5288a3d024e 0x294409386df08f2 0x9dc3024001947a) (w 0x1b5452883450002 0xa5c37040018652 0x28f452880d700d2 0x1b740008a57071a)) (q (w 0x615c8a3d02ae 0xc600082bd1479 0x294451e80d112ed 0x29440f880310012) (w 0x1fd44bc406994ae 0xae451e830b056a 0xc40008a5100d2 0x20fc557406994ae)))))) (q (q (q (q (q (w 0xadc1598a3d0062 0x452882b900d2 0x171a000ca5d14ae 0x455b40318b1a) (w 0x29600084e680d3 0x237a074c00109c5 0x430641578002 0x4245b0887a852f)) (q (w 0x183426685ed07fa 0xf92159c00109ce 0x426e887b06f6 0x9ae1358b40856b) (w 0x193402880fb06a5 0xe1c49b42b789b2 0xaf61b389ae8573 0x26142d083db152d))) (q (q (w 0x123c451863b09ea 0xc2e048808f0112 0x7f2192c7a10da9 0xc9e4a381a907da) (w 0x1efc35182450e41 0x572122c00109e2 0x6a4503432982ca 0x34e06981ce868b)) (q (w 0x1b521b3c93905cd 0x42f242b7856e 0x8b6000822c86df 0xd02115c0010455) (w 0x419f43418002 0x5460008150867f 0xab20aac00102a9 0x415742ad8002)))) (q (q (q (w 0xcf6000833c855f 0xaaa1c3c001092d 0x415842ab8002 0xe3600084cc8563) (w 0x19a21cfc00109c1 0x442c43ab8002 0x84e0008212875b 0x1b1a1d9c0010d81)) (q (w 0x427243d58002 0xf6600084f087af 0x184a1edc0010b65 0x431643dd8002) (w 0xfb600085d087d7 0x2ca21f8c0010b75 0x424943f38002 0x107600086c48823))) (q (q (w 0x1dda1e2c0010789 0x43bf44278002 0x10c60008b42885f 0x173a219c0010f21) (w 0x43ca44498002 0x11560008558889b 0xf0a22ec0010f35 0x43d743c38002)) (q (w 0xd96000836488bf 0x209221ac0010869 0x40ee44618002 0x11a6000894c83bb) (w 0x95a117c001045d 0x42f542578002 0x11e6000867288eb 0x2802163c001058d))))) (q (q (q (q (w 0x450444858002 0x11c600084708927 0x188a24bc001153d 0x427e44998002) (w 0x12c600088f8893b 0xcb225fc0011389 0x4430432d8002 0xe9600083a48987)) (q (w 0x18da266c00113d9 0x416a44cf8002 0x1376000877885ab 0x2312270c0010fcd) (w 0x40f244e38002 0xbb600082ec83cb 0x82a1f2c00107c9 0x40f4420b8002))) (q (q (w 0x139600085a283d3 0x29fa0ddc0010375 0x453e44e78002 0x13f600088a689e3) (w 0x7d227fc0010fc9 0x413d41f58002 0xcee000833a84f7 0x293228bc00114d1)) (q (w 0x4506453b8002 0x153e00087dc8a9b 0x38a046c0010119 0x40a940e38002) (w 0x426000810882a7 0xc621a4c0010691 0x41e943198002 0x7ae00081ea87a7)))) (q (q (q (w 0xe7a000c001046d 0x12fa11bc2130e16 0x35429445598e4e 0xb7e06b82de8a53) (w 0x82207ac7f101e9 0x140c1c7420983ee 0x140e0018842871f 0x129a04ac09501ed)) (q (w 0xedc092874f0036 0x15ce23b825c8ad3 0x102c1db83f7069a 0xf5433180450dba) (w 0x55c33f457f8846 0x2f8436986d10db2 0xcfc177822a82af 0x18cc307815105df))) (q (q (w 0x163655080e90bda 0x55a0adc3b702b5 0x3341f1807100a2 0x1d9a0abc56902b6) (w 0x1f4c0ab8045076e 0x55e1db81570afe 0x1aca0adc0fd0e45 0x1c941f7457f8036)) (q (w 0x8be028822e8b33 0x4ac2528247007d 0x55c1db80030996 0x1a6c0ac85988997) (w 0x129c25282a10036 0x55c1db8007106e 0xfd41c584648b33 0xe2e24d869b06ba))))))) (q (q (q (q (q (q (w 0x21fc1c5857f093d 0x55c1db80070006 0xe2e2cc80450996 0xe94266859704b9) (w 0x2f8405288af0cca 0x12c36a856907f2 0xd3420586dd0236 0xedc1c5849f07ee)) (q (w 0x16644678599008a 0xe2c3b3869a8717 0xe2e1db8599008a 0xbd413d86450da1) (w 0x90412184f7030e 0x46c4758be1101a 0x27841c1834d0096 0x15a4265838b00ce))) (q (q (w 0x39a0abc3b702ae 0xedc43f80030096 0xcf2073c15700ce 0x3a4319838b9756) (w 0xedc07383828937 0x11dc22e40e780ce 0xb84369844b0dda 0x1d9c5f0802f1116)) (q (w 0x46c07d86dd069a 0x55c003812501ca 0x278402588eb10d6 0xedc001806701ce) (w 0xbe1db80670706 0x19e06680651565 0x39e36e8b910f39 0x12a41f783f907d9)))) (q (q (q (w 0x56403383b7094a 0x2c8c11743838836 0x128412380e90c1e 0xedc1c1890713ea) (w 0x33401786d502ae 0x2942f68bdc8707 0x2ac23b813887df 0xd7c50c83890142)) (q (w 0xc07286dd00ce 0x1c066806502ae 0x1a6c25384430706 0x2861db84a50982) (w 0x14405b8b23098d 0x1c3c36986d70492 0x1b5426081770142 0x19c0668065005e))) (q (q (w 0x1c41b81570dba 0x19e1db84a50706 0x108c5f080e30da5 0x2a5c56d84f7072a) (w 0x46c07d83b705ea 0x2860338125008a 0x1b8c59183dd0dc1 0xfdc34c834d0532)) (q (w 0x1140ab83b70006 0x28427a80670256 0x2f82017c02f0daa 0x28603381250236) (w 0x33603381250da5 0x21fc36e80fb0961 0x19c02283b7005e 0xbe06680a102ae))))) (q (q (q (q (w 0x19e0178c0b0011 0xa62050c4230945 0xc3425f40cd9162 0x271c23e82be81c7) (w 0x28c4004411b84ee 0x16742b282ac8273 0xe844d14157859a 0x25c12d829085eb)) (q (w 0x17c418782d30b0e 0x65c2ff85b90686 0x197415283da812f 0x96e53d8008832f) (w 0xbca148c4f31399 0x17342e98a03066e 0xa9612f83d501d2 0x3e20fac4e103e9))) (q (q (w 0x2b6405240e581ca 0x1ab450242f386a2 0x246c09b84108687 0x4de28c838d07da) (w 0x894153855902a1 0x23605285ed011a 0xfec1f383c707d9 0x21ea112c0a50cb2)) (q (w 0xf9c008837b0b6a 0x42408284910ebe 0x2d845d682b2820b 0x42605285ed0212) (w 0xa4e14f82930af9 0xea2153c7a50da9 0x1a6c3e5435f885a 0x1ef445183630186)))) (q (q (q (w 0x9406f40c38846 0x2e842af40258c0e 0xe0e51a86d486f7 0x3b40c285750291) (w 0x526544835a81db 0xcec1be828f0406 0xb340c484330426 0x183c1f4822d0456)) (q (w 0x182c55080e90cb2 0xb02115c0510016 0x238404d82c301da 0x9245d0822b0dae) (w 0x1b6c010801902ca 0x1e8c216846f1796 0x2ec4918bcb010e 0x364002844f12ca))) (q (q (w 0x8c0b28a2f0daa 0x26a4236402180d6 0x840b0408788d6 0x86317816501b2) (w 0x26e11f88410481 0x37a010c0211565 0x22ac1a540d988de 0x240b28a6481db)) (q (w 0x43c0ae40218042 0x18bc06481650042 0xcdc27e40219796 0x84559422b8eea) (w 0x1e603c80e88043 0x22e4084422d8492 0xeb433a872d047f 0x1624143839e8483)))))) (q (q (q (q (q (w 0xf7219bc63d0d52 0x1212007c00f0022 0x10d201dc03b007a 0x105436a435b8622) (w 0xe2622f86d486fb 0x11621a9c3530da9 0x1dec2e6866302ae 0x7ce0f986d482af)) (q (w 0xe5628c853b12b9 0x4401a83cb0101 0x1e741c6866506f2 0xa5c052849907b6) (w 0x20624986d48023 0xde41c0861510f5 0xe3414b86650ae2 0xf41794381814a))) (q (q (w 0x1fcc37d805502a2 0x198c32b85f707fa 0xe3414b80b50bde 0x11e407483d507b2) (w 0x279c0a842f386a2 0x19bc2f683c512ce 0x41c47143a1814a 0x6642ff85b900aa)) (q (w 0x97c50182b1059e 0x2dca083c0e90c3e 0x11dc22641998fc6 0xea63d48454859f) (w 0x1c4c39a873705e5 0x1b3417b42f38dba 0x61c08001078a 0x294000866f09a9)))) (q (q (q (w 0xede226874285ef 0x1d5c39d810b05ed 0xbde38d8751101e 0x1d4a1e3c4770db9) (w 0xa3428543dd872a 0xd3c31e84e707e2 0x1a1c1ee84eb0a9a 0xe3414b83cb07aa)) (q (w 0xd3e1c08750851b 0xa5a1f8c4d50b79 0x193452f43fb8806 0x105604d8a0487fb) (w 0x1cc220dc2cd05d9 0xffc2384443884e 0x1fcc1a8848a8897 0x2e8437086db0dbe))) (q (q (w 0x199432c83ad0cea 0x2dc1ed4351814a 0x30408b8098889f 0x145a04cc42904f2) (w 0xd0c20a40c196d6 0x28c02881178352 0x2942f683db02a2 0x1ca446d81088687)) (q (w 0x42605287ad1172 0x1aea20ac2d50b69 0x1176067845993f6 0x1b7222fc1b70181) (w 0x11c605180b7039e 0xd94057865312cd 0x14c02c86070dba 0xcb433780a300a2))))) (q (q (q (q (w 0x11e608580a50e5a 0x11f636e87370729 0x2fa206cc0d90db9 0x4141a1445d88ba) (w 0xfb42f686590daa 0xffc22680a50782 0x122e39c8735020b 0x1b52248c0a30fa1)) (q (w 0x42c5d083c10686 0x77c1d382d48927 0xd6e169835a8933 0x1b7406781a908b1) (w 0xf040348a630daa 0x124c3a083ff089a 0x96418c40cf8916 0x186c08484bf073e))) (q (q (w 0x1cd4394839b08fe 0x1204159445989fe 0x15b41cc42418482 0x1d8434888d70b22) (w 0x119c1a6840b07ca 0x28c36e824b08d6 0x196434b81e100b6 0x11bc240847f08ea)) (q (w 0xcb439683ed00d2 0x113405283ad12fe 0x116436d814b07fe 0x1cda067c6df019e) (w 0x22b2159c46f01be 0xe66303887f0772 0xc441f2c1df0869 0x1d2c124847905a6)))) (q (q (q (w 0x18cc30786d5026a 0xf8c27d80e90686 0x1b7222cc10b0546 0x11e6237847701be) (w 0x1b7c36c8459019d 0x122e1cd845488b3 0x36422a44938566 0x33c5d586d709ca)) (q (w 0x92067c16d08b2 0x1cb2012c32d00a2 0x45c36a42418482 0x1166539863e822f) (w 0x1b5424fc4f30f2d 0x190424c8b74894f 0xb5c188817d0862 0x1da4124805305a6))) (q (q (w 0xf1436a860f074a 0x2254196834301d2 0x13ec0a581050e6a 0xc62082c6df0546) (w 0x12fc1cf847f050a 0x1ca422681090c36 0x226c37142858736 0x1b740e784670816)) (q (w 0xffc226846f00d2 0x294337872d0146 0xa160678105050a 0x106433783f10e89) (w 0x2940068471015a 0x1cd4196872d078a 0x139422a848108fe 0x225439581eb179e))))))))) (q (q (q (q (q (q (q (q (w 0x33c082814b050a 0x12dc1a685f6850b 0x1b74051831308d6 0x1964237848108fe) (w 0x13941f682ed097e 0xb3439c80a5089a 0x1d04397894f07e3 0x37a082c105050a)) (q (w 0x192c20a4285857a 0x100420184ab10f6 0xf041c6805900a6 0xacc24f86d5045a) (w 0x244215ec52707c6 0x28c0e786dd015e 0xa24188805900a6 0xe943b4832d0e5a))) (q (q (w 0xaf615e849f0daa 0x154c27782030a5d 0x184423085f90b92 0x1abc34587df0c7e) (w 0x100420184ab0c66 0xeb44bf82d305ae 0x115414b838d01d2 0xace27d82b30e7a)) (q (w 0x28c30384df0db9 0xb4c16b831100a2 0x163402c80530e5a 0x1b541d287690492) (w 0xaf4159810b0686 0x1b7c08280cf0296 0xacc24981048567 0x10561598baa857b)))) (q (q (q (w 0x4fa20cc7d508a9 0x17a412a8a250ef6 0x5cc4cd87cd030e 0x42c279841908e2) (w 0xaf414284150dba 0xacc08280cf09e6 0x115401282ca819f 0x76a012c0df08de)) (q (w 0x100c057863f0202 0x1a439683c50956 0xb4c16b873308a2 0x1cb2080c10b059a) (w 0x1b740808419016e 0x33c1598105004a 0x960b686df0db2 0x12ea067c4c10da1))) (q (q (w 0x522082ca81047a 0x12dc11285f700b6 0x165c25f8167061e 0x92c126869111ae) (w 0x11d431586970cb2 0x294034848108fe 0xffc22683ed122a 0x94293848d09f6)) (q (w 0x32c378410b8db2 0xb6413580090197 0x117436e413f858a 0x60c452414988ee) (w 0xb1409f8b4111fe 0x4fe0d4814908aa 0xf6c03e85830ad9 0x17245ad85b50c7e))))) (q (q (q (q (w 0x14c18881e10b7e 0xb5c200840300b2 0x8b43b4897f05a6 0x5260a583a50782) (w 0xae426087b10209 0x61c05187051296 0x188441a8a030446 0x1ec2082c25f0f8e)) (q (w 0x15bc20584a30792 0x13b428b861903c2 0x16fc26085f90bfa 0x92c126830f053a) (w 0x41431583410376 0x139422a86dd08de 0x4fc3958bcf04be 0x13ec08581490daa))) (q (q (w 0x41636c80250a4e 0x1b52085c3ff0781 0x93406041738332 0x2002060c311061e) (w 0xb3c36e41db9252 0x23444ed81db0447 0x76e082802509e6 0x93402a805b04ad)) (q (w 0x896163879d0496 0x1b5411ecba10781 0x1b72135c105093e 0x1cac14c82b389ca) (w 0x41427981db04d6 0x23c4fa4105804a 0x6a43e889fb12d6 0x23c3d282da811f)))) (q (q (q (w 0x1443b2408f805e 0x1b541da822d0782 0x23e0128105011e 0x1ca20abc0b702ad) (w 0x19d433b8157122a 0x91c36e8477042a 0x1b520edc3b50952 0x19c1fc89a10782)) (q (w 0x23c1da81db123a 0x27d2033c025020a 0x240c0048429148a 0xbc03384f30d02) (w 0x106a033c025020a 0x41a047c6d7016e 0x19a02dc10300b6 0xffc1f6406782da))) (q (q (w 0xa7409b41038e6a 0x19d420387051446 0x12a4081814b122a 0x1c1402d8700820b) (w 0x2da41ed879d0e32 0x2942f6846b0146 0x94260810480b7 0x13c0fe410582da)) (q (w 0x42c39a4107901a 0x7f636a814903b7 0x91e03384f90332 0x9ae25a8315131d) (w 0x4b4252804b115d 0x1d841f4839700a2 0x13ec0a5805b069a 0x11bc1ff80a50cb2)))))) (q (q (q (q (q (w 0x25d42fb405b889a 0x4cc25b412d87a2 0x101c21c848d00b6 0x4b41d6844d0cea) (w 0xffc23b83870dba 0x9446d8407089a 0xeb434b867509f2 0x16e03380a50cb2)) (q (w 0x246c1a0825f0181 0x16c5e7872b03d6 0xf542e683ad0c56 0x3040dd405b89f6) (w 0x91c02d86d88183 0x16e0a58ab3020a 0x2dd41f986010335 0x1662c6841100b2))) (q (q (w 0xd3407d881b0941 0xbc4a38343064e 0x1b5a082c0a50cca 0x972096c47702ae) (w 0xfd425b834d081e 0x11dc41c83f90806 0xeb433a8069042a 0x1440abc0a50cca)) (q (w 0x1da436c858d0626 0x12340cc86d50492 0x16c0e286dd004a 0xf520ccc06709f2) (w 0x71436e8199025a 0x2acc02d806709f2 0x22b4465405b8296 0x59a096c02f0846)))) (q (q (q (w 0x18ac07e8313032e 0x25bc3ff4167875a 0x12e41c28800832f 0x241d884bd0d36) (w 0x66621185290ce2 0x128c24b85770921 0xe341a184a901f6 0x66436e84770337)) (q (w 0x133a0ccc1a90f2e 0x13720d4c05f07fe 0x288c14e81df0492 0x6a60a581a90e8a) (w 0x65e21184c1032d 0x6a621186710352 0x9243b4835b0749 0x3a43a2860f03be))) (q (q (w 0x1b540d486dd059e 0x19c01284fb0332 0x2acc36c805b0546 0x65c06141998296) (w 0x122c237837f17d6 0x52c39a83ff06de 0x66402d8067004a 0x228c23784548187)) (q (w 0x1b5c16682ed0146 0x65c04786dc832f 0x66402d80250186 0x3ec24b408f82da) (w 0x66c08240c387b6 0x162082c38d0952 0x115412482d705a6 0x1b5402cc0e90c1e))))) (q (q (q (q (w 0x30c05786d9020a 0x13ec09686dd08ee 0x23c151802500ce 0x264004410580b6) (w 0x4145f38be1037a 0x23c017805b0296 0x28c11b4099804a 0x108c23782cd1196)) (q (w 0x30a06fc0df0dae 0x37c36e84771722 0x264047802500b6 0xbba012c14b1566) (w 0x1cd202dc15113a2 0x56a047c7390e06 0x90438440998626 0x23c4378167053a))) (q (q (w 0x174c052866f136e 0x804313408f81d2 0x6ec118818d073e 0x1cec55481090c36) (w 0x1ce439a873d0736 0x1a1c1d6862b0546 0x52c4bf868b07aa 0x23e0478133004a)) (q (w 0x172431e84b50605 0x8e206fc31502fa 0x78c2de410583aa 0x4b60e3803e8213) (w 0x2f7c23f85850631 0xe6c245861b0376 0xe544a7415b8e52 0x59e36e806908ee)))) (q (q (q (w 0x1b5c0bdc17b007d 0x940a486d502ce 0x29540288104832f 0x4c0db8b7102a2) (w 0xbb41878311030e 0xb340dd86ff0486 0x97c22386d50c36 0x18ac0cb80138546)) (q (w 0x173405285ed075a 0x2bc1d0410587aa 0x2a5435c84b6832f 0xb4c2c183970ec6) (w 0x11543cc88ed0806 0x8541fc83cb069e 0x110436e806908ee 0xeb43578675007e))) (q (q (w 0x6661f180a50cde 0x159c2b282731315 0x241424a85a90956 0xeb43578039006e) (w 0xf5434380a50cde 0x176431c83a68337 0x1862de806105aa 0x2a1c18783111701)) (q (w 0x66c0308769074a 0x1cb41e2800d032e 0x1cbc4a18513065a 0x941d686970e62) (w 0xeb431581990026 0xf542e680a50bda 0x149c08283e3004a 0x11fc5be40138db2))))))) (q (q (q (q (q (q (w 0x2a406540618d2e 0x1b7411184770022 0x2d2a008c03f02f6 0x92c12680b3061e) (w 0x186c11281bb0dfe 0x18ac3a1873104be 0x2a61ea85cd122a 0x101c46d847f122d)) (q (w 0x245a065c3ff089a 0x11fc24083490ec6 0x186c0dd8455061e 0x2a4065872b179e) (w 0x149c0a486d50022 0x245434b86750c56 0x2472008c0250db2 0x144c2ad83f9019e))) (q (q (w 0x15140ea80990dc2 0x441da853d0a86 0x13dc36c89150d2e 0x1022008c0250026) (w 0x5ec0fe401390be 0x1ca204cc02502ce 0x2640828011011e 0x26623e8738811f)) (q (w 0x26454985490519 0xbdc1e383dd09d6 0x7ec22086d50dba 0x52c4bf868b007e) (w 0x23c1f180250022 0x18ac0ad87388133 0x16f2067c3ad0d5e 0xfdc019839705aa)))) (q (q (q (w 0x1441f182211052 0x40416c85de8067 0x1b541d282f900a6 0x23dc007834d0066) (w 0x1cbc53a84f10e5a 0x1a1c0a587330e62 0x33c07485d307aa 0x94008808f0132)) (q (w 0x29540848150801f 0x2cc05686e316e2 0xab4125824d061e 0x186c166892d0376) (w 0x264067800f04be 0xeb4315808f07c6 0xf542e680a50bda 0x1b52007c0250022))) (q (q (w 0x5ec36a40338066 0x1cec0ed82f3011f 0x4cc2c184b68133 0xf2c20183b70f32) (w 0x8540348477156a 0x1b540bd86dd077e 0xc00280990292 0x1abc33a814b007e)) (q (w 0x12340128011075a 0x37c25b4099801e 0x6ec0c6847f0496 0x13fc46d89410c36) (w 0x2aa439a81030e52 0x19d4315873d0e76 0x2ce1ea8687075a 0x92c1268017012d))))) (q (q (q (q (w 0x133447b82f51282 0x142c46d83ff080e 0x19d4399872b14ea 0x1a1c289868b075a) (w 0x13ac178409787aa 0x1b74051846f0dc6 0x139415680df88aa 0x144c04b825f059a)) (q (w 0x26422380b30152 0xf5435286870b9a 0x440a5897f0d16 0x25e007848d004a) (w 0x14c11382bb0909 0x142c3b482d305ae 0x2aa41d2822d150e 0xeb434b873d0e76))) (q (q (w 0x26601283d50d0e 0x16a2054c3e50ead 0x2d6c2da854b04c6 0x2a1c2e485bf0d26) (w 0x20e416b80530152 0xe9418783110b1a 0x1b5404c87690492 0xa8c01f800b03f6)) (q (w 0x3a430783ad0d2e 0x2661f1848d004a 0x92c1478a8906ad 0x13945ef8481002e) (w 0x142c0c6861b0376 0x1ca41cd848b1202 0x18ac39e873b1552 0xf5434383ad0d5e)))) (q (q (q (w 0xb3449680c0802f 0x18ac398825f0c36 0x2a61ea85cd075a 0xb3427280df05d9) (w 0x2a428986d704be 0x25c1f18099002e 0x441ea86a50d0e 0x22007c00f004a)) (q (w 0x62c1224011805e 0x25e1b986d4802f 0x2a142b0820d0bc5 0x144c16982d7066a) (w 0x2ce16c86f70133 0x3063b480990749 0x101c237899d0e09 0x7b40e684a9071a))) (q (q (w 0xeb433a84230142 0x4063b582c081bf 0xb4c02d86d50886 0x12dc21f8213058a) (w 0x128c205825d06f2 0x28c0a680b7016a 0x85424b84a90796 0x37c36e847700d2)) (q (w 0x19d431580fd091a 0x29433285ed075a 0x3ec36c80e90c1e 0x16e012800f177a) (w 0x2e0a05ac0dd007d 0x26a06fc5c90d56 0x69c53582c104da 0x1ec00b40fd81ba)))))) (q (q (q (q (q (w 0x23d4029830f0622 0x1d140a881df1212 0xf6c27185ed0e86 0x28dc3954017814a) (w 0x1b7203dc72f0e66 0x2e7c36e41038962 0x4d404c8742820b 0x1a5c31584e30e96)) (q (w 0x1dac04d4109875a 0x9b416141018202 0x40636a876b0202 0xf6c05185270212) (w 0x2942f6815100a2 0x4cc00b81008267 0x17b4051815100a2 0x3c01280a507b6))) (q (q (w 0x1d4200bc05b0db2 0x19d406587310482 0x1162080c3ad0d2e 0x12fc234847f0902) (w 0x1d045e78427078a 0xfc2080c1010e86 0x294337889b07fe 0x93426a82568267)) (q (w 0x6ec10381330e82 0x2734205807b0c36 0x19bc1d6862b0c76 0x17b40a8800d0146) (w 0x149c27a83db014a 0x2942f68101020a 0x1b640078025002e 0x1e3432e401780b6)))) (q (q (q (w 0x15f42bc82550a6a 0x9741a5840b0b16 0x23b41fa834d06c2 0xa6c25483f911de) (w 0x4b436e8477042a 0x29433283ad0cea 0x28c212407b807e 0x17b40a8805107b6)) (q (w 0x162080c03f014a 0x1b740578477084e 0x1ec1b986d50202 0x54402883db0546) (w 0x1b6400b80a50bda 0x16602d8025001e 0x2de203dc26d12b5 0xe94187831105ae))) (q (q (w 0x1b436a41018ed2 0x4b623b844280db 0xaa42de80370b51 0xd3440a86d7015a) (w 0x28c1f18221079e 0x17b40a8800d00a2 0xf5434383db014a 0x4cc22386d48267)) (q (w 0x2942f681050dc2 0x16c012801700b2 0x87400440178db2 0x3f408486d480b3) (w 0x17b40a880510a4e 0x28c211887d014a 0xb14109410987b6 0x13d44dd858117ea))))) (q (q (q (q (w 0x108c451846f0212 0x13402c83db0146 0x2214455830b0fa6 0x1441ed80a30846) (w 0x16605285ed02a2 0xfc1bf8427076d 0xd3420585728213 0xed442f885d0fa6)) (q (w 0x1b7402880a50cca 0x7ec08086d48267 0x4cc27a81450022 0x16436e80af0212) (w 0x2941ed85ed02a2 0x16c00780250db2 0xb8c0764011802e 0xc343e583af0a6a))) (q (q (w 0x6ec27a869b0fa6 0x221445188ab0616 0x41421186d70532 0x18ac00780170296) (w 0x54402880a3075a 0x441ed80a50bda 0x193a007c05b004a 0x284c203846f0952)) (q (w 0xa6c2548ace8023 0x1e244404017842a 0x113403083ec804b 0x5b40074059875a) (w 0x16e02e81dc801f 0x1cd202ec24d0681 0xb2402e406187fe 0x35606a863a80bb)))) (q (q (q (w 0x12a423789a70ffd 0x108c22684070022 0x30e23b80c28023 0x110a080c48913b5) (w 0x12041fd41058faa 0x1e7455e82b08213 0x7d2099c3d50b9a 0x1454130825906aa)) (q (w 0x6443ae82b104f6 0x173439e87290e76 0x26d20a2c3d50d0e 0xf602a8151007a) (w 0xd743c480430049 0x85406c40258696 0x10e05287ad071a 0x1bc53b825b13f9))) (q (q (w 0x195402580558f4e 0x6cc3f7404b8f4e 0x2206cc3f90952 0x220a4ca7701d6) (w 0x2e841f6414d8fb2 0x4941dd883682b7 0x4244c54007800e 0x13ac28984ad0956)) (q (w 0xf5434387430e82 0xad430a851e824b 0x5ee5d0806882cf 0x22220c5c0170db9) (w 0x4e1da806f0026 0x22037c9030011 0x2c4c242418d903a 0xf54352856f0816)))))))) (q (q (q (q (q (q (q (w 0x280c05182f0832f 0x3a430f881704be 0x6661ea86a50d0e 0x1b520cdc27d0af5) (w 0x67c36a41a78356 0x6a60f886d4833f 0x1b52031c0630da9 0x1a7436a41a18342)) (q (w 0x6ce44886d48357 0x25a20dbc86b0da9 0x1fdc36a41cd8442 0x78e4e586d483bb) (w 0x1b520f5c2211131 0x88428441f1933e 0x7ee51d86d483eb 0x1b520feca490da9))) (q (q (w 0x28fc36a420792ae 0x88e55886d4843b 0x1b52112c7f90da9 0x2c7c36a4237961e) (w 0x90652586d48473 0x1b52122cb190da9 0x8840fc4247969e 0x95e5cb86d483f3)) (q (w 0x1a0212cc2211181 0x8841c8425b8442 0x98613886d484bb 0x1b52131c2211089) (w 0x1f2436a4271900a 0x2f605e86d484e7 0x1a5213dc2210b1d 0x277436a427d8442)))) (q (q (q (w 0xa3e52c86d4851b 0x1b5214cc5af0da9 0x2aac36a429b8f4e 0xab619886d48553) (w 0x1b5215aca1d0da9 0x115c36a42bd93d6 0x6c60d886d4858f 0x1b52164cac70da9)) (q (w 0x224c36a42cf9096 0x6760ce86d485b3 0x1b5216dc6550da9 0x265436a420f841e) (w 0xbb619186d485c7 0x1b52177c5030da9 0xb7c36a42f38a02 0xbde5c586d485bf))) (q (q (w 0x1b5217cc76f0da9 0x223c36a430393fe 0xc5655c86d48617 0x1b52133c2670da9) (w 0x240c36a4319968e 0xc9e44186d48647 0x1b52075c0eb0da9 0x25436a432d9516)) (q (w 0xcc64fe86d4812b 0x1b520a9c1530da9 0x81436a424f849e 0xd0e1a286d4840b) (w 0x1b5204dc09b0da9 0x8840dc4345945a 0x4ce09986d48373 0x1b52083c1070da9))))) (q (q (q (q (w 0x1bc36a405580aa 0x5260a486d480df 0x1b52025c04b0da9 0x4c36a413f827e) (w 0x3f607e86d48027 0x152110c0210db9 0x22025c04b005e 0x3c3694055865a)) (q (w 0x139c1108058869f 0x234c12d801286ab 0x21e45c7401389ee 0x90c37f81870322) (w 0x3a430d80a90c3e 0xa8c067825f0546 0x139c39d40cf869e 0xe5c4b384c886af))) (q (q (w 0xce429f85430a8a 0x3ec52a886f03aa 0x19bc2e980a30652 0x294074839f0d2e) (w 0x88416684f7122a 0x8841ab835d84be 0xd3c00982cd019e 0x61c1218b8e8027)) (q (w 0x3a430f883508d2 0x1841aa8734819f 0xd22030c2cd0e76 0x2be41bb843b122e) (w 0x245d08121085e 0xc3c46880cf1472 0x186c0dd80a901d6 0x13dc29382a3088e)))) (q (q (q (w 0x1abc34b862b059a 0xd1409c40cf922a 0x44c194412182ca 0x1c090819102e2) (w 0x28c06780210c5e 0x187c37f82cd073e 0x1b6a003c25f01d2 0xa8c0548ba100b2)) (q (w 0x184003835d0a4e 0x1e009834f0a4e 0x11bc36e87e90319 0x4e166845509ca) (w 0x1f4c1a6865f1035 0x5c42f885d0cea 0x4a00bc477076a 0xd3c15180eb000e))) (q (q (w 0x92c18780de8027 0x186c25f86af049a 0x18ba02cc2cd075a 0x4c0b28149143e) (w 0x24b4009c34f0546 0x162421b801480c3 0x17d42f886a70c86 0x14741058311061e)) (q (w 0x5623b84e70a36 0x10cc10986650c56 0x11dc1f18aa1075a 0x4c03082cd0442) (w 0x2a3a009c6d9000e 0x20ec235838308f6 0x1b7423784830fd2 0xb34272861b08aa)))))) (q (q (q (q (q (w 0xd3c00382a301d6 0x24518835080c3 0x59423b862f143e 0x2fc08640cf8442) (w 0x4c067806081bf 0x4e1a782a301d6 0x10fc3484061925a 0x5418888f10766)) (q (w 0x1a5c23b851b0416 0x10cc10986650c56 0xb3436c8aa1075a 0x4c030822108ee) (w 0x1042003c527000e 0x1a840f34013861a 0xabc01b800d0406 0x182c19788350556))) (q (q (w 0x186124820b0322 0x2ea067c0a30651 0x11dc1d440bb86d2 0x43623b838081d7) (w 0x48600380670da5 0x20d4188830f08bd 0x3a430f84bf08d2 0x13ec36c82cd04be)) (q (w 0x1bca0a4c0070273 0x61c0678a1f0366 0xb3437f839f0c5e 0x97c074861f02ca) (w 0x4860a481210db2 0x89c2e1803514a9 0x20d451081d702fa 0x2e40588311061e)))) (q (q (q (w 0xe7c110833b0c3e 0xe94124825f01d2 0x52615187a90e26 0x75a0c6c92d0241) (w 0x197452a8339044e 0x2c441a832901f6 0x3a41cf861f0146 0x52436c825f0442)) (q (w 0x63400380670242 0x63c1584121859a 0x9442ae41498172 0x90c2a28511055e) (w 0x91c5418783030e 0x2416584630366 0x34c05180c90522 0x13cc1be82a3039e))) (q (q (w 0x1c03381210da6 0x24c12981ae81a7 0x6840c280311272 0x13cc1be828f062a) (w 0x1c03386d301a6 0x24b4018c1210546 0x28940e181cc81a7 0x22820c6c4f30726)) (q (w 0x3ce07c80f3105a 0xa440fa807f0c39 0x28c05f80c5055e 0x19c369818701e6) (w 0x13cc0c680d302ca 0xa8c00381210062 0x2fc4f7819a80ff 0x6040bf80f903f2))))) (q (q (q (q (w 0x1b4c03f8ac90a46 0x634069816500ce 0x1c090803109e6 0x404166862f0546) (w 0x48400380d30042 0xc607d822a800f 0x1b7423785130331 0x1c4c3d480eb0752)) (q (w 0x1c151800f0e36 0x1fe3d484e680cf 0x19c1108685001e 0x2ec43ba40678546) (w 0x89405fc0fb0226 0x1ff40c382b10146 0x1c074861f005e 0xb2a062c87904be))) (q (q (w 0x9c50183750192 0x295407d82250146 0x31416d81d50dfa 0x3a430f82a310f2) (w 0x32c3ab40c5800e 0xeb434b86750e8a 0x102c05f84a28193 0x97c1ea86a50ade)) (q (w 0x2fc254815a817f 0xa8c06480a909d6 0x1c03386d9018a 0x92c1878848817f) (w 0x11a425f819500fa 0x3a430f88351406 0x16541d6862b00ba 0x19d40928a1305ea)))) (q (q (q (w 0x1a942b5856f075a 0xf5c345825f07aa 0x139415180a909d6 0x31405f80c902b6) (w 0x17636c8067000e 0x594432838315dd 0x57c051803080fb 0x1342018c16502c2)) (q (w 0x1d1c01880511742 0xf5435280a50cb2 0x12c03e825f0042 0x19c02e81650db2) (w 0x16c2025c0070546 0xf9c25485570026 0x79401d803709a6 0x15ac21b84170b02))) (q (q (w 0x29433786590ade 0x151411883d50d4a 0xe7429685470a92 0x12a009c3d70d16) (w 0xcd441a403b925a 0x97c33c81911596 0x15bc14383ea80bb 0x2c4114845303b2)) (q (w 0x64428285150172 0x2aa43ae873d028a 0x3a430782a30e76 0x1c1ea86a50d0e) (w 0xb3403040678096 0x183c1d6862b0eae 0x12c00380e90c3e 0x3ec06788dc80c3))))))) (q (q (q (w 0x77c474805d054a 0xec110806700c2 0x3a430f860f0546 0x2acc01dc1390096) (w 0xe0c06f862e8097 0x12c018805d82ca 0x24b4018c03b0db2 0xc440588b6e8077)) (q (w 0xd41528229061e 0x265c0ef88e90cf2 0x97c0a4860f0dc6 0x88400380e90c3e) (w 0xec01886d90492 0x1b8428980588063 0x1c6a01ac0310db2 0x5c201dc22100fe))) (q (q (w 0x15ec46a8581029e 0xb341cf82550d7a 0xeb435784f50062 0x28c00382210042) (w 0x1740af81610112 0xa8c007803b02ca 0x15141b8404b806a 0x5418688f10766)) (q (w 0xb34109820b0b02 0x18ac018859f08ee 0x19941d686af0d2e 0x1b640258221014a) (w 0x15806a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2332729671694228797330017707311114),(3,15772106807),(7,1523743),(8,106393552768345844042293280),(9,19109822912281026534759721566311137312),(10,15436562487),(11,8670956116770867044384),(13,14161666199),(16,1761313),(18,968390482010407065),(22,134704066871402),(23,14698537099),(24,12483190839),(25,38884340954569406796321739558629793798),(29,1035927980456812574),(30,12323713114164265476107),(31,15436537990),(33,127007485296672),(35,792727004046802990),(42,8523161461411439263790),(43,1751943688910684175),(45,856717076402198422209696555034),(46,87420771352609),(49,87420772114478),(52,5839126560),(54,968387729405567022),(55,8523413689378851078190),(56,102816619053134),(57,113260302065807),(58,995415378846400626),(60,216198622784774158),(61,824258247879999602),(64,11806974655894640771104),(67,8043748798918967836787),(70,56523849355593576647745559),(71,8486470650093141647406),(74,8523238029752802369582),(75,8634112168222302593070),(76,1657382943901327417),(77,833264898251276334),(78,55616786528941771532173446),(80,990912328974418034),(82,428),(83,83566574952471),(85,963870386419859479),(89,13577839549734522953785),(90,126458267099287),(93,968387733029593223),(94,7932924208294592069678),(96,1657382943901212704),(97,986336149297684502),(100,1053968770467184672),(101,13578388963600093536288),(102,8338914727844826472562),(106,8486470661088258187378),(108,571994494476137782681170321489),(112,842273197487636595),(113,12684034080),(114,35893496777464856511355678580290945158),(115,963870377963151374),(116,432),(117,819741999438757918),(118,968390482211733654),(122,102814740168737),(123,69823362131476081516896302),(126,7932924188501302198318),(129,963870377963151386),(130,8486466144289860010016),(131,579425761341856577560853463086),(132,598048),(133,5301985312),(134,4243210554148806836256),(139,1040432129304018990),(141,846779546632380530),(150,8486321991716576870432),(151,65893393987035604224016527),(153,53194765430097064021450774),(154,175925618925600),(155,3394471143134466383898),(158,963884132261617799),(159,571990564692568857784808226848),(160,121508719763608),(161,544750443698991235197847158899),(166,7637672709877845344390),(168,1288047087694594062),(169,130872344544542949781004310),(170,1288046537603203086),(171,512550097373900261895577010204),(172,8080642294766793973914),(179,454635022699853474362992331953512194326600),(180,824246153520562329),(181,8744810645413869043827),(183,10470228001),(185,8523413677836461826094),(189,13825138720),(190,222104838832168),(197,12987566294214842638368),(201,127008760848519),(203,66194370739048437453832234),(206,8670811988390463815726),(207,92919940833326),(208,127004935774254),(211,127004801294382),(212,102815813951534),(213,103915459821614),(216,8080642292017880162350),(218,113260301500449),(219,93469830922286),(220,71032915284523648157630511),(221,175925887426592),(222,113811735502881),(223,127006882013353),(226,1040455773166624883),(227,968387731620216967),(232,8523364134390055624818),(233,1058466323385409650),(237,927843781712404512),(238,1062978718233223214),(240,3416435),(241,68613440138141325228826670),(244,100065759068192),(245,8486326530504804843567),(246,120410617389210),(247,8670816494190054449266),(248,6899902023371278147630),(249,1058472918575366190),(253,846779546095403054),(254,101716235460654),(255,932345739991900206),(258,8006855318471955243054),(259,71032730812578761746235438),(260,1058472918575571058),(261,175925887434799),(263,453139555655469755976649883694),(265,7785349176),(266,193520221216800),(270,824256598612434990),(271,8338910223695779127410),(272,704545),(273,6936818029517639565358),(276,166029410254886),(278,25840670990350),(279,11142887365097552207910),(280,109412029908202684592807978),(281,97318255845422),(282,97317987409966),(283,842270998464127022),(284,846779545893888046),(285,716158662683476102),(286,13824811040),(287,871537293634213799400705351703),(288,842274846687969326),(290,8080516174183534911534),(295,71032730817071915744944174),(299,932338592696590382),(300,1053936882281472047),(301,8670987648569691291695),(302,8486344547652093501487),(304,6936818037214422122542),(305,8633918497493259206703),(306,1040455771018821678),(307,571994192503022838055887429655),(308,8080516178031825469574),(309,418874351858098205),(310,100617462112370),(312,1040455773166034990),(313,1044962121572474926),(315,102816619585650),(316,100617327632498),(317,1035937326977835055),(318,8486470661088258187311),(319,819754100241612915),(320,837768498751094899),(321,14315155332543531278408),(322,127008761372879),(325,121509928059022),(326,1058449279075696686),(329,115461137539186),(330,114363102224523),(331,5906235424),(332,842272097036230702),(333,932333094467485742),(334,927827290380279867),(336,120410953392282),(339,127007485648942),(340,1062978719843835950),(342,6899906540715874902062),(344,1396146124410372118),(345,14361747488),(346,1040445324785672238),(347,708172733762614003680923615263),(348,1040449724912812182),(349,269898132273184108093777444874),(350,1044962122310950958),(355,8080516178031087247406),(356,8670902060382340440110),(357,12215058489),(359,932338592495321134),(360,118210050646062),(362,409868250168680467),(364,1040455770146414638),(367,842273746303639598),(369,70729023383936185790447662),(370,6936818044912748806259),(374,8486434621845811585070),(375,842260551627268142),(376,61484056442545548688442607980019204146),(377,8523220006007638736942),(379,932341891030114350),(380,8523238035801391841326),(382,65894464024291018871464051),(385,842273744961290286),(389,842259450974584878),(396,1040455769877757998),(401,1040455772629164078),(402,6936818031165765992494),(403,6936818029516498550830),(405,2213825479221526577166),(406,1040424983082360878),(408,8633913987296629211182),(409,968387730009669767),(411,289712426678033318798936170518),(414,175925887434784),(415,175925887369248),(416,175925618933792),(417,8523220008206661992494),(418,720663361621123118),(423,1523870),(425,1058448727105191982),(428,98531328466168114862940166),(429,6125540258509114407266810746757162),(431,8671010166018608849031),(434,517964540790104090),(435,8338761585115591278706),(437,96767157788718),(440,134156257820765),(445,202323964821552),(446,127008760717358),(448,34760380859587575962779680),(449,87420973473838),(451,226504764424224),(452,11806758473766678151200),(453,175934074748960),(454,6174736416),(455,66195625441946408410243206),(457,1908873),(458,4243161012903637942303),(460,8671010164368804864142),(466,3758481440),(468,819741999505866782),(469,3246987262537337356310),(470,413),(473,6174736463),(475,1035941170838700064),(478,193519952724000),(479,579422134970316159343226077299),(480,5369094176),(481,113260167397464),(489,981897974370271261),(490,420),(491,416),(492,424),(493,17594266632214),(502,6174670880),(503,819741999438757902),(510,470998320466051795553780915749505871372314),(514,1712334),(515,193520221151264),(518,6936809416135599331503817682403334),(520,4026925088),(521,12765628834200219279389),(524,963870379573952544),(526,517972787932512298),(527,202317388120111),(528,117112149532786),(530,968387729405624455),(534,981902925864427635),(536,6125540256393235927987932551790632),(537,6980042808),(538,6125540257300004097690147737665578),(542,1058448728715944075),(544,8043748803868984664179),(545,8486321991716643979296),(546,1103500118286581875),(547,12214198304),(548,468418345470132256),(549,481941791085092943),(550,5906227232),(551,391843406298734618),(554,5906038816),(557,1540340479873966102),(564,3758489632),(569,222657078026316),(570,48933636538400),(572,15503843417),(578,58830449360938),(583,1017933926738837618),(589,12214304800),(590,8782565635006407011434389515264029),(595,1058472918306930734),(600,819702963084976154),(607,4026990624),(609,11806970149549589790752),(610,1058448729051603058),(614,6979977264),(617,12765628834750780792858),(619,3800421136337515970574),(620,10551929453568162258958),(621,355810211233259542),(626,5838921760),(633,129208120270962),(635,15436898419),(636,15705333875),(645,1612351895698726950),(656,1040455771018674311),(657,127008761127078),(661,747786514412194790885234630746),(668,130305953980587),(677,13429720619805338624043),(679,409875948562219040),(680,100616522227758),(689,950359589014364275),(702,134154512908402),(709,16443416690),(726,121508585685146),(731,100615985488010),(734,2877899250978160459782),(736,87971601735822),(739,1099007517198532722),(740,224853617901608),(746,120409074057373),(750,124255217016946),(752,11142315338119512449038),(758,3514655),(759,3547423),(769,842266599142613106),(772,134150553231474),(775,3547439),(781,3691380768),(783,3547447),(786,932345738918355079),(788,16443400371),(791,1245217),(793,3547457),(799,224306009833544),(803,1044962120431624238),(806,10551929453568162258970),(808,396364600662482975),(812,3514703),(818,3514711),(819,10551893420373096783894),(823,3514715),(829,1441184320109936669),(834,126454441230369),(835,3449191),(836,3481959),(837,3416427),(838,3481963),(839,120410080764061),(847,7932942225441410867314),(850,3449203),(856,113812808974422),(858,842271545871089778),(861,14094090329),(862,8338910223695174844530),(865,396360202615783438),(869,100615985512481),(882,124257364500594),(883,418874351254118429),(884,968374537144442910),(885,968374535870169230),(887,8523224525001234464906),(890,824256598410469415),(894,8634058125027579355278),(911,7018293144695921463842028973703194),(940,93469629595694),(948,4026916896),(953,126454038577241),(958,102815075917981),(960,130872972157180921396854798),(963,3383599),(967,846779546565165170),(975,102816283861146),(980,100066161795102),(982,3514721),(985,102814874558598),(986,968361341596409902),(987,3099395317540793450536),(989,120410416455834),(993,1666447868322136114),(994,120407194820742),(999,7896026205551691227270),(1002,117659958714422),(1005,932347937941610635),(1007,213310893555784),(1009,8523413677836462268531),(1013,8634098644228005576842),(1014,842267148361449518),(1016,102815008776326),(1022,8633913987295756763182),(1029,264947279253169698028885966876),(1032,127005875298350),(1033,581900130816564151433211117614),(1035,8633787858466026315806),(1036,116560246309013),(1039,113260301525022),(1041,1745105),(1044,8634058125027579117706),(1047,8634062630277010899082),(1048,6936818045460759527558),(1049,932332544376094859),(1052,226504563097632),(1054,102816753819802),(1059,842273746773524594),(1063,932338592495231022),(1064,1058448726903808046),(1065,932332544376094855),(1066,1058472919313989746),(1067,6899902032168378056819),(1069,129207784136843),(1073,2351151),(1075,1040455771018895529),(1076,990912328639144083),(1078,8707854111269780349043),(1080,109411771653779054783848495),(1081,1103481976277581939),(1084,113810124955694),(1086,8486470663288824971398),(1087,1040449725315760270),(1093,1482929),(1094,1585386926071545888),(1099,118761685377159),(1102,977398780709625990),(1112,1017931725836279922),(1115,124807925784691),(1117,9003029041347177382002),(1118,100617193595030),(1119,183623744012302),(1121,986391685037965471),(1125,1040449725517127830),(1126,945869733147590762),(1127,114363102093451),(1131,202317388120143),(1132,8670811988389457387634),(1133,193519348686880),(1139,13208386729563971575887),(1145,2878029870760718360582),(1146,481917599077490714),(1147,196819494387782),(1149,119857371365409),(1150,1058448728715903022),(1158,98416425255046),(1161,842273747176341672),(1164,990912328102273183),(1171,14832697501),(1172,124259244089458),(1173,1040428282355720238),(1174,3691372576),(1176,70730241089747271422132338),(1177,8523233532200489115763),(1178,972895730301067417),(1182,968374537145081902),(1188,128104447197230),(1191,119860592590929),(1192,842273745968218226),(1193,118207768879242),(1194,828762947421692051),(1196,119857237147681),(1199,842274297670320242),(1200,12685107368),(1209,6789226065277897228334),(1212,842273747645841542),(1213,842273747646120104),(1214,792727003308638254),(1215,3408030),(1216,846779546565034098),(1219,12214206496),(1220,1062970472500002995),(1222,1058448727910498350),(1224,120409073868934),(1225,1058460275534053515),(1234,1040455772629557383),(1235,986407080079450226),(1238,1040449725315375251),(1240,15680786407223726563342),(1245,1099002568590942322),(1246,10552357343914965073951),(1247,824246703410585742),(1248,842273745229897842),(1249,15638143153),(1255,6973711533054328791094),(1258,102816485294234),(1259,224854222004281),(1260,120409073991837),(1263,986375739837407374),(1265,113259898847289),(1272,1058449279075876910),(1273,103366643761299),(1275,972895730300936330),(1277,7785363769252576936051),(1291,1044962121573064870),(1293,113260301246479),(1295,720663361822449710),(1300,17531121683048928624328710),(1301,986391134678106271),(1305,896319142465953906),(1308,87420772081710),(1312,8523413693231168536710),(1313,8523287577596651708530),(1315,986406525491798130),(1319,995415378779332754),(1321,102815948431406),(1335,1058448728111824942),(1336,202317387923503),(1338,8634112154473641828406),(1340,886435798775263908915116195919),(1351,11141234737),(1352,15638143144),(1353,13355929156955920621615),(1357,14362542169),(1358,86871619870750),(1366,8634058125027780444298),(1369,1294369),(1375,824246703410618515),(1377,4746653365566915461945481910894726),(1378,96768432914478),(1380,127008760987814),(1384,936862532618076299),(1390,113809051148334),(1391,824246153319178382),(1392,13355924648408021327914),(1394,8043492070650799120522),(1395,6715326496793754263686),(1396,1040432681274703918),(1397,927828395059961990),(1400,103366643605651),(1403,65893947393870761792094364),(1404,206715971493944),(1414,101167351849095),(1422,102816485359770),(1436,118761685672083),(1449,8523413693231168536719),(1456,1751930493697449994),(1473,13873626945170107203636),(1476,100066027577372),(1478,129205167022126),(1479,96768164479022),(1482,96768433111086),(1485,842268248410013742),(1488,1687633),(1489,102816485367922),(1490,1040432130646196270),(1493,1491001),(1509,1277985),(1511,113261912113209),(1520,10604478497),(1523,10604445729),(1536,986376289995833478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ed4367848308a9 0xb3433d86d10566 0xd3c36c83ad0c56 0x16c1e14035925a) (w 0x1af425784770a0e 0x43c12a86d112b2 0x69c60080090562 0x28c07d8331030e)) (q (w 0x1742e0816102be 0x59401880151566 0x3a430f82210042 0x1c01a80a50cde) (w 0x21c440585308097 0x2c402b405983be 0x155419b87df0bc2 0x146c21f80590a8e))) (q (q (w 0x3a430784330426 0xaea02bc3d70d16 0x151c01c8473081a 0x2a4c299851b06b2) (w 0x192435584ef1706 0x1abc2e4817d0d06 0xf5c34580a50cca 0x63c0c482490bc2)) (q (w 0x3a430781df0452 0xb341058311061e 0xeca02cc3ad0c56 0xc4c02c847700ae) (w 0x88427d82cd0416 0x12c37183ad0c56 0xd401880150db2 0x277c0374007800e)))) (q (q (q (w 0x1b5a00ac879005e 0xd604b8031800e 0x15440ff820f109d 0xb2401f8003000a) (w 0xd4003834f0dae 0xc41648116806b 0x12e01a834f10f2 0xe0416580150e5d)) (q (w 0x1c4436e87d50832 0x12c27c8173038a 0x13ec00783e3000e 0x129c36b4015806a) (w 0x18c43d683bc8097 0x27c0a3830d067e 0x5e4145888b1046 0xa6c1218a9b07f2))) (q (q (w 0x36c0638041052a 0x1ff41988107171e 0x20441a18117174a 0x12c1a788790062) (w 0x560038035002a 0x2acc02e82c902c1 0xcc414d404182ca 0x20440208ab300ba)) (q (w 0x540b286d7006a 0x2b0c4144015800e 0x1060de803e806b 0xe941d686970131) (w 0x3e007871b0ed2 0x5d41d280b30ed1 0x214c09881610097 0xfc002800301ae))))) (q (q (q (q (w 0x13dc12d83ad0d2e 0xc400a8527001e 0x149c007803f00d6 0x7aa02bc0150062) (w 0x16600480d104f2 0x1b7202dc03f0061 0x3c06b8333002e 0x54293803100b6)) (q (w 0x5c0258130802f 0x214c0b08003000a 0x16c06b83ad0d2e 0xc400a8527001e) (w 0x1ac0328058802f 0x540078057002e 0xc402080310a4e 0x1a5c0608756801f))) (q (q (w 0x1bd41144017875a 0x23d412a804b874a 0x3c00b86d903be 0x3ec00a80e90c1e) (w 0x16c01880d710a6 0x3e0188041069e 0x107c26683cd0a95 0x1a4c276856b0b26)) (q (w 0x10c42e482eb0d06 0xb5c34b860f0d4a 0x3a41ea830f0622 0x9243b483a5075a) (w 0xe94307835a802f 0x10612480e90ed2 0x540038527002d 0x5e36c800f09f6)))) (q (q (q (w 0x1084004885b1065 0xb42e388bb0036 0x13cc0dc89a5050a 0xd3c0078527002a) (w 0x8ba00bc031002e 0x61c3e28adf0c1e 0x54564800901d2 0xd3c27c87e31266)) (q (w 0xc400b802f001e 0x183c1c0852a805b 0xa1456480e90dba 0x13e43f184fb07c6) (w 0x11e40168031002e 0x36414b402d801e 0xd3c016802f0086 0x18fa016c00f08f2))) (q (q (w 0x153c3b484ab13ae 0xa5c1e587530212 0x15c0ef804080af 0x5400386d90086) (w 0x11e4016801709f6 0x28c22d400f801e 0x560328ad107ea 0x18945e58abf0299)) (q (w 0xd3c00786d702ca 0x1b0c09f400f800e 0x119c236846f069a 0x204408b89fb00a2) (w 0x5e007808f01b6 0xb636e800f02f5 0x5e1a78031002e 0x11bc1db850b0131)))))) (q (q (q (q (q (w 0x1a1c3b4827b08d6 0x61c1d6869707aa 0x36c1d282c50582 0x76c1ff829c8083) (w 0x104377810f0782 0x1bac4aa82810302 0xb14374878100a2 0x52c1d2876901d2)) (q (w 0xd3c01880db001e 0x5e01680170492 0x36c02882490f01 0xfc51c80fc805b) (w 0x45c03182e28083 0x10425388110686 0xd3c00b803101b6 0x10e1c181168083))) (q (q (w 0x25cc161826d0135 0x142a880d71472 0xc41a7803f0006 0x11344f14057802e) (w 0x2a3c063847708d2 0x1b741718063022e 0xd3c1a188110082 0x5c02b8031094e)) (q (w 0x3c11e4017801e 0x35c1a24017802e 0x17412484d68063 0x1b845d089bf00a2) (w 0x59400786db0c5e 0x1c00b86d70442 0xfe4538400f869e 0x21544d840418a8a)))) (q (q (q (w 0x6b4011824907b2 0x2402180511266 0x5a408780c7137e 0x5945e5862f157e) (w 0xd3c00380170dae 0x3e1748007801e 0x2f3c46b85970899 0xeb431586970102)) (q (w 0x15142a183b5000e 0x13dc4ec8be10552 0x62a00bc007171a 0x32c5e7404383a6) (w 0x27645f080810086 0x19d43158b8d0a4e 0x10e00383ad0d2e 0x2f8439882cd0101))) (q (q (w 0x5c5c689d90086 0x5e00383ad0c56 0x90c1d6869706f5 0x150c2a28b95076a) (w 0x2e3427b82a9049e 0x2582021c007002e 0x5c021878f033a 0x16c200bc007171a)) (q (w 0x7b43dd862902d6 0x47419085d50982 0x6c2354043800e 0x12a41c6846f08ca) (w 0x12fc186830710da 0xa840ac80250596 0x126a00dc0070f76 0x12a410a4025861a))))) (q (q (q (q (w 0x1c049886900af 0x21cc02b85b080b3 0x1c18386dd00b2 0x1eec0b5801b004a) (w 0x6e00383ad0cea 0x2ec1b5824303d1 0x9656e84250362 0x1ccc05788f30839)) (q (w 0x19340a883db0e62 0x2c01286dd01d6 0x6c07d81290012 0x17bc0ea83e30352) (w 0x6e003801701d2 0x6ec46d826b080d 0x2622012c7430c36 0x175426081ed0a72))) (q (q (w 0x1c08e83210d1e 0x9542d684a480af 0x1c2428197072e 0x29d4275802480b3) (w 0xeb433a862b00b2 0x1c5404683da80b3 0x2a3a02dc0070e56 0xffc23784cd112e)) (q (w 0x142c0c3805b089a 0x1861ec86890a26 0x18402d88e70db9 0x16e1ec86890a16) (w 0x2402d80250e61 0x16407d83010252 0x7541d686750c56 0x32400380570da2)))) (q (q (q (w 0x1c0d480170036 0x2f8402180568037 0xe2200dc0170036 0x2f841d6862b1756) (w 0x1b9c1c34025800e 0x10e1d6810905a6 0x1c00d89d90049 0x15e13780068037)) (q (w 0x1a02ccba3000d 0x7dc003405b8636 0x19e5c6800680c3 0x1a035c6b5000d) (w 0x4a4003406f8256 0x1fe08e800680fb 0x1a046c127000d 0xc04003408f8246))) (q (q (w 0x26608c8006812f 0x1a04fc111000d 0x45400340a9823e 0x2c61828006815f) (w 0x1a059c309000d 0xc8400340b9860e 0x2fe13b80068177 0x1a060ca53000d)) (q (w 0x9d400340c58352 0x34617d8006819f 0x1a069c31f000d 0xbfc00340d9863a) (w 0x3ce3f8800681bf 0x1a07ec8d9000d 0x7740034101908e 0x43e0f18006820f))))))) (q (q (q (q (q (q (w 0x1a088c9cf000d 0x27cc00341138c06 0x45e0f88006822b 0x1a08cc00f1451) (w 0x81c003411d83f6 0x4864c68006823f 0x1a091cb9b000d 0x88c0034125907a)) (q (w 0x4a64bd8006824f 0x1a095caf7000d 0x257c00341318f1e 0x4fe11b80068273) (w 0x1a0a2cb1d000d 0x8e4003414983de 0x53e1208006829b 0x1a0acc245000d))) (q (q (w 0x2584003415b9322 0x5a63d9800682c3 0x1a0b8c25d000d 0xc9400341739062) (w 0x5e61c4800682eb 0x1a0bec261000d 0xb94003417f84c6 0x62e40980068313)) (q (w 0x1a0c6c28d000d 0x23f4003418f887a 0x65614c80068323 0x1a0ccc919000d) (w 0x27c4003419b8552 0x6be4c080068353 0x1a0d8ca6f000d 0x20400341b395e2)))) (q (q (q (w 0x6e615680068103 0x1a0b5c16b000d 0x1754003407180e2 0x7361638006837b) (w 0x1a0e7c00f0939 0x215c00341d392a2 0x766461800683af 0x1a0edc9c1000d)) (q (w 0x38400341dd9466 0x77e521800681c3 0x1a097c12f000d 0x67400341e39162) (w 0x7961048006833b 0x1a0f3c2ed000d 0x9a400341e985de 0x7b616f800683d7))) (q (q (w 0x1a0f7c21f000d 0x2144003413d827a 0x7d634f800683e3 0x1a0fbc6e5000d) (w 0x275400341f985f2 0x7fe262800683f7 0x1a103c303000d 0x28ac00342098efa)) (q (w 0x83e1c780068417 0x1a07ac0f5000d 0x1fb400342138616 0x50e0a18006843f) (w 0x1a111c327000d 0x254003422585a2 0x89e3ed8006812b 0x1a07bc0f7000d))))) (q (q (q (q (w 0x25e400341f383e6 0x8be1a980068457 0x1a11bc2b7000d 0x46c00342399226) (w 0x1e3cf80068237 0x612007c00f0025 0x80c2084013836e 0x4a0dbc1190402)) (q (w 0x144091c1fb0246 0x80632684d901f6 0x28201bc0370231 0x30a050c9bb0b4a) (w 0x1b7408280c3816e 0x193408240a18142 0x3ec04b848f0dba 0x3a42f784f50142))) (q (q (w 0x28600b801b0da6 0x41624780971261 0x1b7436b80c301d5 0x1ac10289a68187) (w 0x466017848f1252 0x17bc07582010259 0x13d408c86dd01d2 0x286050801b002e)) (q (w 0x443a18bcf15f1 0x16041d686750d5e 0x30c27a80cd1376 0x46050801b002e) (w 0x6e36e84b10da5 0x71a008cab30021 0xfc050c13d15ba 0x13ac3b983b68187)))) (q (q (q (w 0x954094856f05ba 0x24f406e840b0582 0x31406083bf105e 0x1a9401f8551000a) (w 0xf6c36940cd87aa 0x3ec04b82c30146 0xfc2a880c9019a 0x87454d8296819b)) (q (w 0x2fc082811987fe 0x13d401f80cd00e2 0x4400b80c3018a 0xbc05081ea819b) (w 0xb0416284be805f 0x2cc1df830d016a 0x1440a886d28143 0xd02082c0e90bde))) (q (q (w 0x18ac08280470486 0x2c343ac4047875a 0x28407d8047058a 0xfc00180050aa2) (w 0x123c08c803e808f 0xbc0238071017e 0x5c00884f5019a 0x2860828758808f)) (q (w 0xba066c1bd17c1 0x239c0cb81b503aa 0x33412a80bf09d6 0x1a245f0807f0dc6) (w 0x11c342822107b2 0x4ca008c0170022 0x16c0c24017816e 0x6342d5819a805f)))))) (q (q (q (q (q (w 0xc341c5404789ee 0x33607486330172 0x5ac1ef81471119 0x19d41c684a90b62) (w 0x2ce4222846f075a 0x34402b890d010a 0x440238117019a 0x26f40754105843e)) (q (w 0x45c08286dd006a 0x4402380e90bde 0x4160148828806b 0xd208ccadd05ee) (w 0x11c08b81191566 0x90c4c340358022 0x50a096c0350253 0x5945f080bb124e))) (q (q (w 0xd41198aad025a 0xd60088047022e 0xd405980bb0049 0xffc0218406804b) (w 0x2ec19e8b89179e 0x19d40748633061a 0x5c0754035875a 0x21f400bc6dd0dae)) (q (w 0x95410f81270126 0x10e01280350172 0x2e3c01482fd13ed 0x10c00b8005085a) (w 0x45c01a80b904aa 0xe1a00bc011004a 0x90c1a08bcf07fe 0x3a41d68633002e)))) (q (q (q (w 0x8c447d4017804a 0x5c37181b50d0a 0x47c1ec868d03aa 0x4408b84f7004a) (w 0x2ec5f08034802f 0x5e01280170166 0x1c0408880ff026d 0x2ec0dd86d30e5e)) (q (w 0x960748633061a 0x1b7423b86510885 0x20a4369834d06d2 0x79c012822315ba) (w 0x5c559801100ce 0x34c0cf8184806b 0x7ec0598009059e 0x5c0f380350226))) (q (q (w 0x1b6c11f8152806b 0x1b4c5d586d70dbe 0x67c1d6867501d2 0x424012822302fa) (w 0x5e01a80170022 0x6d4342844b11f5 0x4400b82210dc6 0x9200bc067006a)) (q (w 0x2cc00880bb17c2 0x24435d4017802e 0x4640b4821f15ca 0xb3430d84550486) (w 0xca01ac06703ce 0xf6c47b800d069a 0x1cc43978a7502a2 0x1a2407485ef0e22))))) (q (q (q (q (w 0x19c07d803507b2 0x87a019c0170022 0x110a01ac1e300da 0xd436e8477016e) (w 0x19c27a83db0146 0x1b744a980348087 0x10c1d480eb153a 0x5c27a81e701f6)) (q (w 0x1bf2019c03300ce 0x19440aa834d00a2 0xec23b8067016e 0x17bc01982210dae) (w 0x5c07d801101d2 0x6a444581888067 0x8d40824035804a 0x45408e82cf0012))) (q (q (w 0x4401a81e7004a 0x11d414b40358066 0x2b7401483f507f2 0x454121806b059e) (w 0x79c01281a90162 0xa601980350022 0x1ac1678add0209 0x9401dc0b1022a)) (q (w 0x79c00880350052 0xdc2014cab30066 0x155c2cd83ed0b02 0x15141d686af0aaa) (w 0x47a019c61b059a 0x186c388403590b6 0xb3406587308087 0x18cc2938081179e)))) (q (q (q (w 0xeb434b867501d2 0xa0c2de40478052 0x115401c847f16c2 0xcc16680ad0a62) (w 0x3408483d90d1a 0xe412580368073 0x1b5c006861b015a 0x3a42f783db02a2)) (q (w 0xcc289855a806f 0xdc388871b103e 0xeb434b80c9004a 0x5c07d80470052) (w 0x5a200bcab30022 0xfa012cae503e2 0x13dc061811f0006 0x4c2001c0170022))) (q (q (w 0x19c001819d02c2 0x30c00b4003802e 0x11bc12a82f08053 0x13ac28980b5127a) (w 0x1d043a88a79089a 0xf5435283d90d12 0x2d40434033807e 0x1cfc23b8394806f)) (q (w 0xf416a81b68073 0xdc01c839d0462 0x17bc27588f7069a 0x1a24052865901d2) (w 0x2c00283d90d1a 0x11dc0b3400b807e 0xedc1ce840707fe 0x19d4084800b0e86)))))))) (q (q (q (q (q (q (q (w 0xcc1d680a50cb2 0x1c5c12a893c8017 0x1c5440b88e7001e 0x324019800b0e36) (w 0x2e01f83d90d12 0x1b8c34288e70369 0xf64344800b0442 0xa400180170022)) (q (w 0x35410380088017 0x2fc0f783e3127a 0xc27a800b00e2 0x532001c0170022) (w 0x1b5a005c18501a6 0xc11286dd09ca 0x462578364801f 0x3d200bc4af09a5))) (q (q (w 0x1740b7815f143e 0xc00781650412 0xc0e6803e801f 0x28e40b14029801e) (w 0x1c1a019c03f01ae 0x1d343a4873f002e 0x1d040088704802f 0x19bc00b806907fe)) (q (w 0x15440808121014a 0x2a400480d71472 0xcc07d809f011e 0x8aa008c0c3044a) (w 0x8bc0c88a3900c6 0xc0148010802f 0x3cc0af4011801e 0x440b2805d0062)))) (q (q (q (w 0xfba001c003001e 0x7ec0c2400f80a2 0xa602c81448023 0xc60e481c31729) (w 0x482019caeb0361 0x2f9a00ec019003a 0x3640a7803781e2 0x2f8201cc1650276)) (q (w 0x39c369403d80fe 0xf6a02ec051008f 0x2942f68151001a 0x18e191821e801b) (w 0x13e4001837d043d 0x3340038be080db 0x13e40318002800f 0x17418c406380ce))) (q (q (w 0x68403384f9038a 0x18c0608057030a 0x1b202ec003000e 0x22fc5e7406380ce) (w 0x1441a6846f0866 0xc642878b390a22 0x6140d08a41057a 0xc031800500ae)) (q (w 0x29432c84f90182 0x2acc003805d00ce 0xdb40df836a800b 0x1a436e405783a2) (w 0x15c559805d9742 0x14035817d054e 0x1c00180c501a2 0x3c4055832a800b))))) (q (q (q (q (w 0x15e36e80eb02ee 0xc412180731196 0x2ec005892b03fa 0xc3411780510006) (w 0x2140fd8563031a 0x1c00281d70116 0x1b74007812280c7 0x13e40028003038a)) (q (w 0x384008400f80c6 0x1cc3ac4011800a 0x440c081a104fe 0x140038003001e) (w 0x2140458036801f 0x6040fe803104fe 0x1c00781650022 0x34c059400f800a))) (q (q (w 0x4a44954011800a 0x1c02c8011030a 0x460028003001e 0x2f9c011889d01c9) (w 0x7f401882cf037e 0x3640c281a11256 0x440b2802117c2 0x44c02c80b30246)) (q (w 0xc0038005001e 0x1cbc3ea8380800b 0xf8c27d86dd089e 0x1e36984f9038a) (w 0xc8c10f807d01f6 0xc002806709f2 0x46138801a801f 0x3ec001807d043e)))) (q (q (q (w 0xde033800509f2 0x1b44233846f07a5 0x22405780598122 0x140018271043e) (w 0xdc033800f09f2 0x1b741fe871e80c7 0x17b4337803700c6 0x1407d800f014a)) (q (w 0x2bc5f0400f80ce 0x13e40018323043e 0x5b438f403780ce 0x19bc11080fb007a) (w 0x140078037014a 0x16f40a8400f80ce 0x12142f682670746 0x3ac052800d07b6))) (q (q (w 0x13a436e83e3119a 0x1f44d685dd0122 0x3ec153821f00ee 0x3c002809703aa) (w 0x2524548400d8006 0xde4d38a4704e6 0x3a407582cd039d 0x87c01b86dd0dae)) (q (w 0x1403f807d0da2 0xaa01bc00f0006 0x17b4051815100a2 0xe4c36980a507b6) (w 0xae0d3827306da 0x87c0ba808900b1 0x1406f80fb0056 0xdc0078003001a)))))) (q (q (q (q (q (w 0x3600280fb0036 0xc153817517c1 0x2b8427486bc8057 0x1b8c47d81b5015e) (w 0xf64346802117c2 0x25c06f81d50056 0x3c0068005007a 0x20c02b400d80ce)) (q (w 0x7f401880090486 0x61402880451256 0x5a4186805b0026 0xad400287cf01c2) (w 0xfda007c00d0006 0x4bc09582cf116e 0x3a010c18b022a 0x68449581cb142e))) (q (q (w 0x84070805b030a 0xc15a815b02d2 0x12007c00d000a 0x6fc292402182b6) (w 0x7c40d382b90c8e 0x69c3ac80230036 0x3ec00181590042 0x11b200dc00d000a)) (q (w 0x25fc05181e10f86 0x8dc36b402187b6 0x17b402180210dba 0x95409088b7014a) (w 0x6a4058812f0486 0xd427480fb02c2 0x3c01981690036 0x11b2007c005001a)))) (q (q (q (w 0x11a010c0890122 0x69c3ac805106be 0x34001801b001e 0x1bc0088008801f) (w 0x1407d800300fa 0x1c008c00f09f2 0xc00280fb001e 0xf4c4a78474800f)) (q (w 0x2943378bcf0826 0x2404c86d102f2 0x90c02d84c3022a 0x9c456282d9030a) (w 0xff40a886dd00a2 0x19bc2f684f901f6 0xc0748633014a 0x1ea40bc401b81c2))) (q (q (w 0x4400680050036 0x3c00380e90c66 0x3e017811c800f 0x622008c16917c1) (w 0x9400e888b0072 0x2bc04c816912fa 0x340028be100fe 0xdf4008401b800e)) (q (w 0x14001801b09f2 0x60c0054007800e 0xc495897d001e 0x11dc05583aa8017) (w 0x1f3c09f8819013a 0xb841fc88230dba 0x95c467887f0026 0xad407d804d008a))))) (q (q (q (q (w 0x15f2007c1770da6 0x2401d80910b4e 0x2c445800f00d6 0x3415a815b02d2) (w 0x14001800703e6 0x1b4c01081028017 0x2e544be85dd0a0e 0x3ec0018007001a)) (q (w 0x121c232400f800a 0x3b41a58ae706c6 0xf842d886290b16 0x86402e840500ea) (w 0x6ac09580b10436 0x222c3ac81a1030a 0x5a40058aeb001e 0x1c002800302b6))) (q (q (w 0x69c0504007801a 0x3400280fb000e 0x270c07c40078006 0x222c0df850d05c2) (w 0x7c011801917ce 0x5a44be81a70eb2 0x1c0b28be1015e 0x160068003000a)) (q (w 0x994291886715d1 0x16ac08340079022 0x22f4586890d0092 0x2cc10b8185029e) (w 0x19c0fc8b951116 0x204400384f90242 0x1122005c003000a 0x2acc5d0850d0a22)))) (q (q (q (w 0x2bac1608023058a 0x33c167800b0372 0x4845ca81f90486 0x1c40884f900ce) (w 0x1822003c003000a 0x26c0ed80090b4e 0x4e408081af024a 0x11a2005c0c51022)) (q (w 0x14941a3842b007a 0x2a3c0ef850d0526 0x240ed81dd0136 0x31405e800b05e6) (w 0x2fc09c81f9058a 0xc0028811000e 0x43c01381be800b 0x1e51c837d02c6))) (q (q (w 0x1406080950425 0x2f2c24d400b8006 0x1c111830d0016 0xc0608095030a) (w 0x38407b4007800a 0x140018007044a 0x44c0ca80088017 0xc003832d0016)) (q (w 0x2540144007800a 0x1400180070306 0xc0608054800f 0x2e00280a9011e) (w 0x9c1a2816502f5 0x43c36e8185037e 0xcb4153837d1472 0x2c04780a90012))))))) (q (q (q (q (q (w 0x141128003000e 0x28e41be810f1116 0x23c0548009065a 0x1e0028003000e) (w 0x5c43c84f916a5 0x3dc060800b174a 0x1c4088005044a 0x7a4004400b8006)) (q (w 0x2c1a1810103da 0xc00280071022 0x1e2002c4470007 0x1b4c00182491436) (w 0x2e1168002800f 0x85418b84b30f6d 0x55c16b81091072 0xa2405287ad075a))) (q (q (w 0x8ac0d982be801b 0x1042a0400f8012 0x3c1dc80611326 0xe943b482c5061a) (w 0x4f41d686970006 0x1400580510732 0x8345384011800e 0x75414a843507f2)) (q (w 0x2009c2890492 0x3c00980b301f6 0x924162830d001a 0xa8c36e83a50ed2) (w 0x183c1d6869707c6 0xc029805101d2 0x13e40e289a50016 0x14003801109f6)))) (q (q (q (w 0x240d9804a8003 0x1da418680b103aa 0xfa005c22b0006 0x1092000c0050002) (w 0x4f406e822d00a2 0x1400380030002 0x1baa000cab30da6 0x360748007805a)) (q (w 0x3e0b282091795 0x83c00540118002 0x3a43b4860f061a 0x2e00280010006) (w 0x42c3a0810d0e7d 0xc006803f09f6 0x2e00580050002 0xc3b4830d02e5))) (q (q (w 0xfd400a86b0801b 0xa5c01f83f909f6 0x20cc03280c71536 0x3a43328007001a) (w 0x140058003014a 0x1e0407440078002 0x35c0b1824900a2 0x140008003000e)) (q (w 0x2e11e8002800f 0x2400584410279 0x1c047808d0152 0x60088001000a) (w 0x7c5e5823b0c5d 0x594113815d02be 0x240c98520800f 0x427981e503ee))))) (q (q (q (q (w 0x28c07d81d28017 0x1c4001866702a2 0x1c4001805f0002 0x29c26d400d8002) (w 0x2f9c00186d70db6 0x3436940118da6 0x445f380a50bda 0x2342db81d28023)) (q (w 0x18bc1d240138002 0x57a00ac0030596 0x13c12c81990282 0x82c0ec80fd0422) (w 0x44001808d0026 0x4e0008015017e 0x8e43c381d50451 0x4d40c381a30c56))) (q (q (w 0x1ba413e80090202 0x63c0a5800301b6 0x2c00081ff017e 0x14dc52785b0802f) (w 0x8e40b0829f0526 0xafc0b881a305ce 0x7bc2db803f0202 0x63c0ff800b002e)) (q (w 0x5405f80110006 0xd9a005c0130002 0xafc05487eb0382 0x7d406d817f0202) (w 0x5405f80110006 0x6940b040178002 0xe9416281390236 0x2c00b81ef09ea)))) (q (q (q (w 0x4c00080150006 0x5bc04f86ca8017 0x2e00a80110016 0x1c400182cb0749) (w 0x46000800b07c6 0x27c0b7401397ce 0x2c0098011000e 0x14431800c800f)) (q (w 0xe55986d30006 0x16001800f0009 0x7bc27a80e30291 0x26fc5e580ef126a) (w 0x6140ed81dd035a 0x2a416282dd0012 0x1ec047808d013e 0x31c08081d3057e))) (w 0x40018005017e 0xe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h8 h55 h59 h61 h72 h95 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u32 := (R (R (R Z3903 u8 8) u72 72) u96 96)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u56 := (R (R (R Z3914 u8 8) u72 72) u120 120)
  have u60 := (R (R (R Z3916 u8 8) u72 72) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1077 18),(R u56 (R u48 Z2025 48) 56),Z3505⟩,⟨(R u1 Z424 1),(R Z1286 u81 81),(R u60 (R u48 Z2240 48) 60),Z3767⟩,⟨Z628,Z1490,(R (R Z2616 u55 55) u59 59),Z3944⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2965,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1129,Z2100,Z3589⟩,⟨(R Z510 u66 66),(R u82 Z1332 82),(R Z2324 u111 111),Z3832⟩,⟨Z657,(R u126 Z1536 126),(R (R (R Z2694 u114 114) u120 120) u124 124),Z4017⟩,⟨Z950,Z1868,(R (R u60 Z3097 60) u64 64),Z950⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3642⟩,⟨Z541,(R (R Z1392 u95 95) u123 123),(R u126 Z2365 126),Z3880⟩,⟨Z713,(R (R u32 Z1631 32) u64 64),(R (R Z2750 u119 119) u125 125),Z4104⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),Z3324,(R u82 Z998 82)⟩⟩,⟨⟨(R Z323 u8 8),Z1251,Z2205,Z3718⟩,⟨Z560,(R (R Z1442 u96 96) u124 124),(R (R u48 Z2456 48) u64 64),(R (R Z3912 u8 8) u72 72)⟩,⟨(R (R Z775 u95 95) u111 111),Z1779,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R Z775 u95 95) u111 111)⟩,⟨Z1039,Z1955,Z3427,Z1039⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1088 18),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3539⟩,⟨(R u65 Z443 65),(R u18 Z1299 18),(R (R Z2270 u112 112) u124 124),Z3789⟩,⟨Z633,(R (R Z1497 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3951⟩,⟨Z922,(R u98 Z1829 98),(R (R Z2990 u50 50) u62 62),Z922⟩⟩,⟨⟨(R u65 Z130 65),(R Z1151 u55 55),Z2109,Z3613⟩,⟨Z519,Z1355,Z2329,Z3848⟩,⟨Z663,(R u63 (R u32 Z1562 32) 63),Z2706,Z4034⟩,⟨Z961,Z1880,(R u128 (R u126 Z3217 126) 128),Z961⟩⟩,⟨⟨(R u65 Z233 65),(R u56 (R u32 Z1191 32) 56),(R u98 Z2157 98),Z3651⟩,⟨Z545,(R u32 Z1399 32),(R u63 (R u48 Z2385 48) 63),Z3884⟩,⟨Z723,(R u98 Z1739 98),(R u56 Z2757 56),Z4114⟩,⟨(R u82 Z1008 82),(R u34 Z1911 34),Z3328,(R u82 Z1008 82)⟩⟩,⟨⟨Z343,Z1262,(R Z2220 u123 123),Z3735⟩,⟨Z597,Z1447,Z2488,Z3919⟩,⟨(R u48 Z781 48),Z1790,(R (R Z2933 u59 59) u61 61),(R u48 Z781 48)⟩,⟨Z1051,(R Z1983 u55 55),Z3463,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1107 82),Z2076,Z3559⟩,⟨(R u65 Z450 65),Z1311,Z2285,Z3813⟩,⟨Z647,(R u32 Z1502 32),Z2647,Z3964⟩,⟨Z935,(R u98 Z1840 98),(R u60 Z3085 60),Z935⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z1156,(R Z2116 u97 97),Z3618⟩,⟨Z528,(R Z1367 u59 59),Z2336,Z3860⟩,⟨Z669,(R u63 Z1572 63),(R (R Z2724 u55 55) u61 61),Z4044⟩,⟨(R Z966 u81 81),Z1887,(R u126 (R Z3228 u125 125) 126),(R Z966 u81 81)⟩⟩,⟨⟨Z300,(R (R (R Z1233 u72 72) u96 96) u120 120),Z2174,Z3668⟩,⟨Z550,(R u32 Z1406 32),(R u63 Z2394 63),(R (R Z3896 u8 8) u72 72)⟩,⟨Z748,Z1763,(R (R Z2802 u114 114) u120 120),Z4127⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),Z3337,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z347 u72 72),Z1268,(R u48 Z2224 48),Z3745⟩,⟨Z612,Z1464,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3928⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1794 u97 97),Z2946,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1063,(R Z2006 u111 111),Z3488,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1114 82),(R Z2088 u33 33),Z3574⟩,⟨Z486,(R u82 Z1323 82),(R Z2302 u61 61),Z3828⟩,⟨Z652,(R Z1525 u62 62),(R u60 Z2656 60),Z3971⟩,⟨(R Z940 u17 17),Z1854,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z940 u17 17)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1176 u95 95),(R u34 Z2128 34),Z3633⟩,⟨Z532,Z1381,(R u126 Z2361 126),Z3864⟩,⟨Z695,(R u32 Z1620 32),Z2736,Z4055⟩,⟨(R u18 Z972 18),Z1894,Z3319,(R u18 Z972 18)⟩⟩,⟨⟨Z317,Z1239,(R Z2193 u59 59),Z3686⟩,⟨Z556,(R u60 (R u32 Z1413 32) 60),(R u63 Z2401 63),(R (R Z3902 u8 8) u72 72)⟩,⟨Z752,(R Z1769 u33 33),(R u56 Z2878 56),Z4155⟩,⟨Z1027,(R u98 Z1938 98),Z3384,Z1027⟩⟩,⟨⟨(R u1 Z417 1),Z1277,(R u48 Z2230 48),Z3762⟩,⟨Z616,(R Z1473 u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3935⟩,⟨(R (R (R Z829 u72 72) u96 96) u112 112),(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),(R (R (R Z829 u72 72) u96 96) u112 112)⟩,⟨(R Z1070 u81 81),Z2011,Z3495,(R Z1070 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1081 18),(R u56 (R u48 Z2028 48) 56),Z3521⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),(R u60 (R u48 Z2242 48) 60),Z3774⟩,⟨Z630,(R Z1494 u95 95),(R (R Z2619 u55 55) u59 59),Z3945⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R u60 Z2968 60),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1132,Z2102,Z3591⟩,⟨Z512,Z1341,(R (R Z2325 u111 111) u125 125),Z3835⟩,⟨Z658,(R u126 Z1546 126),(R (R (R Z2695 u114 114) u120 120) u124 124),Z4022⟩,⟨Z951,Z1872,(R u128 (R u126 Z3214 126) 128),Z951⟩⟩,⟨⟨(R u65 Z227 65),Z1182,(R u98 Z2148 98),Z3644⟩,⟨Z542,(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),Z3881⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2752 u119 119) u125 125),Z4108⟩,⟨(R u82 Z999 82),Z1905,Z3325,(R u82 Z999 82)⟩⟩,⟨⟨Z340,Z1254,Z2211,Z3719⟩,⟨Z562,(R (R Z1443 u96 96) u124 124),(R (R u48 Z2458 48) u64 64),(R (R Z3913 u8 8) u72 72)⟩,⟨(R (R Z776 u95 95) u111 111),Z1780,Z2912,(R (R Z776 u95 95) u111 111)⟩,⟨Z1043,Z1958,Z3456,Z1043⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1089 18),Z2064,Z3540⟩,⟨(R u65 Z446 65),(R u18 Z1302 18),(R (R Z2275 u112 112) u124 124),Z3803⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3955⟩,⟨Z924,(R u98 Z1836 98),(R u126 Z2997 126),Z924⟩⟩,⟨⟨Z139,(R Z1153 u55 55),(R Z2112 u97 97),Z3614⟩,⟨Z522,(R Z1363 u59 59),(R u48 Z2330 48),Z3849⟩,⟨Z664,(R u63 (R u32 Z1563 32) 63),Z2719,Z4038⟩,⟨Z962,Z1881,(R u128 (R u126 Z3218 126) 128),Z962⟩⟩,⟨⟨(R u65 Z237 65),(R u56 (R u32 Z1197 32) 56),(R u98 Z2158 98),Z3661⟩,⟨Z546,(R u32 Z1400 32),(R u63 (R u48 Z2388 48) 63),Z3885⟩,⟨Z724,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2778 u50 50) u62 62),Z4118⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),Z3331,(R u82 Z1009 82)⟩⟩,⟨⟨Z344,Z1264,(R (R Z2221 u111 111) u123 123),Z3737⟩,⟨Z604,Z1452,Z2499,Z3922⟩,⟨(R u32 Z783 32),Z1791,(R (R Z2934 u59 59) u61 61),(R u32 Z783 32)⟩,⟨Z1053,(R Z1984 u55 55),Z3464,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1108 82),Z2077,Z3560⟩,⟨(R u65 Z452 65),(R u82 Z1316 82),(R Z2297 u61 61),Z3817⟩,⟨Z648,(R u32 Z1503 32),(R u60 (R u56 Z2652 56) 60),Z3965⟩,⟨Z936,(R u98 Z1841 98),(R u60 Z3086 60),Z936⟩⟩,⟨⟨Z194,Z1158,(R u34 Z2119 34),Z3619⟩,⟨Z529,Z1369,(R u48 Z2342 48),Z3861⟩,⟨Z671,(R u63 Z1573 63),(R (R Z2726 u55 55) u61 61),Z4045⟩,⟨(R Z967 u81 81),Z1888,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z967 u81 81)⟩⟩,⟨⟨Z314,(R (R (R Z1234 u72 72) u96 96) u120 120),Z2185,Z3670⟩,⟨Z551,(R u60 (R u32 Z1407 32) 60),(R u63 Z2396 63),(R (R Z3897 u8 8) u72 72)⟩,⟨Z749,Z1765,(R u56 Z2871 56),Z4128⟩,⟨Z1021,(R u98 Z1932 98),Z3339,Z1021⟩⟩,⟨⟨(R Z348 u72 72),Z1271,(R u60 Z2226 60),Z3756⟩,⟨Z613,(R Z1469 u61 61),Z2525,Z3929⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z1795 u97 97),Z2947,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1064,(R (R Z2008 u111 111) u119 119),Z3489,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1115 82),Z2091,Z3575⟩,⟨Z497,(R u82 Z1325 82),Z2309,Z3829⟩,⟨Z653,(R u126 Z1533 126),(R u60 (R u56 Z2664 56) 60),Z3975⟩,⟨(R Z941 u17 17),Z1855,(R (R u60 (R Z3093 u59 59) 60) u64 64),(R Z941 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3635⟩,⟨Z533,(R Z1388 u95 95),Z2362,Z3866⟩,⟨Z703,(R (R u32 Z1628 32) u64 64),Z2745,Z4059⟩,⟨(R u18 Z981 18),Z1898,Z3320,(R u18 Z981 18)⟩⟩,⟨⟨Z318,Z1241,(R Z2195 u59 59),Z3688⟩,⟨Z557,Z1423,(R u63 Z2402 63),(R (R Z3906 u8 8) u72 72)⟩,⟨Z755,(R Z1770 u33 33),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z755⟩,⟨Z1032,(R u98 Z1942 98),Z3385,Z1032⟩⟩,⟨⟨(R u1 Z420 1),Z1280,(R u60 Z2231 60),Z3763⟩,⟨Z618,Z1478,Z2594,Z3937⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),(R u18 Z890 18)⟩,⟨(R Z1072 u81 81),(R u48 Z2013 48),Z3496,(R Z1072 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1083 18),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3524⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),Z2253,Z3784⟩,⟨Z631,(R (R Z1495 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3949⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),(R u60 Z2969 60),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z128 65),Z1135,Z2103,Z3596⟩,⟨Z516,Z1344,(R (R Z2326 u111 111) u125 125),Z3837⟩,⟨Z659,(R u63 (R u32 Z1557 32) 63),(R (R (R Z2699 u114 114) u120 120) u124 124),Z4023⟩,⟨Z952,(R Z1874 u33 33),(R u128 (R u126 Z3215 126) 128),Z952⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1184 32),(R u98 Z2151 98),Z3647⟩,⟨Z543,Z1394,(R u126 Z2375 126),Z3882⟩,⟨Z721,(R u98 Z1735 98),Z2753,Z4109⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z3326,(R u82 Z1000 82)⟩⟩,⟨⟨Z341,(R Z1256 u17 17),(R (R Z2217 u111 111) u123 123),Z3722⟩,⟨Z564,(R (R Z1445 u96 96) u124 124),(R (R u48 Z2459 48) u64 64),(R (R Z3915 u8 8) u72 72)⟩,⟨Z777,Z1781,Z2922,Z777⟩,⟨(R Z1044 u17 17),(R Z1979 u55 55),Z3460,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1094 18),Z2065,Z3542⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),Z2276,Z3806⟩,⟨Z645,Z1500,(R (R Z2645 u119 119) u123 123),Z3956⟩,⟨Z926,(R u98 Z1837 98),(R u126 Z2998 126),Z926⟩⟩,⟨⟨Z176,(R Z1154 u55 55),(R Z2114 u97 97),Z3616⟩,⟨Z524,(R Z1364 u59 59),(R u48 Z2331 48),Z3854⟩,⟨Z665,(R u63 Z1569 63),(R (R Z2721 u55 55) u61 61),Z4039⟩,⟨Z963,Z1882,(R u128 (R u126 Z3219 126) 128),Z963⟩⟩,⟨⟨(R u65 Z238 65),(R u56 (R u32 Z1200 32) 56),(R u98 Z2160 98),Z3663⟩,⟨Z547,(R u60 (R u32 Z1401 32) 60),(R u63 (R u48 Z2390 48) 63),Z3886⟩,⟨Z735,Z1746,(R u126 Z2787 126),Z4119⟩,⟨(R u82 Z1010 82),(R u34 Z1917 34),Z3333,(R u82 Z1010 82)⟩⟩,⟨⟨Z345,Z1265,(R (R Z2222 u111 111) u123 123),Z3738⟩,⟨Z607,Z1453,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3923⟩,⟨(R u48 (R u32 Z787 32) 48),Z1792,(R (R Z2935 u59 59) u61 61),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1057,Z1997,Z3465,Z1057⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1109 82),Z2080,Z3564⟩,⟨Z455,(R u82 Z1319 82),(R Z2299 u61 61),Z3823⟩,⟨Z650,(R u32 Z1512 32),(R u56 Z2654 56),Z3969⟩,⟨Z937,Z1850,(R u60 Z3087 60),Z937⟩⟩,⟨⟨(R u1 Z205 1),Z1161,(R u34 Z2122 34),Z3620⟩,⟨Z530,Z1370,(R u48 Z2344 48),Z3862⟩,⟨Z681,(R u32 Z1617 32),Z2732,Z4053⟩,⟨Z970,Z1892,Z3317,Z970⟩⟩,⟨⟨Z315,Z1235,(R Z2191 u59 59),Z3680⟩,⟨Z554,(R u32 Z1411 32),(R u63 Z2398 63),(R (R Z3900 u8 8) u72 72)⟩,⟨Z750,Z1766,(R u56 Z2872 56),Z4130⟩,⟨Z1023,(R u98 Z1936 98),Z3341,Z1023⟩⟩,⟨⟨(R Z349 u72 72),Z1273,(R u48 Z2228 48),Z3758⟩,⟨Z614,(R Z1470 u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3930⟩,⟨Z804,(R Z1796 u97 97),Z2948,Z804⟩,⟨Z1065,(R (R Z2009 u111 111) u119 119),Z3491,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1121 82),Z2093,Z3578⟩,⟨Z498,(R u82 Z1328 82),Z2320,Z3830⟩,⟨Z654,Z1534,(R u60 (R u56 Z2665 56) 60),Z3976⟩,⟨Z948,Z1866,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z948⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),Z3639⟩,⟨Z536,(R (R Z1389 u95 95) u123 123),(R u126 Z2363 126),Z3868⟩,⟨Z706,(R (R u32 Z1629 32) u64 64),(R (R Z2747 u119 119) u125 125),Z4060⟩,⟨(R u18 Z985 18),(R Z1900 u97 97),Z3321,(R u18 Z985 18)⟩⟩,⟨⟨Z319,Z1247,(R Z2196 u59 59),Z3697⟩,⟨Z558,Z1428,(R u48 Z2446 48),(R (R Z3907 u8 8) u72 72)⟩,⟨(R (R Z773 u95 95) u111 111),Z1777,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z773 u95 95) u111 111)⟩,⟨Z1037,(R u98 Z1948 98),Z3422,Z1037⟩⟩,⟨⟨(R u1 Z421 1),(R Z1282 u81 81),(R u60 Z2233 60),Z3764⟩,⟨Z621,Z1479,Z2604,Z3940⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1074 u81 81),(R u48 Z2016 48),Z3498,(R Z1074 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1087 18),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3536⟩,⟨(R u65 Z441 65),(R u18 Z1297 18),Z2258,Z3787⟩,⟨Z632,(R (R Z1496 u95 95) u125 125),Z2636,Z3950⟩,⟨Z917,(R u98 Z1828 98),(R u60 Z2981 60),Z917⟩⟩,⟨⟨(R u65 Z129 65),Z1141,Z2106,Z3602⟩,⟨Z518,Z1349,(R (R Z2328 u111 111) u125 125),Z3847⟩,⟨Z660,(R u63 (R u32 Z1560 32) 63),Z2700,Z4028⟩,⟨Z960,(R Z1875 u33 33),(R u128 (R u126 Z3216 126) 128),Z960⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1187 32),(R u98 Z2154 98),Z3649⟩,⟨Z544,(R u32 Z1395 32),(R Z2377 u112 112),Z3883⟩,⟨Z722,(R u98 Z1736 98),(R u56 Z2756 56),Z4111⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨Z342,(R Z1260 u17 17),(R (R Z2219 u111 111) u123 123),Z3724⟩,⟨Z565,(R (R Z1446 u96 96) u124 124),(R (R u48 Z2460 48) u64 64),Z3918⟩,⟨(R u32 Z780 32),Z1789,Z2932,(R u32 Z780 32)⟩,⟨(R Z1048 u17 17),(R Z1982 u55 55),Z3462,(R Z1048 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1103 82),Z2067,Z3543⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),Z2281,Z3810⟩,⟨Z646,(R u32 Z1501 32),(R (R Z2646 u119 119) u123 123),Z3963⟩,⟨Z934,(R u98 Z1839 98),(R (R Z3015 u114 114) u124 124),Z934⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R Z1155 u55 55),(R Z2115 u97 97),Z3617⟩,⟨Z525,(R Z1366 u59 59),(R u48 Z2333 48),Z3858⟩,⟨Z666,(R u63 Z1571 63),(R (R Z2722 u55 55) u61 61),Z4040⟩,⟨(R Z964 u81 81),Z1886,(R u126 Z3222 126),(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1232 u72 72) u96 96) u120 120),Z2170,Z3665⟩,⟨Z548,(R u60 Z1403 60),(R u63 (R u48 Z2392 48) 63),(R (R Z3895 u8 8) u72 72)⟩,⟨Z747,Z1754,(R u126 Z2788 126),Z4121⟩,⟨(R u82 Z1011 82),(R u34 Z1918 34),Z3335,(R u82 Z1011 82)⟩⟩,⟨⟨Z346,Z1267,Z2223,Z3739⟩,⟨Z610,Z1455,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3924⟩,⟨(R u48 Z790 48),(R Z1793 u97 97),(R (R Z2938 u59 59) u61 61),(R u48 Z790 48)⟩,⟨Z1058,(R (R Z2005 u111 111) u119 119),Z3467,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1113 82),Z2083,Z3572⟩,⟨Z469,(R u82 Z1322 82),(R Z2300 u61 61),Z3826⟩,⟨Z651,(R u32 Z1514 32),(R u60 Z2655 60),Z3970⟩,⟨(R Z938 u17 17),Z1852,(R u60 Z3091 60),(R Z938 u17 17)⟩⟩,⟨⟨(R u1 Z206 1),Z1167,(R u34 Z2125 34),Z3632⟩,⟨Z531,Z1375,(R Z2354 u62 62),Z3863⟩,⟨Z694,(R u32 Z1618 32),Z2733,Z4054⟩,⟨(R u18 Z971 18),Z1893,Z3318,(R u18 Z971 18)⟩⟩,⟨⟨Z316,Z1236,Z2192,Z3684⟩,⟨Z555,(R u60 (R u32 Z1412 32) 60),(R u63 Z2399 63),(R (R Z3901 u8 8) u72 72)⟩,⟨Z751,(R Z1768 u33 33),(R u56 Z2875 56),Z4153⟩,⟨Z1025,(R u98 Z1937 98),Z3382,Z1025⟩⟩,⟨⟨Z406,Z1274,(R u60 (R u48 Z2229 48) 60),Z3760⟩,⟨Z615,(R Z1471 u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3934⟩,⟨(R (R (R Z827 u72 72) u96 96) u112 112),Z1799,Z2958,(R (R (R Z827 u72 72) u96 96) u112 112)⟩,⟨Z1069,(R (R Z2010 u111 111) u119 119),Z3493,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1126,Z2097,Z3579⟩,⟨(R Z509 u66 66),(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3831⟩,⟨Z656,(R u126 Z1535 126),Z2683,Z3978⟩,⟨Z949,Z1867,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z949⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3641⟩,⟨Z539,(R (R Z1390 u95 95) u123 123),Z2364,Z3875⟩,⟨Z709,(R (R u32 Z1630 32) u64 64),(R (R Z2748 u119 119) u125 125),Z4103⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),Z3323,(R u82 Z997 82)⟩⟩,⟨⟨Z320,Z1248,Z2200,Z3716⟩,⟨Z559,(R Z1441 u96 96),(R u48 Z2453 48),(R (R Z3908 u8 8) u72 72)⟩,⟨(R (R Z774 u95 95) u111 111),Z1778,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R Z774 u95 95) u111 111)⟩,⟨Z1038,(R u98 Z1950 98),Z3424,Z1038⟩⟩,⟨⟨(R u1 Z423 1),(R Z1285 u81 81),(R u60 (R u48 Z2235 48) 60),Z3765⟩,⟨Z622,Z1481,(R (R Z2615 u55 55) u59 59),Z3943⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),(R u82 Z906 82)⟩,⟨Z1076,(R u56 (R u48 Z2019 48) 56),Z3500,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
