import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2261234 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 98531217821732469624815622) (lf 1908841) (lf 13825761358)) (node (lf 10035389081661512728588) (lf 14027448523) (lf 136905641320661) (lf 16241279043)) (node (lf 1810581) (lf 12617996333166656897094) (lf 3408183) (lf 1810581)) (node (lf 1433769) (lf 53332555817045) (lf 3359091) (lf 1433769))) (node (node (lf 9597689991) (lf 14027399305) (lf 15906726115) (lf 16644333688)) (node (lf 14161207443) (lf 5436416017) (lf 14020102025498824900700) (lf 126458199326806)) (node (lf 1400995) (lf 66526963769431) (lf 3211591) (lf 1400995)) (node (lf 7852204085) (lf 6510338135) (lf 3416479) (lf 7852204085))) (node (node (lf 5033385995) (lf 129207314784459) (lf 1892527) (lf 12214288438)) (node (lf 10268893319) (lf 50033618214931) (lf 3293443) (lf 128657893703776)) (node (lf 127005875314855) (lf 123709622509721) (lf 3178841) (lf 127005875314855)) (node (lf 66524279021593) (lf 15101296848) (lf 119856431841296) (lf 66524279021593))) (node (node (lf 43433863553039) (lf 14027432139) (lf 134706483716275) (lf 14630469690)) (node (lf 84122707067016) (lf 6241853525) (lf 3178785) (lf 15436054630)) (node (lf 32438747488267) (lf 51133398278171) (lf 3359079) (lf 32438747488267)) (node (lf 1745097) (lf 1908965) (lf 119856968712216) (lf 1745097)))) (node (node (node (lf 1204363) (lf 963883583378350214) (lf 8121032777) (lf 14631067738)) (node (lf 114908697059465) (lf 13893197967) (lf 66528306077753) (lf 123159127523406)) (node (lf 10335993998) (lf 119311441748119) (lf 3359035) (lf 10335993998)) (node (lf 1466419) (lf 68725718605901) (lf 3309941) (lf 1466419))) (node (node (lf 11208417415) (lf 1663051) (lf 1941613) (lf 11677491246)) (node (lf 1243039680132456466) (lf 123709085573321) (lf 1056863) (lf 14362312790)) (node (lf 10773348927599370633250) (lf 66526963769429) (lf 3359055) (lf 10773348927599370633250)) (node (lf 11437260579666835849238) (lf 6376054863) (lf 3408255) (lf 11437260579666835849238))) (node (node (lf 11476787339) (lf 129206509461643) (lf 1657395038865129552) (lf 119858981978166)) (node (lf 12282159251) (lf 133605092925651) (lf 3449251) (lf 15435874405)) (node (lf 1384489) (lf 123709622493337) (lf 3473755) (lf 1384489)) (node (lf 1414164371814629402) (lf 106993846205060452603936802) (lf 128652524994576) (lf 1414164371814629402))) (node (node (lf 9731956871) (lf 14832771277) (lf 134156727894194) (lf 15435874362)) (node (lf 1269787) (lf 14832804051) (lf 3309861) (lf 136355683172466)) (node (lf 95668988559498) (lf 12765570287955624935450) (lf 3309929) (lf 95668988559498)) (node (lf 1876181) (lf 57731273482311) (lf 126454038577176) (lf 1876181)))) (node (node (node (lf 1105927) (lf 1646665) (lf 136904835915945) (lf 1876131)) (node (lf 5570224147) (lf 5436465229) (lf 13872528070710125068344) (lf 128656685744206)) (node (lf 10335993998) (lf 972895731106496662) (lf 3350935) (lf 10335993998)) (node (lf 63225878470707) (lf 123709890977997) (lf 3424633) (lf 63225878470707))) (node (node (lf 40134926082057) (lf 58829979639883) (lf 68726792478765) (lf 123156980039726)) (node (lf 1237015) (lf 123709085524113) (lf 8658067577) (lf 126458467762266)) (node (lf 1368103) (lf 53332287234073) (lf 3162451) (lf 1368103)) (node (lf 12282282134) (lf 53332287299617) (lf 3539327) (lf 12282282134))) (node (node (lf 1207006484530044938) (lf 1053962173263995018) (lf 1990771) (lf 126456051843126)) (node (lf 14429905047) (lf 133605092909203) (lf 3490055) (lf 16241279077)) (node (lf 1384615) (lf 136903761928345) (lf 3408225) (lf 1384615)) (node (lf 4228341807) (lf 1053968771944571042) (lf 10200834072) (lf 4228341807))) (node (node (lf 13892706443) (lf 8707854109071898132620) (lf 68727597867123) (lf 1015866)) (node (lf 1269899) (lf 16443449557) (lf 3359023) (lf 1269899)) (node (lf 25841409253391) (lf 121510733373595) (lf 3285391) (lf 25841409253391)) (node (lf 56630151028807) (lf 1612345848116297798) (lf 10201563160) (lf 56630151028807)))) (node (node (node (lf 4764852231) (lf 14564270279) (lf 1630362445917470794) (lf 15704809578)) (node (lf 10403094675) (lf 53331750412305) (lf 16712106200) (lf 119861129461846)) (node (lf 352291) (lf 1777753) (lf 3227973) (lf 352291)) (node (lf 100067571941522) (lf 15101305045) (lf 3187075) (lf 100067571941522))) (node (node (lf 1138699) (lf 99739700883462732043010058) (lf 1925351) (lf 128654538260526)) (node (lf 47832446984211) (lf 1728595) (lf 8658034785) (lf 14630748250)) (node (lf 56628540203047) (lf 123709622509781) (lf 3408215) (lf 56628540203047)) (node (lf 31339772715033) (lf 106390194929471083827036192) (lf 100065222246416) (lf 31339772715033))) (node (node (lf 1171471) (lf 7315497035) (lf 1666395641519816754) (lf 12214829110)) (node (lf 48932092911641) (lf 1089990970819895442) (lf 3178773) (lf 1876092)) (node (lf 1400875) (lf 9150593986187843141784) (lf 3514795) (lf 1400875)) (node (lf 680003) (lf 860261) (lf 10201022488) (lf 680003))) (node (node (lf 7600842263877932630150) (lf 12322848423588720623686) (lf 68727597867093) (lf 15033172035)) (node (lf 14698111123) (lf 1761367) (lf 3506479) (lf 14698111123)) (node (lf 11142112669538808283150) (lf 120960977617050) (lf 3457393) (lf 11142112669538808283150)) (node (lf 47834057990151) (lf 128108608643271) (lf 12215148598) (lf 47834057990151))))) (node (node (node (node (lf 1138823) (lf 127008023060679) (lf 8121032807) (lf 14362001443)) (node (lf 10035389081661512728584) (lf 114912858300559) (lf 134706416615636) (lf 1015875)) (node (lf 120956615032972) (lf 12617996333166656897046) (lf 3424567) (lf 120956615032972)) (node (lf 1433745) (lf 53332555817037) (lf 3391859) (lf 1433745))) (node (node (lf 10134610055) (lf 15638143177) (lf 15906726091) (lf 1335420)) (node (lf 12013756563) (lf 6510223377) (lf 1711438235534524524) (lf 128657222615126)) (node (lf 1466531) (lf 53332287348761) (lf 3162443) (lf 1466531)) (node (lf 1499191) (lf 6510338127) (lf 3473789) (lf 1499191))) (node (node (lf 5033517067) (lf 120410282221707) (lf 1695919) (lf 12214362166)) (node (lf 12282175639) (lf 63227757748243) (lf 3326211) (lf 133055940280416)) (node (lf 100617059360903) (lf 136903762043081) (lf 3359067) (lf 100617059360903)) (node (lf 34638576115739) (lf 15101264080) (lf 123154966773776) (lf 34638576115739))) (node (node (lf 43433863536651) (lf 14832738507) (lf 134706483585203) (lf 15033172026)) (node (lf 118757524684948) (lf 7852466261) (lf 3244321) (lf 133056611369066)) (node (lf 58827831894059) (lf 51133398212635) (lf 3424615) (lf 58827831894059)) (node (lf 1876169) (lf 1941733) (lf 123155503644696) (lf 1876169)))) (node (node (node (lf 1335435) (lf 1035941177416278150) (lf 8121032745) (lf 15033172003)) (node (lf 936828446616682632) (lf 13893165199) (lf 66527500640313) (lf 13825253454)) (node (lf 1261718) (lf 119311441649815) (lf 3391803) (lf 1261718)) (node (lf 32439284441139) (lf 68725987057749) (lf 3252619) (lf 32439284441139))) (node (node (lf 13355901063) (lf 50033081294923) (lf 8389501035) (lf 113261375242286)) (node (lf 10268876947) (lf 114912858284177) (lf 1056831) (lf 123159932829786)) (node (lf 1384611) (lf 53332287332377) (lf 3440975) (lf 1384611)) (node (lf 11437260579116744491030) (lf 1843297) (lf 3441023) (lf 11437260579116744491030))) (node (node (lf 13624270987) (lf 129207314768011) (lf 202318730330216) (lf 123157516910646)) (node (lf 14429642899) (lf 133605361361107) (lf 3482023) (lf 15436914790)) (node (lf 3825541159) (lf 136904298930377) (lf 3490139) (lf 3825541159)) (node (lf 1414164371814563866) (lf 106994141352965631956762658) (lf 133050571571216) (lf 1414164371814563866))) (node (node (lf 11745239183) (lf 15906513101) (lf 134156727763122) (lf 15704342586)) (node (lf 50031738707987) (lf 16443416787) (lf 3326245) (lf 16241361010)) (node (lf 7315234859) (lf 12765570287405265141786) (lf 3359083) (lf 7315234859)) (node (lf 125358554317000) (lf 57731273482279) (lf 128653061865496) (lf 125358554317000)))) (node (node (node (lf 2617319431) (lf 7047028807) (lf 1049465172316979368) (lf 15435874339)) (node (lf 5570256915) (lf 53331750412361) (lf 13872528070709319761976) (lf 133054732320846)) (node (lf 53328528744465) (lf 118761685926038) (lf 3547567) (lf 53328528744465)) (node (lf 63225610002451) (lf 15101305051) (lf 3449251) (lf 63225610002451))) (node (node (lf 9740205152083657170950) (lf 50033081278475) (lf 8389501005) (lf 11677769774)) (node (lf 47830433718291) (lf 941365585509941392) (lf 1056893) (lf 128657491050586)) (node (lf 30239724216359) (lf 66526963769369) (lf 3277139) (lf 30239724216359)) (node (lf 100617260679318) (lf 106390194929471084095537232) (lf 83572547584016) (lf 100617260679318))) (node (node (lf 13758472331) (lf 1679437) (lf 64329148555347) (lf 128655075131446)) (node (lf 7896026202252887867526) (lf 133605361344659) (lf 3227913) (lf 16242221170)) (node (lf 15637749927) (lf 8265118743802991411352) (lf 3440993) (lf 15637749927)) (node (lf 4228309039) (lf 1089997568963535010) (lf 10939990040) (lf 4228309039))) (node (node (lf 11745222791) (lf 1695823) (lf 66528306159701) (lf 13825065027)) (node (lf 1794203) (lf 14564368533) (lf 3408175) (lf 1794203)) (node (lf 1360121175480811558) (lf 120410684874907) (lf 3375473) (lf 1360121175480811558)) (node (lf 56630687899719) (lf 1612345848116297766) (lf 11677319203) (lf 56630687899719)))) (node (node (node (lf 4764917767) (lf 15638012103) (lf 1630362445917470762) (lf 16241279011)) (node (lf 14161191059) (lf 5436465169) (lf 16712007896) (lf 123159664394326)) (node (lf 417827) (lf 53332287348821) (lf 3260741) (lf 417827)) (node (lf 133052920774802) (lf 15101305037) (lf 3219847) (lf 133052920774802))) (node (node (lf 1812062219) (lf 99740291179273090748661770) (lf 1925327) (lf 133052584837166)) (node (lf 47832446984199) (lf 50033618231379) (lf 1056865) (lf 15033213024)) (node (lf 56628540137479) (lf 136903762043093) (lf 3424599) (lf 56628540137479)) (node (lf 66524279136297) (lf 123709890961617) (lf 9664151568) (lf 66524279136297))) (node (node (lf 25839664226315) (lf 6241787981) (lf 1666395641519685682) (lf 548922)) (node (lf 84628054252200188107210772) (lf 1089990970954113170) (lf 3277079) (lf 128658296356966)) (node (lf 32438747504683) (lf 9150593986187708924056) (lf 3162467) (lf 32438747504683)) (node (lf 811075) (lf 893029) (lf 10201096216) (lf 811075))) (node (node (lf 1187857) (lf 12322848423588720623630) (lf 68727597867061) (lf 1876035)) (node (lf 14698111115) (lf 48934106587207) (lf 3522863) (lf 14698111115)) (node (lf 11745419407) (lf 120960977551514) (lf 3482023) (lf 11745419407)) (node (lf 56630151012359) (lf 15638257863) (lf 475171) (lf 56630151012359))))) (node (node (node (node (lf 1204359) (lf 118211393151111) (lf 7047274569) (lf 14362632278)) (node (lf 114908697059469) (lf 14027448519) (lf 136355885383892) (lf 117661569302606)) (node (lf 10403111055) (lf 12617996333166656798742) (lf 3473719) (lf 10403111055)) (node (lf 1384593) (lf 68725987057755) (lf 3424627) (lf 1384593))) (node (node (lf 11208351879) (lf 14564270217) (lf 15772442827) (lf 100067235512366)) (node (lf 14161240211) (lf 123709085573325) (lf 1711438235534524508) (lf 133055269191766)) (node (lf 1859747) (lf 66526426882121) (lf 3244363) (lf 1859747)) (node (lf 34638441930775) (lf 6376087639) (lf 3359103) (lf 34638441930775))) (node (node (lf 9597722763) (lf 129207314800843) (lf 128658297176238) (lf 113261912113206)) (node (lf 14429659287) (lf 102157552558725185994768402) (lf 3350935) (lf 136354475212896)) (node (lf 127005875298439) (lf 136903762043033) (lf 3391835) (lf 127005875298439)) (node (lf 32439015923739) (lf 1859683) (lf 15369109520) (lf 32439015923739))) (node (node (lf 43433863536647) (lf 15906480331) (lf 133605898215603) (lf 827450)) (node (lf 118757524684936) (lf 7852499029) (lf 3178789) (lf 136355146301546)) (node (lf 58827026554891) (lf 12765570287955625001034) (lf 3457383) (lf 58827026554891)) (node (lf 1745101) (lf 2007269) (lf 10201374744) (lf 1745101)))) (node (node (node (lf 1335443) (lf 1035945575462789254) (lf 108807751456828358694338600) (lf 15033720928)) (node (lf 1812127763) (lf 936862535504150670) (lf 13872528070710125199448) (lf 15369617486)) (node (lf 1261710) (lf 118211661586583) (lf 3473723) (lf 1261710)) (node (lf 63225610018867) (lf 68725987057741) (lf 3375481) (lf 63225610018867))) (node (node (lf 13356032135) (lf 58829174317131) (lf 7315742797) (lf 117659421818926)) (node (lf 14295441557) (lf 123709085573265) (lf 778303) (lf 14630559834)) (node (lf 1876137) (lf 66526426865689) (lf 3457359) (lf 1876137)) (node (lf 12282380454) (lf 53332555800657) (lf 3473791) (lf 12282380454))) (node (node (lf 11476885643) (lf 981897982156300426) (lf 202318730330192) (lf 12214640694)) (node (lf 12282159239) (lf 133605361377491) (lf 3547567) (lf 15704342629)) (node (lf 7046766631) (lf 123709622395033) (lf 3318163) (lf 7046766631)) (node (lf 11584834533905444192282) (lf 106994141370980030466244642) (lf 136349106503696) (lf 11584834533905444192282))) (node (node (lf 13892722831) (lf 14027432077) (lf 133605831098546) (lf 16241279034)) (node (lf 50031738707979) (lf 14295916693) (lf 3309863) (lf 16644014200)) (node (lf 1351139264859291660) (lf 121510733439179) (lf 3391851) (lf 1351139264859291660)) (node (lf 1630279) (lf 57731273252903) (lf 133051108442136) (lf 1630279)))) (node (node (node (lf 1543626759) (lf 5973352521) (lf 1925227) (lf 15436374118)) (node (lf 5570453523) (lf 5436465225) (lf 136905574121688) (lf 136353267253326)) (node (lf 158336117121048) (lf 118761685827734) (lf 3178821) (lf 158336117121048)) (node (lf 92487031301390908245950482) (lf 14832853205) (lf 3473785) (lf 92487031301390908245950482))) (node (node (lf 900812294115631238) (lf 58829174300683) (lf 8389500973) (lf 15369355310)) (node (lf 47830433718279) (lf 1008921229322190992) (lf 8658067553) (lf 133055537627226)) (node (lf 56628540153895) (lf 66526426767385) (lf 3342675) (lf 56628540153895)) (node (lf 31339772813337) (lf 106390194929471084095537184) (lf 10939924496) (lf 31339772813337))) (node (node (lf 13758505101) (lf 5436448843) (lf 63228563054643) (lf 133053121708086)) (node (lf 1253401) (lf 981902380739747986) (lf 3244301) (lf 16643981413)) (node (lf 1384585) (lf 9150593986187843240088) (lf 3473761) (lf 1384585)) (node (lf 581699) (lf 1089999767986790562) (lf 95667712540696) (lf 581699))) (node (node (lf 13892706439) (lf 44535523106831) (lf 68727329415253) (lf 14362001475)) (node (lf 14698111123) (lf 16443482325) (lf 3440943) (lf 14698111123)) (node (lf 1360121175480811534) (lf 120960977617098) (lf 3408241) (lf 1360121175480811534)) (node (lf 56629748359175) (lf 1612345848116068390) (lf 11678277678) (lf 56629748359175)))) (node (node (node (lf 4765048839) (lf 14564335817) (lf 1630362445917274154) (lf 16241680498)) (node (lf 10403111059) (lf 6510223437) (lf 136905574121688) (lf 14362124374)) (node (lf 811043) (lf 66526426882133) (lf 3293509) (lf 811043)) (node (lf 3825639475) (lf 1008927827197329612) (lf 3375485) (lf 3825639475))) (node (node (lf 5033287691) (lf 99740291233316286277107722) (lf 1925295) (lf 136351119769646)) (node (lf 10256632912558071889926) (lf 63227757764691) (lf 3162371) (lf 15369764960)) (node (lf 88858040197222780681601030) (lf 123709622509769) (lf 3473751) (lf 88858040197222780681601030)) (node (lf 66524279136281) (lf 123709823844560) (lf 113259361976336) (lf 66524279136281))) (node (node (lf 43431850270731) (lf 7315628109) (lf 1666395090623021106) (lf 13825065018)) (node (lf 84628054252200188107210760) (lf 1744981) (lf 3375385) (lf 133056342933606)) (node (lf 58827026571307) (lf 1794139) (lf 3309923) (lf 58827026571307)) (node (lf 11953940565911115726914) (lf 958565) (lf 113259898847256) (lf 11953940565911115726914))) (node (node (lf 44531361898509) (lf 12322848423588720590862) (lf 112434676543674628493180980) (lf 15435874371)) (node (lf 1269909) (lf 48934106488855) (lf 3162419) (lf 1269909)) (node (lf 1433767) (lf 120410617757850) (lf 3506545) (lf 1433767)) (node (lf 56630687883271) (lf 15504007367) (lf 1335354) (lf 56630687883271))))) (node (node (node (node (lf 1335431) (lf 127008023044231) (lf 7047274537) (lf 14630469667)) (node (lf 9731956873) (lf 14027448463) (lf 2039929) (lf 119860592590926)) (node (lf 10335993998) (lf 12617996332616565440534) (lf 3522871) (lf 10335993998)) (node (lf 11678318736) (lf 68725718605909) (lf 3277173) (lf 11678318736))) (node (node (lf 13355835527) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 11677417518)) (node (lf 14161436819) (lf 114912858316945) (lf 1711438235534458972) (lf 136353804124246)) (node (lf 335907) (lf 66526426882073) (lf 3342667) (lf 335907)) (node (lf 11437260579666835947542) (lf 6376087631) (lf 3383707) (lf 11437260579666835947542))) (node (node (lf 10403045515) (lf 120410416439435) (lf 7315726417) (lf 117659958689846)) (node (lf 118207768879239) (lf 102158438020455122562727954) (lf 3416479) (lf 15033401440)) (node (lf 8486285992611741450374) (lf 136904298930389) (lf 3440987) (lf 8486285992611741450374)) (node (lf 1414164371814629418) (lf 63229100089443) (lf 126453501706256) (lf 1414164371814629418))) (node (node (lf 9731956875) (lf 13758980237) (lf 134156727894226) (lf 1876026)) (node (lf 118757524668552) (lf 14564368595) (lf 3227941) (lf 15704490090)) (node (lf 58827831861259) (lf 12765570287955625000986) (lf 3506535) (lf 58827831861259)) (node (lf 1876173) (lf 1892455) (lf 15369175064) (lf 1876173)))) (node (node (node (lf 89070240874630) (lf 1035945575865442438) (lf 136904835915977) (lf 1876003)) (node (lf 3422740499) (lf 1712209) (lf 13872528070710125199416) (lf 126457662455886)) (node (lf 1228942) (lf 118761685926086) (lf 3522875) (lf 1228942)) (node (lf 32439284424723) (lf 123709890978005) (lf 3408249) (lf 32439284424723))) (node (node (lf 13745036271623) (lf 58829979623499) (lf 7315742765) (lf 119858445107246)) (node (lf 116558434312338) (lf 123709085556881) (lf 210015311609918) (lf 15369715802)) (node (lf 15302197410) (lf 66526963769417) (lf 3490127) (lf 15302197410)) (node (lf 12282380438) (lf 53332555800609) (lf 3506559) (lf 12282380438))) (node (node (lf 13624369291) (lf 1053955576194228362) (lf 202318730297424) (lf 15369420854)) (node (lf 14429642887) (lf 120410953375891) (lf 3383707) (lf 15705350250)) (node (lf 7046897705) (lf 136904298930329) (lf 3375457) (lf 7046897705)) (node (lf 4228341815) (lf 133606435250403) (lf 9664692240) (lf 4228341815))) (node (node (lf 11745222795) (lf 15906611405) (lf 2007157) (lf 16643981370)) (node (lf 1269907) (lf 14832836821) (lf 3457325) (lf 1269907)) (node (lf 1433647) (lf 121510733439131) (lf 3457387) (lf 1433647)) (node (lf 47834058006599) (lf 56631493189671) (lf 136349643374616) (lf 47834058006599)))) (node (node (node (lf 2617368583) (lf 14027399367) (lf 59930565173291) (lf 15704342563)) (node (lf 10134659219) (lf 6510223439) (lf 16712106216) (lf 13825441870)) (node (lf 319523) (lf 118211594469526) (lf 3195205) (lf 319523)) (node (lf 133602945163411) (lf 14832853197) (lf 3539321) (lf 133602945163411))) (node (node (lf 900812294652502150) (lf 58829979607051) (lf 15906668748) (lf 126455514972206)) (node (lf 47832447000599) (lf 1008921229322158224) (lf 1056889) (lf 136354072559706)) (node (lf 30239724199943) (lf 103972048137830297449857048) (lf 3359063) (lf 30239724199943)) (node (lf 66524279136309) (lf 106390194929471084095471648) (lf 95667175669776) (lf 66524279136309))) (node (node (lf 112159850864778) (lf 6241755211) (lf 1666395641519816786) (lf 136351656640566)) (node (lf 31338296188951) (lf 1089988771796639890) (lf 3490065) (lf 16644874360)) (node (lf 1908905) (lf 9150562459341049888920) (lf 3490145) (lf 1908905)) (node (lf 614467) (lf 827491) (lf 100065759117336) (lf 614467))) (node (node (lf 13892968591) (lf 43435743043599) (lf 68727329415221) (lf 14630469699)) (node (lf 14698111115) (lf 16443416725) (lf 3457327) (lf 14698111115)) (node (lf 1360121175480778766) (lf 990912328639266970) (lf 3441009) (lf 1360121175480778766)) (node (lf 56630687948871) (lf 1612345298024710182) (lf 12214255651) (lf 56630687948871)))) (node (node (node (lf 79187223900077411688054791) (lf 15638077641) (lf 1630361895557480490) (lf 16643981347)) (node (lf 12013723795) (lf 6510223433) (lf 68727329366109) (lf 15369683030)) (node (lf 1368227) (lf 53332287348809) (lf 3342661) (lf 1368227)) (node (lf 7852171315) (lf 6510338139) (lf 3391869) (lf 7852171315))) (node (node (lf 2885902347) (lf 120410416455883) (lf 1892559) (lf 11677958190)) (node (lf 10268893331) (lf 63228026216531) (lf 3187075) (lf 126458870415456)) (node (lf 100617059377319) (lf 136904298930391) (lf 3490135) (lf 100617059377319)) (node (lf 66524279119897) (lf 15101296856) (lf 117657408552976) (lf 66524279119897))) (node (node (lf 25839664226311) (lf 7315496973) (lf 134706483716307) (lf 14362001466)) (node (lf 119307280507029) (lf 6241820755) (lf 3490073) (lf 136354877866086)) (node (lf 58827831877675) (lf 51133398278219) (lf 3342691) (lf 58827831877675)) (node (lf 1679561) (lf 1876195) (lf 117657945423896) (lf 1679561))) (node (node (lf 44532435656719) (lf 12322848423038629232654) (lf 112434676557187076642734132) (lf 15704342595)) (node (lf 1810587) (lf 52232641470535) (lf 3359031) (lf 1810587)) (node (lf 1433743) (lf 1810525) (lf 3539313) (lf 1433743)) (node (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 13825064995) (lf 98530627489893313900199942))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e2377c2cd061d 0xfca378c2970746 0x7aa379c117023a 0x169c2b046f5843a) (w 0x1be62c984f48def 0x1bee35f84030d89 0x1b7c35f83330bd1 0x1bfe2c985908dfb)) (q (w 0x1c062c885930aed 0x154a381c5a709e1 0x1c161dc85910b26 0x12ba383c4030919) (w 0x1632384c4cf0b4a 0x169c2a7470b8b4e 0x1c3e2d385a48e1b 0xee4388c4af0a9e))) (q (q (w 0x1bde37b858c8e27 0x1c56201870707e2 0x1592284c5a70a11 0x1c661fb87178996) (w 0x12bc387c70f0b19 0x1c7612283748e37 0x15ca38fc2610de9 0x1c8e2d287218b4e)) (q (w 0xa9e15382ab03d5 0x5ca155c55909ad 0x1c0c2b944d78272 0x1c9e2d784ae8e4b) (w 0x1ca6087809d0219 0x43a395c0b1035d 0x31c18a472d8182 0xe7c1d086988e5f)))) (q (q (q (w 0x1cce07c83788e63 0x1cc434d83a50d55 0x1cd60b181748e63 0x44227ec59909f9) (w 0x11ec251473781a2 0x102c22547398962 0x85c10e83148e77 0x1cfe39085608e7b)) (q (w 0xb9c38f47418892 0xdec1bc83bf0782 0x1d161a683c28e87 0x43a3a3c0c50215) (w 0x1d1c3164749818a 0x30c06286468e97 0x1814007474d8216 0x18fc037800e8e9f))) (q (q (w 0x15642ab47518c46 0x1d562bd852c8ea7 0x1d5e257827d0b5a 0x12723acc1c50355) (w 0xf841f286d7069e 0x1d6e1a583c2893b 0x13e4297c5590a5d 0x1d7e26485028ebb)) (q (w 0x3d607a80f7001d 0x142a2a1c5a70a85 0x182400747618b42 0x1d96311800e8ec7) (w 0x3a306c60d001d 0x1d9e07885fd8bfa 0x3c4007476981de 0x774262851e8ed7))))) (q (q (q (q (w 0x16ac257476d89d6 0xe9c1d486988edf 0x1d8c03886868ee3 0x1dd626584f68ee7) (w 0x1dde30680710d11 0x18143428071001d 0x1a6a3bcc7770742 0x1de43bdc3a30752)) (q (w 0x1a2403b86308ef3 0x1a1403b862c8efb 0x7aa3bec77d0742 0xe94324477f854a) (w 0xe9435747818c8e 0x184400747838d3e 0x14ea3c3c1eb0f0b 0x169c29b47898b26))) (q (q (w 0x15fa3c6c58d0f17 0x3a2bfc44f099a 0x15ec2d6478f8bf2 0x13de25784f70f23) (w 0x30c070479382ee 0x1e5e26684fa8f2b 0x1e24295479982ee 0x1e7613e83050f37)) (q (w 0x192c32383210cad 0x1e863c5854e8f3f 0x4323d1c5a10b3d 0x188c09747a580e2) (w 0x60431f46238db2 0x181409747a78c46 0x14540ee47a98d3e 0x4a426284ea8f57)))) (q (q (q (w 0x13ae037810c898b 0x4ba3d6c0bf0215 0xf9423447af8302 0x1bc31547b187be) (w 0x48c0d947b380e2 0x1bc08847b5823e 0x11c051800e8f6f 0x344087810b035e)) (q (w 0x14063b085008f73 0xeda3ddc0f90215 0x169c29447bd8742 0x1f062d085448f7f) (w 0x1be60bb86f90a05 0x1f0e24d8157025d 0x6b23e2c2630781 0x1f0c3e3c11f0246))) (q (q (w 0x1276243834f093a 0x42a3d7c7c70f5d 0x30c3ca87c381fa 0x1f2612383748f8f) (w 0x1b743e5c2bf0d61 0x1f3e20183f48f9b 0x3a39fc73f089d 0x1ed400747d18bea)) (q (w 0x1806300800e8fa7 0x1f561ef83e508cd 0x16ba0a3c11f028d 0xf9424b47d78ab2) (w 0x132c2bc47d987c2 0x18b4190863c8fb7 0xf8c13584368fbb 0x15ae2d3856a8fbf)))))) (q (q (q (q (q (w 0x16123f0c0f30219 0x169c2c045858b26 0xdf4131824e8b03 0x1d400747e386f2) (w 0x192409c86b08fcb 0x1fa6077810a8fcf 0x163424947eb8196 0x33c065800e8fdb)) (q (w 0x1eee06587ba8fdf 0xbfe22e82ff07ed 0x1fc634483a70d55 0x13943f9c5990979) (w 0x5943fac1290002 0xccc248416582ba 0x1fe62d085828fef 0x42a3fdc0b10215))) (q (q (w 0x21c07047fd8192 0x89611280348fff 0x2400c0230215 0x3a25ec4bf097a) (w 0x15d225fc0cd0192 0x11c422d48038f46 0x201e07c860c900b 0x142e28585a109e5)) (q (w 0x202636183a30d25 0x202e32583a30c89 0x1fc41cf83a30d0d 0x12b40c881cc8fe3) (w 0x203e09c8178901b 0x43a266c4cd0a1d 0x6f43fb450f819e 0x2046050810a8fef)))) (q (q (q (w 0xf4a409c13907ed 0x16721e9c12507be 0x1d408748158a12 0x20660c88662902f) (w 0x206e34483a10d09 0x124a3f6c4030fd9 0x11bc22c481d8806 0x1c863908528903f)) (q (w 0x1172410c0f30fe1 0x12408648238322 0x3d41be4825809a 0x206e3bd881a904f) (w 0x14342b7c57b0add 0x20ae0b1841c9053 0x18022b6c5a10ad9 0x106a416c60d0746))) (q (q (w 0xde2414c1cb1052 0x13340e3482f81e6 0x1c9639281749063 0x17e440580710fc9) (w 0x1ddc1cf87728bf3 0x1dce3f8827300ea 0x1f9635f83a30d1d 0xbfa298c5990a61)) (q (w 0x131c26485830ac6 0x12b40bc84f309ea 0x131e2cc852285ff 0x8e60ee82390a2a) (w 0x1f42291c4710d2d 0x1cb22c1c07500ee 0x12a440e483380ea 0x20d621584a6903b))))) (q (q (q (q (w 0x11a23c5c78b0ae5 0xb341be4837890a 0x20ee215844c9073 0x7aa41ec5930ac5) (w 0xb418b483f8722 0xbbc0f5402d8052 0x1c2e38585289083 0x5cc1f984170895)) (q (w 0xce419e81ea882f 0x21161a581ea9087 0x20fa423c2e903d5 0x168429c4849871e) (w 0x165e3cc85969097 0x20a23ccc3270921 0x14040d34829895a 0x213623784948a03))) (q (q (w 0x15cc27a8565082d 0x141426784c90996 0x100c0d484ff0a06 0x4e425684a9037a) (w 0x132e0ab849a882f 0xdd227fc56f0839 0xaa43bf45058726 0x213e079810a8eff)) (q (w 0x12b409c85971039 0x13ee2bf84fa8b2f 0x15fe3b183a50e9d 0x42c40ec0a3035d) (w 0x174c00748518192 0x185420b86188ba7 0x1dfc174830e90a7 0xcfc1e183bf050a)))) (q (q (q (w 0x3c30888530c42 0x10ec3e885d30f1e 0xe9c300843f0886 0x31406880b10ec6) (w 0x66423448538196 0xb641ef83e510ab 0xaa415282e903d6 0xc34184828d077e)) (q (w 0xf0c142830e90af 0x1b2c20b86d6850b 0x179c36786350c9e 0xc2c19c828d0efe) (w 0x13c42b8285067e 0x110c21d8071021a 0x31406880b1087e 0x1aba42bc00b0196))) (q (q (w 0x140242cc68d074e 0x1406256880d0322 0x9b442dc0af0205 0x32c06283bb01e2) (w 0xce442b885903d6 0x22a42ec33d10a6 0x1fcc28a4037806e 0xf02045c1dd0002)) (q (w 0xcf40f5885d0736 0x214c42b88590672 0x6f40b185008a2b 0x18ac349865d0a03) (w 0x19142ee86950d22 0x1ad428086608fe7 0x178435b86b30c5e 0x3a43f983a70c92))))))) (q (q (q (q (q (q (w 0x119c24a8067021a 0xff41fd82f50566 0x82c0f584390882 0xefc187821704d2) (w 0x34405885150786 0x214c42b8859018a 0x110421e83d087f7 0x62c0c787f487fb)) (q (w 0x53421781370a03 0x113c22681a9034e 0x133c26485730a06 0x58c0ba84f109ea) (w 0xfca278c4ad0952 0x140e20181390e7e 0x13c435984390d62 0xf141fe862f00c2))) (q (q (w 0x12a4330819908d2 0x192430386ad0cee 0x121c0de8485074e 0x14561d385e10c92) (w 0x181e34a83a70d6d 0x140a39fc3fd10a9 0x3c408645038952 0x1a4427880590fe7)) (q (w 0x1974281868f0872 0x19142ee81bd0c56 0xe42ff86730d16 0xe9c28a85c089e3) (w 0x66423483c509e2 0x126c30384850e7e 0xb640f582b1043e 0xefc14782e904d2)))) (q (q (q (w 0x21641fd83090786 0x214c005803910ae 0x2c406880c50196 0xfee17483be8073) (w 0x13c642181eb0626 0x1e2095c12b001d 0x216427882af02fe 0x140e02382870e7a)) (q (w 0x14563b183a70c01 0xf0442c839b09e1 0x42c28183c3067a 0x165a278c039021e) (w 0x1f443108615037a 0x29400785d30f1e 0x10fc221828b062e 0xf0c18c834109e2))) (q (q (w 0x42c02380590a06 0x1ee2278c039021e 0x29428a45038f6a 0xcfc18a83130516) (w 0x42c023850309e2 0xefa01cc039021e 0x3cc08583090726 0x19c08644f18072)) (q (w 0x14561c980388a07 0x3e410e83390f0d 0xf041df8261009e 0x13c428a837506f2) (w 0xe9c32240398072 0x58c41444f18c92 0x10e435985158856 0x198435c85970d62))))) (q (q (q (q (w 0x1454348473f8c5e 0x1a5c2cb868f0872 0x1cfc1d3862b0cba 0x17741d385e08a2b) (w 0x14541e284688b2f 0x21640748199090a 0x13c40de84f10c0e 0xc6402c810b0362)) (q (w 0xb9c16c833f0c0e 0x9418b884f0b2e 0xd04002800700e6 0x43c03a8027062a) (w 0xefa01cc039019e 0xd5c278c3c304d2 0x1a1228ac1df03ca 0x165e3b88687074a))) (q (q (w 0x165c03880750afd 0xf0c10c828c8aff 0x1dac08646078552 0x181601c86050afe) (w 0x1dfc20b83470d4d 0x1cfe2cb8783051a 0x10ec12882810f89 0xbd424c86a68503)) (q (w 0x1cfc3bf83bf082e 0x1e042ef8281051a 0xc01580cd0182 0x1a8c31686a10c0a) (w 0x10ec221843f0f06 0x15fc08780b10b2e 0xe643bf46058072 0x1dae1e183bf0e7f)))) (q (q (q (w 0x1dc601c87830b2e 0x66c1f981310359 0xf1c2b984cf0ac2 0x105c35a844f0f02) (w 0x178435b84670806 0xd241a382e705e2 0x2c4254828f0efe 0x110c317857f021e)) (q (w 0x18241e886b10d66 0x10ec21f8605074a 0x1dc401c87830b2e 0x181c106828c899f) (w 0xa32303c763009e 0x181c001802b0502 0x43c30283a5099e 0x165c21f857f021a))) (q (q (w 0x64417f42818072 0x1640b186b5078e 0x28c087866108da 0x341e8809d014a) (w 0x10ec35986990f06 0x1e0431786b10272 0x110c140843f10a2 0x125a17fc0390b2e)) (q (w 0x120c1f984cf8802 0x132627a84c90ac6 0x105c1e381770d6e 0x1642f0846d0d6a) (w 0x2c405080bf013e 0x4e417f810b021a 0x12b431786b30d62 0x1e0c21d800d07a2)))))) (q (q (q (q (q (w 0xa0421f88510f02 0xbbc01c85970886 0x1a9a17fc3c30782 0x105c1e381770992) (w 0x1642ef846d0d4a 0x2c405080bf013e 0xf44256810b021a 0xf041778783001a)) (q (w 0x4e421d86a30786 0xbfc1d2862d0d42 0xa0421f88510f02 0x105e01c85970886) (w 0x1a940bc850b1019 0x197c236805902c6 0x27405280a3021e 0x1a8409c841701d2))) (q (q (w 0xbfc1d286a30c5a 0x10ec00683d1095a 0x10fc42887810f06 0xe42cb84430502) (w 0xbfc143872885ff 0xa0601c85970502 0xbfe34f83a90d19 0x42c050839306f1)) (q (w 0xefa20bc28101f2 0x4a2264c3c10e3e 0xe4c3a1457f8eda 0xe417f82810b2f) (w 0xefa17fc28101e6 0x61a302c3c1043a 0x20da303c49702ae 0x48c09286110696)))) (q (q (q (w 0xb5c1c8800f0f0e 0x14141e083c305ce 0xa24143807100ea 0x105c140803905fe) (w 0x18ac1d4862c8073 0x105e10f83c285ff 0xe614080390fc1 0xa0631683a50c5d)) (q (w 0x1b021e8c3df07a1 0x18c2282c6910746 0x822304c62b0746 0xa8c1dc42098432) (w 0x1a662ac857c8c23 0x1f423b6c2f508cd 0x43c0518047004a 0x98c1bc47718216))) (q (q (w 0xabc1e0478186fa 0x12bc38784908f07 0xed23c3c4710e1f 0x1f042d447b58e22) (w 0x1fd625783650f8b 0x20361cf84b5070a 0x20a611582330115 0x93a41bc33f0625)) (q (w 0x214e1bc8375009e 0xee242ac42b0831 0x22a3d0c3050f42 0x7aa42bc2c10576) (w 0x211242cc34d0692 0x1c142494845868e 0x149a382c4030666 0x411d84c30a22))))) (q (q (q (q (w 0x2176036810e8a4f 0x112234cc6990aad 0x41a42fc405053e 0x164083486180ce) (w 0x219614b844890c7 0xfc2433c151028d 0x14fa434c55d079a 0x12ba3ebc4af0fae)) (q (w 0xe143da486b8b52 0x167c2d085a890db 0x21c625084af10df 0x175228fc51f03b9) (w 0xed418280d701c6 0x163c2a885390922 0xe14250859f0b42 0x11bc17882f70c7e))) (q (q (w 0x167c425830481af 0x35c25082f78162 0x35e237863f070a 0x43a248c59d0945) (w 0x1e442b2453981a2 0x163e20183f1095e 0x124a3c8c28f0779 0x18dc20183f10dee)) (q (w 0x1d063a083f08def 0xbc4425c42108cd 0xeca43ac30f10e7 0x212a386c5a50e1a) (w 0xa5c3a048778902 0x156429f48798806 0x12bc43784a690f7 0x7dc06b884a90df)))) (q (q (q (w 0x1f7443ec429074e 0xefa43fc63d0c5a 0x220e178888185ea 0x21dc43f86311096) (w 0x10ec315820b10ea 0xf0a43ac6370c5e 0x22044254877851e 0x13342d8487f8632)) (q (w 0x73625781cd1103 0x3d2442c399077d 0x209c43a40f58bea 0x1122413c4230bea) (w 0x18dc20187070e02 0x21d61df86308e03 0x16c4283c5130a0d 0x6f4289c4af034e))) (q (q (w 0xac1894887816e 0x21ce4398889861e 0x21f4445c43b0c55 0xefa43ec4810c7a) (w 0x220c318488d85e2 0x18b4425863710fa 0x212e317882710e6 0x21cc3ee84810931)) (q (w 0x18c2413c319104e 0x209e425882710fe 0x108c413839506e9 0x112434c83b28847) (w 0x212e18c83be904f 0x6aa211c4390845 0x211431848738a0e 0x21f631a84990976)))))))) (q (q (q (q (q (q (q (w 0x108c25b863d0902 0xc6424d442383ca 0x11241d9887f8802 0x223e21d862b052e) (w 0x2246444820b061d 0x16842a88575111d 0x1284242859f8b3e 0x12cc31a846708de)) (q (w 0x34418b488f8c7e 0x10a4210888e9127 0x108c31f8385073e 0xc642678826911f) (w 0xcfc24c48958932 0x223c1e08630912f 0x18d40f5826f04d6 0x1c6c383488f8846))) (q (q (w 0x6bc01481469133 0x10043a0489b835a 0x223c1ba862e8e83 0x108c0f5826f04ca) (w 0xa5c41342658c6a 0x108e25983850fba 0x223e25d84631129 0x12ec237859f0941)) (q (w 0x108444784688b3f 0x10ec31582970b3e 0x18fc1c282650852 0xbac24c4421873e) (w 0xd9c074874a8b3f 0xccc2bd85d50a92 0x112441382f90af2 0x10ec31582970846)))) (q (q (q (w 0xe1431e84bb073e 0x99415c84290c7e 0x18c4210863d0806 0x1e2c18044218c6e) (w 0x12ec14b81f70892 0x15cc22644239116 0xc0429b85a70af3 0x1d023c5c2970742)) (q (w 0x15342ae849b079a 0xc7c18d81dd0a3a 0xa5c0fb878b0632 0x17cc314843b0c56) (w 0x10a420a84510c66 0x94c31b82650572 0xb34316863f096a 0x18bc16581eb0c62))) (q (q (w 0x1d0631a82650842 0x18f43ee84030845 0xb3431683a10e82 0x10a431884210c5e) (w 0x108631b82650572 0x108e135826f0781 0x1082391c723095d 0xb9c1fd44238846)) (q (w 0x18d421181eb07f7 0xfc2132c42104ca 0x10e413244218806 0x108e28c81dc84cb) (w 0x146622488030941 0x18943a0c1cf0c4d 0x16bc25788930f17 0xe141d985570ab2))))) (q (q (q (q (w 0x11bc25245af873e 0x82c2d7863e904f 0x18ac14b88910632 0x9c08745af8876) (w 0x17d43f78317111f 0x1fba2d7c5af0006 0xe5c1ba47ef8bea 0x16bc449c62f0482)) (q (w 0x22422d7c63503d6 0x18c419f88958876 0x12cc31f45af8b5e 0x227e058810e913b) (w 0x9f418288a180b2 0x153c2d385290a6e 0x18ac0fb82970766 0xe8431b83190876))) (q (q (w 0x55c20948a38c5a 0xe1431a88a30936 0x228e31a81eb1126 0x20a408580e906d1) (w 0xb0415d80b10176 0x17cc3148301060a 0x16a42d085450c66 0x15162d585930a76)) (q (w 0x15142d0c3190785 0xa54147863703ee 0xdfc02a8270852b 0xa3c14d85b7052a) (w 0x9c644f830480ab 0x164138831909e1 0x164c29d81f704fa 0x16b42bd852d0b56)))) (q (q (q (w 0x1322138c637095e 0x9c414a805506fe 0x1d0431a81eb095e 0xbfc31586250c5a) (w 0x16bc45186310876 0xdd202ac265113a 0x18bc138c2410722 0x228c3188055052b)) (q (w 0x22742d7863503d6 0x153443440558c7e 0x442b84c1080a 0xc1411982c1002a) (w 0x14dc378827d0602 0x15642d385670a52 0xe841d985570a9e 0x104a296c29703ee))) (q (q (w 0x6c424d815382a6 0xc6419185d50186 0x18a421d862b0a5a 0x114431a86330be6) (w 0x18dc44e8253082a 0x7ac44983850c5a 0x15444e85af0c6a 0x14de14783c08827)) (q (w 0x6c229dc84b0601 0x11bc0a884a505ee 0xc641578607030e 0x22741cd83bf0782) (w 0x324078885a85ef 0x61c0a881b1097e 0xf041a782af04da 0x17d417b837f077e)))))) (q (q (q (q (q (w 0x7dc17f805503d6 0x104c318843b0c56 0x22742d7862d0c6a 0x77202ac63f0c6e) (w 0x15f422742f78a3a 0x12dc1d985570ab2 0xdd2209c2970806 0xdfc1c2862f0482)) (q (w 0x182444883190826 0x18dc318843b0c56 0x15431e863503d6 0x15161e28466897f) (w 0x6c22abc48508cd 0x18943dc80d1005a 0x12dc2fa86f7037a 0x18d42ab83c50c7a))) (q (q (w 0x16ac3a084ae805b 0x6f424985910b26 0x7b418b80d10c4a 0x100c25b83a7005a) (w 0x175414a86370c7a 0x18ac44883190682 0x18d40f584bf0876 0x104c445402d80aa)) (q (w 0x18dc31e87dd070a 0x189214ac62d074a 0x11ac25fc7710362 0xc1423780b1034a) (w 0x12dc18c86f70e2a 0x15942bd853d0c5a 0x18dc31e840307e2 0x15ec2d684af09e2)))) (q (q (q (w 0x18ac0fb83f10aca 0xe9414a86310876 0x18f420184b703d6 0x1542ab83c50c6e) (w 0xa56016862d0c6a 0x18ac17f87dd0825 0xdfc1c8843b0c62 0xa54317824106ea)) (q (w 0x18d40f58637005a 0x82a016c0550c7a 0xb431f4055911e 0xa5638684ae805b) (w 0x1bc22c8c33b1129 0x153c11585a70a52 0x18fc1c283b30a5a 0x12640fb82970632))) (q (q (w 0x18a421d862b10fa 0x105422886330be6 0x14a624081e50c6e 0x14a22a5c5590a95) (w 0x18c4316835d0502 0x14a442284988a53 0x12040f286350b22 0xbbc1ba4529805a)) (q (w 0x12ba2c8c4250932 0x164431745a99102 0xb424084670a52 0xe14219852c8a53) (w 0x18ac0fb80d70a5b 0x225431687dd0876 0x114431985f30c52 0x18dc294863d082a))))) (q (q (q (q (w 0x35e016863f05e2 0x18da2c7c58f0c6d 0x1c2c38345919132 0x18b43ee81f70de2) (w 0x8a4122862b1122 0x18f406b862f06ea 0xbc423786370a52 0xbc443a802d05ea)) (q (w 0xbfa06bc02d05ea 0x35c44a82810e3a 0x35e01682f105ea 0xdd431783850825) (w 0x10ec3158413884a 0x14a431e83390c62 0x18fc18c84670c6e 0x16be06b802d05de))) (q (q (w 0x2c4303c7710361 0x6f429e8625060a 0xd242b285d50af6 0x100c37b863107e2) (w 0x10ec31581f70826 0x119c1e2846b0c6e 0x16bc31682ef0632 0x14a431e802d0c7e)) (q (w 0x14b443c441381ae 0x18cc2f986290fba 0x14b631681f70c7a 0xc1405881a5097d) (w 0x15942bd853d0dee 0x69631b840307e2 0x16408780c30f15 0x17541e1828f04fa)))) (q (q (q (w 0x14b431881a5064e 0x15ec2d68451095e 0x158c2c9852b0aca 0x18b40fb840307e2) (w 0x105431f863d0c6e 0x18ac23383c508d6 0xa5c1d941a58876 0xdfc1c786310fba)) (q (w 0x153c0d2862f06ea 0x7dc1f885610b4e 0x18ac448862d0806 0xb431b843b084a) (w 0x119c1e285290c7a 0x224206bc41301ae 0x10ec30482ff0672 0x722016c02d01ae))) (q (q (w 0x108431b40d78b52 0xb4258863e834b 0xd9a016c5290c7a 0x16b4257438f81d2) (w 0x12bc3e283668827 0xf0417783c2884b 0x14a60fb858e897f 0x1bc2295c1f704f1)) (q (w 0x10e4016452d83ee 0x42a2b0c3fb005b 0xb5405085a9814a 0x42c023810e8b5b) (w 0x18261cd81ea8b5f 0x1e2a37bc6350ac2 0x3c08780250366 0xc2416884650bea))))))) (q (q (q (q (q (q (w 0x13b409e4465805a 0xfcc2a681c1037a 0x16342b1851d0926 0x11e42d3859303ba) (w 0x16440f885a50b56 0x1754232858f095e 0x441df83190682 0x17d42f98629001e)) (q (w 0x94c31b84030c66 0x18ac1d386f703d6 0x18bc2d682d10876 0x18d431f84b30ac2) (w 0x16ba09ec02d078a 0x16b409e83bf0612 0x4f637b8561005a 0x15942bd853d0a75))) (q (q (w 0x18b417f81f7034a 0xae437b813d059a 0xf1421d862b0c6e 0x133c1f8413d805a) (w 0xc0429f85590ace 0xc6431682ff03ee 0x4f431e8499112e 0xb415c83c508be)) (q (w 0x4f621d862b0c6e 0x16b20d2c2630991 0xc02232c02d0ac2 0x69421344cf8f1a) (w 0xb240f5813d04ca 0x69631a802d08ca 0x119431a82c90c11 0x16bc0b442c9805a)))) (q (q (q (w 0x13b61df83090bea 0x13b228ec1ed04f9 0xb423281a50592 0x1342fa8168834b) (w 0x9041c8842706f6 0x18d40d282cb03d6 0x13609e802d04ca 0x66a09ec12507a1)) (q (w 0xf94241419b8246 0x99609283d4834b 0x6620b4c12102d1 0xf9424241998246) (w 0xf461f184368593 0xff21eac0710b05 0x74c3a043e3824a 0x10de25b870687fb))) (q (q (w 0x802232c3dd08f9 0x75c11e420183aa 0x8ee0eb823a847b 0x11fa206c3d90819) (w 0x46c0ca447d87ba 0xb1e0ec82c6832b 0x7fa162c1d90589 0x4741e541ff83aa)) (q (w 0xf2608e83c88797 0x1fda1e6c11d0799 0x12dc39d447f8972 0x121625d86108907) (w 0x592276c1d70a4d 0xe843d041658232 0x14ee0eb88288a4f 0x215a29ec39f10d9))))) (q (q (q (q (w 0x12e4382453f83b2 0x130626080008ac3 0x7a000c4c30001 0x1394094401f89a2) (w 0x134627381288987 0x5b2094c4e90251 0x145c0ee416d89de 0x77628d81dc89cb)) (q (w 0x5b2257c5b1095d 0x156426f416d8af6 0x7e2ac801e89bf 0x1392273c5990ab5) (w 0x162c26944e58b36 0x13462c584d089a7 0x772211c58b0845 0x153426041dd8ae2))) (q (q (w 0xbde2a682f68983 0x3a000c5110001 0x494007411f823e 0x486090800e824b) (w 0x3a091c123001d 0x187400744e98c2a 0x1446310800e89df 0x3a28bc619001d)) (q (w 0x1c097400f8b6a 0x2e005812e800f 0xf2a006c00d025d 0x76c1e4412f83b6) (w 0xf2e0ed83cc8793 0xf22097c3d7025d 0xf5c1e543c987ae 0x9961ef82648797)))) (q (q (q (w 0x1df21e6c3df07c5 0x12d429e43e38ef6 0x14f617383be8a37 0x1536192831d05ed) (w 0x10da2acc2630779 0x15741e544cf899e 0x13621c804c8ab7 0x119a295c2310a55)) (q (w 0x158e026813d1106 0x15960e780d10c49 0xfec31a856303d5 0x128a2b1c63503d6) (w 0x29c2344567902a 0x2c00381228ae3 0x119c2b882d48af7 0xf0415284448ae3))) (q (q (w 0x158e02685630736 0x6bc0d680cd10cd 0x162e391844c8b07 0x7aa248c7090921) (w 0x164e31a858f8732 0x11b22ccc2e90ed9 0x4322cdc46905d6 0x169e02c85a581d2)) (q (w 0x21542b685750899 0xf04147863f0856 0x18d40f583990c72 0x214c3178231009a) (w 0x18d40f5839904e6 0x16ae1e2804d0c72 0x18e442a856f0825 0x16c621f862a8b5b)))))) (q (q (q (q (q (w 0x119a2d5c5630b56 0x7ac1cc85ab111a 0x7ac1cc853d0c6a 0x51408f453d8c6a) (w 0x42c0d9804701de 0x11408145ab821e 0x15122dac0f1021a 0x13c429e45458572)) (q (w 0x182605082d48beb 0x11b2308c39b0a79 0x181c2d54615878a 0x73c31280c30b57) (w 0x14f40f283570c4e 0x25c05746078ac6 0x6c204bc10b0206 0x73c31280cd028a))) (q (q (w 0x3c407786270fa2 0x189230cc34f012e 0x1f440e780cf0b56 0x25c07880ef0c4e) (w 0x9b430c86070682 0x7942b186110782 0x1e0a2d5c5f50a7a 0x10ac2c545f58736)) (q (w 0x16ac02686390b17 0x113440184a2809b 0xe6c29b804c8b57 0x1c3e8404d8a7a) (w 0x11aa29bc00b001a 0x7bc29f46078572 0x18660de870e8c23 0x18560c482b90c29)))) (q (q (q (w 0x21ba026c04d0c7d 0x188631c861d8856 0x1bde0cb80c9035d 0x1c1618b82070fa1) (w 0x16c631783a70b61 0xc5a17fc43f05fd 0x3e43e880cf040e 0xb343c083750486)) (q (w 0x1342d8839105fe 0x13644e85630a7a 0xefa17fc5650c4d 0x11c431f453d8b26) (w 0x116a267c1f7099e 0x150c2c0836b0386 0x11c421586270af2 0x10e431c82310c7e))) (q (q (w 0xc6431584cf0c6e 0x1c020e1c28f057e 0x18e431f84710856 0xa3c0e1843b087e) (w 0x164c026863b0782 0x7ac19c862d0632 0x62439541c38c6a 0x21ec312845b0606)) (q (w 0x21ac39386190ff2 0x175418c863f08e2 0xce431682bf0692 0x13431d863503d6) (w 0x70e29e863d0386 0x115a2b1c1ef0a75 0xbdc2b4457988de 0x16c6034810e8b03))))) (q (q (q (q (w 0x7ac1df82e7105d 0x70c31785930c6a 0x222404e87d08387 0x13c3e846198626) (w 0x22241ba8379013a 0x10e42c847018626 0x214c31f870788e2 0x18940c888868e17)) (q (w 0x43c3e88627019a 0x1c2c1e0828301f2 0xa0e1ba8379009e 0xce4173882f0501) (w 0x18d40f581c3077e 0x228418141c38b26 0x151c3aa878904f6 0x10cc2bf42818a92))) (q (q (w 0x12242274547886a 0x12342b9858d0926 0x3a43fd457f8b1a 0x1c2e0fb87568b27) (w 0x1122386c7230891 0xd1c29e47158856 0x14f631a81eb0386 0x9e415c822906e9)) (q (w 0x1c9c3c4852f060e 0x11bc28c471d8ede 0x1cee278853c8e57 0x3a408580df0205) (w 0x18e4118828106d6 0xafc26786370872 0xc6431e862d0a2a 0xa061e0826d051e)))) (q (q (q (w 0x1654267c7db089d 0x10e431b8403086e 0xbfc3824595851e 0x25c07780f105b2) (w 0xa041a08595088a 0x18ac1cd83c104da 0x18ec23883190c5e 0x13429e81e50c7a)) (q (w 0x61a140c63f0e76 0xc5a2cac7c702aa 0x1f044354705804e 0x18e421584a28e83) (w 0x21ac3d187078e0e 0x13431d84710632 0x8c43fa47578c7a 0xa043ab863e8edb))) (q (q (w 0xae418742818e76 0x1bc41b2875783da 0x14da3b8c7bf0a86 0x6410045378c6a) (w 0x1dee1af84568403 0xc4a3bec2970529 0x1e3615c878b818a 0x1db23d0c0e910c5)) (q (w 0x15418a478d8f1a 0x1ee618c877c80ab 0x9ec13c85210401 0x80619783ad09ca) (w 0x12923dfc40b089d 0x11c43e2c86b0f46 0x1fde21584a08feb 0xc5418780a105b1))))))))) (q (q (q (q (q (q (q (q (w 0x20a615c8366902b 0x113a42bc4390c6d 0x1f6c31b885b8806 0x1e3431c84390826) (w 0xccc2ea87dd0632 0x1cba3c6c2970c7a 0x1e343be472f840e 0xc1400a827e8f1b)) (q (w 0xe1431f486983f2 0x684232478d8f1a 0x9e2232c48d0926 0x2436c25b04ae) (w 0x9f413c803d002a 0xc1404882c6802b 0x5429a486f8602 0xc041828091058e))) (q (q (w 0x3dc125837a8123 0xb410881dc858f 0xc0443782b90a66 0x14ce31d86290c66) (w 0x12c03480a10fa1 0x4341bc837b0216 0x4a421a844c8a6b 0x15741e48459033a)) (q (w 0x1efc246840905ee 0x1bfc2c284710f0e 0x67620987db0ede 0x21be224849f0919) (w 0x1f6c42b883b0c71 0x1bfc43784030826 0xa5c20987db0ede 0xc0c15c846690df)))) (q (q (q (w 0x1f74437863e90eb 0x254162486f8c7a 0x1f4204ac45908ae 0xdd41bd82cf01ee) (w 0x9e401e823c858b 0xb34417403d84fa 0x20ec0ce423d86fe 0x18ec2388297086e)) (q (w 0x18cc1c6838b047a 0x18bc31e85f30c52 0x1dbc37f886f0f1a 0x67631f84130fb6) (w 0x804114872f0589 0xbe41bf86290c66 0xccc2ea83290632 0x80631b87270a5e))) (q (q (w 0x804162c25d0899 0x67420987db075a 0x1e34317886f0c7a 0x10de42d863c8403) (w 0x97612e82570831 0x104c3ed84370401 0x1c020cec19d075a 0x6743be4201859a)) (q (w 0x1c0607b8838886f 0x1e2a101c203061d 0x92c380482f8632 0x21be166878a8e03) (w 0x67431e87f50c7d 0x11c43fb419d8c76 0xc64437819c90f3 0x17543c6862f0fba))))) (q (q (q (q (w 0x67631e84370666 0x11a221bc0230fa1 0x81c18a478d88de 0xdec05282d6840f) (w 0xe44120827110df 0x21641df487d83ca 0x18b431a82830baa 0xa0e31e819d0c62)) (q (w 0x15742a684330945 0x7dc17d84570792 0x18cc18c879104f2 0x14bc14184710c52) (w 0x21ac39385850f46 0x18b41ba82290ede 0x67431884150c7a 0x6741c986308507))) (q (q (w 0x18c431a874285f7 0xa0c16b80a5033a 0x21f40e181e105f6 0x18fc31d819d0c62) (w 0x18c413982808387 0x6743188605033a 0xa0c1bf87c48507 0x18fc31d84710386)) (q (w 0x10ac24841c38c7a 0x18ec23881c30c72 0x1320e1c63d0c7e 0xa0e0ce86310c0a) (w 0xa0a248c5290c6d 0x67431881c30726 0xd94115854c8507 0x15742ab82b90602)))) (q (q (q (w 0x12440fb83c50796 0x18d420a84390c6e 0x18b431e86290c66 0x70c02681e108a2) (w 0xa0c317819d0c62 0x21ac3e0876f0f12 0x1812141c63f0c42 0x70c026828306fe)) (q (w 0xc020e1c19d0c62 0x7dc182428383ee 0x39e08080e68923 0xa44080c4330891) (w 0x78410b88148523 0xefc18c87068a53 0x18c443587a308e2 0x18fc31d863d033a))) (q (q (w 0x1c1c1c882808e0f 0x67431882730a7a 0xbee17d87068503 0xbec383c5290785) (w 0x18c40e18281067a 0x133c2094281833a 0x1db431c42fb8806 0x18bc17d86370872)) (q (w 0x85c18782b9059a 0xefc1e1837f051e 0xa04026833d0c7a 0x6760ce86310386) (w 0x1e320e1c24f06f5 0x1d4c3de424f878a 0x1c74450827c8503 0x1d5421c863703ee)))))) (q (q (q (q (q (w 0x133e31882970826 0xa0614b82810e4d 0xe5e1cb839503d5 0x2c413e83b10609) (w 0x3cc086810b00b2 0x1dbc20987890eaa 0xa0421c863703ee 0xa0631884cf06fe)) (q (w 0x1fba103c0cf040d 0x3cc1bd810b0496 0x133e38883b68763 0x18b41d8837f052e) (w 0x16da388c6310502 0x1fbc2ea80670226 0x18b4085874b021a 0xdbc44480f48e3b))) (q (q (w 0x1c443be83190e3a 0xa0431683b106fe 0x131c3d540f58c62 0x3d43174281807a) (w 0xec62c0840c81eb 0x14d62db80f30a69 0x10da2c0c2ed012d 0xdec08680a10096)) (q (w 0x10de079884f06f2 0x18ba388c05904f9 0xdfc3104437886e 0xeda3a5c63f0e87) (w 0x7dc388478d852e 0x10da388c71d021a 0x1f4207ac0f50e96 0x16428e471d8196)))) (q (q (q (w 0x1d2e088851d862a 0xcee1a1833b03d5 0x1ef61c5831b0765 0x1bd617782690de9) (w 0x126a3e2c86f06e9 0x100422447ef8802 0x21f621c83d290df 0x3d2440c21f0935)) (q (w 0x3d43178393077e 0x1dbc2c284569107 0x1f1438f83c0911b 0x18d44228391068e) (w 0x674441833f0c5e 0x1fec18340f581ea 0x3a421c863703ee 0x1c9c43d854b06ce))) (q (q (w 0x18ec07a8385057e 0x18623fdc6310c7e 0x3a41b382b901e2 0x18dc14b83b70e22) (w 0x153c297854b0872 0x3d41c287090e4e 0x1fec316863f0c62 0x1c4620083f48c33)) (q (w 0x1fee0f081e50a79 0xefc085837f071d 0x21ec2a583070162 0x10e431b81f70e4e) (w 0x186431d80f5057e 0xd74383873a871f 0x18641c7862d01ea 0x10ac2298518871f))))) (q (q (q (q (w 0x1db411885ad052e 0x18e431d80f5070a 0x11bc3fb45198802 0x1c242ce8619892a) (w 0x3d41c28639033a 0xe3c318863f0a32 0x1c1e1bf87908a33 0x1c1c3b684530941)) (q (w 0x16b42b9859d0892 0x3d4118863b0e12 0xe3c31c842b0a32 0x18fc0ce849b0802) (w 0x3d41c287b9071f 0xc0c2c9836a88a7 0x18c4229863e8a33 0x164e1c2877c88a7))) (q (q (w 0xa0e3eb82bf0505 0x114c19f862d10ae 0x18ec07a838f0632 0x152c28c4707833a) (w 0x18e4118872710f6 0xcfc31682bf0e0e 0x3d41c7831908a6 0xc3a07ac19d0c76)) (q (w 0xb6166802d0436 0xfe4233842b0e55 0x100410d8891052e 0xdfc31f863904e6) (w 0x164c318438f861e 0x8f43be43f98632 0xfe431783190c62 0xa5c38a445381ea)))) (q (q (q (w 0x21ec1c580908a33 0x7dc393877d0a5e 0x11442f98629052e 0x18dc1fc83190c62) (w 0x114c31680f50872 0x15cc14b883a8123 0x2441fcc6390e12 0x1264048c6310c7e)) (q (w 0x18c41c28827033a 0x114e31f87090b3a 0xe3a2c9c42b0c71 0xb61668201005a) (w 0xc4c44487010e39 0x244229862f059a 0x11bc250859301ea 0x18c40ce802d092a))) (q (q (w 0x114c317863f0122 0xb6384859d01ea 0xf41c7c1f710ad 0x1ef418f84230a4a) (w 0x105414b877d0522 0x18fc31886290c66 0x1c242b9854f08a6 0xb431687270a5e)) (q (w 0x146431c45938802 0x18fc31884010b26 0xa022c9c7090ae6 0x125423784a10866) (w 0xa5c3be87bd063e 0x18c40ce86290c66 0x153c229863f0122 0x1c9c29787090b3a))))))) (q (q (q (q (q (q (w 0x18b42c9838f082a 0x18640ce402d805a 0x1c242ce863f0122 0xb601686390b26) (w 0x14cc292831f0845 0x18cc20a838f007a 0xa5c1fc84510c52 0xe2c393887b0a5e)) (q (w 0x18b4318863f071a 0x18bc016837f0402 0xb604880f508a6 0xb4026834b082d) (w 0xf0a01ec19d01ea 0xf424d4091842e 0x3d4016804d0696 0x1d6c026402d833a))) (q (q (w 0x3d627384c2807b 0x4320cec02d1115 0xfe6074820180da 0x16dc211c0f30401) (w 0x10c11c44538226 0x128420d84750087 0x14ce08985d48473 0xb4315843b0c41)) (q (w 0x131c11d45938c7e 0x11bc24c44c78f56 0x11740cf847c8c33 0x10ac11c447d88ae) (w 0xb431486330b5a 0x21ac2b687090b3a 0x95443742398c72 0x188634c844c84ab)))) (q (q (q (w 0xf521cbc39706f5 0x13942904699817e 0x1486237857089cb 0x1c9c237887b10e9) (w 0xb4418947018b22 0x1c56027810c8e0f 0x10a2c4c2f70b11 0x15b43ed841b10be)) (q (w 0xf1c43584130b5a 0x10ac01686290c66 0x10fc31b40438c72 0xb4315819d0086) (w 0x164c1c2838d0716 0x8f431f863b0c62 0x164c31f83850c5e 0xb4c39940438c62))) (q (q (w 0xdfc2428534833b 0xe1431787090a9e 0x8f6318863f0b26 0x10ac2b9886f0935) (w 0xdec12286390e12 0x3cc016862b0c7e 0x8f418c83ad0fba 0x18fc1c2862f0086)) (q (w 0x10e2c9837f0c62 0x42a11ec2e705b1 0x175407987e10d32 0x10c016862b08a6) (w 0x164c31f83850c5e 0xafc18140438c62 0x114e15f8300875b 0x164229ac71b0925))))) (q (q (q (q (w 0x1c243f6459388e2 0x11d4059808a8d33 0x115c181801b03e6 0x18b42ea82bf08a6) (w 0x18cc18c833f069e 0xef20f9c5f30c52 0x8dc11781f30e86 0x1dbc2d6887b0b0a)) (q (w 0x1dfc31d83c70e4e 0x18dc31a80430ff6 0x18ac21d8639087e 0x1dfc01e863f005a) (w 0x18ac31a80430ff6 0x16b201ec62f005a 0xf1c23888790ef6 0x1e8c3b785850c5e))) (q (q (w 0x18dc01e863d10d6 0x18ac21d8639087e 0x16420f9c63f005a 0x1fec18c833d0a42) (w 0x18ac21d843f027a 0x13401e863d005a 0xf0c02181f30c76 0x18d402187fb0efe)) (q (w 0x1f1201ec02d0c56 0x7ce422833f0722 0xc640f985930c79 0xf402187fb0c6a) (w 0x18ec1e385ad0452 0x10ec31c843f0c6e 0x7ce016862b0c7e 0x84424d82550471)))) (q (q (q (w 0xe4443c853d0c7a 0x1f6c0f983bd06fe 0x21ac20985ad0f46 0x1fec3bf863b078e) (w 0x10fc31b86350086 0x18ac21d86390856 0xf41ae863f005a 0x2c41ea810e83e7)) (q (w 0x155c31682d30e02 0xc641a5833d0c7a 0x10fc09e87fb0c6a 0xf4016862b0876) (w 0xf0c02181f3009a 0x18ac02187fb0efe 0x6b2016c635005a 0x2274016403d8312))) (q (q (w 0x10e26681ca805b 0x6920f9c2a51089 0x14da117c49905ea 0xbc40d2423782ae) (w 0x188424241a5892e 0x3240cd42398546 0x189412ac1ad0362 0xb40a88627039e)) (q (w 0x12ac2d542d38a6e 0x18e41c787b28723 0x44c215810d0a4e 0x1f442ea839101e2) (w 0x2c406680c30c5a 0x189437b81b10aca 0x16dc1518627039e 0x11bc29b8151030a)))))) (q (q (q (q (q (w 0xb425582d3092e 0x8dc18c86310c7e 0x1894061810e846f 0xdfc1c2843685a7) (w 0x113c2be87530766 0x18ac31b82970806 0xc64255843b0872 0x14cc11c438f805a)) (q (w 0x18940d885b70186 0x14dc0e78151030a 0x10ac01684ab0c4e 0x18c418c838f0c72) (w 0x8de31f82370c7a 0xe3e23d84790a8d 0x6ec03682d30ba9 0x151c31585b70382))) (q (q (w 0x124c14b829f0546 0x18a4319844f0896 0xb4e20584ab0be6 0x12ac14f8409089d) (w 0xe44169838e8723 0x126431e847b08f2 0x1bfc25284a708de 0x15442a987db0f46)) (q (w 0x17cc31486330aaa 0x14da169c02d0956 0xa8c1c8c5b7030a 0xb425582d30766) (w 0x2bc176837685a7 0x8c3e885b50096 0x189408587fd0186 0x189c0e787e101e6)))) (q (q (q (w 0x10de1bf83850c5e 0x61a290c4cb0a6d 0x3940878155010e 0x1f7419985d5018a) (w 0x10dc16985210c7a 0x8dc318863f005a 0x8de077878e810f 0x175a169c5a90625)) (q (w 0x3f40704437818a 0x1e7c19984368a43 0x151a21bc3ab0cae 0x8da293c4090816) (w 0xc8c323423781e2 0x14ce05f80cb0bae 0x1e3a29ec39b0b1d 0x1c327800d0016))) (q (q (w 0x154e17382d48aa3 0xdd22aac2ef107d 0x12322b2c37b014a 0xac106457d8dfe) (w 0xb9c304458f8432 0xd540f083588b23 0xd662c4846486ab 0xf02232c64f0aa1)) (q (w 0x9c18a4551855a 0x151442a4589821e 0x164e02b81028a8b 0x1132292c4d10a49) (w 0x1e5c0ba45a98852 0x13ee27d81768b57 0x16b641d81630e49 0xf8c41687bb0fe1))))) (q (q (q (q (w 0x5bc037807300ee 0x17ce410810c87c7 0x8f418a43e387c6 0x1826067860c847b) (w 0x432310c09f0245 0x664236462f81f6 0xc4c10c820a8c67 0xb3423646ff862e)) (q (w 0x1c6e16686328e03 0x1d8a1f1c44307c5 0x1fa438ec0cf0196 0x1cc43f880710ee6) (w 0x43c3f9871c8e4b 0x1832392c7310e4a 0x33c06587770fe6 0xe7c3f882730e62))) (q (q (w 0xa2c18b47258e4a 0x43c0858773014a 0xa2e39887f10e4a 0x201a392c43b0d81) (w 0x10e435f472b81f6 0x12b438181770272 0x16a2381c3e30c62 0x10e41e984270536)) (q (w 0x1a2438185730952 0x71a254c81b1072 0x16a60b181750a16 0x18c425684a90a0a) (w 0x20e4404881907c6 0x19c2e186631036 0x32c416804b0092 0x42c068880b019e)))) (q (q (q (w 0xa2c2f980591036 0xa2a254c28b01e6 0xa241be45f38fc2 0x1834395810b0142) (w 0x12a42f9807100ea 0x4ac0c344a98516 0x42c011807100da 0x18ac25685a88e07)) (q (w 0x16a625483a307c6 0x1f9409c86f90355 0x6442d485050872 0x1c0c31588090cba) (w 0x1de441c80d10bf2 0xf8c256837d0142 0xa2c02c84a90746 0xf8e08580230162))) (q (q (w 0x12c34280cb1059 0x42c01183e30512 0xf8e25483a30742 0xa2e1f180f30515) (w 0xf8e2ef80cb0ba5 0x116a145c28b0be5 0x1f6436b44a98322 0x75427281fe8a0b)) (q (w 0x116e3fc845a83ff 0x5da272c43f0d95 0x9bc21345a980c2 0x1d3a120c24106f6) (w 0x34a137c0cd0192 0xf22f9c0030012 0x13340b981c70262 0x334310403d8f2e)))))))) (q (q (q (q (q (q (q (w 0x1afa2fcc1b1035a 0x62c0e346f98272 0xe41454703839e 0x1cae0f983c08073) (w 0x1fca398c2190419 0xa6c227473380e2 0x1be637c864a8e77 0x12ba3a1c4bb10c9)) (q (w 0x1c277475b9062 0x1a3b9c6d30016 0x6042bd47798302 0x2c00385fc8ef7) (w 0x1cc08747918cce 0x1eb23e2c0c10f73 0x343c847ad81f2 0x1f5e05f87e88fa3))) (q (q (w 0xdbe1b782e905b1 0x6ca3eec2e905a9 0xccc2f041b38146 0x73c23247e58d6e) (w 0x73c33347e98f22 0x4ba3f6c00d08ca 0x9e23f8c4c50abe 0x8c413d48078462)) (q (w 0x1ac037800e9013 0x1cc088480b80e6 0x1a43e94111819e 0x172a3e9c0d100ce) (w 0x1e7240cc5cf08e2 0x12b40fb829b00c2 0x9041e884269037 0x16e2120c04b0092)))) (q (q (q (w 0x8ac29f482180c2 0x554070422b8466 0x181e2378606905b 0x204600488110fc5) (w 0x1682418c37f1095 0x44c11c483f851e 0xac40f542398666 0x88c0a942af855e)) (q (w 0xada0a9c4970932 0x112a111c2b503be 0x11841e942b58806 0xf4e2c2845c856f) (w 0x82a425c23106d1 0x205616c8815000a 0x1c36259842b0e19 0x5da42bc1630835))) (q (q (w 0x1c64209485f8eba 0xc9c2ec4719878e 0x60423248658cde 0x195c19385d690df) (w 0x126c0ab846490eb 0x744437862490f3 0x5ec0d8486f839e 0x432441c0d1021e)) (q (w 0x222e18c83bf01fe 0x223e2e983270a21 0x222c03b806b0565 0x222e18c84f10786) (w 0x2c3d4800d111d 0x220c24d81e30ef2 0xc641e1888b043e 0x47c2fc488b90de))))) (q (q (q (q (w 0x1de4005800d111f 0xc9c2f148938fb2 0xc8c36248958642 0x1a9a44ac8950bde) (w 0xccc2ef489d9106 0x2274441889f8d36 0x21bc4458893112a 0x6cc3fe48838302)) (q (w 0x29c0cd41b38192 0x794159446388c6 0x227c35347fd83c2 0x8c4373488b912a) (w 0x177419186849127 0xc4c23181ae912b 0x227e2b98448913b 0x2286187821b1121))) (q (q (w 0x228e36083230bd5 0x1cf211dc5250475 0x18f4193862d01a2 0xf0c0f5821f0936) (w 0x18d418c87fb09e2 0x1264068889c8a4b 0xccc191863d0c5a 0x220c2ea85250c62)) (q (w 0x744255831910de 0x3940aa85368a4b 0x18f618c86250186 0x119406187c301c5) (w 0x74418c863d0302 0x126a0e7c525039e 0x222a10dc30f0436 0xec2292c3190936)))) (q (q (q (w 0xec61ec81d503de 0x119231ec2970c89 0xce43bf47c3830a 0x210c1e148838782) (w 0x22961578186913b 0x1e3a2aac33d0aa9 0x1642453c0bf0182 0x2941b745918612)) (q (w 0x9be068826e86df 0x20ea453c0c3114d 0x324299483b8966 0x15ee006857a8a67) (w 0xeb241ac4b31069 0x3042d843ad874a 0x1fa63f687e89153 0x1ef2295c3a70a55))) (q (q (w 0x87429447bd8742 0x21e14580868a53 0x86a3c6c4bb0f19 0x1f542ab421b8686) (w 0x146625d85188687 0xa0a263c1d7098d 0x1f640a94283874e 0x155e07c881082a7)) (q (w 0x22621d8c1f70761 0x12c43c347ed896e 0x20461d488688f0f 0x1efa3bec4bb0ef9) (w 0xf6c2a347bf896e 0x149e1ec85268a8f 0x9021c7c3db071d 0x12e411c4241808e)))))) (q (q (q (q (q (w 0x15fe25b857e8473 0x1ef201ec1d10079 0x12cc14847bd896a 0xe961d284528523) (w 0x1df2229c3a30f19 0xe9c3b6477d8746 0x16b625985ac8edb 0x19123c6c4b710b5)) (q (w 0x110422186510922 0xa64030827c8923 0x9421d0c3a103ee 0x1f421b8c04f06e2) (w 0xb2423447d18cce 0x8c382485b8b36 0x1944201857e8e0b 0x6043f448698cae))) (q (q (w 0x22ae1bf83789133 0x173a456c3c707e5 0xfd2457c6970532 0x140a343f583ee) (w 0x7dc37048b18336 0x82c18a48b38d2e 0x22de01181b0916b 0x1bb245cc00b023d)) (q (w 0x1fca45dc6e10806 0x1ac08748bd80de 0x2306061810a917f 0x230e1d581d1010d) (w 0x10fc315829b0721 0x20d42d187db089a 0x18fc25586390856 0x9521c8c43903a2)))) (q (q (q (w 0x13445285a382a2 0xe441bf83c10c0a 0x12ac46186310ff6 0xe4643781d10c6a) (w 0x1ecc14d81f70f39 0x3c4316810d00b2 0x6c42fc80b105fe 0x14dc0c281510b6e)) (q (w 0xe4431b81cf095a 0x223a0e8c1d110de 0x50c08f42ff819a 0x33400741438bf2) (w 0x6ca1c8c10f0e52 0xe461c8880b02f6 0x1dc0bd81b30c01 0x334300407780e6))) (q (q (w 0x1dc221810f0e52 0x74443783910536 0x171203bc1d10306 0x110c005868d0536) (w 0x74403b81810306 0x170c14d868880ef 0xe462be85768367 0x14de36e84030dd1)) (q (w 0x15de36d84030dc9 0x73c2558391089d 0x34274407780ee 0x73e0c087790016) (w 0x1c005800d0a21 0x32440e43918dae 0x16de037862e8afb 0x1b5c315c00d0285))))) (q (q (q (q (w 0x18c43ec862a8c63 0x18ae0e8818110de 0x7440c087d90015 0x1b5c00546318c56) (w 0x7440c0862b0c62 0x744037810e8c57 0x5ec2be81068c63 0x74443781b10286)) (q (w 0xe3c25341438c62 0x742318c4a502f7 0x3ec2b8417d82fa 0x1ebc0cd81e90f0a) (w 0x6b40bf83cd021a 0x18ac0e8807708de 0x50c06880cd0192 0x2a03bc17d10de))) (q (q (w 0x32422084e90d96 0x6044378143019a 0x18ac03b840303a2 0x50e118841e80ef) (w 0x210a0bec2bf08ad 0xa842a3419b8736 0x1b4c23886d883a3 0x3409241e98dae)) (q (w 0x115e1ef80070016 0x1a4a08fc00d023d 0x195a2b8c5cb0536 0x21d4323462b88e2) (w 0x123e201848e8c6b 0x20ea233c2cd08cd 0x109a31bc8351006 0x864420463990fa)))) (q (q (q (w 0x22da10cc313062e 0x87424d4317804a 0xa6c31b463f843e 0x1de615c88aa8e53) (w 0x12923c2c4b10fe9 0x152c2ce83670c0e 0x126a303c7270e12 0x167431841a5834a)) (q (w 0x1ebe20881a48f3b 0x1fd61df815501cd 0x9fa0d3c191034d 0x17623fdc7270a5e) (w 0xcfc1e1480380ee 0xbe406783e2903b 0x2c003851687c7 0x1802420c6cf001a))) (q (q (w 0x1a34006800b000e 0x1a3c09c864490df 0xb403b862690eb 0x1dc0e9864090fb) (w 0x22ae0308692914b 0x22de32081630ca5 0x2c00680070c19 0x231625c87129187)) (q (w 0x202632988090c89 0xeca463c00b001d 0x230a464c3330972 0x1c27448c38d7a) (w 0x232e365800b001a 0x9ea3b9c00d0ee5 0x1b7a3aec1750eba 0xde2466c6570272))))))) (q (q (q (q (q (q (w 0x86616687810432 0x1bbe10b821d0ddd 0x1e0603b84b30825 0x6aa06bc07701ad) (w 0x1dc04688cf831e 0x2346208849a811b 0xd2254c2bf0951 0x1252044c2210112)) (q (w 0x1b6a1f0c3e507c2 0x1cd432983e58272 0x10ac42b48d382ee 0x235e03b865c91ab) (w 0x162a46cc1f704f9 0xbda46dc4b30536 0x3c43a748dd8716 0xa7408048df821a))) (q (q (w 0xe361c688dc8203 0x2376238847b0fe1 0x122622584890945 0x106a035c06b0219) (w 0xe141db48e18ade 0x2396078850291c7 0x1e02473c34f0931 0x12ba470c42b11c2)) (q (w 0xab41e140438086 0xefc1cc82ae91d3 0x2164476c3c311d7 0x3bc08348ef8bea) (w 0x166c16a4107817e 0x4c40d548f188da 0x6043d448f38162 0x12cc15188e291eb)))) (q (q (q (w 0x23de152885891c7 0xaba414c7c11051 0x23e61df83c10692 0x1a82247c4b7091d) (w 0x35a47dc6a30872 0x12bc283818f011a 0x4bc42b408d80ee 0x215c12784a291fb)) (q (w 0x15741e583f2849f 0x4dc09985008947 0xeca42bc15b02c2 0x215c0bb48ff865e) (w 0x180c34e867501ae 0x12d414584af0f2e 0x1aa432380770d36 0x240647a862d0cbe))) (q (q (w 0x10e402c880f0d41 0x12bc3cb8647021a 0x203e0748077096a 0x203c351842b049d) (w 0x15b43b081c70312 0x1dc25a886b0f46 0x2c44318176849f 0x10e435081390356)) (q (w 0x93c0b181c50d46 0x141c3cb864701d2 0x1a6c25a828b095e 0x1dc021424f80ee) (w 0x14040a7844e8087 0x2c403282970352 0x35c21d810f0d0a 0x141c301869d0cea))))) (q (q (q (q (w 0x1dc3848573095e 0x24040b88059096a 0x58c0b0815b0d46 0x197c323824f0086) (w 0x1aa434d84b50516 0x1d6a127c8f50c5a 0x12ba3adc07702c6 0x2c4350813910e6)) (q (w 0x1dc074810b0872 0x1a940c8875b0d46 0x35c145869b096a 0x64434d84b50516) (w 0x191c32f824f0d4a 0x93e35488f50c5a 0xa2e086805902ed 0x128a407c039095d))) (q (q (w 0x128e28084c1080e 0x35c251806502ed 0xa2c0b0815b01d2 0x2343ba871702e6) (w 0xe434284b30f02 0x1a7433a84150876 0x4e422880770c06 0x128e3ba8780811b)) (q (w 0x180e0b1807702e5 0x1a8c30180390945 0x5d2046c139011a 0x1dc074810d00b2) (w 0x10e435181630946 0x10a251c08d0d42 0x1a8c0b184a30966 0x23604686a10872)))) (q (q (q (w 0xe6c3bf88450785 0xe404644a38732 0xa3c41d408d8d52 0x167441a837f0782) (w 0x143628685090fb6 0xf041e1839b1089 0x18b404686468c07 0xa2a046c65f11ea)) (q (w 0x4e403b80d701d2 0x12cc01c807709ee 0x191c35281910d52 0x23d432f862d011a) (w 0x14340e3428b91f6 0x1aa403b828b02c6 0x23432386a50322 0x197c47a862d049e))) (q (q (w 0x29e0538198811b 0x104a127c0390e11 0x5cc3ba828b8072 0x104e3ad86a282e7) (w 0x143621c826507fd 0x11720e3c163038d 0x1dc384462d878e 0x1dd6118882a8c8f)) (q (w 0x72a415c845077d 0x142e0b187350a16 0x1ada431c1850f51 0xc1a47ac6ed070a) (w 0x204a47dc1d503b2 0xa5c2de490183ee 0x7dc43749038546 0xe1414c8686920b)))))) (q (q (q (q (w 0x1e4a483c3b50772 0x1f5436947938272 0x1dce36987729213 0x242e2e783850b81) (w 0x217e09c885f11b1 0x1232486c18901ad 0x1352487c3dd07b2 0x8c42e444d389a6)) (q (w 0x1c00688c689ab 0xe540568102918f 0x2446293844e872b 0x23fa489c19101ad) (w 0x4e41fa42938526 0xfde0fb83f687eb 0x218247fc42b0d21 0xafc22e486181e2))) (q (q (w 0xe1435949158322 0x3b426049178dce 0xaf4045491981d6 0x247609c88ac9237) (w 0x173a48fc57b11e1 0x24862dd85c90b5a 0x170c0d980610b59 0x229443e49238d12)) (q (w 0x6cc259870a924b 0x1a2434d86c70d7e 0x3422b891e8e17 0x2c0038762923f) (w 0xccc34a4927801a 0x1abc49349298bba 0x24ae199866e924f 0xa642e683330b65)))) (w 0x24b61da83b71252 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,15302197383),(5,15302197387),(6,15302197395),(7,657604719695413264),(10,67963555842068352477073370509482319890),(15,129659876868988179732037639),(22,95663820357678),(27,515043508832489561450664263814),(28,95),(30,1950159247925174314),(33,576512433309696026),(38,1094498417932353582),(42,8486475169637231820950),(53,11745312913),(59,516155),(67,15033810990),(68,941344690694856838),(69,2028448957264014187361744988487686),(70,14362787926),(72,123709555286215),(74,916177787583101432530488442964),(75,990908476590063756),(83,14161461427),(107,576512433309761562),(115,121510531637384),(122,13097638680886774136866),(128,13577380167728990265421),(131,10268860558),(136,118209245298823),(143,1026913085225517190),(144,94018043199622),(145,98416089710726),(146,124804368777350),(148,14905419600110310195234),(149,92918531571846),(151,194621209362531),(158,15705358563),(161,13355924648408021327914),(163,1035923583082487942),(169,136905574105255),(178,2170465435547780508135207559380998),(180,11678343306),(182,1914089218280603660),(185,576494840318345254),(189,63140926257734355521085995869398171682),(190,13651113095330339184727),(202,11289920813158069854226),(204,12215279762),(205,1026944424931434711),(206,133605428519059),(210,16712089832),(211,93695994050526330485137430),(217,1008919575893114961),(225,70730278001249820706291850),(227,11585037197538547351599),(230,38689094494809606832078874),(231,126459139448934),(232,2535571096775453897606653429432337),(238,14794739153262386675778),(244,136355684065397),(249,9187505493132019638479),(255,247614002861602096447494873094),(256,13892796561),(257,1040450275608510665),(259,127008090284167),(260,977398780709625990),(268,8966144560948835467414),(269,136903627784393),(273,123159329751184),(274,977373487780929670),(277,2028466291749516073564784185065478),(279,136905439813848),(283,100065961099318),(284,4464598507930089889809),(285,17614299378252118969355661541422415882),(286,73148055835491134084399250),(288,1058470171944018059),(295,27717009470),(298,16241844390),(302,1630361895557636173),(306,16242262243),(311,100615448510550),(312,1058469622188753101),(320,3724368744495445259213762556098501381221564482),(321,316947410474810426097557692478),(322,1013428677844287695),(325,28455206974),(328,1657393389329047629),(329,871548477747684348347361648713),(330,38689205319407381657550910),(339,1026937277300465809),(341,3514641),(343,1026944424327389329),(346,1657395039737577575),(347,134705611301043),(354,1657395037858299981),(355,129207382007947),(356,16645005524),(361,118761685434515),(379,14942313105852063088706),(381,4722911475055714762814),(383,100615448576138),(395,12282093703),(413,1121521666105204940),(417,1117026313418997970),(426,1117015867454570648),(428,4192714342501109059612010883309064809450373186),(439,133055739748507),(440,1053963822531436699),(454,122408351372412926619615298),(455,309521584144417456451582492706),(456,16644374648),(458,986405426718515340),(459,1026941125121343642),(464,100949106403997718168330257),(466,12618090910408166268998),(470,12618090910408166268950),(472,297137346941367964621597106216),(484,194620672491619),(485,194621209395299),(486,1859759),(488,1941708),(489,1896078671618916402),(490,113809252540462),(496,16711983320),(497,968357492902936600),(498,8634112112688173015079),(506,108202698242195238399959087),(507,13208332681419566997542),(508,13892722715),(509,15101239507),(510,11677458487),(518,13282196222757367775272),(521,579420620639697219831214784559),(523,128108205899977),(528,1612355193965133894),(529,14698537105),(530,38689094629935189986885658),(539,9150404798711757217846),(553,1585320401323024416),(555,1859752),(557,1878064824006098994),(561,16443400371),(562,12215189558),(563,1099011914909573335),(574,921139219441970303187357958226),(575,13872496542762679066649),(577,202318260568105),(578,12986944728738331623441),(580,114861530243557501728292921),(583,1693419988130259000),(584,846805999452776386206116528150),(590,136904298651801),(593,1121521666642125007),(596,111829918476942290041921591),(599,237503102304318),(606,14351864145614343323654),(607,15101239504),(608,14942159955973048975366),(609,14315123789751604543522),(610,15089887040847405711394),(611,262473514573395310948597170186),(612,1026944424864284875),(613,16711876777),(614,3547451),(615,38689205319407381120532512),(616,14647165183078376472610),(617,2203913),(618,8633724794875492786192),(619,11142297325370740170794),(623,3514649),(626,15369625702),(627,3187043),(628,1035908187906162790),(629,11745312907),(630,262466865186225991416331452422),(631,1089951383434608754),(632,15101264077),(635,166584602312766),(637,38689463510757523381862414),(638,3186995),(639,1914089222441615402),(640,16616688732438838669006218255830958086),(641,10335953035),(642,1876088),(643,3547447),(644,3383611),(645,3947882487389488365582),(646,1089998668676251814),(647,14429569159),(648,1116972981198831736),(649,38689094494807957900247062),(650,1117016417008984216),(651,1053922586415644778),(652,13577366647034503503951),(653,4612122917624927993888),(654,827009236169668783868652159055),(655,15052993570294320398402),(656,85222420037768),(657,927808051544481870),(658,1044958273214808153),(659,309521583849251543470790049826),(660,1089990971021205705),(661,100949254004974105169363023),(662,12322888965331752706122),(663,3514703),(664,3187027),(665,680124364347875382),(666,38690090808160015501213752),(667,1117025763930816617),(668,14429905038),(669,2028466290842674116885172300431366),(670,125359426871496),(671,2028466291749516060052333485178886),(673,3383643),(674,109416789780675346681192522),(675,309517956149306867213540851746),(677,3514715),(678,122408203798455938494070850),(680,123709823770769),(681,981904030141407378),(682,8412728729038447386839),(683,128657558978707),(684,1013428677374484683),(685,222109000089699),(688,299612622926008835875686055961),(689,16617195862012337906097615151594356742),(690,120960977551507),(691,1418704259755442284),(693,3383659),(694,3416427),(695,3481963),(696,1089984369185931345),(699,1117021365884239977),(700,1666466560019808338),(701,15302287528),(702,12282192019),(703,1855549573910167632),(704,8117517736626174992524),(705,126456119574702),(706,3449203),(708,118761685434503),(709,4722929491653247500350),(711,1035947225669755031),(712,119861331779735),(713,8117486211428514922634),(714,100616992137360),(715,125359426855066),(716,133605831188693),(717,133605831123122),(719,136903694917843),(720,15101198425),(721,16241844393),(722,1163291),(723,221199),(724,11142189238979146334225),(725,1950092726666346510),(726,37782879826510994563522574),(727,1228939),(728,10067517575),(730,14765162635),(731,14698274955),(745,684627416971264024),(761,963870386017198219),(762,15101173905),(764,12282282122),(766,80273610948666),(768,927821796849270862),(769,136904500322512),(770,15101296841),(771,4929066279031579845472555744346138),(772,8265109701964690702432),(774,1008886590141939808),(776,16617195862012035674647215093927985158),(778,133597307232307),(780,16711876725),(782,4722929491653247598654),(784,98416425255046),(785,1376380),(789,9150404784419448447030),(790,13651108587333000773682),(791,14698004619),(792,7707632599821088207844081651744802),(793,1094498968359321746),(794,9150548930945954291766),(795,68726658138192),(796,1090000867967975594),(798,927841585306673206),(799,16711819465),(803,227057741840443),(844,38690090803656415873843256),(887,1094495120404390089),(888,1504255607157899334),(889,196819561537571),(890,125359158403281),(891,16308953235),(892,8486511180284925698087),(893,1117019166458323040),(894,9150621011629736509529),(895,8486470663288824971398),(896,1094498968963571890),(897,1414162722278776874),(898,118211594018951),(899,1094493471136465043),(900,227057741840446),(901,4665508870662616104383180993708046),(902,4612167960768430080062),(903,38690090862203211029659704),(904,1612416766616059942),(905,38689205319405182097276960),(906,13624262795),(907,3481959),(908,316947410622438425180156444710),(909,8966135553749580955794),(910,981902926401323098),(911,1026940026280878283),(912,3023183),(913,202868486029374),(914,123159194714208),(915,235304079048766),(916,563008783468060689),(917,9187505493132221030607),(918,10268819591),(919,1040450275608043655),(920,1035947225669755014),(921,1695883),(922,11142315339769518088206),(923,118209782169742),(924,1711436585998581813),(925,1657395038596489233),(926,118211527385238),(927,1026944424931369167),(928,190773858123838),(929,1657384043480358991),(930,123709018415257),(931,14429667481),(932,14429659278),(933,827009236169686802115452338255),(934,84672663699510),(935,963850593868234838),(936,657604169671082030),(937,3514721),(938,3481935),(939,118761684885575),(940,767541564884103319508947787798),(941,4722848419710780194863),(942,232756908816962648371078971406),(943,3449143),(944,3416379),(945,981864992377716826),(946,80273610948732),(947,85221950144570),(948,10402971706),(949,125359426830543),(950,38689574245281106435366974),(951,230906032537662),(952,8377170021388453065394537611518026),(953,16241721458),(954,109411771653779054783848495),(955,8264798949191549976654),(956,120406858768467),(957,125356339486866),(958,436899747296043070),(959,1026944424327389391),(960,233104854466619),(961,123709823754385),(962,4612231017210527318078),(963,37783396492988639521259576),(964,3449175),(965,118761685926041),(966,202318260527184),(967,819735405792378934),(968,11275485242),(969,38689426680319771282890766),(970,100615582810248),(971,3547439),(972,113643749955257344492765209),(973,2810191),(974,8356669707137941661410393692897314),(975,9150593984536427307062),(976,10066550799),(977,3416445),(978,13892796555),(979,1015854),(980,14362673238),(981,14315123807345938333762),(982,14698094739),(983,136905439895721),(984,16309330098),(985,78624410157102),(986,38689205319407381657403424),(987,96217603424395),(988,11745280135),(989,14698602643),(990,12987070831177098764368),(991,202318260338729),(992,3416411),(993,12215001142),(994,11745304711),(995,12282175624),(996,990912328639307915),(997,8486484121853924925523),(998,8929260079443331440723),(999,1612355193964904486),(1000,1376314),(1001,968374534997680271),(1002,16309330130),(1003,1253523),(1004,2040037),(1005,3481969),(1006,995415378779332754),(1007,1941713),(1008,1794190),(1009,8634062630277010899082),(1010,9150566928848098377817),(1011,8486484158686758821927),(1012,12215189567),(1013,1761427),(1014,4464634540025644253246),(1015,16711876713),(1016,282281160255261575416230772770),(1017,1163403),(1018,123709555024025),(1019,14020102025498824892508),(1020,3416435),(1021,38689094571379048176926734),(1022,117112015798416),(1023,689133216293068943),(1024,10335936647),(1025,10201063448),(1026,13651153631026661179442),(1027,100949253964441708053258310),(1028,6774904225824438227951665614864398),(1029,96217066496016),(1030,4612122917624525439038),(1031,28992077886),(1032,103375480398456633684475911),(1033,13208332681418425950255),(1034,4908912642396202648349303235002568),(1035,13892763783),(1036,1089950282781990928),(1037,255042247670909146304857948177),(1038,136904298914000),(1039,1666466560019808306),(1040,6715263404610951700495),(1041,13651108582383788974135),(1042,1400971),(1043,1711502557166149724),(1044,15385534868678362488858),(1045,1121521666642116812),(1046,92919001432212),(1047,118211594100825),(1048,15100256345),(1049,13892788359),(1050,208915598762076),(1051,1121520016703504534),(1052,1094495120404332698),(1053,202318528995408),(1054,3449191),(1055,15100223569),(1056,15704850538),(1057,1026944424662982860),(1058,1121521666642092236),(1059,1026942225236984008),(1060,1026944424931451080),(1061,104576031423286146071388186),(1062,136904768684149),(1063,1794198),(1064,1499283),(1065,8634067138824709456076),(1066,1630371791766306890),(1067,2028404386284037923464322595741730),(1068,1026944424662892697),(1069,136355751149746),(1070,13892763793),(1071,2089320948200596116646685110034446),(1072,10067517579),(1073,14362484822),(1074,1116976276444995642),(1075,126455515504774),(1076,124528510041295340691914806),(1077,228707009282110),(1078,12322848430735546228806),(1079,13825802318),(1080,38690238436163497690366014),(1081,15975159621249294188566),(1082,8486430115490425069607),(1083,15101263953),(1084,136903694663734),(1085,3514711),(1086,11677712430),(1087,16710967385),(1088,136903694885065),(1089,8412728728488557338831),(1090,15101264085),(1091,316949223531480426020239458329),(1092,118761685926023),(1093,1117015867252736089),(1094,38689906390261073732845630),(1095,100615112966278),(1096,8486475169637500305608),(1097,1053910488633172043),(1098,7896134288640320413774),(1099,136905574064343),(1100,12215246911),(1101,1035928531555958952),(1102,1026944424528707788),(1103,1855553422469431376),(1104,8597218685024632193230),(1105,8634085116382599127127),(1106,12214329391),(1107,84122774093878),(1108,10268844167),(1109,8929151935873978343439),(1110,13208386729564038815782),(1111,927820696397815889),(1112,8929260058007687200935),(1113,1035941172315086919),(1114,69521204589668203077222534),(1115,1053942371987087403),(1116,1026913085225582726),(1117,136354877898857),(1118,1433739),(1119,11745280145),(1120,12282183833),(1121,15033761888),(1122,36573585135079581041541152),(1123,125355601035280),(1124,106389936675054052161749017),(1125,15436415078),(1126,9150620988537844391975),(1127,93694038682141518159069203),(1128,136904701575337),(1129,747786514375139104973186785294),(1130,13356005718149585920047),(1131,13825065023),(1132,100949106390486919353589774),(1133,4612167955269865160721),(1134,2535600817310809674953263623241762),(1135,963850594136670294),(1136,4612167957469895024682),(1137,106390084249006641770659857),(1138,1187979),(1139,136905574064281),(1140,123709555335313),(1141,1026944424595824785),(1142,125359426830481),(1143,125359426314385),(1144,8966135553199758000274),(1145,11437733509854981972018),(1146,1117012562409168989),(1147,8412728726838752960665),(1148,1026944424863801489),(1149,1540282755446235158),(1150,896375582583995310105178890287),(1151,1053955570891857998),(1152,108202661326189092844003375),(1153,113259362132049),(1154,927833889127981127),(1155,58490453889899880895847191819340480529),(1156,15369650290),(1157,981863890114289680),(1158,806214708352213018),(1159,1693423836756484184),(1160,61147084264056981416546355700652474402),(1161,4722884448507799199770),(1162,111829881506892948957519927),(1163,1053962166686457949),(1164,122407096840672632358789126),(1165,156546505898354161178027518096747805097990),(1166,108203104088588605979025455),(1167,1094500068408082600),(1168,70727473470071093275525134),(1169,4543769826040101425720461252583471),(1170,100067235840063),(1171,14631108698),(1172,9150512885652569923662),(1173,1116946039874994201),(1174,58491062362195244701993486051009331232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261234,get4 s2261234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fe2ef81130b7d 0x1bb22efc5c5118d 0x1762463c5f10666 0xe14457492b9256) (w 0x231a457c3b9076a 0x22be457892d070a 0xed41db82971251 0x24a619185e8918f)) (q (w 0x24be34380610b81 0xe142f8493182ee 0x24ce48581130bc2 0xeac4458903052a) (w 0x1a5c47f84a6852b 0x24de282857a926b 0x1c4a172c2e506b1 0x9342134359852e))) (q (q (w 0x1ae43f28906849b 0x1f9649688af1216 0x172a07bc0f706ed 0x1b9a457c6930532) (w 0x197a483c67102c6 0x1c08f44138826 0x127c44f40078016 0x100c3f6877d0e12)) (q (w 0xa7c172411f852e 0x1ed43f6858d053a 0xb962018709118a 0x826015830b0411) (w 0x125c230843f07fe 0x234420881b1035a 0x2444226489f8282 0x1c8e391873a918b)))) (q (q (q (w 0x234620182a3089d 0x22c644d88b104a9 0x24462dd875b0b91 0x24b6334875b0db5) (w 0x24e6337875b0dc9 0x1c4a49dc42b10e1 0x17aa49ec43f1206 0x44c2ec85f10b5a)) (q (w 0x222c21c8921127a 0x240c1d581b101a2 0x3c40868059087e 0x61c0a0889f0bf2) (w 0x10ac11c492182de 0x19c42dd866b0cde 0x227c49080770bb2 0x8e60b78439030e))) (q (q (w 0xe7244fc8a30d45 0x3c42da810d0482 0xd4c05781df0bf2 0x125c24d8481056e) (w 0x9060d880d10dee 0xa5648182950e25 0x19a432f881b0cb9 0xe5c14a80770b76)) (q (w 0x17e4078810d0096 0x83c1208355044e 0x55411c843b0446 0x33405881ad025a) (w 0x5440d880d10a4a 0x5bc0c381570756 0x111439985f8841f 0x8e40c38151041e))))) (q (q (q (q (w 0xc8c32f420f82de 0x20940b442238bb2 0x5bc2d1818682d3 0x223a107c20f044f) (w 0x42c08780f1062e 0x90642880d10473 0xa5637b82ff0471 0x19c31742b791ca)) (q (w 0x223c0a285f885ff 0xd5606685b086a7 0x21441aa88e5111d 0x1f4c29c420f841e) (w 0x2144061823886ab 0x18434a420f841e 0x22ac2e542398b9a 0x98e13183708a73))) (q (q (w 0xf8a044c0210111 0x1dc0e44371818a 0x72e03b81ca8393 0x73a1f1c0770e69) (w 0xea446c41cf8d96 0x168e1d388068753 0xad2080c4b30201 0xe7c47142b5896e)) (q (w 0x142e03b850a873f 0x2342149c4b90525 0x1dc2d6462f896e 0x1bde08e88dc8b5b) (w 0x1e4a39ac11b10ad 0x1dc0e6479383a6 0x1f4e03b88d2839b 0x1fea280c11b0a01)))) (q (q (q (w 0x1dc49147fb874e 0x206e25888c4900f 0x69a256c4ad1249 0xe8c14941a780ee) (w 0xe8e1d3884a8527 0x1bda0e3c077038d 0x12cc2c543a787ba 0x1bde0e9885e8b17)) (q (w 0x70a412c29904f5 0x1f8c16b82e903ca 0x1c14013823c8387 0x16ec08985d8847b) (w 0x212e21586c08fc7 0x11ec23c81c103a1 0x1234249844b089e 0x1cec39083a88383))) (q (q (w 0x1c2c030868883a3 0x198c03b84390876 0x21441a9470b8b86 0x1c86472860c86a7) (w 0x12fe1e184bf06ad 0x4aa42bc5150566 0x18141ab82f30b6a 0x219432f485f877e)) (q (w 0x6140b788b090cb 0x23941a9488f844e 0x43a113c227111e 0x223e0668353862e) (w 0x228e29a87871175 0xad20d2c1570349 0xf5c3f848ab8856 0x10ac46a84830e72)))))) (q (q (q (q (q (w 0x22c614d83a88e73 0x173436f82390d2a 0xa6c2d642398d4e 0x1b043ad86628d4f) (w 0x223c1bf885e918b 0xad42ba87a3106a 0xad6338866b0856 0x15cc2c683270381)) (q (w 0x1b9c30b867f0bd6 0xad403b875b0e12 0x65c209892d0806 0x23140c289111272) (w 0x89c0a881ad0312 0x1ca432e42b5841e 0x1e72209c6710cd6 0x1c2437386170cfe))) (q (q (w 0xdfc20980770eb6 0x10fc42b82110c0a 0x244449c8149056a 0x6b40c488c5030a) (w 0x6142ca820f02a2 0x58c42042b582de 0x1f4403b84af007a 0xa6c0e842b5856a)) (q (w 0x197420181d180c2 0x197c33785bb0cd2 0x1ca647d86748827 0x844302837f0c61) (w 0x1ca42ca88570472 0x16743c4803d0232 0x1c243b784af0eaa 0x10e421d816f0f02)))) (q (q (q (w 0xf603b81850292 0x22ec37081d10d2d 0x1c2c01e86a90b9e 0x5440d880b1041e) (w 0x10e421d81850826 0xadc0c3403d856a 0xf6113816f007a 0x46635183270bd5)) (q (w 0x74632f83210cc5 0x14da113c8ab039d 0x17a211cc5351146 0x1e4215ac6a1064e) (w 0x21f403b818110a2 0x10ac22542b7807a 0x60411388408827 0x1c242b9803d10fa))) (q (q (w 0x14de0c08390844f 0x14dc15b82270f4d 0x110401e887d087a 0x7fa01ec03d10fa) (w 0xf200ec3f3003a 0x212c363403d8482 0x9c44218890844f 0xb341ba4271859a)) (q (w 0x198c40386c0856f 0x80e10181ea8a6f 0xea20e8c1d10cdd 0x8940704595852e) (w 0x239428840e381c6 0x78417388b4844b 0x47422e463185b2 0xafc316411b8236))))) (q (q (q (q (w 0x18c631886fe8c5b 0x197e05180a508d9 0x8f2385c2c31235 0x3ec3d24005800a) (w 0x1ca619f83e0847b 0xaca121c24306e9 0x90c42947918c7e 0x1a9e03086a68487)) (q (w 0x22fa2d8c0cf0b61 0xb2c429479d818a 0xc9c2ee42cb83ca 0x201e29e83c08f4f) (w 0xb4a383c0cb0e0d 0x14f41df42d38196 0xbd617a88969097 0xc3a2c4c0cf0b11))) (q (q (w 0x21241654853842e 0x217e174889090af 0x17aa447c8350d65 0x8c18a48a3837a) (w 0xc5410588b5804e 0x16b2105c0d10e6e 0x1fcc481887d00b2 0x180407888e509d6)) (q (w 0x1cde01c86890d22 0xe425980770c39 0xe425d87b48c3b 0x23160c288409177) (w 0x181a468c0cf0c41 0x181e01c8077121a 0x234e0ef81e10739 0x71c20f861506c9)))) (q (q (q (w 0x150c284823102c6 0x1e2284c0390ad6 0x42c08780f1116a 0x13dc0bc456b818a) (w 0x1b3a27bc0390272 0x80a30ac2af0c3a 0xdfc49a42038faa 0x1dc259886b0f46)) (q (w 0x7140ba48d98072 0x1fcc289887d00b2 0x145c07481bd09d6 0xd9c37286530bd6) (w 0x33c18782b90eda 0x1cf410b80b1018a 0x13c41e186150566 0x12bc3cb803d0e0e))) (q (q (w 0x1dc259886b0f82 0xdfc46c83990072 0x1c1c2c487368c2b 0x1d24062851c8b13) (w 0x1b9414b88c90bd6 0x1d4c297861d0d82 0xe403b84b30e4e 0x14761bf86150b12)) (q (w 0xdfc43587a3111d 0x147401c84b300ee 0x14f410885468a3b 0x1626365867d0c26) (w 0xe3a11dc5ff0475 0x185635f86130526 0x2464325813b0f9d 0xe3c094829303e2))))))) (q (q (q (q (q (q (w 0x8ec30a84030de6 0x224415c836503ae 0xf6c07680e90416 0xe4219843508f6) (w 0x8ee1ef885a8417 0x162409484030de5 0x11ec23c814905ee 0x75c12c83db086a)) (q (w 0xd9425384a508ae 0x85c187885b0572 0x66411d853d0422 0x12cc01e837f0e0e) (w 0x66212cc0390786 0x14f4448823b05a2 0x1e8c41e82588527 0x10e4435876f0f82))) (q (q (w 0xe4259851d00ee 0x10f43c9887c84b3 0xd9c074810d00b2 0xf0c10b830f0572) (w 0x1f0414986df0cae 0xf421c886b04b2 0x1474259807706fe 0x4ec00f42598072)) (q (w 0x19142ee803103ea 0x49c34784c709da 0x1afc37e877c803f 0x6ec09a81a88063) (w 0x192c21b811e824f 0x11e400f8031024e 0x129c25283db0416 0x1e8c3e084af0a0e)))) (q (q (q (w 0x20f4393875310d6 0x3ac07680770ede 0x16401c80c50162 0xf420a810d0216) (w 0xae41b2836701d2 0x12cc43587c11122 0xe74129803900ee 0x234c1bf889105d2)) (q (w 0x7e28e82590872 0xcac19881fb0a75 0x31402c85ef04fa 0x3a4075874b021a) (w 0x224415c836706ca 0x1b7c34a86d50c3e 0x1a5414b877d0072 0x1f04297801f0d8a))) (q (q (w 0x1dc1bf886b0e4e 0x96421c88d30966 0xaba00fc0390a3a 0x4e449882b110be) (w 0x1dc1e1843d10fa 0x192401c86b10d5e 0x12bc3cb8439007a 0x113a018c03900ee)) (q (w 0x15cc01886ab052e 0x100c34380770e12 0x12cc28e84390d62 0x7e01c801f0d6e) (w 0xc641a85090b39 0x14f2075c8e50a2d 0x24606883150122 0x191a02ac0d100a9))))) (q (q (q (q (w 0x18fc29e41278072 0x12920fac3e10786 0x126423781270b3a 0x7e259801f06fe) (w 0x1b9a0fdc43d10f9 0x1dc2105c76d0872 0x12dc10542598072 0x7d410186ed0572)) (q (w 0x1dc1bf83990736 0x80e00f86970d72 0x173c2b581130be1 0x1d9407888e509d6) (w 0x153c2298707040e 0x10e4373823104b2 0x1ae41bf82030d8e 0x1bb2101c01f0d2e))) (q (q (w 0x1e4c44b8207896e 0x164025842708be 0x1fcc024887d088a 0x19643b280f109d6) (w 0x1b8404880cf0fbe 0x85c18782d10e7a 0xe436c853d0786 0x1d62048c203003e)) (q (w 0x1d4405884f70272 0x4340858059116a 0x1f04283836701d2 0x15432c886b095e) (w 0xe4370807706fe 0x224425d82b905a2 0x80c04888d30d8e 0x66200fc01f0d72)))) (q (q (q (w 0x8ec16884b1007a 0x66c01c87d50dae 0x1b0202ac01f067e 0x230a018c6890062) (w 0xc443e80918302 0xc6355837f0072 0x180443588290e09 0xae438242038072)) (q (w 0xe41d183670a2e 0x80e01c82030e82 0x1d4c2e082990765 0x1a1c3b1872700d2) (w 0x3a407880ef0406 0xe43a480c50216 0xc6403b837f06b6 0xc425a82ef11a6))) (q (q (w 0x21ba101c01f00aa 0x44c2de820b830a 0x1dd211dc5dd1176 0x1df411d42598856) (w 0xc418c807706fe 0x7c02a8203068a 0x80e14b86868063 0x1644065819908d5)) (q (w 0x181c23780e90216 0x1dc43587a3094a 0x904355823b8072 0x1843c942418966) (w 0x7c02a82408527 0x12d411d405586fe 0x9060c288ca8477 0xe425a820f0475)))))) (q (q (q (q (q (w 0x8ec3be86868477 0xc6403b843d10fa 0xdfc00f80550072 0x8c442a40318062) (w 0x1b640cd801e80ab 0xdfc3be423b8062 0x1b1c34b831900ee 0x7e00f823b0062)) (q (w 0x1512018c2b10785 0x24ec3b6856d08de 0x8ee01c823110d6 0x16e2103c4b3040d) (w 0x126a195c5c70272 0xcfc1f0853d081e 0x1a4447f841a8663 0x229411d43458d2e))) (q (q (w 0x1974335867110fa 0xf42208039040e 0x7c01c820706fe 0x18da1adc01f0cc2) (w 0x19ac3388663052e 0xd6c198837f0cba 0x66c1e14331803e 0x14642248663051e)) (q (w 0x100c1b285490fb6 0x19bc33482310856 0x199c32e866b0ce2 0x7c01c820706fe) (w 0x4f42cc83430572 0xcc600f86610662 0x150c2ce86190941 0x14f410d82b906ca)))) (q (q (q (w 0x86e01c837f067e 0xff41a1c1810fa1 0x8ee25986410476 0x8ec107834310f9) (w 0x10ac259821b0cc6 0x197433586710462 0x7c01c837f0cce 0x86e00f86610662)) (q (w 0x86a11dc0390079 0xa4c3344331887a 0xc421c86410b76 0x86c0cd853d007a) (w 0x19bc258865d0cce 0xe443e801f0ce2 0x229414b82fa807b 0x10e43318669041e))) (q (q (w 0x12c4198887d007a 0x7c32e86710cde 0x224201ec0390436 0x7d2149c2e905de) (w 0x12620fac03d067e 0x21ac18c87a3104e 0x198c25a83fd0efa 0xdfc32e86710c82)) (q (w 0xf421e81f5003e 0x1b1a01ec0390436 0x7ea177c4bb0966 0x19c433184b5041e) (w 0x7c0fa803d0072 0xe4212401f8436 0x22441498814807b 0xe418041f5803e))))) (q (q (q (q (w 0x86e01c83b883f7 0xda2149c0390769 0xe41b243018072 0xd0e01c83b68663) (w 0xc121adc0390765 0xe418343058072 0xc0e01c8302860f 0x9ea1b2c03906d5)) (q (w 0xe413e427b8072 0x9e601c827884fb 0x1ed213fc03904fd 0xe424243678072) (w 0xdae01c878686d3 0x144a1cec0390ac1 0xe444343a38072 0xed601c870e8767))) (q (q (w 0x21aa1dbc0390edd 0xe439343b98072 0x5601c801487bf 0x21b20e6c0390399) (w 0xe414043fd8072 0xb601c802c8503 0x1c32212c0390e25 0xe438c44358072)) (q (w 0x117e01c888c886f 0x133a242c0390921 0xe43f644918072 0x12be01c88088943) (w 0x21c2263c0390eb9 0xe443e44cf8072 0x142601c878489db 0x236a06bc03901ad)))) (q (q (q (w 0xe43c045138072 0x147601c88e08a33 0x162a2a1c0390eb5 0xe43c945458072) (w 0x158601c86f68a93 0x231a021c0390085 0xe4489456b8072 0xb9601c82e48b13)) (q (w 0x8e2107c039041d 0xe434c42398072 0x47e01c811e8b17 0x20922ccc0390e45) (w 0xe43f245c18072 0x14d601c85348c0f 0xbea1acc03906b1 0x21240fa40398072))) (q (q (w 0xbee43d830483eb 0x1230ac4b30c45 0x32c27746198046 0x187e3f9810f019e) (w 0xd0a17ac2f50efd 0xa742a78573058a 0xb7c049808a858b 0x42c07784ee8127)) (q (w 0x13ba16fc8611152 0x153a033c06900ce 0x18de1ad8069849e 0x18da1cac39505ad) (w 0x1b7225cc4b90642 0x12ec3b985490f5e 0x1ad2323c4b90dd2 0x1bac16b838501ee)))))))) (q (q (q (q (q (q (q (w 0x191c1bf85b5015a 0x31425686550d4a 0x18ec45785ed0186 0x1bc038804b0226) (w 0x23943f985cb00b2 0x2fc277406f8012 0x6143b940ad8182 0x44c061c5cb017f)) (q (w 0x1be03780ad0bda 0xe1431b46478216 0x3943758319096a 0x1d40108077115e) (w 0xb7c277866d0d6a 0x43c02380ef01e6 0x43a072c06f0c8e 0x172c08580ef00ce))) (q (q (w 0x1bc07285ed0226 0xed42ce817a80df 0x19b40a48077049e 0x6f430d86810ee6) (w 0x14f4108823b0caa 0x180c37486eb096e 0x17b41e0837f0da6 0x39618c806f0d86)) (q (w 0x13ba0bdc1810ee5 0x3c40798105000a 0xce4136809701de 0x1bc361861f1086) (w 0x1636980e50dea 0x67c2b9881b0dd5 0x6f41d9824f076a 0x12dc16e823b0caa)))) (q (q (q (w 0x186c34086e906ae 0x87414783190bda 0x1600286a501ca 0x5a4077c6390dc5) (w 0x25c074866d0a16 0x984135826d0a72 0x1b0c422834703e6 0x1b4c07286f500de)) (q (w 0x39605f817b0c76 0x140cfc0770cd9 0x56431c400581ca 0x14e413d81750452) (w 0x5ec01640e58d26 0x15cc41d86e301ca 0x203c127852f0f2e 0x67c37584b307be))) (q (q (w 0x14f414787df0552 0x2fc00283bf0786 0x1603786c30da6 0x216406f839b0b69) (w 0x140c27581870fea 0x1bc36186d301e2 0x1482037c005015a 0x1bc085877302aa)) (q (w 0x10ec1314005800a 0xafc01e406f851a 0x39615f836481bf 0x72a0acc1670a7d) (w 0x228424a416b82d6 0xb7e01d84bc84c7 0x1f4c33485490c81 0x13be15f830686af))))) (q (q (q (q (w 0x1a5a281c7db0515 0x21ec183450b8966 0x116e22d83b8860f 0x237a27fc4ff0515) (w 0x218c34d85bf020e 0x11c460808c8a43 0x16fc3eb85210e9e 0x1e52290c8630d36)) (q (w 0x43c010808d01fa 0x16fc29080c10216 0xd4a290c8630d36 0x9be001808d04de) (w 0xeec1a9c7fd012d 0x1c411d86030936 0x12cc3f98047008a 0x1f1c42886a90e9e))) (q (q (w 0x9bc29088630d3e 0x2343d4815702aa 0x9be1c2829282ab 0xd0a1ddc56f0515) (w 0xd3401843438546 0x14fe14b821a8a43 0x1e0c165860503d5 0x14bc1ef42cb8aa2)) (q (w 0x13fe11884fe8aa3 0x19022dfc849077d 0xc7c28f461f80ee 0x154429546378636) (w 0x7dc17d83de8a57 0x18e6039850e85f7 0xea4323c0590fc1 0x1a7e23884ce8d33)))) (q (q (q (w 0x1be1e0806f0219 0x10fc08783c30b1e 0x163c185806e8b1f 0x107a037c3c3021e) (w 0x21cc40743bb8776 0x163e0c881cc883f 0x75c0ed84190cfd 0xe7614b839c8833)) (q (w 0x1a12352c2970a89 0x1a4c348868f0c5a 0x1de4181462d8d0e 0xd9e1db878906ce) (w 0x1a1629e85f51055 0xc0a277c1f709dd 0x6ca357c2fb0f9a 0xa6c13e41b39206))) (q (q (w 0x1bce3bf86028dbb 0x2dc18246f78c8a 0x235a382c3230dfb 0x1dc0e986270886) (w 0xc5c02385fc8c4f 0xc5e087857d00ee 0x15f418b80cd0ecd 0x1e942fe431780ee)) (q (w 0x1dc06680c90cba 0x187c18b810b062e 0xc2c39840c98c4e 0x6bc09f8936819b) (w 0xc2e11d84870362 0x1dea18bc13f10dd 0x8ec0d6809f0fb2 0xc2e221830b062e)))))) (q (q (q (q (q (w 0xa6014843f10cd 0xc5e2438185126d 0x71c392457d835a 0x15f411d46278cc6) (w 0x1b1c11385668e0f 0x6b40c4820f0c4e 0xdfc39545678876 0x93c2ce4627894a)) (q (w 0x150c37346278c4e 0x11bc2b386270ce2 0x132c0ab843b092e 0x6b40c48707030e) (w 0xb411d87d90052 0x121c0a889368053 0xa411d81af0362 0x150e0a881868053))) (q (q (w 0x9b406b80e90205 0x2114057853d0c06 0x132c0cb83470696 0x1f640c3854304aa) (w 0xa4344849d0cba 0x324185802d041e 0x6b20cbc1890476 0x82c18581970a86)) (q (w 0xa6064830b0052 0x142c0c1843f0b05 0xa410383170052 0xd1c379850a832f) (w 0x4b401482ef0996 0x61a105c029040e 0x65c105850b0886 0x12cc37540298052)))) (q (q (q (w 0x82e1908292832f 0xd0a185c1d309ad 0x12d413743178976 0xd0e25d853e84df) (w 0xb12121c7c90485 0x142c49a42c58976 0xe625b803889af 0x1c2a049c1d90125)) (q (w 0x193c37b453f83b2 0x47e25d811e8a87 0x70211cc4b70471 0x33447441c1896e) (w 0xa34087843f0056 0x126a066c2ad00da 0x10fc0d883ff0412 0x162a104c4110282))) (q (q (w 0x74c27b4411896e 0x159e258869e89ef 0x8e21acc4bb06b1 0x81c11d4239890e) (w 0x24dc00381ac8477 0x1e11d84870a0a 0x1e6c182458382a2 0x1b8403088b31162)) (q (w 0x9cc25985cf0d52 0xcfc23082090b17 0x132c24b802d0632 0x12ac01481570302) (w 0x15f40d880b1035a 0x8ec2c182ef04aa 0x16d414a4209800e 0xd2c24385050a7a))))) (q (q (q (q (w 0x12741a3809f015e 0x5440d881a5035a 0x2be11d80070996 0x226a0d2c5a90b85) (w 0x54411d8487126e 0x141400641518bf2 0x514306823b090e 0x83c0a885f90282)) (q (w 0x5160578209010e 0x5142fc813f000d 0x1bfc2318152800f 0x9cc06881af0362) (w 0x1c001823b0052 0x149403b82fa81a3 0x55c33186bf0d36 0x21c0c380b1041e))) (q (q (w 0x3c427588c10216 0x1c05782090052 0x154445840d181a2 0x5160c180d0827f) (w 0x51a0a8c57d0475 0x3440a28151030a 0x14da068c0070006 0x83c36381510872)) (q (w 0x8240148273010e 0x34422080d1015e 0x121c28288b88053 0x1c00480030476) (w 0x1e06880290282 0x1ae2004c1bd0769 0x89c27f40299126 0xbbc35586890d82)))) (q (q (q (w 0x1a6034856a810f 0x1a5a057c2f10591 0x6f41ce40d1870a 0x34606886868283) (w 0x2320a2c1f703f5 0x2dc2f44147800e 0x5460a283030ca2 0x11b20a9c2b90605)) (q (w 0xde4310809d024a 0xb34444824b0626 0x12040f5409d856e 0x95c0eb8280835b) (w 0x1a120d8c279035f 0x23aa104c6030562 0x83e2fa889d1086 0x3ba113c0610ac1))) (q (q (w 0x9ea077c2290462 0xf1c210423b8462 0x58c021424b83ee 0x7600e83f084ab) (w 0x13da12bc839003d 0x233a140c16100c6 0x52c1f942958172 0x12d4267414b829e)) (q (w 0x19ac1e386688563 0xb260b1830a856f 0x10a178c5211091 0x142185c0d70e6a) (w 0xe1425c405189a6 0x3cc40087e08697 0x1186281844e873b 0x1ab4368817d0d39))))))) (q (q (q (q (q (q (w 0x16fa0bec3dd07ae 0xca43be43dd8a42 0x149c226438b8716 0x15cc0db82970716) (w 0x118e127858d091a 0x125e1e088f7077d 0x127606780cb0a21 0x33c1b88113001d)) (q (w 0x214c44844d38196 0x14860a183448a07 0x149634880610b91 0x157423a83c908bd) (w 0x8cc11884c10a76 0x11d649486be8467 0x2262256c0070959 0x203a256c4ad000e))) (q (q (w 0xd3c3fa4527833e 0x5ac2ae88fc8a6f 0x7340c785010982 0x16402d810d01d2) (w 0xb240ba81370266 0x1b44340861b02e6 0x1e5c0b180070caa 0xa2c2b78527099a)) (q (w 0x19b4061805b833e 0x1e5c18581768187 0x1b44340816b901e 0x63e0cf80070caa) (w 0x1b8c0c7843b0a71 0x4a2061c66d0186 0x4cc1d18919036a 0x5dc0ad81c5026e)))) (q (q (q (w 0x17b4407879702ea 0x1a0430d8733015a 0x1c32a819f0da2 0x3a408580b100b2) (w 0x10a407740ad8b4a 0x1a4c2b8844d04f6 0x8c05680790092 0x3a42d2810b00b2)) (q (w 0xa2c29787db0186 0x65c35a819f07be 0x1a4a024c63b0cda 0x2fc02440ad8876) (w 0x1ba426587728093 0xe5407b40bf8666 0x1e43a3804b008a 0x1f84079839d00ce))) (q (q (w 0x19e1bf80490f5a 0xc6403380bf0bd9 0x141398491084a 0x1614b819f0976) (w 0x1b4c033c0f30b2d 0x1602480050d86 0x65c02d40ad815a 0x18ec05686e30cda)) (q (w 0x1a4c211804880b7 0x1602d85cb000a 0x6a2024c0f30e8d 0xc9c37e405b837a) (w 0x160bd8004815b 0xaca05fc0b1117d 0x1772061c89d087e 0x100c20940ef8876))))) (q (q (q (q (w 0x17c4258824f0ae6 0x17bc2f485eb0192 0x3bc2ee843f067e 0xa6c03084fa81df) (w 0x1342d9813903a6 0x1c21e87830bae 0x210c19e8271003e 0x12dc07782730bce)) (q (w 0x17a419f85ef0806 0x11c425684a0809b 0x1342f780050be2 0x10e419f85e90632) (w 0x74c00385d6809b 0xb2094c4410baa 0x16cc353817b8882 0x179c2ec85f1041e))) (q (q (w 0x4a4077804d0bd6 0x119c00f87828253 0x128414d846f0b66 0x179c4218319086a) (w 0x4f407785eb04e6 0xcfc2f78403009a 0x200c2f881290bd2 0x10bc0af841a831f)) (q (w 0x10840f8851f098a 0x6840a584730ade 0x14d4250828b107a 0xf1c2ec8077076e) (w 0x12dc201818f000a 0xc642f285db0ba2 0x17ac2f3884304a6 0x4a42f480ef009a)))) (q (q (q (w 0x168a026c33f0bde 0x1bbc42440ef8aa2 0x52e1df8129803e 0x1e420c7c04d077d) (w 0x63c107819784d2 0x63e02683c30bce 0xefa0cfc04d0785 0x179c0c7819f05ea)) (q (w 0xab4061418f809a 0x30e2f382a9054a 0x14320cfc04d1109 0x85c10f873d11e6) (w 0x68427882b28343 0x203c283819f055e 0x1342f380050322 0x17bc25b85d91006))) (q (q (w 0x30c00385d7031e 0x1342f380c30296 0xefc39f81288187 0x1cfa0a5c04d0bce) (w 0x67e02683bf0bce 0x140c15c88050be1 0x16142ec80050322 0x1c2eb814b076e)) (q (w 0x200c0c785ef096e 0xf0c0cf804d0186 0xd8422d404d809a 0x11c40c885090b12) (w 0x16c43f585d28187 0x17cc430414b91ca 0x67e3808004831f 0xae420788050bdd)))))) (q (q (q (q (q (w 0x17a4286837d072e 0x9f4098813903da 0x141c29785850356 0x203c1ef83b70322) (w 0x17c400284b50bb2 0x2c42ea88390532 0x42c275804b0bba 0x3cc2e9805900e2)) (q (w 0x16cc1ce87bb0fc2 0x175c2f185e70296 0x1e20d0c0071006 0x42c08685f30046) (w 0x2dc2f841b5800e 0x234259858b0cb2 0x12cc2e741cd800e 0x1c259865883e3))) (q (q (w 0x9c6259890684d3 0x1b82152c4b30be1 0x11b400242f58966 0xd8642b8004864f) (w 0x19c40e580e90b2d 0xa6c36c84c70052 0x9c425587610966 0x4e417a843f0a16)) (q (w 0x72e0f882ef04d2 0x12ac0e584f302e9 0x61430a417584e2 0xa625980288397) (w 0xc9a0bac1cb02e9 0x72e15c83c508aa 0xbbc17ac7d90c05 0x2dc1524395840e)))) (q (q (q (w 0xdd4014426984d2 0xc0c28582b904f6 0xd1c0f986f50e3e 0xa3c17782070632) (w 0x13c40d6822e8053 0x6b63ec8499077e 0x6b419f80290119 0x81c00387d90c7e)) (q (w 0xf84423402985de 0x20dc39e83bf09e2 0x2c4134808d067e 0x1e2429783950052) (w 0x5d40bc84f509f2 0x81c13880070956 0x105c0d6402985de 0xa40bac34f0936))) (q (q (w 0x1ba014c20705de 0x7c4030850b03e6 0xa402c81850996 0xbbc30a8207025a) (w 0x1be09686148053 0x61418c84390399 0x10ec28586150996 0x7d20bcc02905f2)) (q (w 0xefc1e1843b1102 0x2320d6c33f0872 0x1c03781ad02f2 0x81a014c2070052) (w 0xa6177802902ea 0xa401681810c29 0x1f0c41040298956 0x89a037c0070c8a))))) (q (q (q (q (w 0x7c47c41758536 0x5e61a088e907ba 0x19720d6c1130ba5 0x736338866b0d4a) (w 0x133a0f8c02908c1 0x7d601483890866 0x163c0c88171083d 0x21d20b8c02903a6)) (q (w 0x5c2103c32b00c2 0x43408780e90162 0x1c4424d417180b2 0x8be1668004844f) (w 0x12134c4690009 0xf3c002427188d6 0x9962288264854b 0x86a166c45105b1))) (q (q (w 0xa4149421b8052 0xb6601484928527 0xb5a177c0290919 0x114416d42d788a2) (w 0xb46168800485b7 0x11221bac0290899 0xa425343958052 0xf76014844a879f)) (q (w 0x12921adc02906b5 0x120400243e18052 0x104e014844e881f 0xeca1d1c0290745) (w 0xa412743b38052 0xed601483b4849f 0xeda20bc029101d 0xa41dc43b78052)))) (q (q (q (w 0xf7e01483de8773 0x12145c0290515 0x1144294441f8b36 0xa0e01482828847) (w 0x12093c029024d 0x1c6c002419d833a 0x109601484248853 0x10da1b7c45106dd)) (q (w 0xa422f44378052 0x112e014873a8893 0x12226c4511031 0xa4248444f90b6) (w 0x7a622881e888ab 0x1eba22dc0290f31 0xa4267445f88a2 0x119e319800488c3))) (q (q (w 0x1206bc02901ad 0xa43fd42198432 0x11ae478800488d3 0x243a0b9c02902e5) (w 0xa42a4446d8052 0x10e014804288e7 0xb92240c0290b11 0x114411c42e58052)) (q (w 0x123601485988473 0x14d2248c0290c0d 0x114430c44938052 0x129e2288630894b) (w 0x12255c65f0009 0xa427b401f803e 0xf6014803c8963 0x143206fc02901bd))))))))) (q (q (q (q (q (q (q (q (w 0x11440e144b388a2 0x12d648f80048387 0x121abc02906ad 0xa417d42cb8596) (w 0xeee01483ba85f7 0x14aa25bc02909fd 0xa410544bb8052 0xd9e01483668417)) (q (w 0x130601484510d5d 0x4fa262c4510c59 0x1ec4002413f8052 0x1a60148068898f) (w 0x1204ec09d0009 0xa43fb425784ae 0x260148008899f 0x952140c0290501))) (q (q (w 0xa418542558052 0x5f6228817c8617 0x118a119c0290465 0xa40b544518052) (w 0x3be01480ee82d7 0x12231c0290911 0xa406141298252 0x160bc80048053)) (q (w 0x1982061c2f111f1 0xf3a0bcc65d096e 0x10dc33442f18f46 0x100c45643cf8cd6) (w 0x19a448e86408913 0x16c439044b78cd6 0x198c1ac865c89eb 0x13e60c883a289ef)))) (q (q (q (w 0x13ee138846f0769 0x13fe32b85090cb1 0x136c198838703b9 0x6c04780bd0466) (w 0xafc1d683a5100a 0x35432185f70c9a 0x21641298341011a 0x16141ef854b10f6)) (q (w 0x14f424b8645076e 0xbbc20484a1069a 0x93c2c686590c56 0x195c32783190c3e) (w 0x26c16b408f869e 0x192407983770206 0x201c130826d011e 0xd3442c83490a7a))) (q (q (w 0x25a047c64f0682 0x15a04dc1eb04da 0x40c0848045010a 0x158c40b864480af) (w 0x15c074823701ca 0xc0c00d80b10166 0xafc43d854b03f6 0xce4179808d07be)) (q (w 0x17dc32681e505ba 0x19242eb861f0632 0xf04327808f00ce 0xeb43c483b68037) (w 0x2c4067808d00af 0x194420084b2810b 0x1294046828303e2 0xa3c0878025004e))))) (q (q (q (q (w 0xf0400d877f0c8a 0x19c3248237010a 0x26c18c861f0c9e 0x193c30283c10036) (w 0x180c27f401b811e 0x193c00d837f0dea 0x85c18a401b8c3e 0x96062864f0dea)) (q (w 0x88401a80890e59 0x14dc1a783c301ce 0xd60518270804f 0x21632884390ca5) (w 0x20cc11b87a50f1d 0x212047c7d70113 0x1904042c13f0d4e 0x1fcc312874d00b2))) (q (q (w 0x187c051c8bd01e2 0x16e404786450cb2 0x84070408f8f86 0x229c3c78021821e) (w 0x3f4047c7d7011e 0x187c05188a70216 0x19143e185b90cb2 0x22604780ab0112)) (q (w 0x9c2047c64f100d 0x187c2a240a38312 0xbc427940ab8cb2 0x1fc1e083e306fe) (w 0x196421580ab051e 0x15cc1c783dc80ff 0xe4201824f0542 0x194c21c86510942)))) (q (q (q (w 0x604320862500fe 0x17dc32b84650292 0x196418c861f0c86 0x194203fc7c30b72) (w 0x1bc04240ab8872 0x11940c086410c4a 0xd1c0f9808d0a86 0x16e403f8603067e)) (q (w 0x196430f864f0f86 0x1fe31f884a80df 0x1e8c267821f1099 0xefc2ba837f0a7a) (w 0x21e2042c28f1076 0x7c0da40b380de 0x119407f85090302 0xdfc29e83930552))) (q (q (w 0x23b41df83c30cae 0x196430f864f0166 0x16e2037c06f0112 0x1bc32581130f86) (w 0x21a2037c0890bae 0x5ea044c61f049e 0xd8432440b384b2 0x22421c86530166)) (q (w 0x193c32c85190ade 0x1904322801b0c3e 0xa3c10e82af055a 0x83c10488ef0c6a) (w 0xc02059c64f11da 0x2d429d827f0f42 0xbec15d82c10162 0x17dc326815103ee)))))) (q (q (q (q (q (w 0x152c43d852f0bae 0x2f6328861f07be 0x10e405e843b0c89 0x194a05ec08d0c6a) (w 0x192432c80bd0c3a 0xdfc25f82110726 0x83c10480b30782 0x2ce320864f11de)) (q (w 0x12f40ca80ed01ad 0xbc05484d909fa 0xed406e80db08f6 0x137403786430bee) (w 0x111c231402f849e 0xbc0df881b0382 0x16342b986430bee 0xaec160824f0b3a))) (q (q (w 0xf7c43d80570606 0x42c40b8236805f 0x175c32b802f0162 0x9cc0648635011a) (w 0x2cc2dc86410cb2 0x19243278066817b 0x220c1df40bd817a 0xe6c154889c81af)) (q (w 0x2f406bc0d70a7a 0x187c01c40bd8c9e 0x194432b83c1051e 0x164115827e8073) (w 0x14bc43d810f028a 0xbec1ef80b1016a 0x12b4108808d03ee 0x17dc326853d0336)))) (q (q (q (w 0x192418c85d70c9e 0x191421c86510072 0x10f43124039817a 0xa6c25740b580c2) (w 0xe430f83df0a5e 0x191405985b90c92 0xe63278067017a 0xf7c046887b0909)) (q (w 0x187c0588237019e 0x184312810f021a 0x16e418c803900b2 0xe605e86450166) (w 0x33c0468635005d 0x43c08680b1046e 0x16e430f80590c82 0xe4c32486570166))) (q (q (w 0xbe2eb83bf0cb2 0x22631a84390111 0x12bc0448423003d 0xa3c30f83df0a5e) (w 0x14f415483930c92 0xbc1e1864f077e 0x12bc09f80aa805f 0x1e3a055c6450113)) (q (w 0x18943e288bd020e 0x2ac05ec05900c2 0xbc2978025011a 0xaa4324864507be) (w 0xf0c29e8393051e 0x16e430f864f077e 0x10e425740258166 0xf7c09f852f0ca2))))) (q (q (q (q (w 0x191405e80670c92 0x23c0468497051e 0x21641a683410736 0x187c32780250072) (w 0xc12012c0b30b72 0x43c05883030c22 0x21ec044805900ba 0x17dc32683df0a5e)) (q (w 0x23411b80110c3e 0x94c1368543012e 0x21141a386f503e6 0x16e418c834f067e) (w 0x94301828f0166 0xbe32780670c92 0x196421c80850ca5 0x94017864f0c06))) (q (q (w 0x4fc05a86528073 0xe4328405d8976 0x128c00f808d00ba 0xbc1df83990a86) (w 0x180c14780670c92 0x2cc2dc864f004a 0x6c03f402f8c3e 0x193c0128603005e)) (q (w 0x180c0f9876a8037 0xbe1c9801e804b 0x11ca01cc38508a9 0x3a4240405d80c2) (w 0x21616486be80ff 0x1832044c7e30cc5 0x23e287810f09a6 0x15a055c0cb0c11)))) (q (q (q (w 0x15e05b83a301b2 0x862059c26507fd 0x10a40cf84ab013e 0x28e23780a2813f) (w 0x192a043c4ad010d 0x2d6037864506b2 0x1b1205ec585076d 0x3ec2fe40d991ea)) (q (w 0x1e8c1dc40dd81f2 0x4b43f440e1906a 0x39e127857e81cb 0x29e26380a71211) (w 0xf1c46a84430059 0x14642b780a709ca 0x1c3f486670c46 0x1fa435240ff825a))) (q (q (w 0x188c00380ff0d1a 0x10ec36740ff825a 0x11441b5410381fe 0x188c327867b0c1e) (w 0x7a436b812d0fd2 0x1a3400380a70fb2 0x151c3a141078206 0x19ec30781b70916)) (q (w 0x1fa4311838b0c9e 0x49c2b987bf025a 0x1a3414b80070cce 0x1b5c083832f0206) (w 0x10e436541038fb2 0x49c2c68103091e 0x1b3c3ec86d703d2 0x1c33380a701fe))))))) (q (q (q (q (q (q (w 0x15cc455862281ff 0x39421d86cf049e 0x4b421f88cb000e 0x9d423941038a0a) (w 0x141420187cf03e2 0x193c1db883d0272 0x394081868d005a 0x1c0534107800e)) (q (w 0x29c0b883e28213 0x105c3cb864f0cce 0x394016800701ca 0x41c36584390d9e) (w 0x41e22080a7800e 0xa6c1e1831901cd 0x79c0f185c50566 0x1ca436b800701ca))) (q (q (w 0x40c34680ff0d7a 0x1b5c05384030306 0x232c07f86bd0e52 0x1d22073c12d020e) (w 0x2fc182413f80b2 0x22c42ef83c30632 0x7dc1db8789014e 0x41c46583a9051e)) (q (w 0x1d54346812d0f52 0x3fc35e80e50516 0x2fe08180e7000e 0xf0c058831905f5) (w 0x79c0f182b3021e 0x1c07f86bd01ca 0x39c3d481030d1a 0x16409681071196)))) (q (q (q (w 0x120433340bf817e 0x1c327806b01d2 0x29e05380bf0212 0x16425880070f1d) (w 0x2fe1ea80710046 0x58c05f843f1195 0x4ac3e8843b0a2e 0x284011807107aa)) (q (w 0x39618383de817f 0x39e0f282e90b25 0x6ac46683210df1 0x21ec28383030f3e) (w 0x107c1ef84170312 0x10ec24c802d027a 0x9cc0648443087e 0x6441e940ff811a))) (q (q (w 0x13a42fe83c7076e 0x41e3c781038a2e 0x426146855904a1 0x125c1e182e90efd) (w 0xfec3bf412d814e 0x21242a9417b814e 0x34c3a283c30782 0xf0a0cac0a70142)) (q (w 0x4220dfc17b0612 0x42614683bd06da 0x154c173836d0991 0x1d4015828d0212) (w 0x2840df81950006 0x1c21d80a702f6 0x79411f82d48007 0x10ec3f082508213))))) (q (q (q (q (w 0x34c2f9810900ea 0x41a0bdc0070142 0x3241178247087e 0x1c05082b904e6) (w 0x20343b24195819e 0x9cc06480ab0e3a 0x8a400180a10572 0x1c520cac195019e)) (q (w 0x5ec0ca81bf80e2 0x6560df825082f7 0x12d20bdc43b02f5 0x91412482db0256) (w 0x5ec06280c10142 0x4240ca41bf814e 0x6fc050817b018a 0x1641f185fc832b))) (q (q (w 0x324221802d021a 0x145c20b879704e6 0x6fc0ca824706e6 0x9cc064817b0182) (w 0x2fc086402d8142 0x6560c8880482f7 0x8320bdc0f302f5 0xac16a81e1087e)) (q (w 0x6fe0bd80a1061a 0x1d941c2842b0561 0x10ec134851708de 0x1d8c31081250c1a) (w 0x3240bd80030142 0xbac07f41c184e6 0x70406780ff85aa 0x28415c80b10e66)))) (q (q (q (w 0x5ec2c880070006 0x1c7401c87648383 0x9cc06487330156 0x70416d80cf0006) (w 0x41a0f1c0a102f6 0x78c147828d00e2 0x9cc064843f0876 0xb40df80070572)) (q (w 0x5ec0e082db019e 0xbb4073402d8142 0x1b408284d305ae 0x284001860d005a) (w 0x4161b9810c81cf 0x2ac269812b006d 0x99c08480c5019e 0x434027825103be))) (q (q (w 0xb400180a10512 0x78416a40378876 0x284186802b041a 0x1884269846a809f) (w 0x10fc09e802d01ce 0x8c3bb806d0876 0x1c400182730142 0x10fc01b804f051a)) (q (w 0xc34072808c8047 0x32405f828d03da 0x1c15c80b104e6 0xdc1448104806f) (w 0x167c15340238046 0xb6c07f4037814e 0xdc227404f8572 0x234405584d30206)))))) (q (q (q (q (q (w 0x164402780cf01e2 0x8c143810d02f6 0x1bc21f843b027a 0x2840018007005a) (w 0x2c413980c90572 0x2e053800a8007 0x83a011c2cd003d 0x81c2d5402d814e)) (q (w 0x1dfa01bc173082e 0x29c421404f814e 0x36053800c817f 0x15ea064c0a70675) (w 0x29c15740e7814e 0x41605388f881ff 0xe5a083c0a711dd 0x29c4244109814e))) (q (q (w 0x66e053819a82f7 0x23b20dfc0a70a79 0x29c44e41c1814e 0x78605382ca83bf) (w 0x201a0f1c0a70411 0x29c24b41e5814e 0x30e05380c283cf 0x4a2002c0a70009)) (q (w 0x29c04d4129814e 0x19e05380668137 0x920f4c0a70ed5 0x29c06b4025814e) (w 0x27e053809e81af 0x16a053c0a70aa9 0x58c1dd405b816e 0x1dc0ed81d709da)))) (q (q (q (w 0x76c41141eb8cb6 0xa2a05ec0bd03b2 0x75440941f38e2e 0x169c1b2420783b6) (w 0xf7c3aa854b04fe 0x75c0ea86770516 0x1464341420983b2 0xa9433e82070e2e)) (q (w 0x74c0d18209013e 0x7ac33f865b0c52 0x196c31481d3017a 0xc6443b8678817b) (w 0x1d540fd86f104f2 0x7541db828b0f12 0x18a40e981d903ae 0x19ca05ec0bd0cea))) (q (q (w 0x7ac33f80bd0876 0x10620d1c443017b 0xfc413c8447087a 0xa2c41e87550ade) (w 0x76c0eb81d5076e 0x1dc0d18673017a 0x2f4220865b0cfa 0x1dc003864280ef)) (q (w 0x33c065876480ef 0x1df421f8522817b 0xccc00481bd0472 0x68c003806e8347) (w 0x68c28485f08347 0x1fac2d882248347 0x64402b814703a7 0x44c2e6800700de))))) (q (q (q (q (w 0x68c35b866f0bde 0x68e3f5835480af 0x12f20eac783017d 0x18e03b806500c6) (w 0x22a0ebc40305b1 0xcc41b2803b07fa 0xc9418e853b08d2 0xee2568077057e)) (q (w 0x9fc1b282df0a81 0x22e03b853b066e 0x45c08e83f70c25 0x76e23a86a083b3) (w 0x7ae25681f307e5 0x4320f9c3230435 0xd340df407980f2 0xaca0f3c1e903ce))) (q (q (w 0x18fc20780ff009e 0xd3c47383c309e2 0x3fe2568176809f 0x6aa0bbc4ad0351) (w 0x1dc0b241a9895a 0x6ae25688ba82cb 0x146a0fdc4ad06d5 0x12b41d14207895a)) (q (w 0x83625683b28413 0xed2107c4ad049d 0x12b43be4219895a 0x87e2568416843b) (w 0xee2110c4ad076d 0x12b41ef4225895a 0x8ce256828a8457 0x211bc0770a99)))) (q (q (q (w 0x1dc0ee400180ee 0x8e603b82f683bb 0x147a11fc0770f55 0x1dc25e424580ee) (w 0x5603b8014848f 0xe3a124c4ad0505 0x12b4212424f80ee 0x99e256843484cb)) (q (w 0x1122134c4ad086d 0x12b422a4275895a 0xa1e03b838c8507 0x1422144c4ad08c1) (w 0x12b4289428b895a 0xa9625685448543 0x5ca153c0770a01 0x1dc48c4173895a))) (q (q (w 0x1dc25682e48553 0xabe2568410855b 0x123208fc4ad023d 0x1dc40d42b1895a) (w 0xb2e25684928593 0xf2166c4ad06b1 0x12b406f403d895a 0xb5625684b881bf)) (q (w 0xbea16bc4ad0acd 0x1dc31b42d9895a 0xb7625683ba85b7 0xd9a16fc4ad0975) (w 0x12b426042e5895a 0x69625681a485cf 0x22034c4ad00d1 0x12b414a4009895a)))))))) (q (q (q (q (q (q (q (w 0xba603b830a852b 0x7c2175c4ad0695 0x12b40b541f1895a 0x12b4352407780ee) (w 0xa6256802882d7 0x7320fac4ad03e9 0x12b407741cd895a 0xde256803681df)) (q (w 0x392081c4ad0205 0x12b427c40e5895a 0xbc625684f685db 0x38201cc4ad0071) (w 0x12b427d40e1895a 0xbde25683ce85e7 0x2d20bcc4ad02f1 0x12b402d40b5895a))) (q (q (w 0x15e256805680b7 0x82217dc0cf0215 0x662051c2190146 0x8c3ee4199800e) (w 0x192c18b85b88047 0xc0611783788433 0xbf400a83fd05b5 0x8e42b442db8172)) (q (w 0xdd40a7842d081a 0x132c311414f8826 0x15cc1f583dc85fb 0x17a2182c20f02e6) (w 0x3a183c5c70226 0x6f42ee41ad835a 0x91c26143098d2a 0x17841c2821c8617)))) (q (q (q (w 0xca40d5430d8be2 0x16c410e8600863b 0x1fac1ad890311ca 0x1d941c287628647) (w 0x1fac48588e50b62 0xccc0e985cc864b 0x153c08983250646 0x12c0924323841e)) (q (w 0x1f841ce837d013e 0x1eec117800701e6 0x22191c323045f 0xcc62e6844d0666) (w 0x1d9419984710011 0xcc42d888e503a6 0x44c003806f0fd6 0xbb405143238646))) (q (q (w 0x2c40018333037a 0x16c442e81d30bfa 0x205a0e9c7330fd6 0x74c176c00f09a6) (w 0x1bc08987eb0e66 0x13b20e9c323000e 0xc1428e43238306 0x10fc0b1842b09d2)) (q (w 0x13b400588410c46 0x32c0c2843b0306 0xbb2182c5b110ba 0x432176c7eb0e66) (w 0x1b42d883050ed2 0x1f42036c11305da 0x10e428b42ed830a 0x11cc14b82410b5a))))) (q (q (q (q (w 0x1643b284ed11ca 0x1fac472810d00d6 0x1204193406b8b62 0x1c037803d0572) (w 0x3a40798763064a 0x39c437845700d6 0x1c03787eb11ca 0x6142d8806d0226)) (q (w 0x1fcc26940e785da 0x242c10e4331821e 0x16f42ef84cb0632 0x44c0e980e700da) (w 0xcac28381a880db 0x22422f821f0322 0x8bc08580b10bbe 0x202c276806d01e6))) (q (q (w 0x1bc07387eb0662 0x74c08983ab000e 0x15e499805680db 0x24cc265831906b5) (w 0x1ccc2ee82990016 0x153c02b84a5035a 0x1fac1d581a1041e 0x1b40a583310b66)) (q (w 0x1ccc03a81ac8017 0x16d42c0830e80af 0x6b40f68045008e 0xc6429788b504fa) (w 0x7c14c830d0456 0x16400580570bba 0x1fac0a585b30662 0x2e1d5806d0342)))) (q (q (q (w 0x13d2026c04d0bc5 0x205c30640578fd6 0x1b63f587330156 0x39e33186a70d81) (w 0x10e40a5c4730d7d 0x16427686c701ce 0x3c4306808f00e6 0x170c3f5800700de)) (q (w 0x2c036868900ae 0x1c0a5806e80e7 0x170c073843909da 0x434363805900ae) (w 0x42c05588bd09da 0x2c036868900e6 0x26a039c02d00db 0xefc30283c10672))) (q (q (w 0x434038804b04ae 0x25a038c06d01e2 0x6fa047c3390336 0x52e1c980ab8846) (w 0x1c404783bf0786 0x3c4086804500da 0x1c60de82ae808b 0x19c423d84790591)) (q (w 0x16407f811705d2 0x5bc0c3812b0a1e 0x87c3cb820f0ae6 0x56c0b082a6830f) (w 0x87c26681c90086 0x11b40c380088343 0x6820c3c20f0b1a 0xe44008c0110292)))))) (q (q (q (q (q (w 0x61c288866f0daa 0x794147809b01d2 0xce419e833f0336 0x127204dc7eb0632) (w 0x65c18880bd0516 0xbc1c98023042e 0xf0c1bf8399037e 0x1fac06b809b077e)) (q (w 0x134003806f008a 0x2e039806d0016 0x2102011c2fb00f1 0x3c21386230542) (w 0x49409086010256 0x79413582610c72 0x35c3f5833d017e 0x52c017400f917a))) (q (q (w 0x35c00783bf0786 0x2c276806d001f 0xefa005c06d005a 0x4b4142402f83aa) (w 0xd041e183bf0252 0x860638020808b 0x3604c882d0019 0x49401e82b9064d)) (q (w 0x67c4938385007b 0x1d94091812b0c1a 0x3a4023800d024a 0x1d2400285b10e8e) (w 0xb4401a406d818a 0x1ce37c81a4806b 0x863a380fd0041 0x4ac03cc0fd01c5)))) (q (q (q (w 0x1d1c3a48047001a 0x2c01080c500da 0x11c3eb812a801b 0x1ffa010c7470e92) (w 0x1d24010807901fa 0x860058747018a 0x8402484a50e91 0x7a005c00b001a)) (q (w 0x2fc0f483bf0156 0x3c4029808e801b 0x1d1c1a940218682 0x1b7426a827e8093) (w 0x3600681de80a7 0x1d8c07481990079 0x16c447287eb01e6 0x3a40798481064a))) (q (q (w 0x68c3c7807b00d6 0x1fac2fe83050c02 0x15c01ec8e50b62 0x1b612783dc80d7) (w 0xa7c16a849f0729 0x16340dd82ef00da 0xc8410782cb0ae6 0x12c0a980f680db)) (q (w 0xe7442785170162 0xd6c1bf89170fc2 0x1d4c43d81550546 0x17ac3eb800b0456) (w 0x12e46285c90226 0x21040ab884d07c1 0xc6419083af0dca 0x1e8c0aa86e70096))))) (q (q (q (q (w 0x3aa025c00b044a 0x99203cc8a90fae 0x1e42e4804b0546 0x23e3f7841280f7) (w 0x145a04cc4cb1081 0x1d1c45a8047014a 0xc8435187490f16 0x1ec18c80990dca)) (q (w 0x6a41f786f0808f 0xdec058845d0452 0x90c07d87b70572 0x266079811080f7) (w 0x145c16780cb0625 0x19ac0c8807b0132 0x8943fc822b0a5e 0xa0c1bf821f0a0e))) (q (q (w 0x1a4404f82970096 0x110422183cd0db6 0x227c18c80070ca6 0xb3203dc0470756) (w 0x110c348807b0096 0xa5c01c86e680f7 0x1ec359804b0d22 0x7b4113407b8886)) (q (w 0x145a04cc003061e 0xc4c18a82cf040a 0x26442e409b847a 0xe7c18c889f0b92) (w 0x11c02583ab040e 0x1ec27686db0272 0x20f4107854f0ca6 0x1b9c003843f0442)))) (q (q (q (w 0x227c04c809a8157 0x23142e440998632 0x2ac359809906d2 0x83c110854f107a) (w 0x4e4023804b0756 0x1ec276843f0db6 0x7c203dc0070ca6 0x26618c849b0802)) (q (w 0x83c2a78343052e 0x1ee03d86910096 0xccc02582070dcd 0x11c2f5807b0dca) (w 0xc040ce80d28137 0xa4c23f837f08e2 0x1b9c107854f0b1a 0x1acc079839d0216))) (q (q (w 0x1c329804b0136 0x17ac03d86e50666 0x641344047808e 0x10416e4017802e) (w 0x6240e54019807e 0xfe09c89010352 0x6ba020c7890441 0x114c14b831b063e)) (q (w 0x1994178852d03ee 0x1a3a025c6690cba 0xa7c132407b859a 0x5420282448137) (w 0xfc416182bd045a 0x514173852d052e 0x21ec29781d903ee 0xf1c110883d0456))))))) (q (q (q (q (q (w 0x2ae0e882f0802b 0x1b205ec53f01c9 0xa5c16f406d8806 0x1a5435b86df0dca) (w 0x114c1058694817f 0xf2c000855e818f 0x34e23686d48003 0x1d0a071c7570b45)) (q (w 0x13b2075c3d907b6 0x7140d440f78882 0x57c218841a81f7 0xc641bf809c81fb) (w 0x156a04ec34308a6 0x96c3c64111846e 0x249c077886e8227 0xe433841219082))) (q (q (w 0x4a614b865c8247 0x15e2091c6610246 0x4ae44884990572 0xc61df803102f5) (w 0x4b610d826f0405 0x1b920a2c09109d9 0x1e9c34a41499146 0x1ae423886b68297)) (q (w 0x1814159415388b2 0x11c36041578782 0xa740898282808f 0x608e80008227) (w 0x86204dc32f0135 0x3ec258411d86fe 0x1b40aa40fb8272 0x7f40b2406d8016)))) (q (q (q (w 0x101c0c9818d02e6 0x4e425b81a905ee 0x19ac32086690cca 0x57e110883d0ebe) (w 0x44a0b2c06d0ce1 0x75a089c20f0ae6 0x1a3c34a83090296 0x1984277865c8297)) (q (w 0x16ea020c0410cd2 0x5ee334865d02ea 0x19a42ec80710cdd 0x61e1bf828280e3) (w 0xbb20c6c44309d9 0x11c1fc818d04aa 0x88c1b441938876 0x3744198817019e))) (q (q (w 0x1d4c12a819b8b76 0x3a422184ed0456 0x2160428662833f 0x1eec11182e5028d) (w 0x2c403a85fd0f5a 0x1d4c0cd810b021a 0x71a0d0c23d0456 0x68433141a38322)) (q (w 0x11c10f84cd0346 0x68621d844309da 0xc03a8621064d 0x1d4c0cd810b021a) (w 0x13a20cdc23d0456 0xb9425884750f5a 0x434058805900ea 0x58c0cf823d0216))))) (q (q (q (w 0x110c27680470336 0x10fc09e809f028e 0x64c0d080070876 0x110c276843f010a) (w 0x87c3cb843b008e 0xcac1cf86e08337 0x1fc085419f8272 0x6860c881a90162)) (q (w 0x43c0ff80b102bd 0xb1402c80170702 0xfb410980ff062e 0xadc25b86691026) (w 0x1d4c1078273000e 0x88441e87970456 0x68c2dd86610cca 0x10fc10f84cd09da))) (w 0x13b402381a30cc6 0x10ec10f84cd0886 0xafc19b0326 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4206335084793312657414),(1,14161666199),(2,1013428123927191666),(3,183),(4,544999332492271641),(5,1761313),(6,123709689618636),(7,123709487964304),(8,51082096950010386231713818),(10,38219726728868479011928720520187142223),(11,517972787932028935),(12,58830448975883),(13,15100985398),(14,59485062437019639940397353020015870024),(15,995415378846400626),(16,1013429227600060555),(17,7933027788886193078410),(18,16711950543),(19,1121520017105690768),(20,4612231017210325721143),(22,15101255825),(23,123709823836305),(24,123709756735633),(26,1098996516981465202),(27,8486430115494854254634),(28,563003285842821152),(29,31608697296444705490859237808514012121835503763462),(30,14429593697),(31,7261870192064704909931283600498710),(32,69521278336062065905975318),(33,3959767066),(34,123709487784050),(35,15705309290),(36,66498853120121881870073996),(37,479173072559014245035200085875395588997152),(38,118207701319704),(39,136904298406002),(40,1193495685647933450),(41,100953939662616411580710926),(42,13356005718149586182223),(43,123159731904608),(45,11437526309087280939033),(46,463914196019830801),(49,14351922699557398528015),(51,1843419),(52,9150512885652569948192),(53,15034146961),(54,37783396438947091045433377),(55,12214255649),(56,9150620972043022581815),(57,747785305227958606541957488687),(59,3689614557359649275918),(60,128653129293930),(61,8486430071511235362848),(63,85219869155383),(66,91282385892043555930038319),(67,8634085152673193787434),(68,1008889889078853665),(69,17377065107396725235215872413134773559489896203139951542550534),(70,14362787926),(71,202326851387472),(72,15033819232),(73,2028471242300489109506482273075206),(74,916177787583101432530488442964),(75,990908476590063756),(76,16710836304),(77,66526963638304),(78,871580820129452313876338696224),(79,1017933926738870386),(81,63473070155292609173970966),(83,1013431426891849943),(85,9150593984538037665824),(86,12618117929805699014681),(87,16645005529),(89,8634121188616502034547),(90,1008919578443186230),(94,19109680895793069922909884284691103750),(95,614088990132480244039597957207),(97,123709756219537),(99,106394622638942783038742560),(100,136903762043084),(102,123708951314577),(104,981897974974750798),(105,206724829847640),(107,15101255887),(108,1117015867520909405),(110,120406926213178),(111,517964540790104090),(112,8389484636),(113,827009236169475100496634708047),(114,47834259308566),(115,70730425151803563880865809),(117,202316918300751),(119,481935193277063238),(122,13097638680886774136866),(123,1892398),(125,767553956373754371656273543182),(126,13356005718149585920045),(127,166029410222094),(128,1657393389329195085),(129,579425457007256649777099194423),(130,123709823328401),(131,15100747921),(132,120410080870554),(136,299615947804081201478028157004),(137,544992186270851104),(140,8634040080387332194393),(141,203417369329699),(142,106393737262827972124393504),(143,4612231010613658845263),(144,8634058124475809529926),(145,981897974974464032),(146,124804368777350),(147,3383355),(148,113256207884346),(149,7505108117011886765905585816625250),(150,106393515834313753963986976),(151,194621209362531),(158,15705358563),(159,14429659151),(160,36573806509514314957979673),(161,13355924648408021327914),(162,15033172014),(163,1753174),(164,9150638986442740015159),(165,931005871429852172731328086071),(167,7464223872095772468167079029702713),(168,846820506821127387566534443087),(169,111834788881261705860694066),(170,14362001441),(171,1013430876263514256),(172,145657470238023674397888280710453490106374),(175,1008920123702435872),(178,36573806509502770085904417),(180,1425579),(181,68726658179151),(182,1914089218280603660),(184,517946396431998991),(185,3154460710),(186,3800421135786149535761),(187,1396146674501730326),(188,8043708217041411850282),(189,69520835334965724870795311),(190,1666451723256750181),(195,121502545084448),(198,1695790),(199,963870386017149067),(202,111830250545370408382062647),(203,1121517817277563024),(204,1466514),(206,120960977100914),(207,58490697219398837500427773339169513504),(208,1396179110363324454),(209,11585073251074577981487),(210,91282164170820652770910246),(211,11437499272096421175318),(212,1396146124410372118),(213,53332488683552),(216,55497419007054343473973257905663180870),(217,123159127916625),(218,7896134300738774040720),(224,15101264017),(225,579422134970316159343226077299),(230,128656685670458),(231,15436472422),(236,1612415116274950179),(237,8486511197880870289497),(238,1805998431794724936),(240,8634089657373205602418),(241,16711950481),(243,15101190297),(245,57181517660198),(248,852048),(249,12986944724889504055321),(250,68727262109773),(253,563016481593032760),(256,13892796561),(260,30790016974870),(262,544983387359035417),(263,413),(270,53332488683599),(271,432),(272,420),(274,416),(277,428),(281,424),(284,1824012830304206920),(285,12322906976431257542670),(286,14698537099),(287,1747451636638908488),(288,15436226662),(291,1751918947952836614),(292,4243215057748501389391),(293,108203325485547936780312655),(294,584378731273512068515273982090),(295,37783396502004084039286818),(298,58827831894042),(300,109412398843077560908603439),(302,1630361895557636173),(305,75264635318065312367788238),(306,53332220182560),(307,68726658236496),(312,134154512908402),(314,63779392733266),(316,1504246261309063238),(317,1504246261309063182),(318,1504246261309030414),(320,3800385095994014294027),(321,53332488618016),(323,14942425704640249831496),(324,68727262249052),(328,1657393389329047629),(330,11437373171306787553299),(336,68726658031633),(338,8389484624),(339,247605841542286926641138581510),(340,14942272559708702466054),(341,3514641),(342,307045703955139225257006268448),(343,66527366414392),(344,6979969041),(346,8486466127797655748697),(347,1053968764360220730),(355,129207382007947),(357,66527433523256),(358,53332220174368),(361,14497276051),(363,563016481593196636),(364,463919145969901590),(365,454633859523945113938808465196839636058135),(367,3948067152569081397327),(370,66194370657973198062354454),(372,3689614557359649382426),(373,4612231007314721300560),(374,1187898),(376,1008919572134707232),(377,7748434218219788238904),(378,16711950544),(382,16711876732),(383,14698029195),(385,1540279456911474710),(387,8486186900221437157409),(389,247603725516224686323537100806),(398,544988887400488992),(401,1187886),(402,981902922777075728),(418,13356496664934795034666),(427,11142887389289425264654),(429,1585320401323098192),(439,121510196109427),(440,118207634554904),(442,24696946768),(462,1794183),(464,100949106403997718168330257),(467,37783396502000237560561704),(468,12322888959833724805134),(472,297137346941367964621597106216),(484,194620672491619),(485,194621209395299),(488,1941708),(496,208915598835804),(497,1360145915297783822),(498,8634112112688173015079),(506,108202698242195238399959087),(510,1504253408134668358),(521,24696914000),(528,1612355193965133894),(549,202317119479825),(553,1585320401323024416),(555,1859752),(557,13872496542762007986201),(561,14021182889409729364025),(563,1017928976721657970),(565,8338910223695174844530),(569,56628540203022),(574,921139219441970303187357958226),(576,63225878470682),(577,202318260568105),(580,13208413755560050876454),(584,871584749101432061770966245408),(590,1117010915222438008),(594,981902925864427635),(595,569518312461471699435135221875),(596,111829918476942290041921591),(597,124255217016946),(603,886435798775101724901966823471),(610,7505070978810781986970028349177906),(613,16711876777),(614,3547451),(616,14647165183078376472610),(619,1711496515086417998),(623,3514649),(627,3187043),(628,1035908187906162790),(629,11745312907),(630,1425454),(631,103367400792108542871592982),(632,15101264077),(643,3547447),(647,14429569159),(648,1116972981198831736),(650,1117016417008984216),(656,109416420679150790068887594),(658,8634004047191259602959),(662,12322888965331752706122),(663,3514703),(664,3187027),(665,680124364347875382),(677,3514715),(683,128657558978707),(690,120960977551507),(694,3416427),(699,1117021365884239977),(703,1855549573910167632),(706,3449203),(714,12322888965331752706062),(720,15101198425),(723,221199),(727,1228939),(731,14698274955),(736,12322861933837510909966),(745,684627416971264024),(766,80273610948666),(768,927821796849270862),(774,1008886590141939808),(782,68726658138171),(785,1376380),(791,1657391190238830609),(796,14429839495),(798,927841585306673206),(803,1794063),(844,12323411386187062575183),(878,1504245710948802574),(892,8486511180284925698087),(893,1117019166458323040),(895,8486470663288824971398),(897,1414162722278776874),(898,12618009843414642122777),(919,1040450275608043655),(921,1695883),(924,4237642543515028428393852107909265964690407458),(931,14429667481),(932,14429659278),(937,3514721),(945,981864992377716826),(946,80273610948732),(954,109411771653779054783848495),(964,3449175),(965,118761685926041),(967,819735405792378934),(971,3547439),(974,118209245290641),(982,14698094739),(985,78624410157102),(988,11745280135),(989,14698602643),(990,12987070831177098764368),(994,11745304711),(997,8486484121853924925523),(999,1612355193964904486),(1003,1253523),(1007,1941713),(1008,1794190),(1011,8486484158686758821927),(1013,1761427),(1016,282281160255261575416230772770),(1032,103375480398456633684475911),(1035,13892763783),(1038,136904298914000),(1039,1666466560019808306),(1047,118211594100825),(1048,15100256345),(1049,13892788359),(1050,208915598762076),(1053,202318528995408),(1054,3449191),(1055,15100223569),(1074,1117010365533331514),(1079,13825802318),(1082,8486430115490425069607),(1085,3514711),(1087,16710967385),(1093,1117015867252736089),(1098,7896134288640320413774),(1108,10268844167),(1113,1035941172315086919),(1114,118761685377159),(1115,1053942371987087403),(1118,1433739),(1125,15436415078),(1126,9150620988537844391975),(1151,1053955570891857998),(1152,108202661326189092844003375),(1154,927833889127981127),(1162,111829881506892948957519927),(1173,1116976276981882938),(1175,8043708236831480209423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x43c255800308cd 0x1641ab4003821a 0x4f422184ed0006 0x10ec10f8797000e) (w 0x11a001c43f02be 0x58c0b94085810a 0x1f603e816c827b 0x4720afc7ad0a21)) (q (w 0x1c07c85650402 0x51c14781f281f3 0xac06785d7051a 0x1e3c419881700ea) (w 0x8f4003864b01f2 0x1d4c2b6841d0452 0x13b445b822b044a 0x11c32c842b0886))) (q (q (w 0xae00180070876 0x11c32c838501c1 0x1c324864b0876 0x6ca001c0030056) (w 0xae03482830f3a 0x1a624e87b90a21 0x114c0fb80eb0361 0x1d618f831b052e)) (q (w 0x682067c39d09d1 0x13a42fe80e18272 0x61a08ec39d01f3 0x5b617f82c70366) (w 0x87c28387bb0239 0x10f4276800302da 0x76c3d6811c82e7 0x12c0d0813900f6)))) (q (q (q (w 0x10f42768173028e 0x1d4c297835d082a 0x5b410f85070456 0x10f4276404b8006) (w 0x1c0d086f9023b 0x12c331821f0a0e 0x5ce252850e8097 0x32c08580a50dfd)) (q (w 0x87c283817301f2 0x32e49582f0814b 0xa643b280390ec5 0x3e606883250fd6) (w 0x67a052c0a509d9 0x6843f381390482 0x87c283822b0ea6 0x10f427680070246))) (q (q (w 0x6820b9c0030096 0x141c00386610fce 0x1cc2764187843e 0x1e5c003806b087a) (w 0xea2035c689043e 0xec02c808b042a 0x2ec05b80b9021e 0x7dc12482e30162)) (q (w 0x51c15f84a909de 0x1aac35f868900d6 0x5cc35d86630c16 0x14bc43d854b0b0a) (w 0x12c001822b0442 0x42c3dc80dc8077 0x222c190815e8097 0x1ce1ce860c80d7))))) (q (q (q (q (w 0x364045c3210599 0x54a063c0c701a2 0xea0a9c191122a 0x12c276403b8872) (w 0x32c24480c50272 0x174a025c6690cde 0xae40a082cd105e 0x18e408184e90c02)) (q (w 0x68c27685b700d2 0x20f410f84cd0096 0xc01d80470442 0x16dc03f81c28097) (w 0x155c02580ab088a 0x8ea025c0030076 0x197409480cb027e 0x26c00e40698cc2))) (q (q (w 0xf1c20183830702 0x1a3c34586870d2a 0xdc200ec221107a 0x129c27485110282) (w 0x18e4166831905a6 0x4fc03f84ea827f 0x68c276802b003a 0x8ac29782f900d2)) (q (w 0x76023821f099a 0xc84262801500f5 0x2ac0be80bf0322 0x11c025801d028e) (w 0xec00182210b0a 0x760d184ec802b 0x120414f80190125 0x32413281ab04a6)))) (q (q (q (w 0x11bc15c82630632 0xf1c09d845908ba 0x1a2c2ff81910342 0x87c283865d0d1e) (w 0x11f200cc2210b0a 0x125415c840104ce 0x252015c48704c6 0xac237827501c6)) (q (w 0x8fc0ee85310b0e 0xb8412e812b0422 0xbc409484530632 0x1d4c2978665056e) (w 0x15b411085850456 0x98a015c2f9044a 0x13a415c83c7103e 0x18e43dd85b70206))) (q (q (w 0x12c45e80f88097 0x1d4c16684530632 0x18e411085850456 0xac0c881a309da) (w 0x5410f84cd0032 0x66001803b008e 0x3f423b81670615 0x11741618697068a)) (q (w 0xf1c09a813b08b2 0x1a2c2ff81910342 0x87c283865d0d1e 0x8942b682210b0a) (w 0x5c05e402b828e 0xc7c16d83fd046a 0x7dc296859508a6 0x199433482f10252)))))) (q (q (q (q (q (w 0x76411587530a5e 0x53a00bc221107a 0x3a408680590752 0xc7c16d81a70902) (w 0xa5c075845305c2 0x8ac3a9852f059a 0x83c2b9821f0a0e 0x51c01581d9002e)) (q (w 0x11c00a84870032 0xec0018221107a 0x13b437c813c802b 0x11c00386630122) (w 0x37200ac03b002a 0x1a418c87470e5e 0x5e17880cb0156 0x133400cc1a301ed))) (q (q (w 0x5400b804b843e 0xec023822b0a5e 0xc6404740178006 0x83c2b982f10252) (w 0x133400c804680d3 0xc00b8069043e 0x7200ac0150076 0x133400a86630122)) (q (w 0x5601d8047043e 0xab41948113047d 0xc7411c40178136 0x139c00b8101050e) (w 0x4e41f983cb0aba 0x26c201843d09da 0xc347868b0d2a 0x83c2b98415002a)))) (q (q (q (w 0x27200bc221107a 0xc9200cc22b0ea6 0x6ca00ec4530c5e 0x1b8201dc039007a) (w 0xa5c00e86b10072 0x5404581470032 0x83c2b9822b0ea6 0xe74288401d802e)) (q (w 0xdfc06c816d033a 0xc00b801d08a6 0x5e1158753002a 0x760a383f50239) (w 0x7402b82b10b85 0x5c35f86890df6 0x5e0018221107a 0x27c3dd839d0249))) (q (q (w 0x1eb41ce8600803b 0x2dc07982e480d3 0x51c03488950bba 0x76003816d003a) (w 0x4b418c84cb10dd 0x8ac3a98697003a 0x1a63238472803b 0xb32045c7ad019e)) (q (w 0x8ac3a9852f00ea 0x1ea03ac20f0ae6 0x51c045807503b6 0x10541ae816d0032) (w 0x5c00e843d09da 0x1ac200cc003002a 0x18423980ff033e 0x1c2298325007a))))) (q (q (q (q (w 0x87c3cb822b0ea6 0x2ec01f80e480eb 0x240414082950002 0x141c20a813903ee) (w 0xfe110883d043e 0x1ac437082970071 0x48c03a8147007e 0x13b4001801d0032)) (q (w 0x5e00a8017087a 0xfc0d28057028d 0x198c35f86890df2 0x10f43cb84ed002e) (w 0x540018007043e 0xbfc03940158872 0xf8c3d940178aae 0x1f841ce80590c02))) (q (q (w 0x6610f87970cba 0x5fc0e683e309d9 0x87c3cb87e100b2 0x7600a8003008e) (w 0xee34b803b0d0d 0x1d2407888b501f1 0xc6401e84910e8e 0x8ac3a982cd08a6)) (q (w 0x1d4c06381470076 0x34426b403b8456 0x188a01ec20f0b3a 0xbf202bc18502d6) (w 0x6cc132831902d6 0xec023803d00ae 0x7600a8003003a 0x58c2e18017010d)))) (q (q (q (w 0x1a2436384ed01ce 0xc00e86630122 0x4f200ac015008e 0x7627680178272) (w 0x1c32e88750279 0x1e3c299810a8077 0x2d40b6839d01e6 0x192201ec0070c96)) (q (w 0x18f432c803d0072 0xc00a80070c96 0x192c0b586448073 0xc01c8047000e) (w 0xe00380150cb2 0x5615c80b70605 0x141c0d183e50341 0x12da01cc21f099a))) (q (q (w 0xe4334866f0806 0xf6110883d000e 0x3fa02bc29b05bd 0x87c3cb813d0a4a) (w 0x1d6432807080e7 0x1ee37280ad0bd5 0x9e1a78027077d 0xfd2043c0e901bd)) (q (w 0x19a4337865d0806 0x112c05685b28117 0xda047c1f70806 0x7ac0fe800102c2) (w 0x88441e84030f9e 0x87c2838139052a 0x1a540ba85cc8123 0x2ec00040918122))))))) (q (q (q (q (q (q (w 0x24e140890105b2 0x12a204ac0670005 0x85c159409b88e2 0xd0427883c3062a) (w 0x20fc165409d818a 0x15cc20181bd0826 0xb4007409f841e 0x5dc0de866e8157)) (q (w 0xa437040b58342 0x2d409c88cd0cd2 0x16bc05880c5009a 0x2ac27680a5030e) (w 0x87c28383ab000e 0x1f2c0ca86e0809b 0x22a052c6690dbe 0x29421e84ed01c2))) (q (q (w 0x87c283804d028e 0x1361108585107a 0x3a422b80110249 0x25c21380350042) (w 0x984057807101a6 0xc6419c87df04da 0x13b40b4804502ae 0x10f401783bf0782)) (q (w 0x134107858d003e 0x1c08380908023 0x13b4045804d082a 0x440a38221107a) (w 0xcc12f8050806b 0x5840a682130026 0x1b74040837502b6 0xdc225808301fe)))) (q (q (q (w 0x41c2e380610536 0x1c06a80350d1e 0x1e5c115852f0556 0x22c1078573043e) (w 0x88441e843d09da 0xc04a8011028e 0xf4412640138876 0x244480818f078a)) (q (w 0x20f40458415000e 0x51c0a585150442 0x1da019c20f0b1a 0x1364123806301da) (w 0x11ec06d81370152 0x6f402d82c10576 0x17a40a88009016e 0x1b7c35886e1056a))) (q (q (w 0x52c0ec80330d92 0x13b40b4808b0026 0x1340088147087a 0x21ec283858d107a) (w 0x87c107822109be 0xc003843b0456 0x27c2f54011812a 0x4e09c813d0dca)) (q (w 0x1ce4152807d07c5 0x1b842e3842b02c6 0x4c30986df0db6 0x1d428a8251019a) (w 0xf40f380d70e66 0x8cc033844309da 0x16742b9821f0f2e 0x4e112856d041e))))) (q (q (q (q (w 0x1ca019c29b04cd 0xa842e640458272 0x1e2a028c08f0dda 0x1d1c017800506de) (w 0x1aca002c09d0682 0x19ac37286e70136 0x92c0a9866e80b7 0x51c02d802b078e)) (q (w 0x15fc088842080b7 0x1a44148829b03ee 0x1b9437385770b92 0x16ea031c5730d9a) (w 0xce338865d0066 0x22cc35c829b01dd 0xaba03ec5cf0d2e 0x99c231828f0b42))) (q (q (w 0x15cc201807d0856 0x1732040c20f0b3a 0x20434a86b700ae 0x20f4107810700c6) (w 0x16c00281470442 0x19c1108585107a 0x13b202bc013000a 0x1b6c3708259039e)) (q (w 0x18e33486b10d1e 0x4c112856d00ae 0x16c052405780ce 0xf427680ab028e) (w 0x4c1108585107a 0xbc007403d80ce 0x4c033803d003e 0x3c02284ec801f)))) (q (q (q (w 0xefc18c8071005e 0x4c033803d003e 0xa94370400f80ae 0xf04147800f0db6) (w 0xf40338013003e 0x15cc0c18050801f 0x4c0a581f700f6 0x51c02b820f0b1a)) (q (w 0x74115887b001e 0x8ac43d81f700f6 0x3c0a3814b00ea 0x83c2c6801300ae) (w 0x20440f78158803b 0x2b40a88389083a 0xad430e82310856 0x1ac436d86e10bd2))) (q (q (w 0x76400e86c90dbe 0x3c0a380750296 0x14bc009806700ae 0x83c2c6822b10f6) (w 0x8942b68221107a 0xc008800f800e 0x197402e85ba8023 0x3a403080768027)) (q (w 0xefa017c4ed003b 0xf619f881d032e 0x78c01e817b028d 0x10f427681390342) (w 0x146012821f0a0e 0x15e19f801f077d 0x58402f81b9054d 0x11cc0bb81a902b6)))))) (q (q (q (q (q (w 0x16f42ee80b7006e 0x15c0a3803f0d16 0x13b409c81e30026 0x1c028804f087a) (w 0x19c012821f0a0e 0xf403f81b480a3 0x9421e81e3004e 0x171a02dc0510cd2)) (q (w 0x78c21e81b5005e 0x1a3c02d804f00ae 0x19c02886690d92 0xac348402f804a) (w 0xfa414d82788057 0xcc2dd823100aa 0x19c4330865d0cd6 0xbd414781208067))) (q (q (w 0x13b40fb80518302 0xf401c81470056 0x19c01281e30066 0x8ac29782250ada) (w 0x2414028402b805e 0x51c02284ed0302 0x78c019802b00ae 0x8942b6822b0a5e)) (q (w 0x18c0128067005e 0x8942b68067004a 0xc0088025805e 0xae3e284ec8023) (w 0x8a019c16f0369 0x16dc276402382de 0xd60b780348073 0x17f201ec00b02a9)))) (q (q (q (w 0x11641987d70e66 0x1460d081390149 0x17ec33181650cdd 0x141c0d0809080b7) (w 0x4e4003821f0026 0x1444035811e8027 0x22a43b2860d0c02 0xbfc01e800b0f5a)) (q (w 0xa540d0809280bb 0x1634283883d0296 0x83c10f822100ea 0x47402e888b0272) (w 0x1054001803d0016 0x4c08e405d8876 0x1054001803d00ba 0x28427440138876))) (q (q (w 0x3cc1ce810b06f2 0xc8410e837f058e 0x4c35f86df0d1e 0x4e21d8003007a) (w 0x1a542ff806d0d2d 0x19407d807680bb 0x24041eb80010176 0xa54110883d0502)) (q (w 0x610f85070272 0x202ec05d0d11 0x161410f850700a2 0x17408e80518442) (w 0xf4009841500b6 0xbaa02dc43b0006 0x1ac4370868f052e 0x4c02d86bf0dbe))))) (q (q (q (q (w 0x4e21d8003007a 0xf433180010d11 0x30406e405b8006 0x1c14086810f0bb2) (w 0x19742ca81f700b2 0x443740598cc6 0x87c28380590342 0x8ac29782210f12)) (q (w 0x4e40018185007a 0x474120843b082a 0x176034811c80b3 0x42446583510995) (w 0x1842e0822901e6 0x1afc34785c7060e 0x8ac297805900ba 0x4c001843b023a))) (q (q (w 0x1574154848080b3 0x245409c81370792 0x21c085405d8342 0x10433880b1070a) (w 0x61c15f811b00ba 0x8842c2821f0a0e 0xfd443f835a8083 0x19c432e8129070a)) (q (w 0x83c2a786690cc2 0x90202ec221107a 0x10402e886f007e 0x16a01fc185082a) (w 0x198c35f86f90342 0x87c2838415000e 0xd6a02dc11d0876 0x153c00080d10132)))) (q (q (q (w 0xec2000c1b3041e 0x9f407f814d0866 0x1ef403081f106ea 0x4370868f0b8e) (w 0x10401f81b300ba 0x15cc3cb852f00b6 0x83c10f822b0a9e 0x121c02c811d0876)) (q (w 0xc01e84150026 0x8ac29786988003 0xac2744013807a 0xc8c0d98013060e) (w 0x51402385570032 0xc01c8001031a 0x1f40d9883a8027 0x83c2b980470646))) (q (q (w 0xf4000818d0026 0x5c2dd40138006 0x66115852f0742 0x11c009801705d9) (w 0xda015c2410002 0xec00c866902c6 0x22200cc03d000e 0x1ccc2744039808a)) (q (w 0x5c18388330fae 0xac04280190072 0x4c001821f0f2e 0x10e4000c001008e) (w 0x5e07b80008027 0x11aa000c43f0001 0x20ea00cc7d70332 0xae33186710252)))))))) (q (q (q (q (q (w 0x1e5c1f185a704a9 0x11c000802b043e 0x5c009820f0ae6 0x403780028003) (w 0x940074001800e 0xe21d843f0002 0x472009c0670001 0x5e008803d0116)) (q (w 0x134405c81b70411 0x45427084e3048e 0x56c20581f9054e 0x112c03086dd02c2) (w 0x1a3c08385c7006e 0xd430986c90dbe 0xeac00380d5023a 0x83c2b98011007a))) (q (q (w 0x5c000822b0a5e 0xc110883d0026 0x2dc15c80a28057 0xad42f48151037a) (w 0x52c08e80510dbe 0x4c02680170056 0x8842c6887b107a 0xc003820f0456)) (q (w 0xf40058001082a 0x2005c4390022 0x2e0058439005e 0x2ca007c001001e) (w 0x14c22581ed0802 0x24bc1f140118b92 0xb5c41881fa802f 0xbe15085ba8057)))) (q (q (q (w 0x176417980150119 0x30c0f08319014e 0x155c0cc802f0062 0xc32e822b10f6) (w 0x15cc2ce84630056 0x19ac2158007041e 0x400586710cde 0xe9c1bf8288802b)) (q (w 0x120c017815d020a 0x83c2b983e701ee 0x15421581790cde 0x8942b6865d0cc2) (w 0xc633586710002 0x8e201ac0f7001d 0x240fa832d066a 0xd4241815d074e))) (q (q (w 0x4bc2ae80310bb2 0x54330817900aa 0x197421584630056 0x1994338866b0cde) (w 0x83c2ce85730006 0x3c1f382250ada 0x1aca004c0010016 0x1b9437380670052)) (q (w 0x87c26680f70346 0x24000800b001e 0x83c2ce83e0802b 0xa41b182e88053) (w 0x9ec1ba8409049e 0x4cc030829b03e2 0x83c2b980730b92 0xc348822b0a5e))))) (q (q (q (q (w 0x1e400586170d9a 0x1acc37280350012 0xa600586e70026 0x11bc18182b904e1) (w 0x83422d80b70312 0x83c2c6808d0232 0xae2f5822b10f6 0x1cc02480e905d1)) (q (w 0x24006802d04da 0x7c1e086cd006a 0x1b9401481490056 0x4c0018015000e) (w 0x1482014c0010016 0x41c00c8017078a 0xc000800502c6 0x8942b6821f0f2e))) (q (q (w 0x2c0148013002a 0xc0a002c009006a 0x2dc41a841d06be 0x1774343869711fe) (w 0x8ac43d820f0b3a 0x5e0b182250ada 0x10bc097818b01e9 0x17c43ba8143041a)) (q (w 0x660b186ed0d72 0x2b420e827707c5 0x58c35b85e10856 0x50c21887f08057) (w 0x64381802b0eea 0x23418c80d3002e 0x83c2c6802d0382 0x13343cb822b10f6)))) (q (q (q (w 0x58c112856d043e 0x3401083be802f 0x3a40198023003e 0x45c003801704aa) (w 0xa4002813d0266 0x2400a8013006a 0xf9c000800b0006 0x78c0004005801e)) (q (w 0x19c4335865d005e 0x26002800b0006 0x68409881e30021 0x15cc297850702e2) (w 0x49c115821f01ee 0x240008005004a 0x2c35980030d22 0x78c002400d8026))) (q (q (w 0x74019400f8002 0x15c00785c901ee 0x1a44366800d009e 0x14012800b0006) (w 0x2e00980090002 0x58c01980e90085 0x9c025805701ee 0x24009800b001e)) (q (w 0x140008003004a 0x380010036 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h56 h59 h61 h78 h79 h92 h96 h97 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have good : Claims4 f s2261234 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1770,Z2647,Z3994⟩,⟨(R Z377 u24 24),(R u119 Z1987 119),Z2994,Z4097⟩,⟨(R u94 (R u78 Z716 78) 94),(R Z2191 u59 59),Z3574,(R u94 (R u78 Z716 78) 94)⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2330,Z3833,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨(R u65 Z115 65),(R u98 Z1838 98),(R u119 Z2727 119),Z4014⟩,⟨(R u65 Z447 65),(R u56 Z2030 56),(R Z3198 u61 61),Z4118⟩,⟨(R u82 (R u65 Z862 65) 82),Z2229,Z3644,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1303 18),(R u63 Z2388 63),Z3875,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1886,(R u127 (R u119 Z2850 119) 127),(R Z4034 u93 93)⟩,⟨(R u79 Z543 79),Z2077,Z3325,Z4136⟩,⟨Z952,Z2256,Z3725,Z952⟩,⟨Z1414,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3908,Z1414⟩⟩,⟨⟨Z310,(R u98 Z1932 98),Z2947,(R Z4055 u93 93)⟩,⟨(R (R Z612 u80 80) u92 92),(R u34 Z2128 34),Z3469,(R Z4157 u126 126)⟩,⟨Z1037,Z2283,Z3784,Z1037⟩,⟨(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3930,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1794 u97 97),(R u56 Z2664 56),Z3998⟩,⟨Z386,(R u119 Z2000 119),Z3086,Z4105⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2200,Z3589,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1235,Z2337,Z3848,Z1235⟩⟩,⟨⟨(R u65 Z128 65),Z1852,Z2753,Z4020⟩,⟨(R (R Z484 u2 2) u14 14),Z2042,(R u63 Z3235 63),(R Z4123 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2235,Z3680,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1366 u59 59),(R u63 Z2399 63),Z3882,(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z1894,(R u56 (R Z2880 u55 55) 56),Z4040⟩,⟨(R u79 Z550 79),Z2093,Z3333,Z4141⟩,⟨Z970,Z2262,Z3738,Z970⟩,⟨(R (R Z1470 u30 30) u61 61),Z2511,Z3913,(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),(R Z4059 u93 93)⟩,⟨Z618,(R u98 Z2148 98),Z3495,Z4165⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z2300 u61 61),Z3799,(R (R Z1070 u86 86) u93 93)⟩,⟨(R u98 Z1742 98),Z2597,Z3934,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨Z88,Z1799,Z2682,Z4004⟩,⟨(R u1 Z421 1),(R u56 Z2014 56),(R Z3094 u59 59),Z4109⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2218 u111 111),Z3613,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1248,Z2357,Z3860,Z1248⟩⟩,⟨⟨Z161,Z1866,Z2762,Z4025⟩,⟨Z512,Z2055,(R u63 Z3265 63),Z4127⟩,⟨Z917,Z2241,Z3697,Z917⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2453,Z3886,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z272 u2 2) u14 14),(R Z1903 u97 97),Z2912,Z4044⟩,⟨(R u79 Z557 79),Z2106,Z3347,Z4147⟩,⟨(R u88 (R u82 Z997 82) 88),Z2269,Z3759,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u63 Z1568 63),(R Z2537 u97 97),Z3920,(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z341 79),Z1955,Z2966,(R (R Z4064 u93 93) u126 126)⟩,⟨(R u79 (R u78 Z646 78) 79),(R u98 Z2157 98),Z3536,(R u79 (R u78 Z646 78) 79)⟩,⟨Z1141,Z2311,Z3823,Z1141⟩,⟨Z1752,(R (R Z2615 u55 55) u59 59),(R Z3939 u126 126),Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z4008⟩,⟨(R u65 Z437 65),Z2020,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4114⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,Z3635,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1282 u90 90) u93 93),(R u78 Z2368 78),Z3866,(R (R Z1282 u90 90) u93 93)⟩⟩,⟨⟨Z194,Z1874,(R u127 (R u119 Z2843 119) 127),Z4029⟩,⟨Z528,Z2064,(R u63 Z3270 63),(R Z4132 u126 126)⟩,⟨Z935,Z2250,Z3718,Z935⟩,⟨Z1402,Z2460,Z3901,Z1402⟩⟩,⟨⟨Z300,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z4049 u126 126)⟩,⟨Z584,(R Z2115 u97 97),Z3412,(R Z4152 u126 126)⟩,⟨Z1023,Z2274,Z3763,Z1023⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),(R Z3924 u93 93),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z349,(R Z1979 u55 55),Z2977,Z4085⟩,⟨(R u79 Z657 79),Z2170,Z3542,(R u79 Z657 79)⟩,⟨(R Z1155 u55 55),(R (R Z2325 u111 111) u125 125),Z3829,(R Z1155 u55 55)⟩,⟨Z1764,Z2623,Z3984,Z1764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1780,(R u56 Z2652 56),Z3995⟩,⟨(R Z378 u24 24),Z1988,(R (R Z3016 u90 90) u126 126),(R Z4101 u126 126)⟩,⟨(R (R u78 Z719 78) u80 80),(R Z2193 u59 59),Z3575,(R (R u78 Z719 78) u80 80)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2331,Z3835,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u65 Z125 65),(R u98 Z1839 98),(R u119 Z2729 119),(R Z4016 u126 126)⟩,⟨(R u65 Z449 65),(R u56 Z2031 56),(R (R Z3199 u30 30) u61 61),Z4119⟩,⟨(R u82 (R u65 Z864 65) 82),Z2230,Z3661,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1341,(R u63 Z2390 63),Z3877,Z1341⟩⟩,⟨⟨(R u1 Z213 1),Z1887,(R u127 (R u119 Z2852 119) 127),Z4036⟩,⟨(R u79 Z544 79),Z2080,Z3327,Z4138⟩,⟨Z960,Z2257,Z3733,Z960⟩,⟨Z1459,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3909,Z1459⟩⟩,⟨⟨Z316,(R u98 Z1936 98),Z2948,(R Z4056 u93 93)⟩,⟨(R (R Z614 u80 80) u92 92),(R u34 Z2131 34),Z3471,Z4159⟩,⟨Z1038,Z2285,Z3787,Z1038⟩,⟨(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3931,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1795 u97 97),(R u56 Z2665 56),Z3999⟩,⟨(R Z401 u80 80),(R u119 Z2003 119),Z3091,Z4106⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2205,Z3591,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1236,Z2341,Z3854,Z1236⟩⟩,⟨⟨(R u65 Z129 65),Z1854,(R u56 Z2755 56),Z4022⟩,⟨(R u78 Z486 78),Z2044,(R u63 Z3236 63),Z4124⟩,⟨(R u82 Z901 82),Z2236,Z3683,(R u82 Z901 82)⟩,⟨(R Z1367 u59 59),Z2435,Z3883,(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z233 65),Z1898,(R u56 (R (R Z2881 u24 24) u55 55) 56),Z4041⟩,⟨(R u79 Z551 79),Z2096,Z3335,Z4142⟩,⟨(R u18 Z972 18),Z2266,Z3739,(R u18 Z972 18)⟩,⟨(R (R Z1471 u30 30) u61 61),Z2512,Z3915,(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),(R Z4060 u93 93)⟩,⟨Z637,(R u98 Z2151 98),Z3496,(R Z4166 u126 126)⟩,⟨(R u18 Z1083 18),(R Z2302 u61 61),Z3801,(R u18 Z1083 18)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,Z3935,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u34 Z1802 34),(R Z2696 u120 120),Z4005⟩,⟨(R u1 Z424 1),Z2016,(R Z3096 u59 59),Z4111⟩,⟨Z795,(R (R Z2219 u111 111) u123 123),Z3620,Z795⟩,⟨Z1251,(R u78 Z2359 78),Z3861,Z1251⟩⟩,⟨⟨(R Z165 u2 2),Z1867,(R u56 Z2767 56),Z4026⟩,⟨Z516,(R Z2060 u120 120),(R u63 (R u56 Z3266 56) 63),Z4128⟩,⟨Z922,Z2242,Z3703,Z922⟩,⟨(R (R Z1393 u95 95) u123 123),Z2456,Z3895,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u78 Z282 78),Z1905,Z2920,Z4045⟩,⟨Z562,Z2109,Z3353,Z4148⟩,⟨(R u82 Z1000 82),Z2271,Z3760,(R u82 Z1000 82)⟩,⟨(R u63 Z1571 63),(R Z2538 u97 97),Z3921,(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z343 79),Z1958,Z2968,Z4079⟩,⟨(R u79 (R u78 Z648 78) 79),(R u98 Z2158 98),Z3538,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1151 u24 24) u55 55),Z2320,Z3826,(R (R Z1151 u24 24) u55 55)⟩,⟨Z1754,(R (R Z2616 u55 55) u59 59),Z3981,Z1754⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z4011⟩,⟨(R u65 Z441 65),(R u56 Z2021 56),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4115⟩,⟨(R u18 (R u1 Z838 1) 18),Z2224,Z3637,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1286 u90 90) u93 93),(R u78 Z2370 78),Z3868,(R (R Z1286 u90 90) u93 93)⟩⟩,⟨⟨(R u1 Z205 1),Z1875,(R u127 (R u119 Z2846 119) 127),Z4031⟩,⟨Z532,Z2065,(R u63 (R u56 Z3272 56) 63),Z4133⟩,⟨Z937,Z2252,Z3719,Z937⟩,⟨Z1403,Z2472,(R Z3902 u93 93),Z1403⟩⟩,⟨⟨Z303,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),(R Z4051 u93 93)⟩,⟨Z588,(R Z2116 u97 97),Z3427,Z4153⟩,⟨Z1025,Z2275,Z3765,Z1025⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3926,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z353,(R Z1982 u55 55),Z2978,Z4088⟩,⟨(R u79 Z659 79),Z2172,Z3543,(R u79 Z659 79)⟩,⟨(R u88 Z1161 88),(R (R Z2326 u111 111) u125 125),Z3830,(R u88 Z1161 88)⟩,⟨Z1765,(R u119 Z2626 119),(R Z3985 u93 93),Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1790,(R u56 Z2653 56),Z3996⟩,⟨Z383,(R u119 Z1990 119),(R (R Z3017 u90 90) u126 126),Z4103⟩,⟨(R u79 Z761 79),(R Z2195 u59 59),Z3577,(R u79 Z761 79)⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2332,Z3837,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1840 98),(R u119 Z2738 119),Z4017⟩,⟨(R u65 Z450 65),Z2039,(R (R Z3200 u30 30) u61 61),Z4121⟩,⟨(R u82 (R u65 Z866 65) 82),Z2231,Z3665,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1347,(R u63 Z2394 63),Z3880,Z1347⟩⟩,⟨⟨(R u65 Z221 65),Z1892,(R (R u119 Z2855 119) u120 120),Z4038⟩,⟨(R u79 Z545 79),Z2086,Z3328,Z4139⟩,⟨Z963,Z2259,Z3735,Z963⟩,⟨Z1464,Z2488,Z3911,Z1464⟩⟩,⟨⟨Z319,(R u98 Z1937 98),Z2958,(R Z4057 u93 93)⟩,⟨(R (R Z616 u80 80) u92 92),(R u34 Z2134 34),Z3488,Z4160⟩,⟨Z1039,(R Z2297 u61 61),Z3789,Z1039⟩,⟨(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3932,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1796 u97 97),Z2671,Z4000⟩,⟨(R u1 Z417 1),(R Z2006 u111 111),(R Z3092 u59 59),Z4107⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2211,Z3594,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1239,Z2343,Z3858,Z1239⟩⟩,⟨⟨(R u65 Z130 65),Z1855,(R u56 Z2756 56),Z4023⟩,⟨(R u78 Z498 78),Z2046,(R u63 Z3246 63),Z4125⟩,⟨(R u82 Z909 82),Z2239,Z3684,(R u82 Z909 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2446,Z3884,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1900 u97 97),(R u56 (R (R Z2883 u24 24) u55 55) 56),Z4042⟩,⟨(R u79 Z555 79),Z2102,Z3339,Z4143⟩,⟨(R u18 Z974 18),Z2267,Z3756,(R u18 Z974 18)⟩,⟨(R Z1473 u61 61),Z2513,Z3916,(R Z1473 u61 61)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1944 98),(R (R Z2964 u123 123) u125 125),(R Z4062 u93 93)⟩,⟨Z638,(R u98 Z2152 98),Z3505,(R Z4167 u126 126)⟩,⟨(R (R Z1100 u24 24) u30 30),Z2307,Z3803,(R (R Z1100 u24 24) u30 30)⟩,⟨Z1746,Z2604,Z3937,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1810 34),Z2700,Z4006⟩,⟨(R u1 Z426 1),(R u56 Z2017 56),(R (R Z3118 u123 123) u128 128),Z4112⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R (R Z2221 u111 111) u123 123),Z3632,(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨Z1259,(R u78 Z2362 78),Z3862,Z1259⟩⟩,⟨⟨(R Z190 u66 66),Z1868,(R u56 Z2768 56),Z4027⟩,⟨Z521,(R Z2061 u120 120),(R u63 Z3267 63),Z4130⟩,⟨Z926,Z2243,Z3706,Z926⟩,⟨Z1397,Z2458,Z3899,Z1397⟩⟩,⟨⟨(R u78 Z288 78),(R u34 Z1906 34),Z2932,Z4047⟩,⟨Z565,(R Z2112 u97 97),Z3375,Z4149⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2272,Z3761,(R u88 (R u82 Z1008 82) 88)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z2539 u97 97),Z3922,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u79 Z344 79),Z1965,Z2971,Z4081⟩,⟨(R u78 Z651 78),(R u98 Z2160 98),Z3539,(R u78 Z651 78)⟩,⟨(R (R Z1153 u24 24) u55 55),(R (R Z2323 u111 111) u125 125),Z3827,(R (R Z1153 u24 24) u55 55)⟩,⟨Z1756,(R (R Z2619 u55 55) u59 59),Z3982,Z1756⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z4012⟩,⟨(R u65 Z443 65),(R u56 Z2025 56),(R (R Z3123 u92 92) u128 128),Z4116⟩,⟨(R u18 (R u1 Z840 1) 18),Z2226,Z3639,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1290 18),(R Z2376 u126 126),Z3873,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1877,(R u127 (R u119 Z2847 119) 127),Z4032⟩,⟨(R Z533 u15 15),Z2067,Z3317,Z4134⟩,⟨Z938,Z2254,Z3721,Z938⟩,⟨Z1404,(R (R Z2482 u111 111) u128 128),Z3906,Z1404⟩⟩,⟨⟨Z304,(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),(R Z4053 u93 93)⟩,⟨Z590,Z2117,Z3432,Z4155⟩,⟨Z1027,Z2276,Z3773,Z1027⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3928,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z357,(R Z1983 u55 55),Z2990,Z4091⟩,⟨(R u94 (R u78 Z703 78) 94),Z2179,Z3553,(R u94 (R u78 Z703 78) 94)⟩,⟨(R u119 (R u88 Z1162 88) 119),(R (R Z2328 u111 111) u125 125),Z3831,(R u119 (R u88 Z1162 88) 119)⟩,⟨Z1766,(R u119 Z2632 119),(R Z3986 u93 93),Z1766⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1792,(R u56 Z2654 56),Z3997⟩,⟨(R u88 Z385 88),(R u119 Z1994 119),Z3071,Z4104⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z2196 u59 59),Z3579,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R (R u88 (R Z1231 u86 86) 88) u120 120),Z2335,Z3847,(R (R u88 (R Z1231 u86 86) 88) u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1850,(R Z2751 u125 125),(R Z4018 u93 93)⟩,⟨(R u65 Z452 65),Z2041,(R (R Z3201 u30 30) u61 61),Z4122⟩,⟨(R u18 Z885 18),Z2233,Z3670,(R u18 Z885 18)⟩,⟨(R Z1364 u59 59),(R u63 Z2396 63),Z3881,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z1893,(R u56 Z2871 56),Z4039⟩,⟨Z547,Z2089,Z3331,(R Z4140 u126 126)⟩,⟨Z966,Z2261,Z3737,Z966⟩,⟨(R (R Z1469 u30 30) u61 61),Z2499,Z3912,(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125),(R Z4058 u93 93)⟩,⟨(R (R Z617 u80 80) u92 92),(R u98 Z2145 98),Z3491,(R Z4161 u126 126)⟩,⟨Z1043,(R Z2299 u61 61),Z3791,Z1043⟩,⟨(R u98 Z1740 98),Z2594,Z3933,(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1798 u97 97),Z2681,Z4002⟩,⟨(R u1 Z420 1),Z2011,(R Z3093 u59 59),Z4108⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2217 u111 111) u123 123),Z3596,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1247,Z2356,Z3859,Z1247⟩⟩,⟨⟨Z146,Z1860,(R u56 Z2757 56),Z4024⟩,⟨(R (R Z509 u66 66) u90 90),Z2052,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4126⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2240,Z3686,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2448,Z3885,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1901 u97 97),(R u56 (R (R Z2884 u24 24) u55 55) 56),Z4043⟩,⟨(R u79 Z556 79),Z2103,Z3341,Z4144⟩,⟨(R u18 Z985 18),Z2268,Z3758,(R u18 Z985 18)⟩,⟨(R u63 Z1566 63),Z2525,(R Z3917 u126 126),(R u63 Z1566 63)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1948 98),Z2965,(R Z4063 u93 93)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u98 Z2154 98),Z3531,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1129,Z2309,Z3806,Z1129⟩,⟨Z1751,Z2610,Z3938,Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1826 98),Z2707,Z4007⟩,⟨(R u65 Z434 65),(R u56 Z2019 56),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4113 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2222 u111 111) u123 123),Z3633,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1277,(R u78 Z2364 78),Z3864,Z1277⟩⟩,⟨⟨(R Z191 u66 66),Z1872,(R (R (R Z2805 u86 86) u120 120) u126 126),Z4028⟩,⟨Z522,(R Z2062 u120 120),(R u63 (R u56 Z3269 56) 63),Z4131⟩,⟨Z934,Z2249,Z3716,Z934⟩,⟨Z1398,Z2459,Z3900,Z1398⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z4048⟩,⟨Z571,(R Z2114 u97 97),Z3397,Z4150⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2273,Z3762,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3923,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z346 79),Z1971,Z2972,Z4083⟩,⟨(R u78 Z653 78),(R u98 Z2163 98),Z3540,(R u78 Z653 78)⟩,⟨(R (R Z1154 u24 24) u55 55),(R Z2324 u111 111),Z3828,(R (R Z1154 u24 24) u55 55)⟩,⟨Z1763,(R (R Z2620 u55 55) u59 59),Z3983,Z1763⟩⟩⟩,⟨⟨⟨Z113,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z4013⟩,⟨(R u65 Z446 65),(R u56 Z2028 56),Z3194,Z4117⟩,⟨(R u82 (R u65 Z859 65) 82),Z2228,Z3641,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1297 18),(R u63 Z2385 63),Z3874,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1880,(R u127 (R u119 Z2849 119) 127),(R Z4033 u126 126)⟩,⟨(R u79 Z539 79),Z2076,Z3318,Z4135⟩,⟨Z948,Z2255,Z3722,Z948⟩,⟨Z1410,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3907,Z1410⟩⟩,⟨⟨Z306,(R u34 Z1924 34),Z2946,(R Z4054 u93 93)⟩,⟨Z595,(R u34 Z2122 34),Z3437,Z4156⟩,⟨Z1032,Z2281,Z3774,Z1032⟩,⟨(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3929,(R u98 Z1735 98)⟩⟩,⟨⟨Z362,(R Z1984 u55 55),Z2991,Z4093⟩,⟨(R u94 (R u78 Z707 78) 94),Z2181,Z3572,(R u94 (R u78 Z707 78) 94)⟩,⟨(R u119 (R u88 Z1165 88) 119),Z2329,Z3832,(R u119 (R u88 Z1165 88) 119)⟩,⟨Z1768,(R Z2644 u123 123),Z3993,Z1768⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
