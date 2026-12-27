import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2577098 : Store4 := (node (node (node (node (node (lf 548871) (lf 3288719399) (lf 120960977551514) (lf 3342691)) (node (lf 1243039680132456466) (lf 828762948696850582) (lf 59930565173323) (lf 15369175064)) (node (lf 14698373275) (lf 12953559213) (lf 2040039) (lf 133052584837166)) (node (lf 30239724216359) (lf 102158438020455122562727954) (lf 3162407) (lf 126458199326806))) (node (node (lf 4764917767) (lf 35737416605713) (lf 1585320401323098144) (lf 3539315)) (node (lf 30238650327047) (lf 101717107974297) (lf 13429720636300764741676) (lf 10603986974)) (node (lf 990895282450497676) (lf 106115490054304) (lf 16712114409) (lf 138550679928886)) (node (lf 3288670247) (lf 14564368595) (lf 3277113) (lf 15704342624))) (node (node (lf 352267) (lf 102816485367955) (lf 1941733) (lf 3539325)) (node (lf 118209782210711) (lf 33539064422427) (lf 64329148555315) (lf 1597475)) (node (lf 53330676293663) (lf 15302557890) (lf 139104597410012) (lf 117660629778496)) (node (lf 58827831877675) (lf 119311441748119) (lf 3260741) (lf 136354877866086))) (node (node (lf 1204243) (lf 12416622771) (lf 15504007335) (lf 15435874320)) (node (lf 1269787) (lf 68723839311931) (lf 66528306159701) (lf 16643981347)) (node (lf 1400995) (lf 12175328511995280900106) (lf 3383707) (lf 1876035)) (node (lf 7315234859) (lf 136903762043093) (lf 3359067) (lf 7315234859)))) (node (node (node (lf 1335431) (lf 385067) (lf 53332555817045) (lf 3342697)) (node (lf 117110136283283) (lf 35737953558569) (lf 130307900334283) (lf 136349643374616)) (node (lf 120407194820747) (lf 16980091053) (lf 1990871) (lf 105565330604086)) (node (lf 56628540137479) (lf 133604958691475) (lf 3326251) (lf 138552827412566))) (node (node (lf 11208417415) (lf 11879702701) (lf 1859683) (lf 3408249)) (node (lf 87421443301523) (lf 106115288703129) (lf 16980484269) (lf 128653464518686)) (node (lf 87971601793174) (lf 581699) (lf 16712016057) (lf 117660227125306)) (node (lf 7046832169) (lf 14832836821) (lf 3440955) (lf 15435874405))) (node (node (lf 5033517067) (lf 133603213631667) (lf 57731273482279) (lf 286736)) (node (lf 7896026202252887867526) (lf 1414163272302936090) (lf 1666395641519685682) (lf 14362632278)) (node (lf 53330676293649) (lf 15503909063) (lf 1139544861982818492) (lf 15369502784)) (node (lf 129204361732267) (lf 14430036119) (lf 3260743) (lf 138554169589866))) (node (node (lf 5570224147) (lf 12685090997) (lf 1908841) (lf 16912449552)) (node (lf 50029859659787) (lf 68723839311917) (lf 139104933028083) (lf 100067235512366)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 3522841) (lf 15704342595)) (node (lf 11879686315) (lf 1794139) (lf 3539291) (lf 11879686315)))) (node (node (node (lf 1597579) (lf 96768768688294) (lf 68725718605901) (lf 3211631)) (node (lf 14295670933) (lf 66524279136281) (lf 129758144512202) (lf 95668115193886)) (node (lf 8043618172539877081226) (lf 1441187618913452064) (lf 1761463) (lf 119858981978166)) (node (lf 127005338443943) (lf 8043744303020015894674) (lf 3309875) (lf 126458467762266))) (node (node (lf 22541666230281) (lf 12953460909) (lf 8929260084949279064226) (lf 3539321)) (node (lf 100615985504407) (lf 136902151184553) (lf 843823) (lf 11677319203)) (node (lf 10738720918) (lf 1630403) (lf 68727329235005) (lf 15369453626)) (node (lf 11342766217) (lf 16443416725) (lf 3375425) (lf 16241279077))) (node (node (lf 13624369291) (lf 8929061900174174208146) (lf 6913024071) (lf 12482723856)) (node (lf 48932092846103) (lf 102816351084699) (lf 16443662515) (lf 1335392)) (node (lf 12953329817) (lf 5973286983) (lf 3260675) (lf 136352327729216)) (node (lf 129204361715851) (lf 53332287348809) (lf 3162451) (lf 129204361715851))) (node (node (lf 12013707411) (lf 1499191) (lf 13282128667113555558440) (lf 100065759117336)) (node (lf 10671579283) (lf 139101174472891) (lf 139104933028053) (lf 13087653934)) (node (lf 1417385) (lf 7315628109) (lf 3490079) (lf 16643981379)) (node (lf 12685025453) (lf 1558296054712582170) (lf 3440993) (lf 12685025453)))) (node (node (node (lf 2617319431) (lf 1450033) (lf 14832853205) (lf 3359091)) (node (lf 47832447000599) (lf 66524279021593) (lf 129207784521898) (lf 10603749406)) (node (lf 14832607393) (lf 106115557171377) (lf 1693419988130267224) (lf 126456051843126)) (node (lf 127005875364007) (lf 6241820755) (lf 3424567) (lf 138553095848026))) (node (node (lf 11275411590) (lf 92487031301390908245950482) (lf 893029) (lf 3391869)) (node (lf 100615985488019) (lf 9150449853405433594024) (lf 1941681) (lf 12482723875)) (node (lf 35736342749209) (lf 598083) (lf 1711436585126035516) (lf 136351925076026)) (node (lf 15637815465) (lf 1540279456911474758) (lf 3522881) (lf 16912449637))) (node (node (lf 2080514055) (lf 7852171315) (lf 128108608643239) (lf 14362001424)) (node (lf 119307817394327) (lf 102816283967642) (lf 16309313715) (lf 15704342563)) (node (lf 352291) (lf 12101532535098123534344) (lf 3350935) (lf 14630469699)) (node (lf 8633859947400709554314) (lf 66526426882073) (lf 3408215) (lf 8633859947400709554314))) (node (node (lf 12013756563) (lf 1396146674501730326) (lf 1117020816129425576) (lf 13087473688)) (node (lf 12550627475) (lf 139100906021037) (lf 9298276040563618513076) (lf 11677769774)) (node (lf 1876141) (lf 63227757764691) (lf 3227941) (lf 119861129461846)) (node (lf 8707709976289488486540) (lf 121510733373595) (lf 3162467) (lf 8707709976289488486540))))) (node (node (node (node (lf 9518817198302440800262) (lf 3288719399) (lf 990912328639266970) (lf 3178857)) (node (lf 10268876947) (lf 1515577) (lf 7181459531) (lf 126454038577176)) (node (lf 102815008776339) (lf 139101174472877) (lf 2040023) (lf 136351119769646)) (node (lf 56628540153895) (lf 120410953392339) (lf 3309863) (lf 128657222615126))) (node (node (lf 10134560903) (lf 35737416572945) (lf 1585320401323098144) (lf 3342709)) (node (lf 47830836371463) (lf 136901614297269) (lf 16980484331) (lf 10604027934)) (node (lf 990895282853150860) (lf 106115489988768) (lf 16712114393) (lf 105565599039546)) (node (lf 3825541159) (lf 14832804051) (lf 3326265) (lf 16241279072))) (node (node (lf 614411) (lf 133603213615283) (lf 2007269) (lf 3383707)) (node (lf 6715326495144419672198) (lf 32439015923739) (lf 64329148424243) (lf 1335363)) (node (lf 35736342700049) (lf 1630279) (lf 139104597409980) (lf 119859653066816)) (node (lf 58827831894059) (lf 14564384967) (lf 3293509) (lf 138553901154406))) (node (node (lf 3422724115) (lf 12685058227) (lf 127008828350631) (lf 15704342544)) (node (lf 32437673615379) (lf 68723570860085) (lf 68727329415253) (lf 16644333688)) (node (lf 1466531) (lf 15772377291) (lf 3244303) (lf 1876163)) (node (lf 4094042157) (lf 136903762043033) (lf 3391835) (lf 4094042157)))) (node (node (node (lf 1597575) (lf 385063) (lf 53332555817037) (lf 3244397)) (node (lf 12147957909) (lf 35737953558553) (lf 130307900334251) (lf 138548666662936)) (node (lf 120409073901723) (lf 1581121) (lf 1990839) (lf 12214362166)) (node (lf 88859811084653856798556166) (lf 120410953375891) (lf 3211569) (lf 14630518874))) (node (node (lf 13355901063) (lf 106114751783081) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 100615582834835) (lf 136902151184565) (lf 1135037413930598572) (lf 133051511095326)) (node (lf 87971601793174) (lf 614467) (lf 136905641238745) (lf 119859250413626)) (node (lf 7046897705) (lf 16443449557) (lf 3506491) (lf 15436914790))) (node (node (lf 10403029131) (lf 133603213598867) (lf 7047274567) (lf 1335312)) (node (lf 7896026205551489900678) (lf 1414162721943142426) (lf 1666395090623021106) (lf 14630469667)) (node (lf 10805829785) (lf 14430036103) (lf 3162371) (lf 126456722931776)) (node (lf 129205167038635) (lf 972895731106496662) (lf 3342663) (lf 136355683172466))) (node (node (lf 3422773267) (lf 16443187381) (lf 66527500755017) (lf 86871619387416)) (node (lf 50031738740763) (lf 106115557187765) (lf 139104664576213) (lf 102266258800686)) (node (lf 1384611) (lf 1053962173196812426) (lf 3359007) (lf 15705071722)) (node (lf 12684992683) (lf 51133398212635) (lf 3318163) (lf 12684992683)))) (node (node (node (lf 1335443) (lf 11812593834) (lf 68725987057749) (lf 3244399)) (node (lf 1237015) (lf 66524816023605) (lf 129758144512170) (lf 100066161770526)) (node (lf 12684894363) (lf 1441187618913386528) (lf 1117025763931635894) (lf 12214599734)) (node (lf 100616656707719) (lf 8929188018558074372242) (lf 3326259) (lf 128657491050586))) (node (node (lf 40133852274697) (lf 12953460905) (lf 8929278099347788546210) (lf 3187075)) (node (lf 118208171548823) (lf 136902151184537) (lf 201217742258222) (lf 11678277678)) (node (lf 10671571094) (lf 1663171) (lf 1711436585663037532) (lf 126456320278586)) (node (lf 15637749927) (lf 9003002018649834406036) (lf 3408193) (lf 16242221170))) (node (node (lf 13624500363) (lf 1482805) (lf 6913024039) (lf 12885426192)) (node (lf 84628054252200188107210772) (lf 103366643826858) (lf 134706483716307) (lf 1876003)) (node (lf 105563922088088) (lf 7047028807) (lf 3285391) (lf 138551351017536)) (node (lf 129205167022219) (lf 66526963769431) (lf 3277139) (lf 129205167022219))) (node (node (lf 10403111059) (lf 31339772796951) (lf 16712016103) (lf 102264782405656)) (node (lf 10671579275) (lf 12685107381) (lf 139104933028021) (lf 117659421818926)) (node (lf 1482921) (lf 1663175) (lf 3522847) (lf 16644595832)) (node (lf 15906250925) (lf 1558295504352788506) (lf 3490145) (lf 15906250925)))) (node (node (node (lf 319495) (lf 35737416622125) (lf 16980353243) (lf 3391859)) (node (lf 30238650327059) (lf 94300641405253634983526424) (lf 1941613) (lf 13087522846)) (node (lf 846764701211852940) (lf 106115557171361) (lf 1693419988130267192) (lf 128655075131446)) (node (lf 127005338427527) (lf 6241853525) (lf 3506487) (lf 827488))) (node (node (lf 11275534473) (lf 92487031319405306755432466) (lf 958565) (lf 3416479)) (node (lf 118208171532435) (lf 9150418326558640242840) (lf 1908913) (lf 12483584058)) (node (lf 53328528793625) (lf 630857) (lf 139104664527037) (lf 138550948364346)) (node (lf 15637881001) (lf 1540279456911474710) (lf 3547567) (lf 16913309820))) (node (node (lf 3154370577) (lf 4094107701) (lf 15638257831) (lf 14630469648)) (node (lf 6789122479188201341064) (lf 1548349) (lf 1099011914909499570) (lf 15704809578)) (node (lf 417827) (lf 1663051) (lf 3449251) (lf 14631329882)) (node (lf 8633913990596238000266) (lf 66526963769429) (lf 3424599) (lf 8633913990596238000266))) (node (node (lf 14161240211) (lf 1396146124410372118) (lf 1925227) (lf 117657945423896)) (node (lf 14698111123) (lf 16980091067) (lf 9150688575524852891828) (lf 15369355310)) (node (lf 1876149) (lf 63228026216531) (lf 3260709) (lf 14362083414)) (node (lf 1433647) (lf 120410684874907) (lf 3195235) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 401455) (lf 120410617757850) (lf 3211625)) (node (lf 12147925139) (lf 35737953558581) (lf 7181459499) (lf 128653061865496)) (node (lf 120407194820755) (lf 16980123837) (lf 2039991) (lf 138550143057966)) (node (lf 30239724199943) (lf 133605361361107) (lf 3244331) (lf 133055269191766))) (node (node (lf 11208302727) (lf 11215841098488869093392) (lf 193520556802080) (lf 3252619)) (node (lf 47832447049751) (lf 106115288719529) (lf 15906726061) (lf 15369224222)) (node (lf 1302559) (lf 106115221553312) (lf 16712114361) (lf 12482797626)) (node (lf 7046766631) (lf 16443416787) (lf 3359035) (lf 16643981408))) (node (node (lf 2885902347) (lf 133602810945683) (lf 1892455) (lf 10200743952)) (node (lf 7895918115861830975622) (lf 1414163272303001642) (lf 1666395641519816786) (lf 1597603)) (node (lf 53328528744465) (lf 56630687883271) (lf 139104597278908) (lf 12885688384)) (node (lf 90068884478223274941366282) (lf 118211661586583) (lf 3342661) (lf 133056611369066))) (node (node (lf 1812127763) (lf 12148170901) (lf 15503777959) (lf 16241278992)) (node (lf 50029859659795) (lf 68723570860077) (lf 68727597867061) (lf 16912449571)) (node (lf 1859747) (lf 14698504331) (lf 3178773) (lf 15435874371)) (node (lf 7315267629) (lf 136903762026649) (lf 3440987) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 97318524510375) (lf 68725987057755) (lf 3309933)) (node (lf 14295441557) (lf 66524816023607) (lf 130307900137643) (lf 10603487262)) (node (lf 120409073868947) (lf 35738222010417) (lf 1892567) (lf 13087719478)) (node (lf 100617059377319) (lf 133605361344659) (lf 3162419) (lf 14630559834))) (node (node (lf 13356032135) (lf 11879702697) (lf 133606435250403) (lf 3449251)) (node (lf 118207768879251) (lf 136901614280857) (lf 876647) (lf 136350046027806)) (node (lf 87971601793174) (lf 680003) (lf 1121530463204868280) (lf 12483035194)) (node (lf 11879653543) (lf 14564368533) (lf 3522875) (lf 15704342629))) (node (node (lf 13624254603) (lf 6863008549520194945170) (lf 7047274535) (lf 11677319184)) (node (lf 7896026205551422750854) (lf 103916399648939) (lf 16443662563) (lf 14631067738)) (node (lf 12953329823) (lf 15503777927) (lf 3187075) (lf 128655746220096)) (node (lf 102816082649227) (lf 1777753) (lf 3424585) (lf 138554706460786))) (node (node (lf 5570256915) (lf 16443220149) (lf 66527500754985) (lf 10939990040)) (node (lf 50031738707987) (lf 106115557187757) (lf 139104664576181) (lf 105564793733166)) (node (lf 1417379) (lf 6241755211) (lf 3408159) (lf 16241279043)) (node (lf 11611234445) (lf 1558296054712647754) (lf 3375457) (lf 11611234445)))) (node (node (node (lf 1597587) (lf 11812593830) (lf 68725987057741) (lf 3285391)) (node (lf 30238650343447) (lf 66524816023593) (lf 1062978719843958954) (lf 102265185058846)) (node (lf 14832378011) (lf 1441187618644951072) (lf 2039929) (lf 12214640694)) (node (lf 127004935774343) (lf 8929206034056095482002) (lf 3359031) (lf 133055537627226))) (node (node (lf 40134926016521) (lf 1466419) (lf 827491) (lf 3219847)) (node (lf 100615582834823) (lf 136901614182553) (lf 1941737) (lf 12214255651)) (node (lf 1318945) (lf 1728707) (lf 1711436585663037500) (lf 128655343566906)) (node (lf 12416589993) (lf 1761367) (lf 3440961) (lf 16643981413))) (node (node (lf 11543879818) (lf 3825639475) (lf 6912794663) (lf 548880)) (node (lf 84628054252200188107210760) (lf 103366643826842) (lf 134706483585203) (lf 15435874339)) (node (lf 1335331) (lf 7047159881) (lf 3293443) (lf 14362001475)) (node (lf 6862972516324592599178) (lf 53332287348761) (lf 3342675) (lf 6862972516324592599178))) (node (node (lf 12013723795) (lf 1396146674501828646) (lf 15638257833) (lf 105563317338136)) (node (lf 12550660251) (lf 139100906021045) (lf 136905641074869) (lf 119858445107246)) (node (lf 1876137) (lf 1654982) (lf 3178789) (lf 16912449603)) (node (lf 12684992653) (lf 121510733439179) (lf 3514795) (lf 12684992653)))) (node (node (node (lf 581639) (lf 35737416622121) (lf 16980353237) (lf 3424627)) (node (lf 47830836371475) (lf 94300641436780481642561560) (lf 68726792478797) (lf 117658348077086)) (node (lf 990879889287708812) (lf 106115557105825) (lf 1693419988130136120) (lf 133053121708086)) (node (lf 8486285992611741450374) (lf 7852499029) (lf 3522871) (lf 1876064))) (node (node (lf 1138699) (lf 102816619602099) (lf 1876195) (lf 3441021)) (node (lf 100615985488007) (lf 1531963) (lf 15839592624) (lf 12885426211)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 139104664395965) (lf 12885450816)) (node (lf 15637749897) (lf 1540279456911376406) (lf 3178821) (lf 128658296356966))) (node (node (lf 3154370567) (lf 7852204085) (lf 128108608413863) (lf 786448)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 2007157) (lf 16241279011)) (node (lf 811043) (lf 58829979623499) (lf 3514795) (lf 786499)) (node (lf 3288703019) (lf 66526963769417) (lf 3490135) (lf 3288703019))) (node (node (lf 14161436819) (lf 12416639143) (lf 7315742819) (lf 119856968712216)) (node (lf 12550627467) (lf 12953559221) (lf 9298276040562678857908) (lf 126455514972206)) (node (lf 1026919682631073954) (lf 63228026183699) (lf 3309861) (lf 14362124374)) (node (lf 26941189349415) (lf 120960977617098) (lf 3228003) (lf 26941189349415))))) (node (node (node (node (lf 1204359) (lf 3154468903) (lf 1810525) (lf 3309929)) (node (lf 14295408787) (lf 66524279136309) (lf 7181262891) (lf 133051108442136)) (node (lf 102815008776331) (lf 16980091061) (lf 1990887) (lf 102266795671606)) (node (lf 56628540203047) (lf 120410819158163) (lf 3309867) (lf 136353804124246))) (node (node (lf 13355786375) (lf 106114751783085) (lf 193520556769312) (lf 3375481)) (node (lf 47832446984199) (lf 101717107875993) (lf 139104127639725) (lf 126454441230366)) (node (lf 1288047087694594070) (lf 1597507) (lf 16712016089) (lf 13087752250)) (node (lf 3825606697) (lf 14295916693) (lf 3391803) (lf 16912449632))) (node (node (lf 5033385995) (lf 102816619585683) (lf 7047274595) (lf 10603446288)) (node (lf 7896026205551489900690) (lf 1414163272303001626) (lf 1666395641519816754) (lf 14362001443)) (node (lf 53330676293657) (lf 12027736542807803314182) (lf 139104060407996) (lf 12885729344)) (node (lf 102816082665643) (lf 14430134423) (lf 3162439) (lf 136355146301546))) (node (node (lf 3422740499) (lf 16443154611) (lf 1044962122311188646) (lf 16643981328)) (node (lf 32437673615371) (lf 68723839311925) (lf 112434528969722038816768052) (lf 16912769148)) (node (lf 368681) (lf 15772246155) (lf 3277077) (lf 15436636262)) (node (lf 7315365933) (lf 136354006220952) (lf 3490139) (lf 7315365933)))) (node (node (node (lf 1335435) (lf 96768768688294) (lf 68725718605909) (lf 3342701)) (node (lf 117110136316053) (lf 66524279136297) (lf 129207851638955) (lf 10940039198)) (node (lf 120409073868939) (lf 1441187618913452080) (lf 1892535) (lf 117659958689846)) (node (lf 96218610196615) (lf 8929206034056162730178) (lf 3277107) (lf 15369715802))) (node (node (lf 891803995751907463) (lf 12953460911) (lf 8634112179769926238370) (lf 3506553)) (node (lf 87421443301511) (lf 106115288604825) (lf 876591) (lf 138549069316126)) (node (lf 10738720922) (lf 811075) (lf 2072701) (lf 12483076154)) (node (lf 12416524455) (lf 16443482325) (lf 3350935) (lf 15705350250))) (node (node (lf 11476885643) (lf 8929043885775664726162) (lf 57731273252903) (lf 12214255632)) (node (lf 1253401) (lf 103916399583387) (lf 16443662547) (lf 786467)) (node (lf 106113677910169) (lf 1035945575395639430) (lf 3227907) (lf 133053792796736)) (node (lf 129205167055019) (lf 53332287348821) (lf 3342667) (lf 138555109113976))) (node (node (lf 5570453523) (lf 9002857885867424759956) (lf 66527500509225) (lf 95667712540696)) (node (lf 50031738707979) (lf 12953559227) (lf 134706483601589) (lf 11677491246)) (node (lf 1482915) (lf 7315497035) (lf 3440927) (lf 16241942642)) (node (lf 15906218155) (lf 1558296054712647706) (lf 3408225) (lf 15906218155)))) (node (node (node (lf 873787397950750854) (lf 11745444006) (lf 139103053766869) (lf 3342703)) (node (lf 47830836387863) (lf 66524816023577) (lf 129758144315562) (lf 105563719991326)) (node (lf 14832607387) (lf 11806208974138999439392) (lf 66528305946681) (lf 15369420854)) (node (lf 100617059360903) (lf 1744981) (lf 3408183) (lf 136354072559706))) (node (node (lf 92919001325703) (lf 63225878470707) (lf 860261) (lf 3375485)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 15906709681) (lf 12215148598)) (node (lf 18144022437905) (lf 1859779) (lf 1711436585662906428) (lf 133053390143546)) (node (lf 11879653513) (lf 48934106587159) (lf 3506497) (lf 16644874360))) (node (node (lf 2080514059) (lf 4094074931) (lf 15638257891) (lf 1597456)) (node (lf 101715631349911) (lf 103366643761306) (lf 16309313747) (lf 15436374118)) (node (lf 319523) (lf 7047028745) (lf 3326211) (lf 14362894422)) (node (lf 8633913991695816810658) (lf 66526426882121) (lf 3359063) (lf 8633913991695816810658))) (node (node (lf 14161207443) (lf 1396146674501828630) (lf 16712016041) (lf 10201096216)) (node (lf 14698143899) (lf 12685107373) (lf 139104664330421) (lf 11677728814)) (node (lf 1482925) (lf 1728595) (lf 3195173) (lf 16913031292)) (node (lf 15906349229) (lf 121510733439131) (lf 3539297) (lf 15906349229)))) (node (node (node (lf 2617434119) (lf 35737416622097) (lf 193520556802136) (lf 3506547)) (node (lf 47832446984211) (lf 106115288719541) (lf 68726792233005) (lf 119857371365406)) (node (lf 990895282853200020) (lf 106115490054320) (lf 1693419987324829752) (lf 136351656640566)) (node (lf 8486322021408760414342) (lf 7852433429) (lf 3211577) (lf 15435874400))) (node (node (lf 221195) (lf 100617462112403) (lf 1908965) (lf 3506557)) (node (lf 118208171532423) (lf 33539064487963) (lf 1990771) (lf 12886237248)) (node (lf 53328528793617) (lf 1876181) (lf 139104127525053) (lf 13087801408)) (node (lf 1400875) (lf 1540278906820018198) (lf 3195205) (lf 133056342933606))) (node (node (lf 1215997189231296518) (lf 7852236853) (lf 15504007367) (lf 1875984)) (node (lf 7969822190145161560200) (lf 35738222026797) (lf 68727597867123) (lf 16241680498)) (node (lf 1368227) (lf 58829979607051) (lf 3547567) (lf 1597536)) (node (lf 4094009387) (lf 66526963769369) (lf 3539287) (lf 4094009387))) (node (node (lf 7748434236364146507923) (lf 100617327796375) (lf 7315742763) (lf 10201333784)) (node (lf 14698111115) (lf 139101174472885) (lf 2040051) (lf 128654538260526)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 3326245) (lf 15369683030)) (node (lf 3288719403) (lf 120960977617050) (lf 3309923) (lf 3288719403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15aa3e8c05b0cc1 0x1f562d887d38c86 0x16c23ebc3df0d05 0x3ac09347d98c86) (w 0x1ab439c81410fb7 0x157c2dc47dd8f2e 0x1e7a3efc3150b73 0x18aa3ebc7c10fae)) (q (w 0x1f8e2da87e18c5a 0x17c23f2c0eb0e59 0x1fa631587e78c5a 0x1fb628e87eb884e) (w 0x1cca3f7c141084d 0x17b23f8c79101d6 0x190c31347f38fa6 0x1fde32185ec8feb))) (q (q (w 0x15f22d2c6430b49 0xcf40b485c30bd6 0x14743f183148ff3 0x1ff63e886a68ff7) (w 0xdd23fac7f50b29 0xd8c1fe47ff891e 0xccc19b84909003 0x20161a183749007)) (q (w 0x15ca403c34b06e9 0x73c10b48098abe 0x203607082d69017 0x1f6a407c0f1025d) (w 0x204e0a08811814a 0xdd240ac0af0261 0x4f432e481786ca 0x52c33d48198282)))) (q (q (q (w 0x4d421383d307be 0x19641a486609037 0x58c1258016903b 0x1636319858c903f) (w 0x20860b482390aea 0x11e2411c28d04e9 0xb84187482588ba 0x20a61148212904f)) (q (w 0x984126482b8392 0x7ac0f78542905b 0x20c62d285b0905f 0xb841888833858a) (w 0x128c24848358282 0x20e6154817c906f 0x20ee31c863b0bdd 0x4b241ec0b30261))) (q (q (w 0x20fe34886f30166 0x21063ab86c9002d 0x17ca421c5610c6d 0x211e2db88458bea) (w 0x8cc1924849884a 0x16662ad85989097 0x16ca426c7f30849 0x5a427c6390c76)) (q (w 0x1782428c0fb01fe 0x21562f688538c86 0x169a42bc55d0b55 0x21662b685a78c76) (w 0x1caa42bc8570bcd 0x214639386bb10a2 0x1b363ad86cd002d 0x214408080f901fa))))) (q (q (q (q (w 0x214642483128eb7 0x1dde3738777002d 0x1afe39f86bf002d 0x1b46368875f002d) (w 0x1aee39386bb002d 0x20e242dc0f101e6 0x6641074839855e 0x217e423831290bb)) (q (w 0xff2430c14f025d 0x1652431c333066a 0x1fd413c48658c86 0x21a63f1851c90cf) (w 0x16c2435c5b90625 0x21be13c886d90ca 0x9e4438c55d0b35 0x110c2a048738ae2))) (q (q (w 0x18b42ed48758882 0xef443cc56f10ef 0x21f632185d690f7 0x16642b7487f8c4e) (w 0x1c3435b80169103 0x220e11383228d6f 0x1d04387828d0f0d 0x1c3c1e9871e910b)) (q (w 0x21f42f648878e26 0x222e31d86389113 0x1e922aec55d0ae1 0x15c63898745051a) (w 0x5a42cf86350aed 0x1eec37388388b3f 0x163a446c2ed05e2 0x154e2bd823b0aa6)))) (q (q (q (w 0x1b263bf86c902f9 0xb4a447c5bd0679 0x150a448c16102c6 0x20e4449c4410886) (w 0x1b9c0be48919122 0xabc44886e78f76 0x12c423848958552 0x5a42ac857e912f)) (q (w 0x15fe2eb83bc8ab3 0xffa44cc3650801 0x2a4096489b80ee 0xc7c0f482d2913b) (w 0x41c099489f85da 0x228e0e784969143 0x165a452c22f063d 0x66410a48a78b4e))) (q (q (w 0x178a455c22f1153 0xfbc2ec88ad8c76 0x22c61bd83ee915f 0xc0c459c2310645) (w 0x22de198834e916b 0x85a45cc36507f9 0xdec3c848bb8332 0x1ed42cf829a917b)) (q (w 0x1acc3788016917f 0x230e0e682129183 0x12f20cec15f0339 0x8ac10a48c588f2) (w 0xf4c38148c7831a 0x12bc3d048c98de6 0xaea466c6f71197 0xc52467c17102ee)))))) (q (q (q (q (q (w 0x86410a48d1843e 0x1876316861c91a7 0x190c30c48d58b52 0x12f246cc5b111af) (w 0x236e0ba81bb0956 0x2cc46ec14b0259 0x5c40bb82b891bf 0x238642783108573)) (q (w 0x18ec2cb48e38a6e 0x210c30c48e58c36 0x239e078812c9087 0x18ac29b855b0c79) (w 0x2fc05d80168ab7 0x12ae22084aa91d3 0x23ae28685090f7d 0x23ac3c085070f09))) (q (q (w 0x98413482d491d7 0x23be0a7883c91db 0xc42478c35b1009 0x18cc2a548f38b62) (w 0x5a4001857511eb 0x23e6234851a91ef 0x1ab247dc3df0a39 0x18ec30d48fd89be)) (q (w 0x137c28087868c37 0x23fe47587890f02 0x8d42b08619098d 0x14343c346198b62) (w 0x140c3c049018f82 0x1d32480c9010a02 0x1aba481c7c7051a 0x140c3c248fd91fa)))) (q (q (q (w 0x14243c3490589fe 0x1e12482c9050f96 0x1c72483c70f0a16 0x241e48385110a12) (w 0x152e2a6854b0005 0x3dc2a6c14d025d 0xa4411b89049213 0x4ca482c27904f6)) (q (w 0x132244dc1051136 0x1fd428f490b89be 0x22dc1ba490d84f2 0x24460f481da921f) (w 0xc42489c217042a 0x58410b491585b6 0x244e489891782be 0x2466145828d0d11))) (q (q (w 0x1c0a48dc8310591 0x1bb20e1c7390386 0xffa48ec6e9051a 0xe0c1a0491f8216) (w 0x16b2491c4051243 0x137c29b455f8abe 0x23ee14888fa8b5b 0x201a492c0bb0265)) (q (w 0x24c099480786c6 0x24a605c8132924f 0x24ae0b2843d0861 0xdd2496c5a50c6d) (w 0x14424c492f86ce 0x53c33f4931809e 0x1e9413885710522 0x24d61b183749267))))) (q (q (q (q (w 0xc52491c3631245 0x1fa428f4937851a 0x24ee25184929273 0x24f60bf81bf042d) (w 0x84a49fc02d0429 0x23a40984941839e 0x137416d854491d3 0x251625185409287)) (q (w 0x1a5a4a3c0770265 0x140c3874949851a 0x8dc265494b8a0a 0x140427f8430929b) (w 0x142c2878430929f 0x254e20b834092a3 0x2556188886d04ed 0x1a844abc05b0cb9))) (q (q (w 0x256e26e854492b3 0x4341ff495d880e 0x229e45382c492bf 0x9b42a04905920a) (w 0x7cc10949618a8e 0x7c4109496383de 0x84a4b3c1eb12cb 0xa40cf4969835a)) (q (w 0x25ae1098217035a 0x25b6489804f042d 0x19ea4b7c237058d 0x9c44428291029e) (w 0x136c131824c92e3 0xe4a4b9c50b0a8a 0xa9418f4975874a 0x25e61d7854692ef)))) (q (q (q (w 0x25ee19983350809 0x16f42e8c6330ba1 0x25fe26e851c92fb 0x15124c0c46908cd) (w 0x5fc13c498385e2 0x261e1488750930b 0x4ca4c4c5470ea5 0xd241ba498b8052)) (q (w 0x219e433851a931b 0x4ca4c7c04f0425 0xf6428e4991820a 0x26560e882169327) (w 0x19b633c866d002d 0x19e619282690645 0x15862b086370a71 0xcf400188f50b79))) (q (q (w 0x14f413684fc91eb 0x5ae0b5801689fb 0xc8c19081b50575 0x2666084812e932f) (w 0x266e19281f10641 0x10ba4cec3ab0a81 0x217c211442f887a 0x267e02d864e90bf)) (q (w 0x151438249a18dd2 0x154e2a981689347 0x49a4d2c7f30845 0x118c49549a7812e) (w 0x26ae31d856c9353 0xc6018829901a9 0xa66284850d0861 0x1502218c8590591))))))) (q (q (q (q (q (q (w 0x135427d49ad83ee 0x21a418844d584ce 0x26be08582d490d3 0x15861f685610bc1) (w 0x109a4d8c2330979 0x26d61de89b39112 0x178a4dbc1510641 0xfc43ed85e39356)) (q (w 0x9b416949ab81d6 0x1fcc21349b984ce 0x25c1ea887a9377 0x10341f849bd934e) (w 0x25a64b48216937f 0xfbc4e0c8550845 0x13142fa861e9387 0x16bc2e749c58bce))) (q (q (w 0x271e00183610aae 0x4ba4e4c0f5025d 0x21c42ee49cb81ee 0x273611a827690e3) (w 0x49c4e7c88104ed 0x274e251870493a3 0x27561f280990cdd 0x176e2ed87e70845)) (q (w 0x166c3f3c45504f5 0x275e05285f30bea 0x2766211840d13a5 0x49a4edc9bb024d) (w 0x2776052887b90f6 0x672094c14f0251 0xc1419049df835a 0x190c2f689d893c3)))) (q (q (q (w 0x1a4437587db0ad6 0x103417d87048ad7 0x275c321857e93b3 0x27644d1457f8bda) (w 0x108a4d1c407081a 0x26da2bfc0a50afe 0x171419e49d785de 0x278e18289b68b8b)) (q (w 0x2796348813b0ad5 0x16524f3c44d04f1 0x165613b84230fee 0xc443fbc84f0a71) (w 0x16524f4c2e1028e 0x1ba4376891d0282 0x107c41d85328b2b 0x13742758705081a))) (q (q (w 0x27b609f857e93d7 0x1bc4284834f06e9 0x17762fa85dc93df 0x1bd437b849b13d5) (w 0x27c646486f693d7 0x27ae27f850913d6 0x165409a88391095 0x237434880a50afe)) (q (w 0x91403a84a502fa 0x1bec359801700f2 0x8d437486fd0de2 0x5343764245881a) (w 0xa444f289e9025a 0x1d4375866f0132 0x5c40f824500f2 0x1bc4359840d06ce))))) (q (q (q (q (w 0x1bcc28586e90936 0x142437a84ff0e06 0x1bdc24489eb09b6 0x165609a812e848b) (w 0x9164f7824513a5 0x9122cec5bb0b39 0xd8c27f850913e2 0x20044f5424593de)) (q (w 0xac1ba4839875e 0x2bc46e49d38266 0x75416889d291bb 0x13644f684990d22) (w 0x1ba400286b3046a 0x13fc46486f30a16 0x2942b549d38a12 0xc8c09a814d0d22))) (q (q (w 0xb4c37582e10dda 0xb6c4e984db0916 0x17cc2fa863f0a72 0x103425c841f0c9a) (w 0x126c25184a50e0a 0x1bcc28586e90dfa 0x232437a82451072 0x15ae28484ff0dee)) (q (w 0x10344d189730e09 0x20324b9c6b3080e 0x178429c89bf05b6 0x17b42fa86430c7e) (w 0x232437a841f0be6 0x1a42406c50909fe 0xc8409a857f029a 0x147c22688228aff)))) (q (q (q (w 0x18e431d86290b2e 0x1bb448e82e10a72 0x93441682630afe 0x128c382880d0dd6) (w 0x123426d823512e6 0x23242b5835b0912 0x1bf424d86b30dee 0x1bcc28586e9000e)) (q (w 0x91441c84ff0e06 0x14e2122c5090dea 0x12262f985f50c7e 0x15ae122841907f9) (w 0x15aa2bfc233063d 0xd04283824506c6 0x1092122c6fb0de2 0x38408f456b90aa))) (q (q (w 0x49a31cc13505b6 0x18cc2de463b814a 0x19322dec33d0bf2 0x21dc1dd480d827e) (w 0x19ba41cc5f1105b 0x5040a38691107a 0x24bc00b4973826a 0x17b420f434f869e)) (q (w 0x274e2eb86431347 0x237409a80e11385 0x2943378691102a 0xd3c4e983bb0132) (w 0x1bcc37486f10d66 0x1bd437b88c9081a 0x1c141a08389070a 0x142c28484ff0946)))))) (q (q (q (q (q (w 0x1bec12283770a0e 0x3ac16542458de2 0x53c098434f8dd6 0x279607583f08713) (w 0xcf24f4c9d30779 0x1fa428c45c38b86 0x27be48e831093d7 0x20fc34880f311d1)) (q (w 0x1bc435981350282 0x25f419e483f876a 0x25f618986ec91d3 0x10122f3c5f50bcd) (w 0x1f642f049f1821e 0x27ce05282768fb3 0x1bb24fac0550241 0x2341d949ef93de))) (q (q (w 0x27de20b85408767 0x108c4df86390a6d 0x10342f885e50c7a 0x1f8e3f183108c73) (w 0x29437449f98a3e 0x1ba4124834e93f7 0x92611a840d13da 0x26c425e823102f9)) (q (w 0x27b616d831e869f 0x14c41782cd03a9 0x150c249849109b6 0x27fe17782d493fb) (w 0x1ffc16c4a0181ea 0x1f6c1a180e10dd6 0x29440683bd13b6 0x203623484bc8fff)))) (q (q (q (w 0x52418a851f0432 0x19ba501c6ed123a 0x1ba404980990712 0x8cc17e817c940b) (w 0x53c19283210462 0x147c14182910cde 0x1a4450283bd0896 0x1ba435984d90ffe)) (q (w 0x175c2fb85bb0ae6 0x18bc50185ed0c86 0x107c2f985f50b6e 0x1bf4379864d081a) (w 0x1bdc28488c90df6 0x91428584ff0e06 0x24c3f383bc940b 0x26fc34880e10266))) (q (q (w 0x6fc1ad82350492 0x2814249849109b6 0x166c2d585d70bc2 0x17cc2f685f50c86) (w 0x142c374840d083e 0x1bcc37b88c90c9a 0x91427f86fd0a12 0x53c148866e8493)) (q (w 0x11a40dd83250a3e 0x1a440be89b10466 0x280c3ff830305fe 0x16dc31785730bae) (w 0x17b42fa85bb0c86 0x136420f85f30bee 0x150c2a089fd080e 0x1acc32682490e0a))))) (q (q (q (q (w 0x142c37482450df6 0x1bdc46487030de6 0x2002124c50909fe 0xd0412486f50832) (w 0x2472124c6f10df6 0x146428e8469069e 0x1bd431c862d0c56 0xec41d7870506c6)) (q (w 0x23241a084ef09d6 0x1334248835b0dee 0x1bec359824909ba 0x1c0c28582450de2) (w 0x926283850909fe 0x24aa1a7c92d0a6d 0xcc44d44573866e 0x10be0b2842e8baf))) (q (q (w 0xe42128c16304a1 0x110c27d4391866a 0x10ce0b2843289f7 0x752127c163049d) (w 0x5840eb41d582c2 0x76e0b081da83af 0xe3a0ecc16103b1 0xcd41c9438f866a)) (q (w 0xe5619a83948727 0x20920cfc15f033d 0x110c27c45e1887e 0x9360b1824c89f3) (w 0x11e21b5c33306d5 0xcd44ba4479887e 0x17d60b2894e8be7 0x2542315c1611221)))) (q (q (q (w 0x110c26a463982ca 0x13f61d784fc89ab 0x71214cc1650531 0x10dc23841c582b2) (w 0xd86195836088e3 0x8ea273c43b09cd 0x56c11c423b82b6 0x128621c84a08473)) (q (w 0xdfa1c0c32d0701 0x55c0c5437f865a 0xd1e19483468317 0x225a215c15d0855) (w 0x223444a4643886e 0x1f9e4b887868d67 0x20823ffc91712d5 0x1b8445f482182b6))) (q (q (w 0x22364bd8922904b 0x1f6a44ac32b138d 0x15540014897826e 0x155e2ab80028aab) (w 0xa2a7c54f0005 0x15d40b440038aa2 0x15d62bb81688aa3 0x5a22bbc57902d1)) (q (w 0x15f40b445798af6 0x15ee2df833c82d3 0xd6219ec5c10679 0x184c25943598b9a) (w 0x16fe30884b28afb 0xd62259c6170965 0x16ec2b443598c5a 0x16ee31985f88ad3)))))))) (q (q (q (q (q (q (q (w 0x16022e0c6330b8d 0x18d42fd45818c66 0x15d631a85748b8f 0x17f22bdc6350af5) (w 0x18942a745cd8c4a 0x15de31285768a9f 0xa2e4c6150b91 0x18542bc40038c2a)) (q (w 0xcf630a833c8af3 0x170a2aac5eb0aa9 0x16bc2c445c38bd6 0x164e2d785928b13) (w 0x155a2d1c5af0b45 0x57c00b45578b5e 0x5be0b7801682bf 0x5a0b2c165002d))) (q (q (w 0x58400b415582aa 0x58e0b1801682c3 0x5a0b6c16d002d 0x1a3c00b45af8d86) (w 0x17e636b80168bd7 0x5a2fdc6df002d 0x1b6c00b45fd8dc6 0x5e32580168c23)) (q (w 0x5f2004c00902f9 0x4c0be400f801e 0x5f6362817c8027 0x10ae21a832f0855) (w 0x10ca309c337085d 0x6cc2f04433887a 0x17d619b85f48bc3 0x135230ac3370c71)))) (q (q (q (w 0x110c27e44d5874a 0xa6619b829889fb 0x5520b2c33702c9 0xc9c2d741558d82) (w 0x5f63b1817c8b5f 0x17e22f5c69b0bd5 0x1dbc2fd45f98ece 0x17f63b985fc8bf7)) (q (w 0x5a308c76b0c21 0xbc444840178cae 0x189609d89bc8c2f 0x1bf2316c4ad0dfd) (w 0x24b429a4633895a 0x3c00481628c6b 0x11ac23687f88c73 0x192e02781d888db))) (q (q (w 0xb6416a81eb03b1 0x16462aa85908d1f 0x1b0628e887f0775 0x9da361c7e10a3d) (w 0x3d416a46c58b3a 0x1b6e17485588daf 0x180236fc0f3025d 0x2446046e38aae)) (q (w 0x8c43b1c00f0026 0xc8419182af0552 0xf6441647f98df6 0xbc42a3482d8ade) (w 0x22fe14189ec9123 0xc4417081010dd5 0x1b0604c86c09223 0x1bec15582b10ec5))))) (q (q (q (q (w 0x13142408532922f 0xc42240c88b07da 0xe942a249238faa 0x253e11b89d09257) (w 0x20b24a8c2fb0a89 0x2641dd482d812e 0x1b0614886c092d7 0x14722adc55b0a39)) (q (w 0x16e431383111286 0x18324a1c5df10fa 0x11c24b8c4a10b86 0x10aa4bac5750c0a) (w 0x114426246e38dc6 0x10024dec3b91353 0x2f409849c786c6 0x201640283b893db))) (q (q (w 0x27f613b84c30a39 0x2252502c137134d 0x4144604a0786de 0xbb41914a098212) (w 0x3842004a0b8462 0x283e070863a941b 0x151a508c4a50979 0x9b427d4a1384da)) (q (w 0x285630e85e484db 0x151a4e2c9c507d9 0x1d8a136c54104da 0x27642a347638df6) (w 0x6ac23849d9880e 0x286620e8340942f 0xea44ce4a1b8a8e 0x28761828322933b)))) (q (q (q (w 0x20fe41f87f90dd9 0x14cc29b81e70941 0x182e30584a0943f 0x1bb2510c1450c99) (w 0x25c3484a23860a 0xc844db814d0cde 0xef40348380944b 0xe1412440698772)) (q (w 0x289e37d86f10682 0x285e28c8a170a39 0x285a514c2fd0ec5 0x1ba22bdc57b0c0a) (w 0x181626482730a1e 0xdfa512c3051449 0x28ae26384c500de 0x8cc1188a290ff1))) (q (q (w 0x144448e8151064a 0x18141dd4a298506 0x28b641d84228c0b 0x211c2114a2f8a6e) (w 0x183450f4a318622 0x4d441f460d8b86 0x23a45154a1f884a 0xb3c0f581d491d3)) (q (w 0x1bc44a983ff0a8e 0xfd413642cf8df6 0x124c1b482cf0706 0x128c28685730922) (w 0xb3e2c1818a84db 0x108a519c2f105ad 0x98c12748399072 0x28de16c8a3585ae)))))) (q (q (q (q (q (w 0xb5a51cc84d024d 0x2b44604a3b81fa 0x1ec1c94a3d816e 0x10ac2624a3f8802) (w 0x290e20c83409483 0x29162bb85850389 0xd02523c2830629 0xf941a043e187c2)) (q (w 0x2926159832487cb 0xff2525c3a90681 0xad43b14a3f947e 0x293e1708310949b) (w 0xc4a528c0fb07fd 0x1e41274a5385c2 0x26d252ac2d305ae 0x4c252bc13b012e))) (q (q (w 0xc242a34a59826a 0xd6c1f944a7894e 0xc1c184876294b7 0x297e170885e94bb) (w 0x1542253c407094d 0x17bc20f4a6185be 0x2996423842694c7 0x2832533c095024d)) (q (w 0x10344d14a0d880e 0x29ae254854294d3 0xeea536c2ed063d 0xdec4e9834113aa) (w 0x1bcc1e686fb0de2 0x27561d0880093a7 0x1bfc537ca4b0682 0x1ba44e986f5095a)))) (q (q (q (w 0x140428285030dfa 0x1c0437b86fb0de2 0x172c19d834693a7 0x11c0328557112a) (w 0xee41f683ef0042 0x15d42c540478776 0xd6c1ba4225844a 0x15d62b984908677)) (q (w 0x162e1d783a51001 0x14b22e5c3d512d5 0x9c06e496b89ba 0x1c12538c8b70056) (w 0x126c25182db0a72 0xd6c1598491136e 0x222c2e583ed0cde 0x17b42f7887d10a6))) (q (q (w 0x6dc01c4a73884a 0x205415980df064a 0x514348866f011a 0x17d45398135027e) (w 0x1bcc28286e90df6 0x2932539c64d0a06 0x14cc26e852d055a 0x129425184b50e0a)) (q (w 0x19bc1ad84910936 0x214c44585cb07da 0x10942f685ef10fa 0xd0453986ed0292) (w 0x1bec2fa86f10c9a 0x1bcc1bd85050dd2 0x140437e862d0a06 0x29ce5218400949b))))) (q (q (q (q (w 0x10942fb85b91222 0xa0c48b86ed0292 0xd04382858b0a5a 0x7bc25184b50c9a) (w 0x1bc41b184910932 0x293437a86fb0bea 0x18b437b870113a6 0xd1a488c5010dfa)) (q (w 0x274e1dd83b90042 0x26f2023c37b008d 0x137c534887d11ae 0x171c52049bd86f6) (w 0x26f453485bf11ae 0x15d22dfc37b09be 0x27522bac35b088a 0xddc40245c78752))) (q (q (w 0xfb2402c3631002 0x1fa421148f191e2 0x26f6514866e8fd3 0x20bc1b382f103a9) (w 0x124c2488a030a86 0x137426f87050946 0x23ec4de851c93ab 0x17c42dc87e113aa)) (q (w 0x1ba420f864d0bee 0x1c0448887030a22 0x26f637d82990dee 0x18dc29b82db143d) (w 0xdcc1e549d58bda 0x28f41f68a0386ee 0x12441b183670dea 0x14cc306849b06de)))) (q (q (q (w 0x137c23d86ef0df2 0xbbc376460d8e06 0x109409a8973107e 0x111c26382370dd6) (w 0x14443748a290a36 0x275446b850d0dfa 0x18f442287e109be 0x2754429860d0c7e)) (q (w 0xa64381870509be 0x28a428d460d8df6 0x143437e89c5088e 0x1bd41f685e50fc2) (w 0x20bc17d81d4907f 0xddc41f84dd0a86 0xd9c51e83730796 0x9b4249849106b6))) (q (q (w 0xf741e6860d0946 0x26f41ef866f07b6 0x1bdc38089110e06 0x1bf431686fb0532) (w 0x4d44f0426d8a1a 0x20fe26182768c1b 0x167404c82910b96 0x25ce2f6887d0bee)) (q (w 0x15642b984450965 0x79c12d83630922 0x14cc29b86f50936 0x11ec35886f90b7e) (w 0x14640d585ef1116 0x1c042f887e10a3a 0x254c2c589448357 0x11c22384c48b7f))))))) (q (q (q (q (q (q (w 0xd042df86f506f6 0x1f8428c81ab0e0a 0x1bbc37d86f10be2 0x214c43e847b0d62) (w 0x107c38089a311ae 0x11c2ba83ec8357 0x214c43e847b06f6 0x15d44a986f48aeb)) (q (w 0x1bbc37d86f10bda 0x107c25187010d62 0x137426f8705128a 0x1bcc38087030356) (w 0x1bdc488826d1192 0x9cc1a989e88357 0x143c263857b0dd2 0x1bf423e849d072e))) (q (q (w 0x14cc28c851d0682 0x235c44587e1095a 0x1bc42f685ef0be2 0x137c37786f90df6) (w 0x1bcc37f8705083e 0x2054504449d8e02 0x38431d8691029e 0x1bec378895307fe)) (q (w 0xdec37a860d0aeb 0x2474337860506ee 0x202428e88fb0506 0x1f8446b887d0bee) (w 0x1bf428786e90be2 0x181637f85ed095a 0x9cc44783530a3d 0xd741af84cb0a96)))) (q (q (q (w 0xfb4010809f0906 0x861bd83b90776 0x24c05283890d21 0x24742ba83770776) (w 0x132a1aec50f0dd2 0xb141bb8389890a 0xbc437582370aea 0x151416d83110dda)) (q (w 0x1bec378835d12a6 0x12b437e850f0dd2 0x288c2a2435d8dfe 0xd7432689530292) (w 0x25cc33780210dea 0x1ba430284dd09c2 0x1f8425686fd0a1e 0x157c43e885311ae))) (q (q (w 0x17b42f885b91012 0x1be437d86f10bee 0x107c37f86b10dde 0x1c0c38081ab093a) (w 0x244413688c90de6 0x95441040218dee 0x9b61f686f48357 0xd76251899d0681)) (q (w 0x4ba24ec7df0bed 0xc8a270c37500a2 0x11d44d84575829a 0x289c1ad826c8c1b) (w 0x9141bb84d70922 0x22b453142458492 0x13fc28488c9048a 0x1bdc28386fd0c5a))))) (q (q (q (q (w 0xbc44f740218042 0xc143fc424585b6 0x19bc09a81490dda 0x214c023426d9442) (w 0x108c2f6804790fa 0x1f7e1e984268d63 0x26d23fcc845084d 0x1fac2bd851906a6)) (q (w 0xdd22bdc6ef0df2 0x21f44024911869a 0x101c37b84270bda 0x12940ea48058042) (w 0x15cc4b9c4910932 0x1bcc40288c90a02 0xd0408080ff0706 0x1bc440083630802))) (q (q (w 0x103437a84070df6 0x18ca4d1c6f70042 0x26f637986ff0a1a 0x15ea4e2c5ed084d) (w 0x1c0c26f850f13f6 0x105420984450a02 0x268c4de86f70042 0x1bfc31987010e0a)) (q (w 0x18ca2bdc7051346 0xed42bd88c90a02 0x1bdc4d186ff137a 0x8dc4aa457b8e0a) (w 0x52c097495585c2 0x1bec37889209347 0x15ec34880f707fe 0x1c1420686f5080e)))) (q (q (q (w 0xeea378c6f70042 0x1bcc4e2887d124e 0x3dc1ff83770de2 0x15ec34886f5080e) (w 0x1bdc3828021081a 0x10041b1862c8df7 0x103437a840701ee 0x2322490c6f70042)) (q (w 0x1bf437d89bd8a02 0x15ec34886f11242 0x14242bdc6f70e0a 0xe361c68a508de3) (w 0x18b237dc5070af5 0x1bec37e8921900a 0x103437a86f10de6 0x1bee01086f70e0a))) (q (q (w 0x1bf42568a270dfd 0x1bc437d88c90a02 0x1c1420686f50af6 0x1bca2bdc0210dee) (w 0xd9c0ea46f18a1a 0x276437dc4910926 0x18b44eac4a3094e 0x1bd437886fd0ae6)) (q (w 0x1bc6010857b0dee 0x109a4ecc57313a9 0x17044e949eb93d6 0xc144be49d3911e) (w 0x177430f497d85b6 0x16e410c897c93df 0x131423a8621097a 0x10a42a384dd14ba)))))) (q (q (q (q (q (w 0x101c4ea84a3128a 0x1bc41bd86f70042 0x27642bd86f50e02 0x1bd437b80210af6) (w 0x2894287891c92fb 0x274c1a9851f0506 0x21f43f083bb0772 0x1be421385ed0be2)) (q (w 0x140438184450dde 0x84204840b0af6 0x1c04378837b0dee 0x25f437f86330dea) (w 0x1bdc4ea857a8df3 0x1bf42b9862d0042 0xed437c88c90a02 0x1bc637b86f50de2))) (q (q (w 0x201237cc3491269 0x1bcc37886f7137a 0x26ec37b48058a1a 0xb6c4ad8604923b) (w 0x109c2fb855f058e 0x1a4408586eb046e 0x1c0c374891d0c76 0x1bcc37b85010a1e)) (q (w 0x38438088050a1a 0x84203837707fe 0xb1248ec57b0de2 0x91437582370712) (w 0x18144ad86e905b6 0x235c28087030a1e 0x17dc2f685b90abe 0x8420386f7084e)))) (q (q (q (w 0x1bfc28686f30af6 0x26f448e8701100a 0x20da122c6f70a1a 0x15ec378838986c6) (w 0x1bf431682450ae6 0x134c1244245848a 0x91420389d5128a 0x1bdc01086f50af6)) (q (w 0x1bfc28386328493 0x2322124c2450492 0x142412244d389fe 0x181628382448af7) (w 0x9242bd89210de5 0x15ec26986050dfa 0x14d2122c6f7048a 0x2424348424988fa))) (q (q (w 0x19340a4813f0dda 0x1c1420686f5048a 0xeea010c6f70042 0xdec1dc44d386f6) (w 0x914136864c8af7 0x21a2010c0210dee 0x207c16a424589be 0x181605c812c84db)) (q (w 0xe4a316c8570591 0x9ac190407d80fa 0x193651685328c67 0x1bae014807702bd) (w 0x2442378c0bf0265 0x103452f46f786c6 0x1bfe0e884968dfb 0xa5c24ec49d084d))))) (q (q (q (q (w 0x20160e682d68e0b 0xe02464c0f10d6d 0xa5c38f491d8ba6 0x256e05986709243) (w 0x294a4bec1cf05b1 0x256a4dec40d1092 0x256e38f888707be 0xb244e9c1bf0425)) (q (w 0x232607988c893ab 0xc5a3fbc7f714a5 0x74c16c49d9852e 0x19c41ea870e93f7) (w 0x155a504c0a90176 0xc4250fc0e301ce 0x14da510c29305ce 0xb9c188825d84ba))) (q (q (w 0x86c10e85509447 0xb8448d8a52843b 0x289e13182d8944b 0x12b438c4a2985ae) (w 0xd8c520c71b147b 0x66c07d86b6949b 0x29361b28217149a 0x1c6c52ec4b90925)) (q (w 0xa642868719095a 0x1d6a52fc2130e2e 0x1c1c26482d706f6 0x9bc52984df046a) (w 0x3744ce83ab0e42 0x1ada047c2db011e 0x298e38b8013001e 0x1c445268a4307fd)))) (q (q (q (w 0x24c1dd837706f6 0x19c41a08039011e 0xc4c141829706ea 0x16e443e88d7062a) (w 0x12e421385f70bda 0x1c3c10c87170e1a 0x1c24327814914be 0x8a45318713045e)) (q (w 0x23e1098217035a 0xb5a526c4df0989 0x8bc1074a5f8202 0x29de0048a6294eb) (w 0x83a53cc0e10591 0x6cc1074a7b88b6 0x29fe17d854694fb 0x84a540c40d0d61))) (q (q (w 0xb5a541c4bd091a 0x1c1c0708a85839e 0x152439089bd137e 0x16e4429831305b6) (w 0x52421385f70bda 0x86411784b90e12 0x116c0d98478950f 0x84c24684bd0a4e)) (q (w 0xdd41ad8a87042a 0x193c3898a4b079a 0xd042e387110756 0x29a2293c70d0e2e) (w 0x1434206870f008e 0x1ad438589450e42 0x1c64283871d08f6 0x149c37484b1008f))))))))) (q (q (q (q (q (q (q (q (w 0xeac3898a4b079a 0x1c5c1a085c70e22 0x12e410945278e1a 0x228e0e788a3150f) (w 0x298a544c35d0e41 0x119c0c8819b060e 0x12d425485070866 0x1ba4525899d0a8a)) (q (w 0xeac2568719095e 0x1c6c38687170682 0x121c1654a638a4e 0x2a3625d82149517) (w 0xdec299847d0989 0x1c7c387871d09be 0x1034280850d0a0e 0x235c4458a630e42))) (q (q (w 0x4fc21385ed0bde 0x1c4c2568719079a 0x298e293871b0c9e 0x1c7c2dc82db13b1) (w 0xf8438485f70242 0x86411784270ce2 0x84c09a80d90192 0x14c026812f0266)) (q (w 0xdac002800d00a2 0xfa4531869306ea 0x12bc3748a4b079a 0x1c6c1a083ad0e26) (w 0x36638687170a4e 0xeb608280a90265 0x12f24ecc45b1519 0x43410681db12c6)))) (q (q (q (w 0x119c0cd86b7011e 0xffc38e843313b2 0x12bc37483cd0a0e 0x36438885010e3e) (w 0x12b438c83410742 0x1c5c52585270e36 0x36438888170e1a 0xd041d088b8811f)) (q (w 0x36638687171496 0x85a293c3a10721 0x119410a48b988ca 0x1c724cec99d0972) (w 0x17b443e857b0a0e 0x1c84531c40d083e 0x23c1a183cd133a 0x1c4404783490e1e))) (q (q (w 0x1c3438b83410e26 0x25a40cf8216933b 0x1c6c548c1d1151f 0x144ce8719095a) (w 0x98c2a240d981b2 0xeac1e68046933b 0x1c4c1a085c70e22 0x12bc258871b1496)) (q (w 0x1c5c38680d90dd2 0x366206841e808f 0xdec45743ab8e26 0x22243f7441f8af6) (w 0x21f42f683aa8fdf 0x171c388870f0af6 0xf3438687170682 0xeae04783430e3a))))) (q (q (q (q (w 0x2a22549c0431129 0xf0c38687170756 0xf0c04743ab811e 0x206e40d87129513) (w 0x69c0f2806f1041 0xb1c4e185390622 0x288c07582e114a6 0xb410b4a95881a)) (q (w 0x2a661178214952f 0x2a5445b8709005a 0x193c38383c3027e 0x157c44583731146) (w 0x3642fb85ef0b72 0x12fc04783cd0e2a 0x12c4374835d0e42 0x1c441d585070e32))) (q (q (w 0x1c3438b83410b8e 0x228e0a581308787 0x22dc27f802b07ce 0x1c4c1e186931512) (w 0xeae04783ab0a0e 0x1ada1e1c47f0a69 0x12b438c834d14a2 0x23c02383ab0e36)) (q (w 0x1c3438b83410742 0x100403d83fc808f 0x1c34525804687cf 0xc1c2a240478e2e) (w 0x1c3c531871288ff 0x11c38883cd0692 0x12b438c808f0686 0x294639083ab0e36)))) (q (q (q (w 0x524384822f1439 0x21f42f68427026a 0x2944283871d0af6 0xd0c1e687130c9e) (w 0xd2438784af0dd2 0xeac38d84ad0e32 0x11e0238711011e 0x23e1d483a107fd)) (q (w 0xea621784db0a25 0xeae211885507d9 0x1ba608381030d6d 0x29da42ac0510265) (w 0xaa41904a1d8e2e 0xb52531c2fd14a3 0x14344434a778496 0xbf41904a898a02))) (q (q (w 0xf544a5871e952b 0x11940cf4a9b87be 0xac1e480c8953b 0x2a7e0d9819e8793) (w 0xb4a550c191041d 0x152551c2d700f2 0x47608e811f03ea 0x7d626783a509f5)) (q (w 0x842552c17f042d 0xffa108c17f0432 0x8dc2634aa792a6 0x2aae0f782129553) (w 0x2ab60b882291189 0x19fa48dc91b0625 0x21bc18a4aaf8516 0x2ace03a81629563)))))) (q (q (q (q (q (w 0x28da55ac36b06e9 0x65c4894ab7839a 0x5840af82169573 0xcc419983749577) (w 0x14c4c6819e8663 0x2af610a8213035e 0x4aa558c28b1561 0x2ec096412b81e6)) (q (w 0x19ec05d866c957f 0x2b0e1b184989583 0x132246ac8d50991 0x8dc13a4ac5846e) (w 0x2b261338542958f 0x23de197843511ed 0x9d2536c23114d9 0x251a565c5b110ca))) (q (q (w 0x2e44204947820a 0xe8c2004acd817a 0x3224f8c9f10726 0xe4a567c005001a) (w 0xe145534ad18746 0x24ac5534ad38682 0x156a495c97b082e 0xeea2adc4df07be)) (q (w 0x4fc3294ad5814a 0x124a56bc7450d2e 0x15542c34ad9894a 0x3c00485fa95b7) (w 0x89c0044add8f66 0x2435d4adf8456 0xb62570c731001e 0x41444e4ae38216)))) (q (q (q (w 0x5840af820e95cb 0x5f4007800915cf 0x2bae1bd89c295d3 0x2ba2570c01315c1) (w 0x2bb64b38ae98026 0x1a94004800f0bd5 0x13ea577c6a50026 0xebe2a38543075e)) (q (w 0x2400780130d7d 0x12ac25e4af18e92 0x2a4081813295e7 0x2bde114821495eb) (w 0x1d0257cc7e90a39 0x259c16b4afb87a6 0x2bfe13482d295fb 0xe42580c2f914a9))) (q (q (w 0x25e427d4b038746 0x2c162548aac92f3 0x85257ec1c715f9 0x2c260da8b07835e) (w 0x13e257fc26115fd 0x40c368497992f2 0x19f2585c72d020e 0x12f2586c79707be)) (q (w 0x3c455f4b0f8946 0x2c4620689c2957f 0x4ca589c10b05ad 0x13a42a14b158182) (w 0x176e2ed84d2962f 0x85258cc5810c05 0x66c10b4b1b831e 0x2c7e02a811a963b))))) (q (q (q (q (w 0x202a590c1cf0931 0x141c1d44b238052 0x2c9615883248753 0x136c0e78507085d) (w 0x5453b807b1546 0xfde1fb8b02885f 0x85253bc4db0a12 0x2b2c1874b278336)) (q (w 0x2ca601482149597 0x2cae116822915dd 0x2b62348c4b10d21 0x6d425e4ad98392) (w 0x297e17d8a5e965b 0x2512597c2f1063d 0x12f2509c4a31426 0x7ac1094b3188e6))) (q (q (w 0x13cc17a85429667 0x140425686a6966b 0x2cd659a84a30d52 0xd0259bc4ad0d51) (w 0x2c3c59b4b3989e2 0x2cee28086a708ee 0x1a4259ec2b1165d 0x14043538b3b1656)) (q (w 0x2cee1198b2e8d23 0x1a4659a869115dd 0x2c3c0298b2b03a9 0x2cdc25184930922) (w 0x1a942fa85010d4e 0x756348847702e6 0x150a348c945166d 0x1a6c50c4b358946)))) (q (q (q (w 0x1502348c6910d4a 0x1a443534b3f896a 0x75457784f30a02 0x1a4625786a883ab) (w 0x1a7a5a0c10107fd 0xf643604b43881a 0x2d1611382128d83 0x2d1e38f83d90ce1)) (q (w 0xbe05e8197005d 0x2d261e983d90cfd 0x2d2434483d50f49 0x1dec1ef867a9697) (w 0x2d3e1ef866a969b 0x2d465a58b4d0f0d 0x2d4e3d083d50d09 0x2d5634383d50f45))) (q (q (w 0x7dc10781991189 0x1d425abc17103d6 0x2bee282851115f6 0x2bba5acc1c90425) (w 0x1aaa5adc30105fa 0x6cc10a4b5d8a0e 0x2bca0dcc1b916bf 0xcc40af4b6188ee)) (q (w 0xb5c0e68ab296c7 0x16242e74b6585aa 0xacc17783208b9f 0x191c0a486a096cf) (w 0x268434948199032 0x2da627b83409343 0x2dae05480af0d6d 0x17d2219c3370865))))))) (q (q (q (q (q (q (w 0x10f430a45f5887a 0xa6621e82988c2b 0x152375c3350dd5 0x3045664b6d809a) (w 0x2b5e40c8ad6959b 0x2a72531c15114c5 0x143c5444a9d805a 0x2d265a48b4c9513)) (q (w 0x2daa5a6c15116cd 0x13ac4fb4b678162 0x282605c8a0893ef 0x2c1231cc0130c71) (w 0x57447b4b0582f2 0x295e1ea8a5691ef 0x29ca55ec0051579 0xcfc4954b6b92f6))) (q (q (w 0x2d860b88b609257 0x32a236c43708d9 0x18e2063c0c7000e 0x92c21740cb82fa) (w 0x10be0bc8aac8497 0x17a31cc00d156d 0xdaa02fc54f0ac6 0x2b821fcc05107f2)) (q (w 0xa409845638e62 0x2140788b1e955b 0xffa042c00d05fa 0xd8c5394ab7880e) (w 0x2c7e467831e95c3 0x1176016845d153d 0x123402981ef03b5 0x2dbe0ed8212953f)))) (q (q (q (w 0x10fe21f84410979 0x7dc0f5885d085d 0x6640c688c490bb 0x18125b9c21516e3) (w 0x22dc55a460581e2 0x2dde029890e96eb 0x2bb25bcc0930501 0x2782576c3230f3a)) (q (w 0xc642a149e1829a 0x2a560a68a948633 0x2dee05c80bd1575 0xd8c4894b7d8262) (w 0x2df60e88b7c96ff 0x2e0600780131575 0x89c115817d15be 0x3c00985fc95bf))) (q (q (w 0x243a5c1c7b70012 0x1dea5c2c00506ce 0x1e225c3c78b09a6 0x1d4a5c4c78509be) (w 0x12e42484b8b9426 0x2e3e1178940971b 0x147a5c8c1c71051 0xb6c45247e98fd2)) (q (w 0x231e4638ae89727 0xbae17682eb15d1 0xb52176c07305a9 0x128c4484b958c96) (w 0x25de1198976972f 0x13125ccc4a90a8d 0x25e45354b9b86f6 0x2b7c1914b9d8952))))) (q (q (q (q (w 0x1ecc26f87ba973f 0x137c56e4ba18f6e 0x3c00985fd0eee 0x5925d0cba10012) (w 0x10f4004800f0026 0x2e9611e80ca9747 0xdd25d3c01302bd 0x137c38f493f927e)) (q (w 0xac4115831e9753 0x2d1e5a3870e9757 0x10025d6c93f121d 0x175c1ba4baf8202) (w 0xb5c17b8ba49763 0x65c10a4ba585b2 0x26061a189809767 0x8525dac9ef0991))) (q (q (w 0x11e45794bb7831a 0x2ade1bb8ab688f3 0x16b2421c8430b59 0x2ee6211883b9076) (w 0x24325ddc22b1541 0x243614883d90132 0xb525dec23704ed 0x213c2d64bbf85ea)) (q (w 0x2fc5604bc18626 0x2f43364ac1876a 0x26b42a24bc38172 0xddc46a82ca935b) (w 0x235620083fd01c2 0x4c00780090c21 0x240b04bc58f5e 0x12e42a14bc78026)))) (q (q (q (w 0x230425786109793 0x12c425787bc9183 0x2f125e6c0211797 0x2f2418f4bcf895e) (w 0x58449d8bce9793 0x4c00780090ec6 0x110c2798ba302fa 0x8c42bf88a51792)) (q (w 0x12b45e2457f863e 0x15fe182857e9793 0x1cca5e8c61d0add 0x12bc48b4bd3895a) (w 0x5f40af816114ea 0x3c0098009178a 0xaac22084a30952 0x12f20afc57f0562))) (q (q (w 0x14a4292815f0632 0x12b42fc415f8afe 0xb4a18cc0150ed6 0x12c42fc457f85e2) (w 0x29d61788542922f 0x1e0a5eac43f15d1 0x25433d4bd7895a 0x12c43c04bd9814a)) (q (w 0x2f76258868297b7 0x1efa5efc4b10f21 0x2f3c3b14be18962 0x2f3e25887c08ec7) (w 0x3c00980090da1 0x47c025805497c7 0x145b7404b8246 0x19c404b870e8247)))))) (q (q (q (q (q (w 0x4ec32e409797b2 0x3c00b4b6f826e 0x2f8e3ce8be297b3 0x4c5f2c0090bf1) (w 0x2b725f3c7ab001e 0x61c3e04add8026 0x16c3554be98e3e 0x199c02d86ac97d7)) (q (w 0x2fbe052827897db 0x202a5f8c1cf12d1 0x4e41884bf3832e 0x1140e24bf58516) (w 0x5825fbc2c5058e 0x1e7a5fcc0ad016e 0xdec5624bfb8962 0x139c2c98622958b))) (q (q (w 0x1512273c2590472 0x1e243bc85938836 0x2ff605481308c47 0x253a316c62d07e1) (w 0x1c124a7c70f012e 0x19ec3bd878716a2 0x2864529878897ff 0x101c21285f70b72)) (q (w 0x82600c7570efe 0x25a40104c038426 0x301e25786f2980b 0x302632c805b0d39) (w 0x1b6a605c4130b85 0x3cc42046db85ce 0x4ba607c815181b 0x104c2e24c0d981a)))) (q (q (q (w 0xda424c4c11882a 0x302e20a8c0a9827 0x62a60ac24105a9 0x2b1c00f8bf702ce) (w 0x16944328bbd046e 0xa3c143855882cf 0xff61fe877897ef 0x271a60bc0f91081)) (q (w 0x20043bc49c78202 0xb2a60cc407081a 0x2e245544c1b837e 0x16040c54aa98f0a) (w 0x210260ec01f0aa2 0x66c4894c1f9636 0x105446b88e89843 0x16c41ed83dd081a))) (q (q (w 0x23a6188824511c6 0x10922a6c0f50a99 0x30962d58c23908a 0xb8420680eb0592) (w 0x2b843bc4c278282 0x1d5c0df877f184e 0x152a614c7410f06 0x22144794c2b81ce)) (q (w 0x38416484ff0b4a 0x1d0417081411852 0x23ce34e877b037e 0x12fc614c4ad11d5) (w 0x1ca461488f2985b 0x12d42484c2f897e 0x1de41f283630a5a 0x20d444285f5184e))))) (q (q (q (q (w 0x2fd433d87570efe 0xb8416285a50b62 0x2fd63c1870f0e82 0x2fd22bbc5770c15) (w 0x182e3a088350506 0x148429a849b0979 0xc4c44284dd0432 0x1dec0a088350c16)) (q (w 0xb142d285b10c6e 0x1c3c4798785046e 0x6fc34e874105c2 0x2cc40f78af28a43) (w 0x23ce25687808c17 0x2fd611682290d91 0x1e1c5548b890491 0x1c3c3a082e10a5e))) (q (q (w 0x145425689009863 0x169430e86371862 0x1e1411b82c50b52 0x1c3c0df8521185e) (w 0x1486394874105c2 0xd8c3bc80eb137d 0x10341fe4c2f86b6 0x135c24d8539080e)) (q (w 0x222c6178499092e 0xc442d885b310a6 0xff63bd82e10282 0xff226bc2190425) (w 0x1a743a084ff110a 0x30bc3bd43fd8f06 0x3ac16385ab0bce 0x15cc24c83630ef2)))) (q (q (q (w 0x30be3c2823705c2 0x7c2158a1f0c01 0x208c5de82c71552 0x1d5443285a511ae) (w 0x8dc170852f0d8e 0xdc44b84c318f0a 0x14d40f2839b06aa 0x209c28e851b0b5a)) (q (w 0x30c42d886270c6e 0x1d543c388851712 0x1d04170852f0efa 0x2b1a618c70f0f0a) (w 0x161c0b34c338b3a 0x59e02285550b06 0x30bc22285011861 0xff43c187410e1e))) (q (q (w 0x5043bd43fd8d3a 0x30be28088848b0f 0xdfa618cc2d07f9 0x131c26585d509c6) (w 0x28424280eb143e 0x2ef416282c70136 0x16c443285a511ae 0x30bc11b82e10622)) (q (w 0x1d0436387550b0e 0x30c4479870f0f0a 0x1a74394852107fa 0xff6016837486ff) (w 0x1dec290c40d0849 0x2002618c7790bab 0x1dec1c282191802 0xd8c4878341127e)))))))) (q (q (q (q (q (q (q (w 0xc442db88451862 0x300617087570efe 0x205433d81470ef5 0x4c409780731082) (w 0x141c5c28c01026a 0x30c627f88849803 0x4ca600c7411802 0x30de0498c3581c2)) (q (w 0x21942d28bbd058e 0x1cc5b14c39846e 0x4c409782151652 0xc4441381350432) (w 0x30ee1708c390b62 0xb1a4d1c0e11345 0x10344d18c3d984a 0x12e449f4c3f8ef2))) (q (q (w 0x31061b1890f0922 0x4d41ad8815121d 0x179c3bd8c3f137e 0x1de44d182c70b56) (w 0x30ec145867b1882 0x8dc1708573170a 0x59a4d1c70f0f0a 0xb1c1628065003e)) (q (w 0x21942d28bbd158e 0x30bc11b83110b62 0xb8438786c70eaa 0x24c2032c4450e82) (w 0x30ec097899508c2 0x62c58c847082cf 0x6841aa801f1633 0x146c28e8bbd158e)))) (q (q (q (w 0x16cc3148597104e 0x4d40b38784803f 0x1e144d18065185e 0x7ec38787831802) (w 0x121455440658e82 0x7c2d3861b058a 0x240447f8237051a 0x12b43c0850711d6)) (q (w 0x14bc0fd870f00ca 0x2ad200fc74105c2 0x2a3c0028065805a 0x7c3944167842e) (w 0x23cc3c1401f86fe 0x50c607867a86ff 0x4d4098812f00e6 0xc4461c85b09347))) (q (q (w 0x21142ea4c0185c2 0x84c0df82c90b56 0x1756117872901d6 0x2eb63bc83631759) (w 0x12b43c1822f0baa 0x7c25f850711d6 0x269444b45d58d3a 0x25c5a88bad081a)) (q (w 0x5443bd86590cf6 0x12b43c1822f0646 0x12fc28384ff11d6 0x7c39485d505b6) (w 0x5445cf45d58d3a 0x1b2244bc09714c6 0x225c3ed49a58602 0xabc36448978efe))))) (q (q (q (q (w 0x298c19183250602 0x64410a4b9f82a2 0x303e2af89d4975b 0x30be20680eb1879) (w 0x30bc16d884d112d 0x21363878237081a 0x1dea44bc22f173d 0x2b82426c729109a)) (q (w 0x2412617c7570efe 0x84c10a81bf02fe 0x2e7c387867b012e 0x1ca4117870f046e) (w 0xa443f649058f0a 0x233a61dcb511873 0x12b40ed89010a2a 0x84c539878300a6))) (q (q (w 0xa0c4a780e1185e 0x1d5c3bf831f173e 0xb6c11787290f0a 0x1e144268779120a) (w 0xbf44d2484d8d3a 0x241619183251612 0x175600f85d51099 0x213609d88970cf5)) (q (w 0x7c2ea869d0ef6 0x225e28387808bab 0x24124a7c22f003d 0x253c2ea801f029a) (w 0x17560bf8822803f 0x1b22482c0a10a95 0x27524a7c3070612 0x11d458749a58b4a)))) (q (q (q (w 0x2e7e2548a1a93ab 0x1e02617c7570efe 0x1e0c10a84ad0322 0x1dfc50d8c3d8946) (w 0x30bc61fc6c90eae 0x30a661487829883 0x1b2427685430946 0x8b44a784bf0452)) (q (w 0x150427583409887 0x1d5c3bf8c3d1432 0x13b450c8544988b 0x31144a78c2f0d92) (w 0x1e243ab877f1886 0x8b44a74c43803e 0x23ec3c34c478f12 0x311c2a284dd09d2))) (q (q (w 0x3116622894e988f 0x31062a284ed1881 0x6cc3c08b0f17ad 0x12142634c498322) (w 0x284c26e8783090b 0x8b44a786c90a8a 0x169446b82c50452 0x8dc3a083130b62)) (q (w 0x312e10c870f0f0a 0x313616d85450f11 0x2ef422681a51839 0x1e1c442851b1046) (w 0x1e1411b86c70efa 0x1d0416e82df0e1e 0x14542298900983b 0x39c02082ca989f)))))) (q (q (q (q (q (w 0xa2404d80a111ee 0x30746278ac704f6 0x1f8462684dd098e 0x16d443285a511ae) (w 0x1c3c3c282370b62 0x23de3a082dd05be 0x22142a284f317e9 0x1e240fd88f7062a)) (q (w 0x1a743a082db0432 0x1b2247bc7891896 0x22143118b9f09e6 0x5fc6248ac7129e) (w 0xb1407581bf041e 0x1dfc43285a5134a 0x1e1411b87890eae 0x312410a46238e1e))) (q (q (w 0x30762a2894f134b 0x253c29d84770979 0x253c5cf8c3e929f 0x13ce27987570efe) (w 0x16c41888885183a 0x7c3c487290c46 0x2da436446238e82 0x12a43ab877f187a)) (q (w 0x15142a3801f0f12 0xb6c4a7c01f0f12 0x7c39488f70c46 0x2862311cc430d3a) (w 0x188c47bc7570efe 0x3102311c01f0f12 0x161c3114b9f988a 0x1e222c3c7410d3a)))) (q (q (q (w 0x1dea311c01f173e 0x30325cfc789188e 0x196260ecbfd102a 0x52c60e49a39346) (w 0x2e7a61ec587183b 0x86418a85b50fc2 0x306a5cfc67b0516 0x4cc10b8c1b81c2)) (q (w 0x2ef4563809302fe 0x16945cf8785046e 0x86418a85b110ca 0x25125cfc67b0516) (w 0x1fe42cd4c3f89ba 0x8540bf8ac71883 0x1dec33d828b16a2 0x251425481da9887))) (q (q (w 0x2b3c0cf84f31662 0xb2c07081331316 0x312456385970b4e 0x84c10a81bf02fe) (w 0x188c3c28c43046e 0x30f45cf867b0516 0x7c3c487410b0e 0x1d044d187290e1e)) (q (w 0x140447944f38b0e 0x30cc47545878f06 0x188e21184ad0bee 0x7c3c488f709e5) (w 0x16c42d2896e89e7 0x23de11784f291e7 0xbfc18f826b0a89 0xc0c4d286c89347))))) (q (q (q (q (w 0x13cc47b89a3134b 0x23dc4a7801f0f12 0x1e2417f89a4929f 0x268e27988f7003e) (w 0x20243ed841b0ef1 0x25c5a884230bee 0x1b224d2c77b080e 0x269415482af185e)) (q (w 0x1ca442689a3063e 0x23dc279801f0f12 0x188a426c77b129e 0x2c3c3c1821502fe) (w 0x1f8428f84690e52 0x1f9c5a884230be2 0xc141918135029e 0x1c3c3bd884d0d3a))) (q (q (w 0x1e1c279801f0f12 0x57c4a7840711ee 0x7e00f878909e6 0x1b22279c5a712dd) (w 0x12c448046238606 0x1bca426c5150fcf 0x16f23f3c5150fce 0xf741ed842b082a)) (q (w 0x16f612288e911c6 0x16f447bc1490cb1 0x1d5428387851712 0x12c43c087890efa) (w 0xb843bd86f3095e 0x1e1c44287290f12 0x7c3f3801f0e82 0x1f9e45382748b7b)))) (q (q (q (w 0x190a453c7e111f1 0x12c444b464387ba 0x146a47cc01f0de6 0x235c313851d0c86) (w 0x1804304842b1552 0x12bc363877d0ab2 0x1e2417182e50962 0x302437946099712)) (q (w 0x60413a4643803e 0x38c6154181851e 0x241604d8904929f 0x16b41728bf70c11) (w 0x10ac1bb86011832 0x18dc0c08aa90992 0x16a42d285990c3a 0x2e243c486c70efa))) (q (q (w 0x1e0c2588785046e 0x2d445344181895e 0x2b1c3bc82a910ca 0x8c414180f70d92) (w 0x81c19183210466 0x6044b782cb05b6 0x8dc3bd812f01c2 0x1e243c3814d0f0a)) (q (w 0x7c379870f11f2 0x21342de86430e52 0x1bca0c0c01f0de6 0x182600f85bd8962) (w 0x8dc56581ff0fcd 0x1c3c39485070f0a 0xc3a321c01f0de6 0x80c10387e79066))))))) (q (q (q (q (q (q (w 0x190c44b8785046e 0x7c379870f0e52 0x18243a088850f02 0x190c28087808c87) (w 0x128c50d46098c12 0x1d5c3bf84af0f06 0xb6c0c0801f0de6 0x12bc3c146098c12)) (q (w 0x286c17f86228c87 0x12bc3c184a30c1a 0x7c37987570efe 0x12c43c086090302) (w 0x151200fc01f0de6 0x25c34e418189d6 0x136c03d8a768c13 0x188e285801e80f7))) (q (q (w 0x17fc23e84470855 0x1f8460585350a36 0x16cc2da83dd1116 0xc44471824511d2) (w 0x51c12244478282 0x1e1c3bd867b16a2 0x213660e869c88fb 0x1dec1708785088e)) (q (w 0x11f43aa877d0e52 0xb8431187851712 0x111e3c387290f12 0x11f624c804f14e5) (w 0x2f043208219181d 0xb8420680eb0b5a 0x308c31f48978282 0xb843bd85ad11d3)))) (q (q (q (w 0x24d247cc7870e52 0x28fc2e3808d14e2 0x1e04256878306c6 0x1de447c84070a1e) (w 0x1e143c38729112e 0x171e00f877b0282 0x103461381ff1781 0x28aa44bc14105c2)) (q (w 0x1744211842b07b6 0x87446b88450b76 0x16b45e086370c7e 0x3fc37b884087b7) (w 0x101c1b1840107ce 0x1e0444b877907b6 0x1bcc25784b10f06 0x1b1c3be81410b8e))) (q (q (w 0x1e1c39482e10ef6 0x188c5c4884d0f0a 0xa0c14b82930cf6 0xf6e3c48787088e) (w 0x111e0f481f3092d 0xb24162806b0355 0x7c28283da8357 0x8a442e43db8e82)) (q (w 0xa8415386c9173a 0x171c4698bfe8b8f 0x9f600f850b04fa 0x24c16d8ac90501) (w 0x284c20389ab0c5a 0x7c116820d0d92 0x1ca407581bf0946 0xd8c3bc827d16e6))))) (q (q (q (q (w 0x128c49d849106b6 0x1e0458284ad0f06 0x7c3bf850f0c2a 0x9a42a1427d8d3a) (w 0x6e446245c784d6 0x4540994623961e 0x1d5c5be8bf51426 0x188c00f81d1159a)) (q (w 0x143c3bf84a31276 0x1e045eb801f0c2a 0x1d0400f827d0a1e 0x1bcc00f850507b6) (w 0x23dc00f850f17b6 0xc4213ec7410ef6 0x164411d43db851a 0x1f3c20687968b23))) (q (q (w 0xc44298851c8c47 0x71c57946c78c4e 0x217610f8936909b 0x225e2fc84ad0c21) (w 0x28ea469c05b0041 0x14c421148f7839a 0x24de0f782d691f3 0xefa4d1c4ad0f8d)) (q (w 0x824d2c329065a 0x5fc1008a2b842a 0x1ac2c842018432 0x88c18a406b82b6) (w 0x28ee25880208b23 0x18ea51fc4af0041 0x1c6a4e7c0a5139e 0x103429b4a69895e)))) (q (q (q (w 0x29c625887c28a6f 0x2b5253bcafd0041 0x8b458d4aa990fa 0x2b2e45280209593) (w 0x199a5bec3d30845 0x12bc3a64b9f80b6 0x2f5e20685da9783 0x248648c89210ce1)) (q (w 0x261e48c89870ce9 0x19aa3f4c40d0fd1 0x2fde1da80970132 0x2f1e0be800f178d) (w 0x1f1a5ffc05b0cc9 0x128c3314c0f8946 0x2e565ca82d29833 0x24da56ec7b315b9))) (q (q (w 0xbe45cc493785f2 0x199c146864e984f 0x30ae1898311043e 0x100c029848d03b1) (w 0xb542a384d5126e 0x106c17d81010a8a 0x103432d440394be 0x2d0c35744d58cd2)) (q (w 0x297e02d865a926f 0x2d0e13d82070595 0x28c61e9828d1461 0x2e62617cb5d0d4d) (w 0x8245124b998612 0x12f2619c0eb040a 0x128c2a341ad835a 0xc544368bee987b)))))) (q (q (q (q (q (w 0x3f460b4c438282 0x240098bd8982f 0x14003811097b3 0x311e0758706988b) (w 0x31260458307023d 0x1f1a625c4071425 0x3e436841c38386 0x12c43534c4d81fa)) (q (w 0x314605585ea989f 0x314e14683d30a3d 0x2e0a62ac2f30d91 0x132a62bca1d051a) (w 0x2bca62cc23706f6 0x1e4a62dc4bd03ee 0x188262ec7c9081a 0x3bc2aa486b90d6))) (q (q (w 0x12c437640ed81da 0x1d2a376c74b01df 0x167c14e4c5f8962 0x31860fb84bc8b3f) (w 0x2e72631c1e9178d 0x16c3314c658606 0xc0c17f8ba298cf 0x294617f8a5098d3)) (q (w 0x2d0a635c4410df5 0x15b42b785a70b32 0x1ff625887fc98db 0x19d2637c231063d) (w 0x19aa638c1410276 0x1912639c141028e 0x243664c7580b6 0x183263bc013001e)))) (q (q (q (w 0x3ac39c4c798946 0x1e3c63b4c7b8f2e 0x2f960078be498ef 0x15fa63ec3df0e71) (w 0x51432c4c7f978e 0x197c5ec4c818cf6 0x1a2c1ef87ce9907 0x31f663e8672990b)) (q (w 0x321e34583d50f11 0x19aa644c9bb0fb5 0x1912645c13f028a 0x191e64586470276) (w 0x1a0a645c2a51095 0x10343454c8d87aa 0x323e26a81450cfa 0x1a9a648c36312e5))) (q (q (w 0x31da649c4b10a1e 0x319264ac30105fa 0x128c37d4c6582ee 0x134c43c87da992f) (w 0x1d9454087be9933 0x2a063c887c30daa 0x2d0416a892b00f9 0x1e6203ec1010836)) (q (w 0x194264dc73b01d6 0x49c02d865b01d6 0xc0e1818c6e993b 0x3c0be8009174d) (w 0x31be2878bca974f 0x8cc64fc47515e5 0x298c5ec4ca182e2 0x1a125ecc13f0cbe))))) (q (q (q (q (w 0x12c43e84ca3895e 0x324e649850f0fa3 0x2a02652c1610931 0x2448b4ca78962) (w 0x8cc37d8441001e 0x2a5419083250602 0x15cc0fd814d0c0a 0x2f2c285850f1926)) (q (w 0x2d4c3c146fb8a1e 0x19cc1ea872896a7 0x32ae028890e9953 0x31861188c610645) (w 0x22ca656c14d1925 0x1eac5f248b38602 0x324c30288b30962 0x143c65682a5053e))) (q (q (w 0x2cc56042a58df6 0x2b060588bc28df7 0x2ff25e1c27117ed 0x57c6324be58296) (w 0xbb603a82ec97ef 0x2312042c1770109 0x5dc5ce48c5887e 0x25c621c8970973b)) (q (w 0x1f22bbc4390aed 0x534042407d85f6 0x32b44e48c92810b 0x7bc5e342a5854a) (w 0x31fe0658c7e98cb 0x324e32881450ce5 0x1206456861b0901 0x1d52633c4af18cd)))) (q (q (q (w 0xf4c3964cad934a 0x2aac57447298e52 0x8bc14f88c5087e 0xa940108977114a) (w 0x1f2425687c2853f 0x1f1425687be92ef 0xa7c45580209557 0x1234487429f854a)) (q (w 0xc0446348ab8426 0x8418e843f05fa 0x17ea14fc29f054a 0x14d420384df07ce) (w 0x19e45ea48c78a72 0x322c010822f195f 0xc8c5ab80209917 0xa7c64581790462))) (q (q (w 0xf4c3c4429f854a 0xc0444142a58f4e 0x2d5e5e987349107 0x2f4e3c884ad0f25) (w 0xc7a5acc22716b1 0x1c0a645c301044e 0xb12381c7c10962 0x32ce16d8cb1837e)) (q (w 0x1b245c183d317c5 0xddc2038800996b 0x32e63948738996f 0x244a65dc22b0649) (w 0xd0c52b4cbd82fe 0x33060e38bc6997f 0x1a5a361c44b0d85 0x194a639cc7118e6)))))))))) (q (q (q (w 0xd8c1f34cc3828a 0x10345168536998b 0x3326288827c998f 0xcc455d4ccb87a6) (w 0xb541238160999b 0x2c46284ccf85ae 0xddc20388388163 0x19d241cc4050802)) (q (w 0x2c43364c519986 0x9fc10b40b180e6 0x73c12382d884ff 0x334642989c49987) (w 0x243c1ad8cd387e6 0x335e20d83fe99ab 0x33663a581410d4d 0x4c266dc2fb199d))) (q (q (w 0x12b43a64cdd80e6 0x1bd625886f499bf 0x132a66fccdf0e95 0x15ea0aec15b02ba) (w 0x17b443e885311e2 0x23da670c37b0846 0x3384206897705f6 0x2f34555837f07a6)) (q (w 0x2f4a671cb850a16 0x338e2888ce3170a 0x541e98cdb1501 0x12c425785f90f02) (w 0x2a0667180210a22 0x58a672c20d08f1 0x73c16c84990666 0x1639986)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(15,117660227911766),(16,1425454),(23,7305734908138730094727),(24,693282995252667918627511648273),(35,14564114486),(37,990895283658555540),(47,19948973277228446670471174),(50,1053962170780434567),(52,846853145309220565352855535686),(53,282270278373146871828672757766),(61,9003105606939358675099),(62,1139543761330290875),(66,106115020087443),(71,120411087610010),(75,963870386016215063),(88,55314075418151553731903512),(99,963870386419859607),(101,1026919683100868776),(108,1585335794821455960),(118,122407096840672632358789126),(119,105564794052672),(142,990879889287708810),(145,8633913992795529773191),(148,869282149592932502),(149,87971601760395),(170,80273610948643),(174,203417369329699),(175,16980582593),(176,873792345753075846),(177,581900129672843494267743715462),(178,124804368777350),(179,8634112174269348044970),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(190,107214464712872),(192,1139544311153205436),(197,10847144907794660253702),(206,1035923583082487942),(207,1035927981128999046),(213,52174511276858908223245567086349860904),(214,129757942718631),(220,15637799081),(225,9150639005139001606187),(226,10994736874783114616842),(234,1139547606466412574),(235,1053944579064430763),(236,1053937981860438154),(237,1053944578930204810),(250,136355885244596),(256,401447),(264,96218676338727),(270,117269494144196338226946082),(274,247603725700719154157431570448),(284,11289920813158069854226),(285,11289920815357093109778),(290,309521584070535900715876286496),(292,14020088509751536410684),(293,9003105586046356021395),(294,837769598330101906),(295,1089971177462849682),(296,1089973376486105234),(302,14020088496554242416693),(310,73449401725068866288173190),(318,117660630597718),(319,824257149844930711),(332,1859799),(335,16644579511),(338,1135024762164027481),(348,1116998273120780461),(359,14905428604010761609222),(373,68915893012529460567990440),(374,103366643605651),(385,139101174431917),(396,1053968769729249414),(408,195),(413,1622091),(414,14794739153262386675778),(419,1468229558448218118),(423,1418702609883824188),(428,15532626932808100134920),(430,1139539913643598018),(432,1486246156249423882),(437,128657491845258),(447,128658297241686),(448,12470512453668838203410),(452,139103993348315),(454,133605428519059),(455,1089990970954121427),(456,981902380739747986),(457,1089988771796639890),(458,1089990970954113170),(468,5030641769895663112414069523923122),(469,29319845736440270149992480),(470,120407194804371),(471,9335169527061367193780),(473,9003002018649834406041),(481,14020088509751536091179),(484,896316391606640786),(493,11806461178467179749408),(496,1121521666105204930),(498,1121521666105032857),(499,120960977551507),(507,995413179554291858),(508,128657693171867),(510,13557358727),(513,1139547059864953006),(527,34760011924706101771681818),(533,194620672491619),(535,1117022465396433069),(536,1292566082363932698),(537,16242262243),(543,1876144),(547,129206173704365),(558,128106460790951),(566,2454431560583041301546289728946210),(568,1621353597059530792),(572,76171477274750966398550184),(574,71032804635591001436078219),(575,139104597278901),(576,1032479775976032704315389599826),(578,13651113095330942828587),(580,1589839395187032124),(590,3579064702804748009504),(592,1639370194860736556),(595,139103992914013),(597,138554371817644),(601,224307486441518),(617,12618090910408166268950),(618,1135026959375114256),(619,11745443889),(624,108862389870731),(627,36272091640008663909163026),(633,15385102504420222361626),(636,1135043461982863540),(637,1117027414004367540),(638,136355885326525),(656,1585335794821455904),(659,981904030141407378),(667,14020088509750865256508),(677,14351864145614343323654),(678,12953542815),(679,14647012050793696149510),(680,14315123789751604543522),(681,2312442300355490579888528234397714),(682,14942159955973048975366),(683,15089733908562725388294),(684,15089887040847405711394),(685,309521584070576447955929595929),(686,3514655),(687,3547451),(688,37782916774058281973399612),(689,837768498281513018),(692,3547417),(693,190771777732640),(696,1116998272918749241),(697,16242229475),(698,106115489988767),(699,32947139636544433371283490),(700,14794739135668052885538),(701,12618090910408166268998),(702,217710416674862),(703,1139516821147631786),(704,3186983),(707,136904902885462),(708,3350827),(709,134705946779861),(710,3186995),(712,11806208971938969419793),(713,139104597270716),(714,10671570977),(716,3449143),(718,3547447),(719,2434136759790973803798492227059736),(721,3350841),(722,3383611),(723,3416379),(726,14020088512500852293692),(727,80273610948675),(732,3547457),(733,3187043),(734,117659421958230),(735,9335110972568489337026),(736,3187015),(737,14942313105852063088706),(738,15052993570294320398402),(739,139104060121269),(740,3285319),(741,12618009843415447429145),(742,3252579),(743,2711851),(744,3187027),(746,11437733493362508881970),(747,133056142303399),(749,284755528881373903497283764246),(750,3514711),(752,136355079839911),(753,2842911),(755,3514715),(757,711649014735487006),(761,1103514963975757970),(762,2040035),(764,1035908187906162790),(765,1089951383434608754),(766,1116972981198831736),(770,100616052662419),(772,7896026205551489368087),(773,76171514168240217020301483),(774,129757875806377),(776,1053922586415644778),(777,15705358563),(778,1859767),(779,9334921798841869369497),(780,1445753894462185570),(781,3416435),(782,3449203),(785,9298276025712023183453),(786,3579060201952221806617),(789,1053944579265749130),(790,27808651491857247890653210),(793,1103488024195801248),(794,1418702609883955260),(796,8929066404873044705419),(797,10551929453568162258970),(801,128657222451247),(803,86871619936289),(805,1053937981860438171),(806,37783211994024354570240032),(822,684627416971264024),(828,106115020226720),(839,8633918497494601515146),(840,128653464035358),(856,156547503123621811077211596800598703620128),(857,7121285487298574753916),(859,819735405792378934),(861,837749804301860922),(863,864771402066083904),(864,4464634531228745654297),(865,15532703502249109282872),(866,1950089428668399638),(867,8357145076113027251948350610014240),(868,963869287847886934),(870,981864992377716826),(872,80273610948704),(875,103366643826847),(877,123617277192009961460531234),(879,10738720907),(881,262474119589653374185372729350),(883,1135006073687965820),(884,6899902026121131114550),(885,116009685147786),(886,126456723521600),(888,118208171556999),(890,119858445213786),(891,129208120205447),(892,129208120205527),(893,968361341193633816),(894,309514329630174497402702397472),(895,1062978718233125003),(897,136354878308472),(898,36573585108045336745869337),(916,963872582959571002),(941,85221144477754),(945,1053941280529547432),(955,1134987379708313724),(1000,15435423775),(1001,3383583),(1002,2629919),(1003,1117019161626460249),(1004,2842945),(1005,10551947470165694996502),(1006,5801383230797183359292692140400662),(1007,1585333595798167584),(1008,3449209),(1009,1697892797673570336),(1010,837722313356206107),(1011,19647258443769736931442730),(1012,309521583664748077786442694688),(1013,207264452116512),(1014,4464634536726706454560),(1015,1544788004408139807),(1016,8486484160886587252763),(1017,2892063),(1018,3088695),(1019,309517654212968340240143351840),(1020,235851754438688),(1021,36574286084320138245832736),(1022,15436333103),(1023,1035927981598785687),(1024,129207382008018),(1025,15839617219),(1026,846779546028163211),(1027,129207314866311),(1028,3547423),(1029,129205167055014),(1030,15839133801),(1031,10738720915),(1032,86441553801713007995387935),(1033,708131022280062442320593084447),(1034,87971601784967),(1035,14698463371),(1036,10603733025),(1037,106393368152294568601002038),(1038,109408252772368),(1039,8965991420966902775942),(1040,282280554095039643588122443794),(1041,11437526296992653131814),(1042,614054529363309102598229131288),(1043,11806479192865622130736),(1044,11745468586),(1045,15772016813),(1046,10588976081698453446681),(1047,139104596893867),(1048,2629947),(1049,1445688469694595114),(1050,309514328670813196232205615135),(1051,139103993348298),(1052,542278793642921171429886263318),(1053,13023964332520536506428),(1054,118208238706841),(1055,93696068076206599713513494),(1056,963850593868234838),(1057,13688047119174080364604),(1058,3514721),(1059,2892097),(1060,176478126571552),(1061,106115221495968),(1062,76170960756886063776391339),(1063,3121473),(1064,3579082717203525926944),(1065,3383643),(1066,111611101757579),(1067,2842939),(1068,2580767),(1069,837756952268292154),(1070,96718529974000387191210001),(1071,29319845722916825407553568),(1072,106113543651481),(1073,14765744323),(1074,3383607),(1075,36574286156372784414244886),(1076,36574286084320138514333728),(1077,1670871199909281824),(1078,2629943),(1079,1445686270402805782),(1080,2810167),(1081,1292563883072208918),(1082,16980418780),(1083,3449175),(1084,2810143),(1085,26599578080260235488083990),(1086,3383639),(1087,3088727),(1088,2547999),(1089,106114617548960),(1090,9150548936445525671993),(1091,1117010367546597430),(1092,2892119),(1093,3416445),(1094,1058471271456235674),(1095,14315123807345938333762),(1096,1139540462862344379),(1097,16980418748),(1098,32039338462675541940060166),(1099,1053968766440915078),(1100,120960977158283),(1101,120960977199251),(1102,720663361889706131),(1103,869297544769192109),(1104,102815008735371),(1105,10671562902),(1106,106115490054319),(1107,1896143544348737592),(1108,127005875372207),(1109,71637525817826995942580358),(1110,3416411),(1111,1544785255830536218),(1112,12765664863547799822362),(1113,12953428128),(1114,139101174341792),(1115,126458200121478),(1116,127006949105834),(1117,127005875364010),(1118,8486484121853924925523),(1119,106114683740217),(1120,1053937980115337350),(1121,102816149790859),(1122,1117022465396441256),(1123,63143238685186380719965445198768341052),(1124,819742553758810166),(1125,15704260655),(1126,15704899680),(1127,1116994424628682904),(1128,11806208971939372072977),(1129,11677196305),(1130,544759813427198308464242081834),(1131,3383667),(1132,3039553),(1133,9298212957179056849065),(1134,87421510426759),(1135,118208171557017),(1136,1715907196183052320),(1137,37783211921949166198521888),(1138,3039543),(1139,87971601760403),(1140,209463475404832),(1141,7651246166),(1142,102816753819802),(1143,118210453299353),(1144,1558296054712647751),(1145,11843327642267988451354),(1146,2028448957264014187361744988487686),(1147,103366643802251),(1148,106390084339080283384422432),(1149,13872496542762679066649),(1150,9298275992726473170974),(1151,1135024761694109782),(1152,8053899350),(1153,9150639008432972570679),(1154,117570471175457090184601610),(1155,7651115062),(1156,14698422431),(1157,13651153631026661179442),(1158,4464580488031405129753),(1159,126458200146054),(1160,15503802503),(1161,1053944579131490442),(1162,1441255788969918496),(1163,1035908187906162735),(1164,1116976274834137143),(1165,19647258443765338347929626),(1166,14757908718808822603794),(1167,990912328639144095),(1168,1116992773347090489),(1169,1292568831210225696),(1170,118208171557011),(1171,10671570967),(1172,100615985512595),(1173,1139531116543705242),(1174,3121467),(1175,15772205195),(1176,129207784136843),(1177,9150310227517561577527),(1178,15772377286),(1179,9298140884736309698590),(1180,1589837195895308344),(1181,139103993348266),(1182,11744403495),(1183,111062486999175),(1184,129205167063215),(1185,849303339624973870246088081440),(1186,139104597401820),(1187,120410684514451),(1188,7084261359569871495198),(1189,16710811702),(1190,13651108582383788974135),(1191,117570471193471488694116358),(1192,139104597278907),(1193,1139536064883155138),(1194,309519768837001462063827255318),(1195,6442835999),(1196,10603986991),(1197,74960116147105199498666038),(1198,139100838338653),(1199,990912328639144083),(1200,139104060407989),(1201,15906234541),(1202,103915594293418),(1203,12685009069),(1204,11745444009),(1205,1121523865061097589),(1206,1053944579131490459),(1207,11585073225236054728730),(1208,32947139672586426409041964),(1209,8670987639222433071242),(1210,259998239548003133278107533346),(1211,138554170458236),(1212,9150688575525389566132),(1213,14698438810),(1214,1058448728716075162),(1215,1693488158186602552),(1216,1040455769877454919),(1217,1139544860908855483),(1218,1396207697464320022),(1219,1116998270905163831),(1220,8707854100274663620672),(1221,91819892490375),(1222,15503909066),(1223,96768768565387),(1224,120407194779795),(1225,13872496542762007986201),(1226,129204361674891),(1227,74960522106096258303393944),(1228,120407261962379),(1229,106115221528736),(1230,1139544860908757171),(1231,100059182391327),(1232,100067236364342),(1233,136355146301543),(1234,188022327369750),(1235,10551929440923711389721),(1236,13651113095330674655303),(1237,27808651491856696322809878),(1238,139104597278893),(1239,986391685037965471),(1240,129757942915241),(1241,188572754444320),(1242,3579064714900315308054),(1243,106115490054297),(1244,134702725243050),(1245,157786428866592),(1246,37782510941170765541015584),(1247,12765709902292852490266),(1248,1562802403186245664),(1249,29319845736440270149648410),(1250,226505905602592),(1251,129207382007995),(1252,12550668447),(1253,14698152095),(1254,1396214294534086678),(1255,26296202859679909463449626),(1256,16926990841650492131721238),(1257,11812593707),(1258,1139539913844588713),(1259,106115422945433),(1260,15638257839),(1261,3579064684661128249366),(1262,26599578080272879938953242),(1263,1035925232752582790),(1264,139101174431903),(1265,139101174431897),(1266,12765561280205473407007),(1267,11437454260289403281430),(1268,3579082729849721765910),(1269,4464634540575601393696),(1270,100616052662407),(1271,3039575),(1272,599229175598864247485581377675),(1273,11437373169657520209951),(1274,8117414163730484330634),(1275,1139544312226996437),(1276,36573843362462369485094944),(1277,1058448728715903115),(1278,7626953570371634206016490371997718),(1279,106115422896282),(1280,106115422896287),(1281,972895730636341331),(1282,10551929440373620023313),(1283,32947139632030936394186758),(1284,5866744739803985289270),(1285,106115422855328),(1286,120410079993883),(1287,10552235715936553009183),(1288,129208186962093),(1289,139103993299125),(1290,3039579),(1291,113652309244507546731610184),(1292,139103523545282),(1293,1139540463399223484),(1294,819754099772031030),(1295,123615100291544634567647238),(1296,11806479223652350337056),(1297,114859759342597481028821024),(1298,37781330205425513064038426),(1299,851283146058317978),(1300,102816485294234),(1301,11812519982),(1302,1715924790516842528),(1303,37783211944482009621430304),(1304,299610809352780439751368302624),(1305,1139516821147566234),(1306,73146911988722182323912850),(1307,8929066404872709161106),(1308,3579082699059637731350),(1309,1425511),(1310,126456051884086),(1311,1425515),(1312,128658296979510),(1313,125359158419650),(1314,2150183021712667094620374800023562),(1315,1441253589946597408),(1316,1121502421899804825),(1317,125359158403266),(1318,13651153631026661310546),(1319,11806479192865622130720),(1320,1139516820744831129),(1321,11806479192865622065184),(1322,8929070911221921120426),(1323,436896997308620825),(1324,10671538209),(1325,1558357077607989274),(1326,129207784317098),(1327,119852807610399),(1328,960671696029296940649682370594),(1329,12953493657),(1330,176478126538784),(1331,10551785325735635533849),(1332,128655074705455),(1333,139104597016749),(1334,106115422945453),(1335,1058471271456252098),(1336,138553901154351),(1337,1026941125121294490),(1338,1139544861982597307),(1339,102815948292142),(1340,1414215499172503594),(1341,1049465718582927530),(1342,1049435481946013865),(1343,139104060407995),(1344,329431550906375587449425897025201423261728),(1345,1058473469405429935),(1346,1058449279075868826),(1347,15906234538),(1348,15502876726),(1349,11585037204685372932122),(1350,15637799078),(1351,1035927981598785670),(1352,8671005642625087791238),(1353,3911052058432072990726),(1354,106115221594271),(1355,109413152407687),(1356,12953444518),(1357,819708464468508697),(1358,109413622153383),(1359,130305752514731),(1360,1040428282691272873),(1361,103366643761299),(1362,11745443879),(1363,9335079442422691283098),(1364,15237406969485557424159),(1365,133056612319346),(1366,91819959640199),(1367,684599924280991799),(1368,19647073926779507122053142),(1369,873796744135131270),(1370,128657491804298),(1371,120406858768467),(1372,8633913996643820191879),(1373,873794544776331398),(1374,7932933217693541458059),(1375,118208238706835),(1376,824246153117777944),(1377,129207784661162),(1378,111829918476942290041921591),(1379,11437499272096421175334),(1380,11745435783),(1381,106115490054190),(1382,824246153117778006),(1383,963870386017198219),(1384,1089992620221554834),(1385,9335147001365508145306),(1386,12617969311018801094687),(1387,12886196257),(1388,129207784300717),(1389,11031450212346624032774),(1390,1089970077414260850),(1391,1026926829993599151),(1392,1058471271456063642),(1393,986391134678106271),(1394,986376289995923603),(1395,7158129430350789689478),(1396,8412526042313250930856),(1397,284755528881373903497283764250),(1398,58337312417002146078392416),(1399,810742502202261534),(1400,864790096045736000),(1401,1135035764528513196),(1402,102815008759955),(1403,11745468582),(1404,36574286124867380446691360),(1405,864791740279365696),(1406,102816082665626),(1407,102816753819818),(1408,76473487157030168680571050),(1409,995415378779332754),(1410,1139547060603052205),(1411,101716638163113),(1412,12416573609),(1413,716157561896435770),(1414,9150566928848098377817),(1415,139103993397424),(1416,37782510941183411468107802),(1417,986391685037899935),(1418,118209782210714),(1419,1139547611231781052),(1420,31738066224959517207355398),(1421,96768768680071),(1422,127005338452103),(1423,74960522106096258035064984),(1424,1058470170803527855),(1425,1058448728514551943),(1426,1121502421899878560),(1427,127005405601927),(1428,96768768532615),(1429,810745251451093022),(1430,129757942849705),(1431,1139516821147680944),(1432,136905037242544),(1433,103915661418669),(1434,139104597401788),(1435,128653464494110),(1436,1139547611365933250),(1437,1139516821147680937),(1438,9335174003719671251113),(1439,139104597385436),(1440,120960977617083),(1441,777520038599202472565867233302),(1442,106114617548970),(1443,9150548930945954291766),(1444,117657945710681),(1445,136349643120727),(1446,136902151200921),(1447,5829855740962542395422),(1448,136353804386393),(1449,1053959970750283865),(1450,1089954680358510679),(1451,128658297012282),(1452,129205569708205),(1453,869298643206914078),(1454,127004197142558),(1455,128104917229737),(1456,1135044010999939241),(1457,91819019944070),(1458,58639839069350577686372486),(1459,716156463526002742),(1460,1139545411201548469),(1461,125359024062618),(1462,13624508557),(1463,2214846489),(1464,74962108706231131907154087),(1465,9150648035428604969135),(1466,8634112174271495225478),(1467,1035945573516140678),(1468,828762948696850455),(1469,7158160955549053804682),(1470,12987052816778924843040),(1471,8080588237275466612874),(1472,68915929865478614002499718),(1473,1116991675178483832),(1474,129208053055627),(1475,103371201321300480420937750),(1476,9298249001915302977622),(1477,8670960612126774755392),(1478,129207784521905),(1479,129205569806511),(1480,12550791341),(1481,106115221545021),(1482,8633923006042299809964),(1483,1139539913106530491),(1484,16980345005),(1485,13651113095330339184727),(1486,1139547061408465069),(1487,136347495292959),(1488,76171477310752275358351477),(1489,124806650757288),(1490,8412557571358597644442),(1491,1026919682631073959),(1492,9150404784419448447030),(1493,1121502422705234089),(1494,127005405601961),(1495,120960977551547),(1496,133056142327975),(1497,100617126535303),(1498,1544798451580682290),(1499,100617126535337),(1500,309521584070576447957808676896),(1501,1040437628540108969),(1502,11437499272096421175318),(1503,1139513522210095258),(1504,128655745876015),(1505,711652309847171095),(1506,1053941280395296874),(1507,1026919682631098536),(1508,1053941280395296871),(1509,15705358383),(1510,15705358510),(1511,136354877866031),(1512,3039519),(1513,128658297274458),(1514,810744701695393960),(1515,309519770017737215563647942678),(1516,58337017233056070312927263),(1517,126458199195695),(1518,126454038126616),(1519,126458467663919),(1520,133056342933551),(1521,98967590600800),(1522,10671562899),(1523,1035926881885814886),(1524,9150620988537844391975),(1525,1089957978893049873),(1526,136350046027823),(1527,11437373169657520111647),(1528,129205167055017),(1529,1058448729051619463),(1530,963869288183488598),(1531,139104462839981),(1532,7932973744041330139274),(1533,15435825199),(1534,87971601784979),(1535,133048557756447),(1536,393702715667657787947958591520),(1537,11812552750),(1538,11409891374),(1539,117659421990998),(1540,117658348077103),(1541,122408351372412926619615298),(1542,7895927126909040771158),(1543,1139547061072363626),(1544,123315045737123898500644930),(1545,1058470171944239243),(1546,846779546430816403),(1547,963873134997454934),(1548,139104126582800),(1549,1414224301640867890),(1550,117658415734870),(1551,64684025391519459930357846),(1552,8634116660276319305863),(1553,235851754471456),(1554,173179591688224),(1555,139102986395821),(1556,128657222680662),(1557,96723215973921764250345504),(1558,16308330582),(1559,86869069840414),(1560,8966081495708430155833),(1561,37782289463144991374442527),(1562,10671538203),(1563,10670530583),(1564,36574286124865179208646681),(1565,5030567465986074187789208274599961),(1566,139103993299132),(1567,139103993299061),(1568,170980568399904),(1569,240186664156269352916145717279),(1570,981886983952621703),(1571,6863008500583537827867),(1572,9335043392731595620505),(1573,139103992979549),(1574,102814740168800),(1575,126454440779806),(1576,864774697848930337),(1577,113643491624268673533354039),(1578,7896057746693142413398),(1579,74960116241692341310070841),(1580,111829881506892948957519927),(1581,1135035764528619696),(1582,9298212975316300472413),(1583,126456722620463),(1584,127556302250144),(1585,1026919682966642856),(1586,1067478468093370536),(1587,15703859231),(1588,1139535513248047272),(1589,8671001163215454716076),(1590,86742604520875811462660118),(1591,15704973359),(1592,864774697848676383),(1593,864778000075071521),(1594,83566038081560),(1595,981883686357368922),(1596,1139539913844727977),(1597,9150566947541339070491),(1598,9150422813660022513722),(1599,76472970675220451356410024),(1600,963853889651261473),(1601,98967590600720),(1602,9298275989428407902297),(1603,9298122867041077305433),(1604,29319808829425377574379542),(1605,106115221545133),(1606,8486186877131357364311),(1607,9298140881437774815265),(1608,8670987648568281907338),(1609,837753100084658209),(1610,981890834323800154),(1611,9335110971466762797228),(1612,284753715345052498618726211606),(1613,9298140900131283918875),(1614,86446239720557494717898774),(1615,9298212982467824287913),(1616,1135035764461543593),(1617,128653061382168),(1618,71032730740514567887077510),(1619,41875590779867242140303082551891058720),(1620,7896044216647773003834),(1621,1035945572442398854),(1622,188030850195478),(1623,7121235942205115662496),(1624,1414224295265525810),(1625,1414234198319259698),(1626,9150548929847785488473),(1627,129207313866835),(1628,1117010367815032890),(1629,869295894897696928),(1630,1053944579131260967),(1631,896269657999400985),(1632,8412557569709665771688),(1633,8670811988390866796691),(1634,129207382007955),(1635,37783211944481459865616416),(1636,105565600014422),(1637,7084387494448593641561),(1638,96217066455174),(1639,58639839069354975732777094),(1640,190771777699872),(1641,29319808829438024776679450),(1642,4665484087679292375581851732148250),(1643,139102919475354),(1644,8486367051903113371681),(1645,76471716269599640574312582),(1646,87971601801363),(1647,128658297061440),(1648,34760196396652087829258272),(1649,569518311428350442466978832416),(1650,5111781309110353233405274670563495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577098,get4 s2577098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec26284510f79 0x17bc43e88d70902 0x137c1bd84230bda 0xdfc4bb8aab081a) (w 0x339e1e9837e8903 0xc6466d44818902 0x338c2b981630902 0xc6628585111502)) (q (w 0x1bd618c86f50f21 0x2f4a540c0ab0501 0x338c2b986f502c6 0x2e1218cc50b0632) (w 0x134a37acbcd0a22 0x338e1e98cdb9366 0x274075889519a5 0x12b436c86a90146))) (q (q (w 0x3ac66a403d807a 0xf4669c6a7112b 0x102c67180930266 0x2d5c5558ce106f6) (w 0x164201ec27d07a6 0x144401e4591852a 0x125201ec319053e 0x12560e88367150e)) (q (w 0x142c2b986f5007a 0x1bd62588732807b 0x329a5dbc22d176d 0x7ac5ce4ca787a6) (w 0x331a670cc971276 0x1f0c671c4df05c2 0x33846538cc899d3 0xa7c18c80210ae6)))) (q (q (q (w 0x33262858bcd08f6 0x12b449488950d51 0xf444b8b5707a6 0xc6414f827d06f6) (w 0x33ac4948cd299d7 0x2d5c555889706f6 0xa7c13e83d3007a 0x338c3bb4cd38632)) (q (w 0x338e35f86bb0bf6 0x1f842bd844b0a31 0x108c2f685f110fa 0x1cdc39d84df081a) (w 0x1312675c3d30e66 0x17b407588d711fa 0x24da676c4231386 0x11446768895912a))) (q (q (w 0x22542114ced86f6 0x33b42bd887d0bda 0x33ac1e98ce31252 0xa7c13e837b007a) (w 0x33a43a548958632 0x9f467583d3112a 0x2a4a44ac319053e 0x28c4f2853906de)) (q (w 0x2024429888b0fb6 0x17dc2f685ef0d56 0x103417084231252 0x22543a786dd0f9a) (w 0xf4c671806119d6 0xf413e8cd308f6 0x158a44ac29f0632 0xeac2038a13176e))))) (q (q (q (q (w 0x12441ad873706f6 0x4a549c5730946 0x33a65098875176e 0x24a442989e50d55) (w 0x108c1d585ed06f6 0x5845498ce9080e 0x24ec248835b0666 0x334c44a8b050946)) (q (w 0xc6414f827d07a6 0x14442b98cc9007a 0x22565e48be6807b 0x2f4a01ec50b0079) (w 0x842b986cd092a 0x6341074a9397be 0x12942174bc9845a 0x8fc5db80ca894b))) (q (q (w 0xe8401c80dc9993 0xa0403f818d071e 0x19f405580831992 0xb841228283052e) (w 0x1cac3c787430f32 0x1fe13e83d30f2a 0x8fc16282db075d 0xa8454040ab846a)) (q (w 0x83418a82970cfa 0x2edc00988c50432 0x17dc2dc855f0156 0x24ec20381bf0846) (w 0x129403f8ce90946 0x2f7c0108a9317a6 0xa7c3a1827d07a6 0xc6401e872b0f1e)))) (q (q (q (w 0xf628585110ae6 0x1fe49d81eb192d 0x8fe029800d13e1 0x2bc218cc805199d) (w 0xa7c66f438f976e 0x2a061b489f0900b 0x3bc549ccc302c6 0x15cc01e88050a22)) (q (w 0x27c2077c29f0e96 0x3392402c00d06ca 0xa0c0e38281031a 0x91c03b824505b2) (w 0x3bc1ff88971556 0xf44bd831905b6 0x28bc26f8aaa831b 0xc6416d818d080e))) (q (q (w 0x20144bb803d12f6 0xb5a0c6c03d179a 0x8fe4bd8ccf047e 0x12f2540c00d1501) (w 0xa040ce81b313be 0xffc2008077091a 0x9145178283080e 0x2f8412382d909be)) (q (w 0x2a045388021122e 0x2a4c010823f05b6 0x3bc01e8573031a 0x2aac5dc897681df) (w 0x3be28880ee831b 0x3bc1e9851106fd 0x14441e98bda833b 0x304a077c0ef0042)))))) (q (q (q (q (q (w 0x6740778163039e 0x2f32077c03d0ae6 0x3bc2b9803d0712 0x86421f8952833b) (w 0x8fe16d840710be 0x225c123c3870681 0x8fc1ff88750713 0x1444549838f100a)) (q (w 0x25ec18c82f50ae6 0xa7c077819d160a 0x14445498ce7007a 0x3be2b9803d033a) (w 0x15cc1b18b8512e5 0xe2c1b48916833b 0x2ee211fc3ff0802 0x1efc3e1831985c2))) (q (q (w 0x8fc20384b10e66 0x1bb40108bcd033a 0x332c14f803d01de 0x19320cec29f01de) (w 0x1244200849b080e 0x137c66f823f86c6 0x15cc3a78afb0ea6 0xd941238610871f)) (q (w 0xe22123c4ad0f5e 0x91c3d5838986ca 0x63420383ff0802 0x25dc4bd8b5705c2) (w 0x8fe26f823e831b 0x126c2038a2d118d 0xd8c24a84910802 0x15cc11f873705c2)))) (q (q (q (w 0x2b8211fc38f031a 0x25ec0c6823f0f76 0xf4077819d071e 0x3bc14f8ccb053e) (w 0x636133899c81df 0x6764a28a1303e9 0x21d4200897b0711 0x3bc1ff819d07fe)) (q (w 0xf4077841b007a 0x12045e9403d8a16 0x338c36640ef8a22 0x7d607d8896833b) (w 0x3be01e80ef01fe 0x210411fc37b1621 0x3e436685fb0eee 0x91e2b9893101c2))) (q (q (w 0x144412383d3182d 0xf4080803d01de 0x14445c280ee848f 0xe3e653827c8713) (w 0x8fe3a7823f0ea5 0xb2414a81dd1041 0x16e42af8311058e 0x2ee421d84e50bee)) (q (w 0xb842068cc70846 0xdec66a44818dfa 0x8fc24087cd0c9b 0x9f403080e119d6) (w 0x8344558b70847f 0x14640ee846c8903 0x157c3f08a530592 0x14d4320863d0b72))))) (q (q (q (q (w 0xa0424084930936 0xa0c14984150826 0x137c1708869145e 0x1e443ca87990e56) (w 0x1d0c3ac86cb0f1e 0x9c41c78021047e 0x3bc23d857301c2 0xe240ce807300f2)) (q (w 0x144401e829f048e 0x676123829f1996 0xd8c11fc8631949 0xb8426f8a2f080e) (w 0x1aec2fd87770d7e 0x15cc49880fb0ae6 0x3bc123819d1996 0x225a077c03d053e))) (q (q (w 0x5820cec03d01fa 0x24ec49884910666 0x15cc01e819d0946 0x67601e80f901de) (w 0x1a9a123c511121d 0x19345554389966e 0x332c070827d17a6 0x144401e829f033a)) (q (w 0x31dc2e38280871f 0x214c46283f1041a 0x101c21185ed176e 0x1e40398ce907a6) (w 0xccc288816104fa 0x24c4248842f06b6 0xe3c251893b19c2 0x15cc01e80e1053e)))) (q (q (q (w 0x7d203cc19d01de 0x144403c803d1956 0xccc07d8160833b 0x128c49d89310922) (w 0x15cc0778079033a 0x191201ec50b007a 0x4c203cc149028e 0x4d435f81470162)) (q (w 0x4d466e80f3024a 0x3be66b87528163 0xa7c01e859515ad 0x6740588ad6833b) (w 0x1d2201ec03d053e 0x1c0a058c6a50282 0x2e143e3419d807a 0x1f042fe8b15095a))) (q (q (w 0x268a0fac929007a 0xdec52d438f892a 0x1f02209c787121e 0x6742b985fd071e) (w 0x268a1c7c50b007a 0x179c209442f82c6 0xf54412441381d6 0xc444e181e5034e)) (q (w 0x10345298a230a72 0x1ab4075814105c2 0x26ac2e38b788a33 0x12041ad8b830156) (w 0x12445db8407037e 0x1f3c6078ce91276 0x12b43e384a50a32 0x104c2db85ab0c7e))))))) (q (q (q (q (q (q (w 0x1e1c1bd842f0e72 0x5043e087b704e2 0xa7c3a881f50d5a 0x15cc0ce838f001a) (w 0x144401e87970f96 0x2f409940ab8a16 0x25cc1a68572833b 0x7d60028363126a)) (q (w 0x85410b81b51981 0x10f40bc8c6a871f 0x3408789f08827 0x10be0848898821f) (w 0x43a240c8e10a69 0x2f0c304451986ca 0x18f63fa8bbc8c13 0x2a7203ac0750265))) (q (q (w 0x18fe48981db02e2 0x2952326c1cd151d 0xcbc371470389fe 0x1eee170862c8dc7) (w 0x82402c9870e11 0x3ac1f748259226 0x22663ed85e310bf 0x191c33f8b6f0d41)) (q (w 0x231e5ec8be29157 0x1972470c6df0d7d 0x1e603c867f0286 0x50e147818304f1) (w 0x15ae0a0856b13c9 0x2792494c2af1975 0x49a4c3c1411382 0xa4c2a8487390e6)))) (q (q (q (w 0x1e46288744933b 0x270649083149357 0x277e12181c70195 0x9b24f8c171193d) (w 0x277c16a426d91ee 0x3e457349df85ae 0x245c04a2d81fa 0x3e40b082d2945f)) (q (w 0x9b647b826d103e 0x58252dc1510575 0x135c18a4a81839a 0x2b9e10c8ab09527) (w 0x24b6163892d0b59 0x167418a821104f1 0x16c38042118b72 0x1a4a57dc6650d56))) (q (q (w 0x8204bc0970c12 0x2c4621f8609845e 0x2ba243cc879077d 0x2952158c2b10556) (w 0x2cde59782f10556 0x2cdc15588931981 0xaae59782f1167a 0x22ea0fcc1c703f1)) (q (w 0x4045d24b3783a2 0xe6403688f4967b 0x23d653288d08733 0x17ea5b7c1350dbd) (w 0x19925b8c0af0152 0x2dbc5b88687028a 0xabc1548adc96df 0x2e0609f866496f3))))) (q (q (q (q (w 0x1aaa5b7cb6f0d56 0x2dbc09a8b810262 0x41c4fd4b6f8f46 0x2e065b8813093f7) (w 0x2b725d2c28d0e39 0x141414f4bb78542 0x2f0e0d086da853f 0xb625edc4d30e85)) (q (w 0x73413f4bdf80e6 0x2bf44b4800e84ff 0x22b41f64be1839a 0x22241de4c0f8bb2) (w 0x2fc05d86be9113 0x3146256879e9827 0x1512635c37b07e5 0x7543564c7784d2))) (q (q (w 0x32961168020993f 0x28ba2f1c5e307e5 0x171c5e34ca79056 0xd04278852d036a) (w 0x7a60f484bb0972 0x76c5bbc00516ed 0x2dde5bb81d89977 0x286a660caff14a9)) (q (w 0x18ea661c52d096a 0xab42964cc990b2 0x333e10b80209997 0x43e0ec8053021d) (w 0xea626d86150751 0x334e33a80990e11 0x79e0f381e10591 0x9ea402c9211009)))) (q (q (q (w 0x200c3b54cd5846e 0x338e5838ae899bb 0x14b2087c10f03ad 0x24ec44b41d7967e) (w 0x4c0078009178e 0x8545e64b3f9746 0x339e1098bcc99cb 0x3372674c9530a89)) (q (w 0x128c44b4ceb895a 0x54675c76719d6 0x1e82676c00b0022 0x33c63cf8cef895a) (w 0x2f1421f8bc71275 0x2f9c18984ad0432 0x15cc16d830915e2 0x2b5c21285f70b72))) (q (q (w 0x24ec6774cf389fe 0x33cc5f1879f03d6 0x33be28084ff0ae6 0xd0450c84f10a89) (w 0x33b4677889319e7 0x2c245e64cef8a02 0x14b40da8b0f19eb 0x5d41a084f108ee)) (q (w 0x33be2808cef19da 0x33bc0bd830719e5 0x2ce2677c50119da 0x33d415b4b398886) (w 0xade1348407128a 0xadc15a83091129 0x75c1348407128a 0x101c6768b390a8a)))))) (q (q (q (q (q (w 0xad62808cef0a0a 0xb6c0a4821910a1 0x224c32f843f080e 0xade3a488750f3a) (w 0x11de23b8b2d0a59 0x11dc15b8307167d 0x339a23bc53f0a7a 0x7c427f85731276)) (q (w 0x2b3a23bc47703d6 0x32ac099812f01ae 0x12e450d40d7800a 0x24ec5e683310426) (w 0x11dc27f8573056e 0x128c4018a1a8a7b 0x6bc54e8ab48a7f 0x7a4661821501ae))) (q (q (w 0xcc42818b3912a6 0x2dda06bc53f0a0a 0xcc459c8a6b0a06 0x11dc29e853f01ae) (w 0xcc459c40d7856e 0x12e467141e98a8a 0x9a429285410952 0x75e1988b3903ae)) (q (w 0x128c4018b391289 0x7a40eb80211796 0x140415a82b701ae 0x75e0e78a9281af) (w 0x7120f4c93d0595 0x1241b683610b9e 0xb1c42f83f303be 0x187c2af85e70596)))) (q (q (q (w 0x77e07584cb0c42 0x85a15bc1c9042d 0x821b0c49308c2 0xbcc169436d83ae) (w 0x1dea23bcbf5039e 0xd8c2024525884a 0x116450886c88a7b 0x73c5fa820f1542)) (q (w 0x150660b8c1488b3 0x2f9460645cf9082 0x196409f869d026a 0x1a7440a877b1902) (w 0x4d43bd8c81027e 0xa7c00f48518cb2 0x1034211427d84fa 0x284658d8020927b))) (q (q (w 0x315254ec2af13ad 0x73c1bf4b1b85ee 0x2ce60e38b44965b 0x2eb212bc2570aa5) (w 0x15022a9c6c917ea 0x12a42a982f5000e 0x8d40e682d28a83 0x5fc0cd88231082)) (q (w 0x119c25b8214967f 0x85c0e68841069a 0x154c17a8541167e 0x2da42a145418952) (w 0x71c2a982f5167f 0x21942a0877f0eae 0x214414683150b62 0xbd44dc8542968b))))) (q (q (q (q (w 0x2ddc580855296ef 0x219400f8541168a 0x214414683150b62 0x73c49d45418e1e) (w 0x2d142a0837e968b 0x4544c14541803e 0xdfc2a988ed04d6 0x30361788323063e)) (q (w 0x15043a08bf7045e 0x30322a0c01f168a 0x86400f8b4517ee 0x11941ba4c0d8a82) (w 0x15141fcc3f9042a 0x154c17a88ed04d6 0xae600f8b450572 0x90427b808904dd))) (q (q (w 0xd04254855305ea 0x66c22d8841097a 0x854461877f0eae 0x86400f85150572) (w 0x25d2044cc0d0a82 0x2241bf426f8352 0x1e1a044c01f168a 0x7c5a280890b0e)) (q (w 0xae622289008113 0x250225bc4b70425 0x13de0e784930972 0x23dc2e74541803e) (w 0x8b458e85539636 0x161e109801f17ea 0x11a4233834d0aa5 0xc542da87e10a36)))) (q (q (q (w 0x8bc1068741110a 0x7c10c8bf5045a 0x8522a9c51510a2 0x178410a445b88b6) (w 0x116c57945cf956a 0x161c2a9801f038e 0x22415c8b890a82 0x15060e78a5c8113)) (q (w 0x2cb4109455386fe 0x226044801f0aa6 0x221418a861908ed 0x214410c822f0e82) (w 0x2e24109801f0852 0x15cc28087870f0a 0x7c0448433039e 0x11dc2518b7688ef))) (q (q (w 0x10cc2b98459039e 0x2952044c01f0112 0x128c00f8b7705f6 0x1d5c50d44598866) (w 0xeba23bc4a30efe 0x15cc0b984a30a02 0x11da1d7c2fb0866 0xebc00f86c905ea)) (q (w 0x10cc00f84590396 0x298c61d867a875f 0x2e2428a88510ef6 0x15cc222870f1202) (w 0x18343644459875e 0x116452a81cb0916 0xbbc00f84330ae6 0x30746044459803e)))))))) (q (q (q (q (q (q (q (w 0x21443bd87ed1692 0x1c3c14680890de6 0xebc5c484590e82 0x16d215cc5730572) (w 0x2ebc3bc43af914e 0x271a22cc407081a 0x23fc29944779486 0x22437984b10936)) (q (w 0x10942f7888b0f12 0x119a2a9c77b10a2 0x21043648475032a 0x19ea043c0870122) (w 0x217447d874102a2 0x46c28087871712 0xfc45b680e1010e 0xd6c1b383730396))) (q (q (w 0x1f842a984910926 0x17b42f885b910a6 0x1de420684250bee 0xae4387885108ee) (w 0x1dec32c87570682 0x14fc3c484b10f02 0x12bc3c1801f0efe 0x6b2043c0890de6)) (q (w 0x11d420684670aa6 0x1de417d8b1b0f12 0xae400f836306e6 0x1e0c25887810ef6) (w 0x21c04486f3095e 0x154c22c8788810f 0x1e0c04384910946 0x1bcc00f877b095e)))) (q (q (q (w 0x190a043c2b90112 0x128c32540898946 0x6562e38aff11da 0xbc41198b07063d) (w 0x6ec5878783180e 0xbc43648233063e 0x141c46241ad803e 0x21c0b884a90462)) (q (w 0x92c1fb42b982be 0x13c25181d90752 0x15fc5df8a751306 0xae40d6824309da) (w 0x21c3ab815f05e2 0xfdc1d441ad803e 0x92c0b9824313be 0x84c0e68c1e82e7))) (q (q (w 0x128c0b986c917ea 0x1d5c2a285430496 0x1dfc1a041738efe 0x5cc125c75709d6) (w 0x21c27f801f010e 0x2514283837e82e7 0x101c29242b9810e 0x16dc42282b907ef)) (q (w 0x214427f88850622 0xb6c0d68741010e 0x12f41d783108573 0x13a429d8787110a) (w 0xbd45fa82b909ba 0x214400f817305b6 0x5ce0d68741010e 0x19643bd884910b9))))) (q (q (q (q (w 0xae64288547080e 0x150a125c24b010d 0xfda044c6f30112 0x251432143af90a2) (w 0x16dc42286f3075e 0x214404482db0622 0x92c61881ad0e82 0x2260b981ad010e)) (q (w 0x2c5c37982b90f0d 0x22417c84a91722 0x1d0400f80870e1e 0x12c44754089835a) (w 0x6b604384bf02e7 0x7a125cc2d010d 0x8b453e42b99636 0x92c3c181cf0572))) (q (q (w 0x92e00f81ad0042 0x84c0e7850708f1 0x21c0d680211722 0x6e415cc01f0112) (w 0xae423a87810b7a 0x30a215cc08709fe 0x2fd412182d3039e 0x92c15c81ad0042)) (q (w 0x92e00f8087097e 0x2fd215cc507010d 0xb4a17cc01f05e6 0x90c15c82f9165a) (w 0x21e00f808717ea 0x21e04381ad0de5 0x250415cc84d0425 0x1bcc04380890496)))) (q (q (q (w 0x229200fc01f035a 0xbcc57440878552 0xf442e2408985ee 0x140438f41ad879e) (w 0x1c3438b8a428497 0x25f40148ab285f3 0x6d463143af9016 0x1c6a1fbc3230642)) (q (w 0x18e435b4459895a 0x11de28480bf0176 0x73431c85070ffd 0x2dd427e891e89d3) (w 0x149628384ff0752 0x4cc27483af1481 0x4ba29dc70d0dd2 0x86418b45538232))) (q (q (w 0x11942ef82150b72 0x247c3888ab509a6 0x14045a388050aa6 0x1dc292871d0a76) (w 0x1adc55982db0e12 0x53400f83af16ce 0x11dc2748b65026a 0x1ba4099812f0126)) (q (w 0x10cc23343178e1a 0x12ec51e84658a0e 0x4cc38683af0e36 0x16dc422881a88ef) (w 0x1c2409a871f1382 0x14ee1ea8cda8a4b 0x149427f871d0e26 0x864338801f026a)))))) (q (q (q (q (q (w 0x244c49a814d0e22 0x2bc0158b2908ee 0x4bc4c58093017e 0x119a23bc0050266) (w 0x286450945258976 0x1e46538a250e42 0x2ad40e78707045a 0x384002870d0e2e)) (q (w 0x2ca410c8477015e 0xac0148217037e 0x42c5bf45538e12 0x161c11785528b0f) (w 0xa40158b2906ea 0x1c822a9c477000a 0x19c454d86fd187a 0x44c0a587130e12))) (q (q (w 0x11dc3888115029a 0x8642a98131026a 0x3dc4058707042a 0x14fc390458788ee) (w 0x109c2f68853137e 0x52c38986711536 0x24d41ad87110226 0x1c5c2c3802d06ea)) (q (w 0x4c409a847701c2 0x66c51e45538aa6 0x154c38d80051226 0x2ad41a68a3c8b0f) (w 0x154c38d85870216 0x2a3a23bc00508ee 0x52c1e445539172 0x340278133025e)))) (q (q (q (w 0x11dc18b85530c7e 0xdac17c889a862f 0xdd402982f98d6e 0x2b3a2c3c477062e) (w 0x138409985bd8296 0x2a3c28682f900a2 0x11dc18b83750b0e 0x85c2308a5c85f3)) (q (w 0xbe423b8213151e 0x118623b88c8862f 0x1c7c402844b0a3d 0x141c27f87e10e32) (w 0x109c4da871d0be2 0x1c440a686710a76 0x282457081350126 0x2d9c05d801f0e26))) (q (q (w 0x1c5c2308133025e 0xc5c0e886b70e1a 0x1c8217cc47705f2 0x88c4ce43179426) (w 0x118618983110442 0x303a23bc37b1059 0x1c8a2c3c57b06f6 0x1d122e2c739051a)) (q (w 0x74c51a45e198e2 0x141c62841d393f6 0x13f41ff46198f42 0x13fc26884cf05aa) (w 0x233453d84bc899f 0x7c43d08c5109fb 0x820fbc1eb03ee 0x1e8427e84af12c6))))) (q (q (q (q (w 0xc7c52d832289fb 0x5c40bb82e10e8a 0x131a31fc50f0a02 0x169430e86370492) (w 0x8dc31f82c50b52 0x137c46681f90e5a 0x7b44bc882f0f4e 0x1c4c27e81bf03de)) (q (w 0x5dc280850f0f4a 0x7dc3d086190f46 0x23320fbc7a118a2 0xb120fbc1f70452) (w 0x7e62d3888b0786 0x2ef2124c2131199 0x122c2bf43c390e2 0x133426c861314ea))) (q (q (w 0xd7406b448b8a0e 0x1cdc04c853a899b 0x1366395872d0ce6 0x5a227ec50d0f09) (w 0x14043e5457f85ba 0x13f231fc28d0c33 0x16fc1a04643814a 0x11f61b1847c8b7f)) (q (w 0x192e2b9893b1555 0x1966118823315b9 0xc840da826b15b9 0x23b41fb467b8646) (w 0xbec16b814d13c2 0x17d424946e981ea 0x1c3e35989b68de7 0x1b5a3abc21913a9)))) (q (q (q (w 0x8a406546d785f6 0x1dee5da83ba8ef3 0x1a0a3bfc1150a8d 0x1e26353879f0276) (w 0x19fc35081390bc1 0x213c29b45e198e6 0x2f6c3a047ff8626 0x20b649b86a09037)) (q (w 0xbaa058c0b10f39 0x73c249482f887e 0x2136117898e9083 0x2262427c14f0649) (w 0x2f1a42ec37b081a 0xef2438c1af11da 0xc7a442c3d50132 0xbac453c1c70562))) (q (q (w 0x2ca45b148b98426 0xd1a47fc2151186 0x2e122e4c58f0b92 0xcc40608b7b166e) (w 0x25d60028caa92c7 0x4c24bcc4c30a6d 0x194c56b81451582 0x2eb24cec135000a)) (q (w 0x5dc58049c7845a 0x2826085819c93f7 0xa0251ac383154d 0x64e05a8193054e) (w 0x3192176c2ed0265 0xddc5544a3d8882 0x35e0af80d694b7 0x1c3a53dc00b19d5))))))) (q (q (q (q (q (q (w 0x1414381470f85de 0xcfe19f8a348e07 0x28ba50dc8931435 0x564522417d82fa) (w 0x9be21b826e82b3 0x13320cac1770329 0xcb41cc44cd82be 0x28be0838be08733)) (q (w 0x29ea0e9c00d03a5 0x145401e4a358022 0x11f6008847c807b 0x291615782a90011) (w 0x300a267c4cf09b5 0xcdc26d4a7b8432 0x250c1dd43a98752 0x260c245807a9287))) (q (q (w 0x2be203dc2f105aa 0x2524349448b87a6 0x29f610d826e9293 0x260a1a3c44f068d) (w 0x5441fb444f89ba 0x7bc4624aa794c6 0xbc44498c7e9553 0x101c3ad840095ff)) (q (w 0x103433e475b87d2 0x109c21283d5190e 0x6e45874b01876a 0x19f404a8710960f) (w 0x2c6e0a88882962f 0x21ca596c3df15f1 0x9540354b37812a 0x2d164a486ac84ab)))) (q (q (q (w 0x293a2e2c5c50e0d 0x13b423f4b47851a 0x1de6116877888ff 0x2b462008ad10809) (w 0x1fda5b3ca631155 0x170430147f785c2 0x124451e84988b83 0x28f630288e08c07)) (q (w 0x2dfe08481050d7d 0xdac02988bb0b79 0x1d422dec3e90042 0xef45c4c3d30a02) (w 0x21f42de83750686 0x4d420684250bda 0x9e22dec7410126 0x201420c8b41197a))) (q (q (w 0x23741d686be8833 0xeb42808418875b 0xd941bb8b7b0e12 0x167443e83750776) (w 0x26d42fb85ed0686 0x16f43a18b89084e 0x337c1a0850d0e82 0x1d2439f81330126)) (q (w 0xeb609a847b0042 0x10661ea89b30b95 0xdd425c83f514fd 0xac59489130ea6) (w 0x7ec099898b075a 0x251c35f87450e9a 0xfec1fe89128b7b 0x251c35f85bd0216))))) (q (q (q (q (w 0x1d141d680ee87fb 0x7ec097853d0e9a 0x24d448940ef81ee 0xff21d6c0290056) (w 0x1afc099802b126a 0x15ca1fec0ef128e 0x12e41a08491070a 0xd3401682151226)) (q (w 0x42407783fb06ea 0x1d2439f810b16fe 0xff41b28a7281df 0x3be3a4873f01de) (w 0x42c5bf81090759 0x3be077812f0262 0x8dc1f988570595 0x115448643ad86f6))) (q (q (w 0x5144da83fd8896 0x1d441ec86530e8a 0x1d3c283874b09fe 0x1d040df8723075a) (w 0x2fc33a82171016 0xd6c35f80af0052 0x3bc3a1837509c2 0x24c09780e1101e)) (q (w 0x16f609889630e12 0x265454784630931 0xac35f8051009e 0x4bc40789630b7a) (w 0x267451e44638262 0x16f63a28ad7026a 0xb2c17082370f99 0x83429248dd8592)))) (q (q (q (w 0x2a0c25c8361091e 0x2e321b0c9d906ea 0x294353437386e6 0x61c667499d8e32) (w 0x24a456b4a3d82fe 0x7942a84a7f826a 0xc440d385391446 0x7740ac4a238626)) (q (w 0x2a0e16382c5008a 0x1b0253fca7f1155 0x143400f4b4186f6 0x2e26281801e96ff) (w 0x169c5de88bf12dd 0x22fe2b785990ada 0x2e3614f8305132d 0x2ebe33e828b0e85))) (q (q (w 0x27525dacc470e21 0x2a940104bbf845a 0x31da5edc1bf154b 0x5243334be184d6) (w 0x90c1fb4bf58f4a 0xeea1fbc2d505ae 0x20fe43e8865107e 0x1a820c0c41d0301)) (q (w 0x9e220ec713139e 0xa6424c4c078416 0xd3e1a782c89813 0x303609680f10d7d) (w 0x2b12607cae10e85 0x290c4004c1789be 0x3ac1f94801870a 0xd6c614c37b183f)))))) (q (q (q (q (q (w 0x2f0614f8bc0985b 0x1afc5e08ab90041 0x67434b4bc1853e 0x30c614f80e101d6) (w 0xf5466889bf1311 0x44c08a86750e8a 0x27b409981350296 0x85c246835b017a)) (q (w 0xd8c3a18c31032e 0x123614f86bf0e46 0x64c14082a118c5 0xb2c33a8235016a) (w 0x1d24404855f140a 0x1d3a0c9c1bf053e 0x17a41f9837b0a16 0x30c424686970326))) (q (q (w 0x194c1ad83630e86 0x65c10b82150e46 0xa865e0829f0d7e 0x1236203840d1715) (w 0xdec3a884ff0e9d 0x16f4246885f16fa 0xa7c3a48c630e8a 0x194c0c985f7045a)) (q (w 0x65c10b82150e46 0x16f65e0829f0d7e 0xf54246841f0e9d 0x19d43a28c630a16) (w 0xdd41a1814b045a 0x85410b874913da 0xa7c3a186bf032e 0x64c2f485bc883f)))) (q (q (q (w 0x194c3a1841f0d2e 0x65c10a82170e46 0xa845e0829f0d7e 0x24d430a83728327) (w 0x1afc0cb82150326 0x303a0c9cbc1053e 0x1cfc3a480e11862 0x1c8c35f8193053e)) (q (w 0x1bb20c9cbc1053e 0x64c150c50f053e 0x1afc5f982a08327 0x64e14f87410326) (w 0x64c14f850f19bd 0xe3c08088ec8327 0x1f04382879e8543 0x1c143d0441f8d06))) (q (q (w 0x107c25687c70d0a 0xa0405a88191696 0x143c10a8219047a 0x8f60cb850517e6) (w 0x71c11e822d02f9 0xa840cb8215042e 0x1eba150c1971412 0x2fcc28787ab095a)) (q (w 0x107c150837e883f 0x82150cbf30a1e 0x107e0c982a118de 0x313c246c7d10041) (w 0xa84010841f0dee 0x1c0028a090326 0x107e5d980208543 0x1e343d88b9b0ef9))))) (q (q (q (q (w 0x6722dec43b086a 0x843fe819d81ea 0x4d44f68ad68c2b 0x1f7c3cf46ed853e) (w 0x185237bc7810f82 0x8f465a46158a1e 0x21f418a857b0506 0xd0c2fb85ed0b72)) (q (w 0x2ad43768bd31556 0x71c10a8219045a 0x64c2858197042e 0x18545f98005000e) (w 0x2df211ec2a10a1e 0x12b43e387a118ba 0x1bb4287823d0dee 0x674150861517e6))) (q (q (w 0x18545f9850f06fe 0x286c17a8894833b 0x143c0ce800b0972 0x8541168217038e) (w 0x141430a8bf3032e 0x293c3ea87da833b 0x1a9c6198790847b 0x142c12842a194e2)) (q (w 0x1455c42518502 0x1bfe1b386fe8c2b 0x1c1603b80730a79 0x67a326c0050c99) (w 0x6c601281b1007a 0x1b1a3a0c4dd0915 0x1b1e2ef887d0b72 0x16c41db88d71215)))) (q (q (q (w 0x2ec2fe477d92aa 0x3c42fe47d1817e 0x211c527481981e6 0x28bc0e68a26908f) (w 0x51400b489596ca 0x1bee05d80bf0df6 0x1e7a4c4c0f30265 0x14142fe4a05991a)) (q (w 0xbae18e82ea9413 0xc7605f814d0261 0xae2513c14d157d 0x143404b4a2f845e) (w 0x1fa61ef87e89573 0xfa415c88c30b9d 0x229c10945cf8a5e 0x10fc2e78b6105d6))) (q (q (w 0x6ec57442eb8a5e 0x10fc19286791416 0x14bc15c82eb0b9f 0x19fc48687a485d7) (w 0x2aa410948a78e26 0x8bc4e981c29553 0x21b413d49d38386 0x5fc09a80930626)) (q (w 0x21b610b812f0266 0x12b438f88bb0f81 0x1ab410c87c710da 0x6fc4e987510426) (w 0xb0416180e10386 0x1644a741c38e72 0x284c31142c1824e 0x6e446242c3880e))))))))) (q (q (q (q (q (q (q (q (w 0x40c2fd486d961e 0x93c0818074918b 0x12bc3e24075853e 0x1d41308a9493a7) (w 0xd342fd407595f6 0x2e2e5ff8700952b 0x53c43081071701 0x2faa430cb8b0d56)) (q (w 0x2e063808665029a 0x1bc11d80330b91 0x3541dd83bd030a 0x21f413c827709ca) (w 0xa4457c85690b3a 0x108c3e585f70bda 0x1efc5aa80990a02 0xa7c38e84b102e6))) (q (q (w 0xce3d18687057a 0x1f34178867b1669 0x199425780330f8a 0x2e04505870110c2) (w 0xbbc33d89508067 0xcc203840d0f9a 0x2e0450587950f46 0xcc50086468067)) (q (w 0xce43080750f46 0x109a037c10113fd 0x1bc019417396aa 0x31a450d403380ea) (w 0x57c67084a30c1a 0x12bc25887c50f7e 0x1be01987010ede 0xd4c1a385c108e1)))) (q (q (q (w 0x221413c87e9030a 0xf4c04c82910062 0x21f42fb859d0ad2 0xc62068b7d0bda) (w 0x1d653186590649 0x2de428f846918c1 0x1a1c0a780750506 0x2df42f887e10062)) (q (w 0x199428087cb07a6 0x1f3420684b10f7e 0xa7c38e870100de 0x2bec5b787a30f2a) (w 0x12c428687be8063 0xc638080310f0a 0x24d2037c47d1921 0x1ecc037857308be))) (q (q (w 0x1c044e980310066 0x2b944cc85fa8063 0xf4c3e54033902a 0x23d20c2c8eb00eb) (w 0xd1e0a3829707be 0x199425887bf0c32 0x1a1c018874f0e02 0x143c38e44718f46)) (q (w 0x17061ad89be88fb 0x140421380750f09 0x1efc42280758a1a 0x1c0418984b10b6e) (w 0xc43a78b6f0f46 0x274c3d9853e8b93 0x1c0410f85c905b6 0x19943e680310e9e))))) (q (q (q (q (w 0x1cdc0a589c88b93 0x11c4018874f05c2 0xca32ccb8b0d56 0x109420687950296) (w 0x196418985b7108a 0x11c43808665043e 0xc43a78b6f0f46 0xc62e48b8b0d56)) (q (w 0xce5f286df0bf5 0x2c741ba848f0a49 0x11c6593834d0336 0xce0a588150065) (w 0x2ad449e83431111 0x290c48f45c98f2a 0x119232cc76f0f66 0x23fc33dc34d0976))) (q (q (w 0x19644a386eb0bf6 0x3d4018876f075e 0x1f3455986d68cb3 0x196455a85c9069a) (w 0xc43b783af1556 0x2d5407a809316de 0x2dc405f83af8f0a 0x2dc405d83ae8b93)) (q (w 0x22521d7c5c90bf6 0x41c002876f0f66 0x28da1d7c3af0062 0x734006897d04fe) (w 0x2ec4405427f8062 0xc413f893100a2 0x22ec28680cc84ff 0x3400280311556)))) (q (q (q (w 0xebc13f8031039a 0xebe189874e84ff 0x2c742fd8ab317bd 0x1726018876f1556) (w 0xc40e382f315b9 0xbae11782ea8cb3 0x2aac4e3865916c9 0x1cc3b780310b92)) (q (w 0x2aaa2e4c27f0bf6 0xa401584330a4a 0x172432cc0311652 0x2acc039897c8b93) (w 0x9fc2e48b230bf6 0x9fe3d180310ede 0x2b722e4c29104f1 0x1b5e01881c7138e))) (q (q (w 0xc44e3822915b9 0x1c06117874e8dd7 0x71425085890c1d 0x183e04c84fc8943) (w 0xebe10c822f075d 0x2b6a3dfcae10f29 0xb1c0f381c500ce 0x141438e48618592)) (q (w 0x3fc2fd48858f96 0x73c4dc488981f6 0x1dfe089877e912b 0x1e8c47d83df11f1) (w 0xac45bc87cb0d0e 0x1d3c14f88a50e3a 0x17b416482db05c2 0x15bc3e985a70fc2)))))) (q (q (q (q (q (w 0x23d601887b30ada 0x22a447cc63f0e39 0x23fe32181269153 0xaea48fc22f0061) (w 0x322c58d81ef1662 0x1aaa498c29f02ee 0x2b7447f8679029a 0x84c0c8893111ea)) (q (w 0xa7c38e8031042a 0x7245554931923e 0x1a1a4a3c0310426 0x2a9c14186ab166e) (w 0xc43d988a50aea 0x1a1a2bac29f0e3a 0x5340a886ab14ce 0xbf456e81af064a))) (q (q (w 0x854109817f0aea 0x1c74018894711ea 0x15d6498891f053e 0x2cc40cc8ba50f95) (w 0xc40e481ef1556 0x2aac0cc88f88393 0xb444448f58062 0x1ecc47a8ae1126a)) (q (w 0x85429087950ede 0x169442285b10622 0xb8410c82c90b56 0x1e8c2ba874f144a) (w 0x312c21245758062 0x6ce58781b315ba 0x7240d988a91555 0xc418882150426)))) (q (q (q (w 0x7261e984fc8367 0x22264228aab084e 0x222425183051435 0x6cc3a7815f0f96) (w 0xc20d9c8450ede 0x6cc3d143af875e 0x16ac2d285b1075e 0x6ce2ba87cd0592)) (q (w 0x14fc3e581c91555 0x109c1e687b301ae 0x22a642281c98f46 0x1a1c47ac0990f09) (w 0x1aac13c80330a1a 0x66438e88ff0c7e 0x14fc555821502fe 0x72231fc0310f66))) (q (q (w 0x166c31f87d30bda 0x9e231fc2db1152 0x53c0bf86870c1e 0xc8c47f86ab042a) (w 0x2294141829f0e3a 0x1e8c444859b1556 0xc429f815f0f96 0xf4c475460f8f66)) (q (w 0x1f4c2f68889884e 0x1f1425687a30c1e 0x1d3c0af87cb0a7e 0x183e16d87b30c7e) (w 0x1dbc3d984b9167d 0xc4116822915ba 0x6cc16d860f0c7f 0xc20d9c5750f9a))))) (q (q (q (q (w 0xa9c5db45758426 0x2c9c12085fa854f 0xb5c16a8aab0dae 0x183e01888c31282) (w 0x2b7223ec0a508f9 0xf4c30c46d797e2 0x213e117884e8c33 0x2ad2454c2e10f99)) (q (w 0x61247cc37500a6 0x182a0c2c4450a02 0x544494460b88e6 0xa2414a8884923f) (w 0x65c0cc803c910b 0xdd42eb8498832f 0x1d3c47a8ab08baf 0x8bc0bf871d0a1a))) (q (q (w 0xc455582171176 0x26fa45dc21916de 0xd823ecca530fb2 0x1f34325893b08be) (w 0x1c040188b6f0fb2 0x175c1ad83630f2a 0x22ec10c8031042e 0x6cc0df80330d0e)) (q (w 0xc1c31f436196de 0x8b41148add08bf 0x3d4542463f8062 0x8b41148add05e6) (w 0x2a5455a47018062 0x2aac099810b0206 0x1c0613f88a10e02 0x1434019850f159d)))) (q (q (q (w 0x1cdc1b080e10266 0x19642fd8aab0e02 0x1cdc1b080e10266 0x22ec34346598e02) (w 0x196400680a90c56 0x1cdc1b080e10266 0x18fc3e6462b8e02 0x5343a786fd0cb3)) (q (w 0x2dbc29e812f0f2a 0x1cdc1b080e10432 0x1e145aa862b0e02 0x4cc03b80a90176) (w 0x1c0439b836101c2 0x1bc40b987848fb3 0x16dc4ca88450bf6 0xa2c558831502fe))) (q (q (w 0x258c38e814d0e9e 0x4bc04980330d0e 0x38431587d90266 0x864380873706c2) (w 0x31020b9cb6f0062 0xa2c3c2827916aa 0x258c2fd871d0176 0x1a1c5b780931652)) (q (w 0x84c0e8821502fe 0x6ca1b0c03102e6 0x1cdc0df8b6f01c2 0x18ae0188213039e) (w 0x4bc0a683610e9d 0xd860b9862b0266 0x9fc46188c50265 0x7243e6427f8062))))))) (q (q (q (q (q (q (w 0x16c41888a4f05b6 0x9e42cd8865108a 0x249c0a6874f0516 0x1cdc0d980e1025e) (w 0x2c9c0cc871d04fe 0x8540bf83611556 0x2dbc0188213037e 0xce019868702e6)) (q (w 0x3ac0908a430f29 0x76c0d981eb03da 0x2dbc3b787b30e6e 0x2243074173837e) (w 0x1aac3d9808302e6 0x2c9c2fd89c70066 0x26d2044c0311556 0x1e141a186430c32))) (q (q (w 0x66428683750e3a 0xc4044821500a6 0x2aac01986ab16de 0xdd465f87848113) (w 0xcc35580530a1a 0xfa448e41739556 0x7402b88f90006 0x143c43e871d15aa)) (q (w 0xe5c33283430bda 0x1b741a08a57084e 0x2dbc3b787b30eda 0x2d5401986ab1556) (w 0x1a1c0b985fb00c2 0x23ac0188aab164e 0x15d43e284ad0112 0x1e5407581b280c3)))) (q (q (q (w 0x25040df873715c2 0xc43b787b30426 0x18401986ab16de 0x226555862b00c3) (w 0x23fc3e985ed00e9 0x1aac5b7850f0e3a 0x22403080e10066 0x297203ac63f00c3)) (q (w 0x12cc0e784450ae6 0x1f3452986db0e6e 0x1ec436e83af00ea 0x11ec10c8b6f03f6) (w 0x184018822f0e9e 0x3740d8829a80eb 0x1684482880b088a 0x154439b84b30116))) (q (q (w 0xba417086db0af2 0x7ec3d8876d0dba 0x11ec01986ab0062 0x1a1c049828304a6) (w 0x37401285fa8113 0xbcc04588f71546 0xc40e7880b0062 0xe6c28b84e682e7)) (q (w 0x14e429a827300ce 0x5cc39b8861058e 0x7ec3b686dd0112 0x2b74117874f08f6) (w 0x15c02c8229045a 0x222c2d28283079a 0x34434380930b66 0x1d42d887d3024e))))) (q (q (q (q (w 0x2dbc03080310cca 0x18432c80330d56 0xc4117874f110a 0x192c454408980c2) (w 0x12cc0338445058e 0x7142c285890a9e 0x1db436e81b3037e 0x49c2d2803103f6)) (q (w 0xcc3558b6f0fa6 0x9404580dc81a3 0x8e42228271151e 0xc2ab858f0966) (w 0xb7c10b82c700ce 0x1cdc0d980d1037e 0x7ec3b686dd02e6 0x8b456e825308f6))) (q (q (w 0x199402b80590452 0x49c04985a5079a 0x22418a85b10fa6 0x864018822f0e9e) (w 0xcc3558b6f00c2 0x2d5404a890680cf 0x1f4c09380670d0e 0x1d3c04483150b62)) (q (w 0x18410c8031045e 0x19e01986ab16de 0xf7c38e82a30f95 0x34601986ab012a) (w 0xf742ab8c110849 0xab438e87cb0136 0x1f340688687054e 0x19c134826b166a)))) (q (q (q (w 0x16dc3e98845024e 0x1b7404483150b62 0x8645b787b10eda 0x8b456e822f0e9e) (w 0x199402b80590452 0xcc35580610062 0x2265b7842680cf 0x16e418a888500e9)) (q (w 0x8645b780890bee 0x184018822f0e9e 0xd8c223406780ce 0x2a1439b80eb0f2a) (w 0xcc355803103e2 0x1d603380e100c2 0x2a1416c82630dad 0x19c0708031039e))) (q (q (w 0x3ac3df407580ea 0x1dbc3d980750e6e 0x19c07080330d56 0x2aac17986ea80cf) (w 0x17ea03ac06100ce 0x1d416a82410cf6 0x143c31c8a29041a 0x18455586eb0062)) (q (w 0x614555407580ce 0x38403a408980ce 0x1e1423e89bb024e 0x1aac5b780890a1a) (w 0xce0338aab0066 0x1f3203aca6514a5 0x8645b7807508be 0x1cdc018822f0e9e)))))) (q (q (q (q (q (w 0x18437586190066 0x2aac27e80671556 0xdbc250403180ce 0x1fdc1f881e10092) (w 0xce52985b110a6 0x2bca018c0310f45 0xa7c1178c5b163e 0x19e257866e80c3)) (q (w 0x137c03ac5090061 0x34628380308113 0x223a0b9c40d0f75 0xc20c2c4090816) (w 0x7f4162419989fe 0x1a120d8c237158e 0x271c15d406780ce 0x2bfc276807a8367))) (q (q (w 0x224c43881af05a2 0x2ce4109821505e2 0x71611782f1063e 0x23b413583f91305) (w 0x14bc35985130366 0xa7c1558cc1039e 0xbc40e2822f063e 0x6cc0e389fa8367)) (q (w 0x150a0d9c29f038a 0x224c37441c589a2 0x273c35641c985e2 0x7b620e848b0e3e) (w 0x7f628e87f513e5 0x7b60f68407184d 0x2244203848b1199 0x8d416981cb03de)))) (q (q (q (w 0x6cc178801f03da 0xa0c50581350392 0x25620f6c29f0566 0x7bc44884070916) (w 0x7c0f680e11466 0x4d40e481b30042 0x7b614f82831416 0xbc40f684dd14d5)) (q (w 0x6cc01082b317da 0x7cc0e241ed8392 0xbc40f6889f165e 0x57c15d41c597ee) (w 0x714181817102ee 0x6544cb41c5853e 0xbc414f81958642 0x1ea0f6c15f0366))) (q (q (w 0x820f9c4ed0486 0x1c62120c1b317ba 0x90404c82698962 0xa7c0d9801f0042) (w 0x6cc5fd80208483 0x2bfc0f9851284e7 0xa7c1418b2f0466 0x101c210427f838a)) (q (w 0x14fc5ca84d11306 0xbc4449829f0a26 0x113a14dc1c50366 0x211414d42a3880e) (w 0x61c13f82790b36 0x57c5a88021026a 0x7b413982410366 0x8d426e807a84ff))))) (q (q (q (q (w 0x16743f0827711f6 0xa6c2fb85f10a26 0x9fc3e08291053e 0x57c5a881ed026a) (w 0x2cea03dc2730482 0x7cc13c8aff0506 0xa6c2fb85130b3a 0x9cc1208135038a)) (q (w 0x8403d8683030e 0xa7c0af8b5103da 0x6cc01082690366 0x7244d0407b853e) (w 0x11920f6c29f0366 0x166c2ee83bd0686 0x27545ca823504ee 0xc7c14181af0376))) (q (q (w 0x9ce41f85ec8483 0x1a7c5a082a30bb5 0x9fe3358c9f0d42 0x137402d8c1914e9) (w 0x2e7c52f8b41095e 0x84201827f18ea 0xa7c0e281b3003e 0x57c5a8813503da)) (q (w 0x7260f981c90062 0x72457f82330481 0x7140d982f1003e 0x2d4403d81ed053e) (w 0x275465141c982be 0x2bac33e42418466 0x99c16a89af01c2 0x19c5cb8b35080e)))) (q (q (q (w 0x90457f81f30062 0x25c04c867f0cde 0xbc400f8b510392 0xa7c0af81c50366) (w 0x19e09a81ed00f6 0xdec33e83d90f2d 0x65203dc3bd077e 0xbc414f815f00ce)) (q (w 0x14bc0e2870f0366 0x374013803880cf 0x22fc09340278796 0xc8c2e78c5a832b) (w 0x1f040e789a2838b 0xa642a089a28393 0x7263e081c90426 0x7b6109829914b9))) (q (q (w 0x1f3a0f9c9a30f81 0x1d442a387a502e6 0x4c418e8113022a 0x4440df8a9f0fa2) (w 0x7cc49a81ed0f2e 0x1c00280e10e72 0x7241a5837506b6 0x2c7407e85fc822b)) (q (w 0x329c16187a482e7 0x15b41ad88ad07e2 0xb431d8375156a 0x67410b871f12d2) (w 0x1edc1da89750bfa 0x1e5c0b980e10ee6 0x12b459087c68393 0x144326850b0ae6)))))))) (q (q (q (q (q (q (w 0x24d40e441ed8f82 0x1f0408a87871346 0x7b42fe8217005a 0x259c5c1411582e6) (w 0x28a44b28b8282e7 0x7264b480f91546 0x25a4514817305ad 0x7c41798b8282e7)) (q (w 0x4520f6c21312d2 0x4dc33341158392 0xa401280db0d12 0x45409a88f70bfa) (w 0x25a45c1826104ca 0x5cc0f682d3042e 0x4f408a41378392 0x4dc59c87510cce))) (q (q (w 0x3d4356411582e6 0x19d208ac173022a 0x52400b413780f2 0x2f64577413d8d7e) (w 0x7260f2857682e7 0xb1a025c08d0095 0x2a0a0f2c0eb05c2 0x7b60d38237050a)) (q (w 0xc2120cb4f0d59 0x90c01842618a16 0x99e27780308487 0xc213fc4ed0061) (w 0x10b4018429b89b6 0xa9e25f84fa8547 0x10ca155c81f0061 0x12fc12742ad897e)))) (q (q (q (w 0xc0e2758030849f 0xe4a190c3850061 0x12fc1ca4361897e 0xe4e25f8512870b) (w 0x17ca1cac4bf09f1 0x12fc2b9439b897e 0xf2e4fb8030875f 0xc21c6c38d0061)) (q (w 0x12fc31c43f995a6 0x108625f8b9c8807 0x2952216c4bf1741 0x12fc5fb4433897e) (w 0x1f625f807c888f 0x7d2227c4bf19c1 0x12fc28c41f5897e 0x9b6136803088bf))) (q (q (w 0x43a23ec9df0061 0xea4018410f897e 0x128625f84d88753 0x28da0e9c4bf03a5) (w 0x133c01844b3897e 0x134625f8ad0899f 0xc223fc47f0061 0x12fc46e43f787ee)) (q (w 0x6060c0803089b3 0xc226dc4bf0b79 0x12fc2eb40319002 0x141a58ab4897f) (w 0x1bc4085829909ee 0x71611781c48533 0x3332273c17111b5 0x13ae0818299020e))))) (q (q (q (q (w 0x13ac49282991999 0x2c5427488a08533 0x2a4214cc4eb0532 0x2da42a244e9800a) (w 0xf4c3cb44eb82f6 0x18d416244ed8f16 0x13e61418b9289df 0x62a048c0910241)) (q (w 0x13ee2a885810036 0x4ba23bc477134d 0x4fc34988151192 0x13f609a864f0e26) (w 0x19c438981450c9d 0xbbc1fb44fd89fa 0x1cb42e2848a87ef 0x218c1a044ff8e72))) (q (q (w 0x12a41e581790836 0x542808a348a0f 0x142e0bc89530a13 0x7c425e852b01ad) (w 0x12a42858547135a 0x142e184842083e3 0x1d420f8c50703e2 0xf9406b450797ea)) (q (w 0x13c40bc83408a27 0xc2425485490a12 0x35c2848a4a8953 0x2f32254c1790952) (w 0x12a42854509960a 0x12a625485088a17 0x82284c50b01a1 0x142425442298452)))) (q (q (q (w 0x12a618481790a7e 0x14265f78ac70d29 0x146a285cb910041 0x14e228bc28d0fc6) (w 0x1b7c2fc4519893e 0x4d43cf8cd9101e 0x1f0428986828a57 0x1d9c3d5828d0516)) (q (w 0x51c40a86828a27 0x4d4295879f19b2 0x14143e0452b8616 0x144e2898719052e) (w 0x1e442dc891519d1 0x1eac213853b0bee 0x141438c80990ece 0x13c43cf85130332))) (q (q (w 0xf841a086830f02 0x14ac3b387ab07ca 0x57c3a580d7079a 0x13c65b38ad687c3) (w 0x144e15482af001d 0x14ae368813f002d 0x2bba2a0c3051125 0x11c466645499252)) (q (w 0x15ce649872c8a9f 0xc7409886fb0da1 0x22bc2694575826a 0x181c50b457786f6) (w 0x1c2c38a8c0b1752 0x1ada2c0c7e10e3e 0x5f22c2c0fb01fe 0x1c412741b98372)))))) (q (q (q (q (q (w 0x1c616a811f04ca 0x31622c4c4df0d81 0x305a2decac711ca 0xafc26545cf9086) (w 0x120c2dc88d70622 0x1ac41d585f70bda 0xf4c1bd8b7d1386 0x100e08384028907)) (q (w 0x172a01bc03701b5 0x188c3d245d786f6 0x17ee08182ec8be7 0x4ca303c20d087d) (w 0x2e9c30382d91566 0x5408185fb05ea 0x6440cd840316c6 0x17ee40582d98a1e))) (q (q (w 0xbb2292c34d0a49 0x1494540810305f6 0xab410b82150662 0xb6601082d90bf6) (w 0x19d43a9837b0b11 0x177c2dc83db0e86 0x1ee55a834300f6 0x1a2c1ec883f1325)) (q (w 0x16d444587e10b5a 0x101c18885b10b66 0x24c03d80ef1136 0x4cc40282db026a) (w 0x40c57a82ed101e 0x149203dc40305f2 0x1ec6668b270336 0x143c2018501055a)))) (q (q (q (w 0x41408486ba80f7 0xbb609786a48207 0x5e45f384b11621 0x1b22201c17b02ea) (w 0x14343db8c570906 0x12b43d585010a1e 0x1b4c0bc817502f6 0xbb2241c79d0ec2)) (q (w 0xd6c0df862d01d6 0x10f40bd86030926 0x110c2a182db02ea 0x1cc443a84070882) (w 0x4bc05842ed8f1e 0x12b43d580d10906 0x5e40bd817515e2 0x106c3c782ed0f5e))) (q (q (w 0x1cc42a081170232 0x101c22084430a86 0x110c2a182fb10ea 0x26f439840b18882) (w 0xd8c10c88410f1e 0x1ebc21f80210c06 0x110421e84ad0962 0x2f9c05886e70f3a)) (q (w 0x45e0bd817502f2 0x100c3a441198a02 0x104a08cc5010232 0x8bc51f87af13ae) (w 0xa0c62b86810e92 0x10b438b87ed11f6 0x1f8421f80d10a1e 0x5ec65a84270be2))))) (q (q (q (q (w 0x1e743db817502f2 0x100c08b8af085db 0x45e0bc817502f6 0x46408b850d05d9) (w 0x153420940b18162 0x28fc09f87af0d4a 0x10fc3ce822f0cbe 0x2bc40a48c82822f)) (q (w 0x5e40ba879d022e 0x2b1a058c0b102f6 0x185401e411790ca 0x5d617783228233) (w 0x5e6130845f0709 0x5ee1dd887f0a3d 0x17e2176c0eb0bc5 0x100e2588bcb06ce))) (q (q (w 0x2f32176c2ed0fb5 0x67449a84138c2a 0x3161e38077018a 0x2aec216c9170041) (w 0x1dc19a80c5016a 0x10f61c28260818b 0x143c1e38077018a 0x1e2c176872c818b)) (q (w 0x1dc1e3843c887f 0x29ca062c0c5102e 0x143c45b4441866a 0x314221c3c50056) (w 0x332c1c78912818b 0x8454680b10a5a 0x24d401480051796 0xac19a80c707ca)))) (q (q (q (w 0x1dc1cd80c5019a 0xc841a0438f8162 0x2c419a838f08bf 0xa9615287ce871f) (w 0xe4c058833508bd 0xeea1c7c38f018a 0x120e1e9845f9366 0x28fa292c7c70f42)) (q (w 0x140400f852513b2 0x47609a811c8a4b 0x3441b083a70a4a 0xfec1fa838f08ca) (w 0x141bb809306ea 0x33401589350052 0xfda1c7c0c500ee 0xf4c31143f78162))) (w 0x21dc2f683bb084a 0x232c56f0fa6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(15,14362787926),(16,1425454),(19,534855084482549830733255590036),(23,7305734908138730094727),(24,8670996655769348751474),(25,170158797597620390137328398109107162447898),(27,55616823422429918951276679),(30,1035928528602734689),(35,14564114486),(37,8117526762518469673113),(47,19948973277228446670471174),(48,76171477274752067051053208),(50,1053962170780434567),(51,139102583791803),(52,846853145309220565352855535686),(53,282270278373146871828672757766),(55,8670996659618042036398),(56,66497856896849516015337587),(58,1761394),(60,10201079841),(61,41875428523058437976406816180870733911),(62,1139531116610805875),(63,9335110971466964222126),(66,106115020087443),(67,869298094323654809),(68,118205889585269),(71,120411087610010),(72,8117526762519073603724),(75,963870386419859479),(85,74961887300266249642098785),(88,229),(98,116010758946967),(99,963870386419859607),(101,1026919683100868776),(104,1892466),(107,16980582616),(108,1585335794821455960),(118,122407096840672632358789126),(119,986393883255758912),(129,8080511661237051899962),(135,70730241085226080816947315),(138,1116995523670524024),(139,15237528551280588808230),(140,70730646787499860863950945),(142,990876590350090273),(145,8633913992795529773191),(148,869282149592932502),(149,87971601760395),(155,105563317084184),(158,7084207325725359611937),(161,11437526317883373985814),(170,80273610948643),(172,262473513392659557448776220682),(174,203417369329699),(175,16980582593),(176,873792345753075846),(177,581900129672843494267743715462),(178,124804368777350),(179,8634112174269348044970),(180,14905419600110310195234),(181,873791246241448070),(182,873793445264703622),(183,873797843311214726),(185,477899263172476097389094772769),(186,106115422879904),(188,7896156825885682581643),(189,36573843362474465589395478),(190,1026919682832433320),(192,139102516641906),(194,117269494288334069109948482),(197,10847144907794660253702),(198,139102986346675),(201,963870935370252352),(202,3914940843157395123115444261830678),(203,824254950284402785),(204,2039922),(206,117660295028871),(207,1035927981128999046),(213,52174511276858908223245567086349860904),(214,123314123386405015691821122),(216,6369444173129812637842476311650351),(217,1139528366422450351),(220,1049464069583921324),(225,74962034730069009176444955),(226,9298212961577841582240),(228,32947139636544433706827810),(233,71031291804385585078034547),(234,1139547606466412574),(235,96722736381154319414001696),(236,1053937981860438154),(237,1053944578930204810),(239,2332739577330310856679650824142879),(242,94905288935630121780789279),(243,1414190210337841178),(244,11585343440663337033754),(246,427413762655321143917864083924467887513646),(248,16980336813),(249,136355147202680),(250,8670956105228142829683),(251,15704891488),(252,126035128903319903525101618),(254,299616551602849651702133833759),(256,401447),(264,1072108970797933207916078432278),(270,117269494144196338226946082),(274,247603725700719154157431570448),(276,11879686190),(284,11289920813158069854226),(285,11289920815357093109778),(286,309512515282083774287235506198),(287,581900130890490747562029564038),(288,9150296712870456139806),(289,102816485367922),(290,309521584070535900715876286496),(291,126457394684038),(292,128654673002592),(293,127005807804470),(294,837769598330101906),(295,819754100241612915),(296,56221839838157080735432850),(298,282270278373169389826809610246),(299,2312442301262406305528384630046738),(302,14020088496554242416693),(304,1499250),(307,134704470073458),(308,126456051449903),(310,7158183480145334026354),(311,31738066224962816346259490),(313,874021033058849703535061688342),(318,14362820694),(319,139104664068210),(332,118210050777247),(333,1099002567986659442),(335,1581239),(336,5111736738430579021288643240517664),(337,129208120270962),(338,1135043459901522009),(339,1117027411990839411),(341,7158178972145177116786),(342,15705333875),(344,75264044855604722401665196),(346,1139547609419481246),(347,129204361732262),(348,9298212983018318332079),(352,7890565457472423925014783756255249),(353,74962071767705884943982685),(359,14905428604010761609222),(364,76473081328655048102535214),(373,8633945524040234934363),(374,27506087995559712257204246),(380,100067303481398),(385,139104664330354),(395,8670960606629216616502),(396,2535600816706162261670369016897568),(398,118210453299335),(400,120410819158130),(408,195),(413,1622091),(414,14794739153262386675778),(415,9335038907827223019674),(419,4464548950738848653329),(423,37783211921946417352228890),(428,15532626932808100134920),(430,1139539913643598018),(432,963886882650996851),(437,128657491845258),(438,96722736381093845670412320),(441,129207784497329),(447,128658297241686),(448,12470512453668838203410),(450,981902380672106611),(452,128658296782878),(454,120960977100914),(455,986405980299575447),(456,981902380739747986),(457,1117019165787865203),(458,1135043461982355571),(460,2028471242300489109506482273075206),(461,1103499570611110003),(468,74962403881174953736159346),(469,29319845736440270149992480),(470,284753715308100463677694885914),(471,15436898419),(473,9003002018649834406041),(481,12654984380961251581974),(484,896316391606640786),(485,1139540462795399282),(493,11806461178467179749408),(496,139104932905062),(498,1121521666105032857),(499,120960977551507),(507,869297543158382706),(508,9335079442421617213554),(510,4464575984432851640345),(513,1035939524524425263),(521,1053968769125638279),(524,3579060208550902235161),(526,450657930411919904025178538010),(527,100617126207534),(528,1139547057784463475),(533,194620672491619),(534,1035923581605855366),(535,120960977199243),(536,1292566082363932698),(537,6936818044912748806259),(542,981902380672409746),(543,539798075721182078118398255126),(544,1026941125725339802),(545,116011832893591),(547,139101174341747),(551,76473708734156024967446643),(556,128655075106870),(557,128108608225455),(558,128106460790951),(559,3579064714901120614422),(560,7870367244415686452791706793541649),(561,8670834501989950545984),(562,5821675552989273276751554587918358),(566,2454431560583041301546289728946210),(568,129208119844999),(571,299616249482075199291347124249),(572,76171477274750966398550184),(574,68915708536074926610923634),(575,139102986346610),(576,37783211994006760236449824),(577,4464548962835825426454),(578,13651113095330942828587),(580,1589839395187032124),(581,36574286124867380379582496),(582,15436464159),(586,129207784300683),(590,3579064702804748009504),(592,539798077787366040310141870112),(594,1117021915640619181),(595,139103992914013),(596,2072749),(597,138554371817644),(601,6899902032168378056819),(603,130307765690538),(607,1058456974516346995),(614,1139547610694844610),(615,68312389427989571186147442),(616,8080637785666051260531),(617,12618090910408166268950),(618,1135026959375114256),(619,11745443889),(620,777502511240898437642916806682),(621,1666451723256750181),(624,108862389870731),(627,1135035761374396585),(628,1058472368484507787),(629,1139531665024450741),(630,1117012560395837527),(631,37783211994004011390222378),(632,12147998753),(633,15385102504420222361626),(635,129207784399023),(636,106114616631353),(637,252569993078376515249381892130),(638,12214255649),(639,5030513006902465600555706632060960),(643,136352327729185),(644,767579045237236939775961128998),(645,12550774830),(649,8412584594056007590027),(651,36574286156377732552253472),(652,14020088496555383291949),(656,1585335794821455904),(659,981904030141407378),(661,657601420891267103),(667,14020088509750865256508),(669,34760196392146285420027926),(670,129207314825370),(671,139103993364668),(676,477899263283174577329709195294),(677,14351864145614343323654),(678,12953542815),(679,1058472917770322058),(680,14315123789751604543522),(681,896316393150300294),(682,14942159955973048975366),(683,15089733908562725388294),(684,15089887040847405711394),(685,309521584070576447955929595929),(686,3514655),(687,3547451),(688,37782916774058281973399612),(689,837768498281513018),(692,3547417),(693,29319845736432572427624479),(696,1116998272918749241),(697,102264782405665),(698,7932969233844163133473),(699,34760011924706101771321366),(700,14794739135668052885538),(701,12618090910408166268998),(702,217710416674862),(703,1000285777286429109445917474850),(704,573076715654437772499189105773013447016502),(706,986388384355237942),(707,34760011924706101771714630),(708,37783396492984790827851801),(709,134705946779861),(710,3186995),(712,11806461178465904492561),(713,139104597270716),(714,10671570977),(716,3449143),(718,3547447),(719,2434136759790973803798492227059736),(721,3350841),(722,3383611),(723,3416379),(726,14020088512500852293692),(727,80273610948675),(732,3547457),(733,3187043),(734,284755831075917288663650066470),(735,1139539913643614402),(736,12766061198457352970266),(737,14942313105852063088706),(738,9150449853955188408377),(739,139104060121269),(740,11437526291493953937430),(741,12618009843415447429145),(742,3252579),(743,2535600816705977789725482202652727),(744,3187027),(746,11437733493362508881970),(747,103367400765086945107173401),(749,284755528881373903497283764246),(750,3514711),(752,105563720712225),(755,3514715),(757,711649014735487006),(761,1135043460169924701),(762,2040035),(764,1035908187906162790),(766,1116972981198831736),(770,100616052662419),(772,12953460782),(773,9298280538115193307307),(774,129757875806377),(776,1053922586415644778),(777,15705358563),(778,1053944579668435079),(779,9334921798841869369497),(781,3416435),(782,3449203),(785,9298276025712023183453),(786,3579060201952221806617),(793,1103488024195801248),(797,10551929453568162258970),(798,13909362977973501091862),(803,86871619936289),(806,1035930730847658123),(822,684627416971264024),(828,106115020226720),(839,8633918497494601515146),(840,128653464035358),(856,156547503123621811077211596800598703620128),(859,819735405792378934),(861,837749804301860922),(863,864771402066083904),(864,4464634531228745654297),(865,15532703502249109282872),(866,1950089428668399638),(867,849264650346164774728439889952),(870,981864992377716826),(872,80273610948704),(879,10738720907),(881,32040297801453765893636102),(886,12282028065),(888,118208171556999),(889,136905037275306),(890,126456319918127),(891,12987624847057311547424),(892,129208120205527),(893,7932816107058248818721),(894,309514329630174497402702397472),(895,129758144094347),(897,1121499673859096746),(898,129207314342035),(916,963872582959571002),(928,74051171000361621890990112),(939,1139539913844531249),(941,986399378061893690),(945,1053941280529547432),(955,1134987379708313724),(956,1026919683100909743),(957,35063091916325800731099158),(958,3579439765654531617179110517549393493321203744),(959,139104059924635),(964,1035914785915191329),(1000,9150553421901131235448),(1001,3383583),(1002,2629919),(1003,1117019161626460249),(1005,10551947470165694996502),(1006,5801383230797183359292692140400662),(1007,1585333595798167584),(1008,3449209),(1010,837722313356206107),(1011,19647258443769736931442730),(1012,309521583664748077784295014425),(1013,207264452116512),(1014,4464634536726706454560),(1015,1544788004408139807),(1016,8486484160886587252763),(1017,2892063),(1019,37782916774043986778521632),(1020,235851754438688),(1021,36574286084320138245832736),(1022,15436333103),(1023,309520072249192106574746091552),(1025,15839617219),(1026,1116998272919207993),(1027,129207314866311),(1028,3547423),(1029,129205167055014),(1030,15839133801),(1031,10738720915),(1032,86441553801713007995387935),(1033,708131022280062442320593084447),(1034,87971601784967),(1036,1116980129165262968),(1037,846816881224440323224990384150),(1038,109408252772368),(1040,282280554095039643588122443794),(1041,11437526296992653131814),(1042,1053944578527281198),(1043,11806479192865622130736),(1044,11745468586),(1045,15772016813),(1046,1135026963468754974),(1047,7121294495597609738408),(1048,2629947),(1049,1445688469694595114),(1050,309514328670813196232205615135),(1051,139103993348298),(1052,542278793642921171429886263318),(1053,13023964332520536506428),(1054,118208238706841),(1058,3514721),(1059,13023964301730452537376),(1060,176478126571552),(1061,106115221495968),(1062,106114617401483),(1063,869295894897615001),(1064,14362001441),(1065,3383643),(1066,111611101757579),(1067,2842939),(1068,2580767),(1069,837756952268292154),(1070,2535585955985303265378411156332566),(1071,12765561280206010277919),(1073,14765744323),(1074,3383607),(1075,36574286156372784414244886),(1076,36574286084320138514333728),(1077,1670871199909281824),(1078,76473708738664575349948591),(1079,1445686270402805782),(1081,16926990787607296603275286),(1083,3449175),(1084,1292580927314640918),(1085,26599578080260235488083990),(1086,3383639),(1088,2547999),(1089,106114617548960),(1091,1117010367546597430),(1092,12987052826125444849696),(1093,3416445),(1094,1058471271456235674),(1095,14315123807345938333762),(1098,1103511113872875695),(1099,1053968766440915078),(1100,27808651527885493341773846),(1102,720663361889706131),(1105,10671562902),(1106,106115490054319),(1107,74960116115554163516694566),(1109,10604445729),(1110,3416411),(1112,12765664863547799822362),(1113,12953428128),(1114,139101174341792),(1115,126458200121478),(1116,75264044855605821913292968),(1118,8486484121853924925523),(1120,1053937980115337350),(1123,58337312398983898270539807),(1125,15704260655),(1126,15704899680),(1127,1116994424628682904),(1128,11806208971939372072977),(1129,11677196305),(1130,544759813427198308464242081834),(1131,3383667),(1132,3039553),(1135,118208171557017),(1136,7084270387665820500032),(1137,37783211921949166198521888),(1139,87971601760403),(1140,209463475404832),(1141,7651246166),(1142,102816753819802),(1143,118210453299353),(1144,1558296054712647751),(1145,11843327642267988451354),(1148,128657491804331),(1149,13872496542762679066649),(1150,9298275992726473170974),(1152,8053899350),(1153,9150639008432972570679),(1154,117570471175457090184601610),(1156,14698422431),(1157,13651153631026661179442),(1158,4464580488031405129753),(1159,126458200146054),(1160,15503802503),(1161,1053944579131490442),(1164,1116976274834137143),(1165,19647258443765338347929626),(1167,106114617516185),(1168,1116992773347090489),(1169,1292568831210225696),(1170,118208171557011),(1171,10671570967),(1172,869290946692645017),(1173,1139531116543705242),(1174,309521584070553912365539541018),(1175,15772205195),(1177,9150310227517561577527),(1178,15772377286),(1179,9298140884736309698590),(1180,1589837195895308344),(1181,139103993348266),(1182,12987070831177367224352),(1183,111062486999175),(1184,129205167063215),(1185,42041297796418856933272514776873041942),(1186,139104597401820),(1188,7084369466306188484638),(1189,16710811702),(1190,13651108582383788974135),(1191,117570471193471488694116358),(1192,139104597278907),(1193,1139536064883155138),(1194,309519768837001462063827255318),(1195,6442835999),(1197,74960116147105199498666038),(1198,139100838338653),(1199,990912328639144083),(1200,139104060407989),(1201,1058446529491361943),(1203,12685009069),(1204,11745444009),(1205,1121523865061097589),(1206,1053944579131490459),(1207,11585073225236054728730),(1208,32947139672586426409041964),(1209,8670987639222433071242),(1210,126458199761035),(1211,138554170458236),(1212,940872213031940002235445379123),(1213,14698438810),(1215,1693488158186602552),(1216,1040455769877454919),(1217,1139544860908855483),(1218,1396207697464320022),(1219,240188176272918688670088126495),(1220,10671538315),(1221,91819892490375),(1222,15503909066),(1223,96768768565387),(1224,120407194779795),(1226,129204361674891),(1228,120407261962379),(1229,106115221528736),(1230,8486322015906839584791),(1231,100059182391327),(1234,188022327369750),(1236,13651113095330674655303),(1237,12886147105),(1240,129757942915241),(1241,188572754444320),(1242,3579064714900315308054),(1243,106115490054297),(1244,134702725243050),(1245,157786428866592),(1246,37782510941170765541015584),(1247,12765709902292852490266),(1248,96723215973969593341706272),(1249,29319845736440270149648410),(1250,226505905602592),(1251,15503581353),(1252,12550668447),(1253,14698152095),(1254,1396214294534086678),(1255,26296202859679909463449626),(1256,16926990841650492131721238),(1258,1139539913844588713),(1260,15638257839),(1261,3579064684661128249366),(1262,26599578080272879938953242),(1264,139101174431903),(1265,139101174431897),(1266,12765561280205473407007),(1267,11437454260289403281430),(1268,3579082729849721765910),(1269,4464634540575601393696),(1270,100616052662407),(1271,3039575),(1272,1135035764461404329),(1273,11437373169657520209951),(1274,8117414163730484330634),(1276,36573843362462369485094944),(1278,7626953570371634206016490371997718),(1281,972895730636341331),(1282,1035911484024758359),(1283,32947139632030936394186758),(1284,824239005419749496),(1285,106115422855328),(1286,120410079993883),(1287,10552235715936553009183),(1288,96768365748270),(1289,139103993299125),(1290,3039579),(1292,139103523545282),(1294,819754099772031030),(1295,123615100291544634567647238),(1296,11806479223652350337056),(1297,64475265903537215234865257122017591328),(1298,37781330205425513064038426),(1299,118210453299347),(1300,102816485294234),(1301,11812519982),(1302,7158178970498392875142),(1303,9298212983018721075375),(1304,299610809352780439751368302624),(1308,3579082699059637731350),(1309,1425511),(1310,93465401024551),(1311,1425515),(1312,128658296979510),(1313,125359158419650),(1314,8412584594056007590023),(1315,1441253589946597408),(1316,1121502421899804825),(1317,125359158403266),(1318,13651153631026661310546),(1319,11806479192865622130720),(1320,1139516820744831129),(1321,11806479192865622065184),(1323,436896997308620825),(1324,10671538209),(1325,15237960912789815353375),(1327,119852807610399),(1328,960671696029296940649682370594),(1329,12953493657),(1330,176478126538784),(1332,128655074705455),(1334,106115422945453),(1335,1058471271456252098),(1336,138553901154351),(1337,1026941125121294490),(1339,102815948292142),(1340,1414215499172503594),(1341,11408908334),(1342,259998238514953939953316651042),(1343,96218610122785),(1344,7158178969948368552070),(1345,52174349017582079009859655311515041832),(1347,15906234538),(1348,15502876726),(1349,11585037204685372932122),(1351,1035927981598785670),(1353,11806704430571753766944),(1355,109413152407687),(1356,12953444518),(1357,819708464468508697),(1358,106115422822553),(1360,1040428282691272873),(1362,11408883751),(1363,1026926830530420889),(1364,9150620985243001528488),(1366,91819959640199),(1367,684599924280991799),(1368,19647073926779507122053142),(1369,873796744135131270),(1370,128657491804298),(1371,120406858768467),(1372,1040431580085157911),(1373,873794544776331398),(1374,7932933217693541458059),(1375,118208238706835),(1376,824246153117777944),(1377,129207784661162),(1378,111829918476942290041921591),(1379,11437499272096421175334),(1380,11745435783),(1381,106115490054190),(1382,824246153117778006),(1383,963870386017198219),(1387,12886196257),(1388,129207784300717),(1391,1026926829993599151),(1392,1058471271456063642),(1393,986391134678106271),(1395,53497365842395795596451862),(1396,8412526042313250930856),(1398,58337312417002146078392416),(1399,810742502202261534),(1400,864790096045736000),(1401,1135035764528513196),(1403,11745468582),(1404,36574286124867380446691360),(1406,102816082665626),(1408,106394770266968805148909600),(1409,995415378779332754),(1410,1139547060603052205),(1411,1139539910153593001),(1412,12416573609),(1413,716157561896435770),(1414,9150566928848098377817),(1415,139103993397424),(1417,986391685037899935),(1419,8043600154838469697559),(1420,31738066224959517207355398),(1421,106114617548953),(1422,127005338452103),(1424,1058470170803527855),(1425,1058448728514551943),(1426,1121502421899878560),(1428,96768768532615),(1429,810745251451093022),(1430,36574286124867378299011097),(1431,1139516821147680944),(1433,103915661418669),(1434,139104597401788),(1438,8412701688746569187496),(1441,777520038599202472565867233302),(1442,9150449851754554531870),(1443,96718677800160054364004384),(1444,117657945710681),(1445,136349643120727),(1446,136902151200921),(1448,136353804386393),(1449,1053959970750283865),(1451,128658297012282),(1452,129205569708205),(1453,869298643206914078),(1454,127004197142558),(1455,128104917229737),(1456,1135044010999939241),(1457,91819019944070),(1461,125359024062618),(1462,13624508557),(1465,9150648035428604969135),(1466,8634112174271495225478),(1467,1139540460647653546),(1469,7158160955549053804682),(1470,12987052816778924843040),(1471,15503638614),(1473,1116991675178483832),(1474,129208053055627),(1475,103371201321300480420937750),(1476,16711598166),(1478,9335169500119573987480),(1479,129205569806511),(1484,16980345005),(1489,124806650757288),(1491,1026919682631073959),(1492,9150404784419448447030),(1493,1121502422705234089),(1494,127005405601961),(1495,8043645190834743615543),(1497,100617126535303),(1498,8043618185727237677083),(1500,309521584070576447957808676896),(1501,1040437628540108969),(1502,11437499272096421175318),(1503,1139539913844580521),(1505,1012672734756945604285275889698),(1506,1053941280395296874),(1507,1026919682631098536),(1508,100617059385513),(1509,15705358383),(1511,136354877866031),(1512,3039519),(1513,128658297274458),(1514,810744701695393960),(1515,309519770017737215563647942678),(1517,3087360039),(1518,126454038126616),(1520,139102986379445),(1521,98967590600800),(1522,10671562899),(1523,1035926881885814886),(1524,9150620988537844391975),(1527,11437373169657520111647),(1528,129205167055017),(1532,7932973744041330139274),(1533,15435825199),(1534,87971601784979),(1536,393702715667657787947958591520),(1537,11812552750),(1538,11409891374),(1539,1396146674501804054),(1540,129207046324394),(1542,58034343015760600828526656),(1544,123315045737123898500644930),(1545,7932964730244871307328),(1546,846779546430816403),(1547,916113412467674390415538610231),(1549,1414224301640867890),(1550,117658415734870),(1551,12765556771658043711519),(1552,8634116660276319305863),(1553,235851754471456),(1554,173179591688224),(1556,104576326557677776622018591),(1557,96723215973921764250345504),(1558,104579573292723340455665695),(1559,86869069840414),(1561,37782289463144991374442527),(1562,10671538203),(1563,10670530583),(1564,36574286124865179208646681),(1566,139103993299132),(1567,139103993299061),(1568,170980568399904),(1569,240186664156269352916145717279),(1570,981886983952621703),(1572,9335043392731595620505),(1574,102814740168800),(1575,126454440779806),(1576,15435915360),(1577,113643491624268673533354039),(1580,111829881506892948957519927),(1581,1135035764528619696),(1582,9298212975316300472413),(1583,126456722620463),(1585,1026919682966642856),(1587,15703859231),(1588,1139535513248047272),(1589,12765664862997775466522),(1590,86742604520875811462660118),(1591,15704973359),(1596,1139539913844727977),(1597,9150566947541339070491),(1598,9150422813660022513722),(1602,9298275989428407902297),(1604,29319808829425377574379542),(1605,106115221545133),(1607,9298140881437774815265),(1610,981890834323800154),(1611,9335110971466762797228),(1612,284753715345052498618726211606),(1613,9298140900131283918875),(1614,86446239720557494717898774),(1615,1139505274328907806),(1616,1135035764461543593),(1618,11879653422),(1620,7896044216647773003834),(1622,188030850195478),(1623,7121235942205115662496),(1624,1414224295265525810),(1625,1414234198319259698),(1626,9150548929847785488473),(1627,129207313866835),(1628,1117010367815032890),(1629,8634112172070593200299),(1634,129207382007955),(1635,37783211944481459865616416),(1636,11621840609843316252698),(1637,9187577554574280925337),(1638,96217066455174),(1639,11409866798),(1641,7084369463005371957271),(1642,11437499272096353927190),(1643,139102919475354),(1644,8486367051903113371681),(1645,34760196392146838866886678),(1646,15839289450),(1647,128658297061440),(1650,128658296930470),(1656,15705358432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119424187dd0ea1 0x1cb40758a248907 0x120c3c587450f4e 0x8bc0df8ad70332) (w 0x24c59482170432 0x10fa241cb230052 0x4740cc8c9d08ca 0xe9c00f83770222)) (q (w 0xe441d28945070a 0x2c0c1ba835b0042 0x11961c28198887f 0xeaa292c077071e) (w 0x1e7c3e1840d07a6 0x150625887910f82 0x2b5c06f8a0b1489 0x10fc2928541026a))) (q (q (w 0x120c010837506b6 0x31c00f83770126 0x149c1d38023000a 0x2c0c1c883a5128a) (w 0xac1c7838501a2 0x2c40628077019a 0xac0028ab48047 0x8bc4de8696818f)) (q (w 0x1a5408e8b290432 0x1abc51d8b230222 0x8c35386a10d3e 0x1406380d1128a) (w 0xe1458180c5019a 0xe3c1c883a5074e 0x1fbc1dd402380ee 0x8e1e38022818b)))) (q (q (q (w 0x19ca063c52b0bd5 0x1c1a066c6950276 0xd0206fc71105da 0xf1427041118162) (w 0x9f40bc8acc823b 0x5e601180c100ee 0x28221c7cb010f15 0x16e44684391852e)) (q (w 0xe4421380170bee 0x64c01083d5028e 0x2f403b8ccd1582 0x51e0bc80230182) (w 0xe8c130842f0709 0x51c05883350682 0x51e03b80230182 0x110c1ba83650879))) (q (q (w 0x2f406081470da2 0x2020a3c02300ee 0xe7c03185790ace 0x9dc0d481e304be) (w 0x16744e083db01a6 0x5ec2ef85b90ad2 0x2d2c3d283bb0d82 0x1e6c36783770126)) (q (w 0x1c4c33f87450516 0x6a61fa8b0282f3 0xd8c3d0850118a1 0x1dc1da817908ca) (w 0xf1c00f4179828e 0x117a0bcc14702f2 0xddc049801f16a2 0xb6c09041e3828e))))) (q (q (q (q (w 0x2a9212fc5b10622 0x97c43282790806 0xdac028804d00a6 0xd041d383a30706) (w 0x24c28680b1066a 0x8c0f180bf00ee 0xd06201802084bf 0x2f1c5b682f30241)) (q (w 0x244c10b8af71592 0x14041fd8bcb0042 0xa408883a706d6 0xf1c0648acf0352) (w 0x51c03b833504be 0x1c820d4c0b102f2 0x109c206895b01ae 0x97e2f3884507da))) (q (q (w 0x16dc18a88d114f5 0x14c388864f04be 0x2fc1e086b706ca 0x51c011807706ee) (w 0xf5422f425f86b6 0x6a4338825f003e 0x5e40a383770126 0x14b425d8ce48353)) (q (w 0x4441d083a50a02 0x1dc19a80c90052 0xa0c40283c7028e 0x7a0d4c1470352) (w 0x19d438483c70832 0x5e40a383770352 0xe140cc81e28353 0x6a41b1817900ee)))) (q (q (q (w 0x1434666842c82f3 0x6a41b38179017e 0x279a0bcc02300ee 0xa440bd85df0b3a) (w 0x19fc3cf87a50776 0x6640f18b510e26 0x24c1b1838501a2 0x1dc0a3801f06ee)) (q (w 0x78e2808bca8353 0x2b3c0d4890906d5 0xf1c0118179028e 0x6a6547834082f3) (w 0x333401080d10805 0x1dc1b18367070a 0x8c0bc80b3015e 0xdac02981a884bf))) (q (q (w 0xe140a380af01a2 0x1dc01181790166 0x3334460405384be 0x2bc029836504be) (w 0x14e011817900ee 0xdd20bcc0b10882 0x1bc3b141a980a6 0x5940b6816b02de)) (q (w 0x4240d4802b199a 0x1dc19a81790216 0x1b7a0b5c0b10046 0xe14068416d8296) (w 0x1dc0b588b702f3 0x14c1ba802b078a 0x1dc6668a3a80a7 0x6a6571817882d7)))))) (q (q (q (q (q (w 0x6a40bc806f1181 0x143419a81611566 0x8c666816b0bf2 0x5ae058807702ca) (w 0x2bc05f819916a1 0x51432d41798046 0x3841f9878b0cfa 0xeec2ec88ad025e)) (q (w 0x4d41bb809302f2 0x51c029801f015e 0x1dc01180bf070a 0xfec097417986b6) (w 0x5ac015837502f2 0x5ae02981350046 0x4d40a3811d159d 0x476011816b00a6))) (q (q (w 0x22da0a3c13509c1 0x1dc1c2814701a2 0x474059816b000a 0x266203bc0530046) (w 0x1dc0118053026a 0x2a9c16b402382d6 0x144a029c0b105de 0x5444db83230462)) (q (w 0x212c00740778162 0x298c03b83010a26 0xa7c00280c302a2 0x6dc19240778162) (w 0x476157884a8187 0x51e0588b1b15d1 0x12f20b5c5290979 0x183422b8ba30462)))) (q (q (q (w 0x6a6058888c82f3 0x4a0dbc0b112a5 0x2c400740138162 0x260588008801f) (w 0x290a12fc0b106b9 0x2c41f243358162 0xd760588a188683 0x29ca1b3c0b116d5)) (q (w 0x2c406543858162 0xe4605883f88197 0x2f1a1d0c0b115bd 0x2c423e43a38162) (w 0x5f6058817c874b 0xac21e0c0b10a7d 0x2c459e42b18162 0xf1e0588c62878b))) (q (q (w 0x13321f2c0b10b7d 0x2c445c43f58162 0xfee0588ba687f3 0x2912201c0b1154d) (w 0x2c452544198162 0x10be0588778885b 0x2dca21ec0b115c1 0x2c4037443f8162)) (q (w 0xc6058803080df 0x6e2220c0b114dd 0x8bc46640b18162 0x110e04c85c88373) (w 0x19e41928b0917a9 0x233433c8aec88af 0x1e7c305821288bf 0x1e8425488cf095a))))) (q (q (q (q (w 0x322232c8cd053e 0x344c78133157a 0x48e10981db0246 0x2c2422f814f08ca) (w 0x117e0dc88cd053e 0x67a124c1b90491 0xa7c0af8b610c16 0x8dc068879e88cb)) (q (w 0x165c2d382c5095a 0x5fc232893304f2 0x144c78215124e 0x1e8412481bf03b6) (w 0x2334192829f0e26 0x117c18f82db0e5a 0x117c18f8b330372 0x2ad20dcc1b9119a))) (q (q (w 0x42c58581310056 0x4bc0dc82bd020e 0x32cc4b44107829a 0x220c5f141b99756) (w 0xc8c17881c48493 0x2c2412441c5845e 0x9261178679064a 0xac4628860b1051)) (q (w 0xbc60af822f0f42 0x229462d847318a1 0x8bc3d0815f05e2 0x328417e8be285e3) (w 0xbf66458cf1114a 0xbf417f8bad17c5 0x8bc4528cf11916 0x3ac2c9878a85fb)))) (q (q (q (w 0x25410a817f10e6 0x2f8c043826b0cfe 0x41c350872d1612 0xc6c141822f026a) (w 0x1c4c254824905fa 0x14340d9426b853e 0x22443341b384d6 0x19fc4538095003e)) (q (w 0x854234808702fe 0x1a843898af317c6 0xbc43d2829f020e 0x1e9c124831b0506) (w 0xbf411781b309ce 0x139c23c408783ee 0x1e840438c508113 0x41e2588c2e810f))) (q (q (w 0x25c29d41b38042 0x15220fbc66b0d3a 0x9260a88b1b14c6 0x2932135c0a51959) (w 0x28fa178c32d065e 0x143403342fd83f6 0x146c23482b88637 0x20bc45286270506)) (q (w 0xbc437788d7045e 0x1dd465082fd09be 0xae623d80d10636 0x57c2398a2f147d) (w 0xae623d82b90ee2 0x17741dc83d3010d 0x8dc3b884cb0c3e 0x143406887550a02))))))) (q (q (q (q (q (q (w 0x1c94196832f0652 0xae623d82b9147e 0x187c34c85dd04d5 0x1d5429782f100f6) (w 0x2c6203dc5010ee2 0x619c8001034a 0x2fbc0008c530eb9 0x177c43e859d0c4e)) (q (w 0xb6434c80a5134a 0xa3403d87750952 0x143428087550ee2 0xae439e847b088a) (w 0x651f81fb01a2 0x26434c88a30ced 0x17744d28093014a 0xcbc11b84cb0c3e))) (q (q (w 0x696068807b865a 0x27ca000c0010e4a 0x14343aa426b857e 0x51a000c0010573) (w 0x51e117891f14c6 0xf6c15fc2db0781 0xd7461f851685b3 0x12f41e0846905b6)) (q (w 0xcbc4a642fd8946 0xcac60f432f865a 0x69415c4339865a 0x161c03e8758834b) (w 0x14343aa832b0652 0x101c0d2872501a2 0xae61e9875c80fb 0x21f44a2862712fd)))) (q (q (q (w 0xa3415c83b900fa 0xcb419480670e7a 0x14343aa85010ee2 0x43b481a50e4a) (w 0x177415c83b88003 0x43ba82f10c3e 0x140428687710eaa 0x6068832d0652)) (q (w 0x2054594822f1355 0x4d440781310b5e 0x6964d983b880fb 0xae6196832907a6) (w 0x6643b8807d0eba 0x1f6000827109d2 0x1d64178c0310221 0xc9c40587250672))) (q (q (w 0x22b45f7817f0d32 0x32b42ef85d90b3a 0x1d5403e8699014a 0x30d434c407d80ea) (w 0x13da193c33907e6 0x306c24c4339875e 0x11ce1b1836708bf 0xc9e196832b064d)) (q (w 0x24c19384730eb1 0x16742af85e7177a 0x8dc19786210c3e 0x1f41d783390e4a) (w 0x12c4377407d8002 0x43b2807d064f 0x4258876480fb 0x1dc425c86f28657))))) (q (q (q (q (w 0x2504117873d051a 0x1f419586ef039e 0x66403d87548657 0x1ee19587250a06) (w 0x1cf411781510649 0xa0c03d8771051a 0x295c3aa407b80fa 0x1d740a685030d32)) (q (w 0x8bc19286770652 0xa4414587710e7a 0x1f4141807b0cee 0x1ee0008765064e) (w 0x1d9403d84ad0ed1 0xa8c03740018002 0x4288870a80f7 0x1cf40a4865480fb))) (q (q (w 0x4385875d053e 0x1b7c4f685ae864f 0xcae000870b0c0a 0x52c33b83d50349) (w 0xcb419483270656 0x1f63ae807d0eaa 0x14143aa82b90ee1 0x1f434c81410a22)) (q (w 0x1c2c3ae829f0e7a 0xbcc60a40018002 0x696491812680fb 0x2ee05f80bb0eed) (w 0x2fc457e8a2902f9 0x10c409342b9839e 0x2fbc01f8254864f 0x20242ce863b04f6)))) (q (q (q (w 0x52432b42558002 0x9a194c75f0e7e 0x28143c0402786ee 0xcb61ea84268657) (w 0xcbe31d80e10571 0x72e17b81cb0865 0xc4c18881a70355 0x2df20d3c5b90abe)) (q (w 0x4e44aa41ab8fe6 0x110a09cc28b012a 0xcbc0104187830e 0xce622a844285ef) (w 0xa218c0a513b5 0x42aa40038002 0x115600085568867 0x170a19ec0010679))) (q (q (w 0x4447447d8002 0x132e000854a8907 0x287a266c0010d61 0x423644e78002) (w 0x13de000897088db 0x2412289c0011821 0x44a745258002 0x1ae000806a8a4f)) (q (w 0x6b2076c00101d9 0x402f41ad8002 0xb0600082c080bf 0x9f2000c0010309) (w 0x3403b4185857a 0x72e0bb81ca80ef 0x14ae1e985010f8d 0xe1229fc51104f9)))))) (q (q (q (q (q (w 0x4421b2c01106ca 0x5c40cf4385867e 0x29443c863a82e3 0x3fe07f83648a83) (w 0xd96010806f1795 0x59407f8cc5047d 0x120a11fc3e701fe 0xa344fe43e78996)) (q (w 0x9440da817c8a87 0x20cc52941b5842a 0xb1402282c68a93 0xb1e4798312808b) (w 0x15b417685a71515 0x1556286827c8a97 0x14922abc04102b1 0x79c29c457980ae))) (q (q (w 0x2adc211458785ca 0x16dc43e88450776 0x310413b45938b62 0x1fe22d7c0950276) (w 0x130c4e145bf8276 0xcf411d80e90816 0x15942b3858d0996 0x64031839f0102)) (q (w 0x4ec06a80d306ae 0x17dc213401984b2 0x147c13c80190ad2 0x16fc317859b11f6) (w 0xf7c09d80950b5e 0x19840a286828033 0x2e3425c85c680c7 0xc144f0832302be)))) (q (q (q (w 0x2064d58647026a 0x3332069c9c7195d 0x203c36f80d5955a 0x2a644d5413b826a) (w 0x33c45580cf0276 0x8ee06788aa8277 0xf542bb8081191d 0x24c37d80e1003e)) (q (w 0x2424098812f0cb6 0x26ac36f829f028a 0x18c0688135019e 0x4ec01084b10476) (w 0x173c2b9413b819e 0x323c345867d05b6 0x1c1419181750d12 0x3441198b2513aa))) (q (q (w 0x22cc00f8013025a 0x1a0c513808501e2 0xa7c27e813b0cda 0x21625881350dbe) (w 0x292416d85cf0bf9 0x27bc26941458646 0x14045c18cb5182e 0x1ddc20681450466)) (q (w 0x1aec0378c970d9a 0x22cc09480530126 0x143460e80d114c6 0x1b7c5f285f902ca) (w 0x2e0a029c0210962 0x8cc30e8501182e 0x10341f781450bca 0x325c366877706f6))))) (q (q (q (q (w 0x38407a80f710b6 0x298c0688c1d00a6 0x17e40b288b30a1a 0xa7c27e808517ca) (w 0x8425881350dbe 0x1a145f2861080a7 0x4d436f813b00a6 0x14045a54053947e)) (q (w 0x3440708c8f0aee 0x19f40498081003e 0x4c405f8683025e 0x12c402988151396) (w 0xa7c09d81350042 0x33341178b2880a7 0x1b7c029880f0262 0x4740b94053826a))) (q (q (w 0x22ac09a88b314c6 0x3332029c0530103 0x8436f8815101e 0x5c0548a58810b) (w 0x2b5c09a86df102a 0x4a6029813b026e 0x2b5a0a2c8151819 0x2a4470417394b2)) (q (w 0x4a40a48173015e 0x4d4029813715ae 0x5043a941298276 0x203c2a741378d5e) (w 0x5ce19881608283 0x8ee16488571161 0x5c60ed81711225 0x20b212cc41b10c5)))) (q (q (q (w 0x131a1abc4070a8e 0x2544e8439f8892 0x7a441144498522 0x112611b844883d3) (w 0x130e4b7883107b5 0x9d22a7c5250001 0xc7c107828302fe 0x25bc16582db037e)) (q (w 0x83e11b859b0b56 0x101c2068a130e75 0xc7e1ae84ea84eb 0x3ac3914565860e) (w 0x259c5ea45678e86 0xe2c07d853c8ad3 0x8dc206892c8717 0xc14339868b01d6))) (q (q (w 0x15d229ec2db05de 0x4bc09a8abf01e6 0x14343cf4573826a 0x15cc45545758962) (w 0x222bbca630ae7 0xde05b8419006e 0x15cc0568077018d 0xabc4638b5a80ef)) (q (w 0x4a42ba40ad8602 0xe415780c2816f 0xc8a061c573026a 0x1dc06180db015a) (w 0x2b609a85730aee 0x206118808117c5 0x30c06d82af015a 0x15dc2b9813500ee)))))))) (q (q (q (q (q (q (q (w 0x15dc118803680ef 0xc8c2b98077026a 0x15dc03b80370602 0x20201bc573026a) (w 0x3c06340778466 0x4d44cd400f8012 0x15dc01b8083001e 0x2dc01040818ae6)) (q (w 0x2042b981351252 0x1a8458d88d28103 0xabc00780530cba 0xdc04085770106) (w 0x285448540378ae6 0x20f401b405387de 0x296201bc1350ae6 0x33643cf4081817e))) (q (q (w 0xdc0408ad6815b 0x2de09b87a68103 0x4ac04088e70da1 0x4d401b89ab0166) (w 0x2fc473813c817f 0x2cc04081350256 0x167a040c0371356 0xdc56b40b38346)) (q (w 0x14442b840378102 0x29442548bc48103 0x184205fc14f023a 0x30e0a7881501fe) (w 0xd0c04983bd0f05 0x1844270813111de 0x24f42f6887d102a 0x53c09480c30f26)))) (q (q (q (w 0x2fe05f87c917ca 0x2f2c286852b0f05 0xc8c4b38bc48187 0x84427822f0552) (w 0x2fc0a7811d0186 0x31e1758020817f 0x2f2c06dc1470041 0xfda09bc50d0257)) (q (w 0x17dc404863b01c2 0x4a403387c9127a 0x4dc3c1879302a2 0x2fc354829f0e36) (w 0x4f46448734827b 0x4dc3c180a50252 0x2fc354829f0e36 0x4dc3c1852b0f26))) (q (q (w 0xf4c0cc87c6827b 0x4ae09e812a8463 0xf4c09ecb4d0f8d 0x4a40338c5d0bb6) (w 0x1aa414f871b014a 0x1e0c3c9812b017e 0xa0c4f14233826e 0x3ac44c89cf18ba)) (q (w 0xdec1198735046e 0x29409487930256 0xa7c38d81370f06 0x2b2a095c0bf0d52) (w 0xb2c13d82db040e 0xa0c2d3859912de 0x18ec4e7856d0ade 0x4dc3c180a50252))))) (q (q (q (q (w 0x1cd411b80bf0d52 0xa9a119c29f0e36 0x47c2a2808d02be 0x3840a883051892) (w 0x8ce095841b0466 0x9ec5be82e30165 0x16642f6896f0b0e 0x15bc3e985a71116)) (q (w 0x29431d89cf0ada 0x146419e40b3846e 0xa742cf85a105ca 0xa9c12d825c854f) (w 0x138c1e7877a84b7 0x82c412425d86f2 0x3fc2ce827b02fe 0x4a41e884230bee))) (q (q (w 0x1c6c09b8783014a 0x4ac05f86a9053e 0xaa6611859a854f 0xa9c12d81a304f6) (w 0x97418580cf11d2 0x1cd411b82330f92 0x1aa409b8783014a 0x4a414f871b017e)) (q (w 0x10ca12dc6d90f5a 0x16740b4827b0036 0xa1c2d685f705ca 0x23a412d8b7d051e) (w 0x33c05980e301ce 0x8dc11987c90616 0x4dc3c180a50e6a 0xa7c38d80bf0d52)))) (q (q (q (w 0x2ce36c87ad0252 0x4a405982a913e5 0xa7c38d8735046e 0x4dc3c180bf0d52) (w 0x120c16086628167 0x4a43d686d907a2 0x1c6c09b8783014a 0x96e05f86a9053e)) (q (w 0x96c11b8c4113e5 0x4a44f9859b0aba 0x29439a823704ba 0x2fc354829f0e36) (w 0x2cc20a81370f06 0x83a153c2330f92 0x8427382530742 0x68c105801b053a))) (q (q (w 0x15bc2ae859904f6 0xf4c0d685a304b6 0x33c18587ad0db2 0x29439a823704ba) (w 0x2fc354829f0e36 0x2cc20a81370f06 0x2ce15382330f92 0x166c13d820b01b5)) (q (w 0x29409480b30ff2 0x2fc35481370f06 0xa7c38d8735046e 0x10540d684268167) (w 0x1c42038b7c819f 0x2d3417781010f8e 0x1e0c14f812902a2 0x17b409580b3026e)))))) (q (q (q (q (q (w 0x1e0c094863b0fa6 0x2fc354829f0e36 0x6c13d40db826e 0x122a00dc0a510ca) (w 0xa0c15987c709be 0x19c3e487830252 0x43a0d6c1370166 0xb6c16b8a6d114a)) (q (w 0x1e0c09483d31772 0x2cc03387c90256 0x6b406d80e1026e 0x1c2033c0b3027a) (w 0x19c203815105de 0xa7c05980db01c2 0x1c6190811080cf 0x19c203876b07fe))) (q (q (w 0x30c4ed40b38256 0x2cc07081470042 0x4dc3c180a50252 0x2fc354829f0e36) (w 0xe5c3b581108167 0xfc00185d30702 0x19c1de801d0db2 0x17dc404863b00da)) (q (w 0x21f41dd812b07d2 0x2cc09484230bda 0x1aa414f871b014a 0x8c409b8783017e) (w 0x7609b878300ce 0xf7c3e3850316a5 0x19e00e8685007f 0x1b62cd88450659)))) (q (q (q (w 0x7ac0f7816b1149 0x2d841fc821303b6 0x2ce07f822f02be 0x3844c1820f0e69) (w 0x105c19f884509ba 0x18408884270fda 0xa4411780750ed6 0xa7c38d801d0d0a)) (q (w 0x4a403380b30f8e 0x11a43f5851e817f 0x1f1c1488129017e 0xa7c38d801d0d0a) (w 0xea205fc0670166 0x17dc26e859d139a 0x1aa2061c4230916 0x38408287350892))) (q (q (w 0x1cd206dc3ff12be 0x1f244c1859d177a 0x172c2c484dd0bbe 0x1a1404c82910d82) (w 0x43e14f871b003a 0x18440cd810112d9 0x43c1bb83ff01b6 0x2fc3c180ff0252)) (q (w 0x1a1405987c701a2 0x36e14f871b003a 0x101c21182730915 0x19c09480d101b6) (w 0x26405987c70522 0x7434280bf0f06 0x32ea06dc29f0e36 0x43e1098b5f1552))))) (q (q (q (q (w 0x5fc4da844b1219 0x1ef41178099042a 0x4a405f878301b6 0x1a1405987c700ce) (w 0x19e14f871b003a 0x57c62e85db0331 0x26403387930252 0xa7c38d801d0d0a)) (q (w 0x2b3c42a40b38f8e 0x1e0a05fcab506ea 0x2644da40b38166 0x4ae075843081b7) (w 0xd0c05f86a90032 0x1b64059829101b6 0x19c3c981290f5a 0x1c6c00e86850f06))) (q (q (w 0xc1445240b3853e 0x11940cf8061035e 0x23e41a5834908ba 0xa7c11782150426) (w 0xfc0598067003a 0x8201fc01d0d0a 0x2712033c03f03c6 0x219460340b387be)) (q (w 0xfc01081290166 0x1a1403387c70522 0xfe14f871b003a 0x4b4079831d0c21) (w 0x1e0c3548a27029a 0xfc0498099012a 0x74342829f0e36 0xfe2868bca803b)))) (q (q (q (w 0x19e2a282db07b5 0x1fb42fb84dd0b72 0x31045de40b3884e 0x4a405940bf8252) (w 0x1fb2059c01d0e9a 0x2cc3e4813789be 0x82059c129080e 0x2f4460b413d838e)) (q (w 0x271c010416b9022 0x150422881de835b 0x71e2698796835f 0x620f1c2e10489) (w 0x3ac21b80df0d72 0x176c23b817b07d6 0x1b45de40df86f6 0x37e06f87110e56))) (q (q (w 0x2872118c3c309a5 0x8ce22383c105fe 0x1a5212dc8471279 0x1c1c35c872f0032) (w 0x1c1c644869284bb 0x1c62139c2910e22 0x3442b786250d86 0x1c1c34987db01d6)) (q (w 0x21b214ec2730e22 0xff406d42a78946 0x32245ae86a70553 0x7c14e827304ba) (w 0x9ce549802084bb 0xcba14ecb8f0041 0xabe01081d70faa 0x1a52159c2b90041))))))) (q (q (q (q (q (q (w 0x26a42bd41d783ae 0x10341bd84df099a 0x24f42f688d710fa 0x21dc2a183ba8573) (w 0x1cea16bc7e10b32 0x2d5a175c72b17ae 0x1744241430b9056 0x3264383406980d2)) (q (w 0xbac396432f8d26 0xcf6590802085d7 0x62e0c584330b05 0x7b21a4c7e50f15) (w 0xc365de81ed861a 0xc5a1bcccb905d5 0x1ad426682b9080e 0xc5e1e9847b0e22))) (q (q (w 0x71e43b82d7038d 0x1c7a1c0c8771036 0xb643cc4317862e 0x1e5c3a185b5168e) (w 0x6140528c990702 0x157c1868a52830b 0x1f2186c5b90b3a 0x5cc24c407d81f2)) (q (w 0x335200ac0150666 0xb8435e4333814a 0xf4c26f82b9198e 0x1ab4052885c8703) (w 0xe5e44383d3054a 0x11621dec0a51931 0xf0e1c4899d014a 0x3a0ebcb4703ad)))) (q (q (q (w 0x296c2f6400f8026 0x6ac40840138186 0x6ae5328b468187 0x9fe13f83071669) (w 0x2c3a1f5c48916f9 0x6aa058c22d0162 0x1d5c5c141ab87a6 0xb6c18383090626)) (q (w 0x25845d143098782 0xb844b743ef9732 0xfde3a8871f0f9e 0x91220bc2e10985) (w 0x1e5c33e8b0d052e 0x131410c886a852f 0xfbc26e82db13aa 0x133420389450a8e))) (q (q (w 0x1ae4391872d1972 0x10a4251847b088a 0x246a1f7c27d06f6 0x841028209057e) (w 0x32e40e3420981d6 0x1c1c16c80a50b6a 0x106613e87230e72 0xc5c26684a71439)) (q (w 0x56c11b8713110e 0x15f42e6842b03be 0x11ec22281fb177e 0xf4c0c2415b86f6) (w 0x82438487450ea2 0x9f420c850d02b6 0x3120adc50f0a1a 0x9f4052872d1972))))) (q (q (q (q (w 0x1c1c286827d06f6 0x152a062c50f0e46 0x1f1c4098237014a 0x3ac3d287510e3e) (w 0xa3420e418586f6 0x77e44383d3046e 0x11842c882df0afd 0x15c2dc84cb0866)) (q (w 0x28c3ef864f0bee 0x1c4c38a86b5013a 0x4940ef83bd1932 0xf4c1de41df81d6) (w 0x77c38487450413 0x314286827d030a 0xde2062c50f02b6 0x1c1c286827d014a))) (q (q (w 0x15520adc50f018a 0xfdc2d5855d1022 0x1d4a0c2c0eb0e3e 0x9f40ef870902d6) (w 0x143c0ad81850a1a 0x24f2062c0d1018a 0x1c820adc72d1972 0x5ae15287a70862)) (q (w 0x1e2a0c2c0a50479 0x166c42287970fbe 0xa34286827d13e6 0x1c4411b87430f2e) (w 0x344062872b0a1e 0x77e0928ad6818b 0x15c2a740c5818a 0xc5e2868cb8847b)))) (q (q (q (w 0xb021bcc3d30aa9 0x16ac2a8855d0a4a 0x88c11081ed050a 0x10de22a85128863) (w 0xfda223c0e10879 0xd9c07083e51992 0x1ce438f850d04fa 0x3141b1850f0ee6)) (q (w 0x20e42b78a0e88a3 0x143413e80a505ae 0x11561b183170e0e 0x8dc14680e1139d) (w 0x1166170872106ce 0xf4c5dc8a310e41 0x6da22cc45908bb 0x8fc203845904b2))) (q (q (w 0xd8c37c827d1222 0x1144062850f08aa 0x1e9c0528954836f 0x14341f2827d08a3) (w 0x1cb43af87130ae2 0x6de28780c5036e 0x34216bc0a505ad 0x3844ed41b7836e)) (q (w 0x9f41e980a51072 0x1d4428787090a1a 0x3141b181b70e8a 0x2e645df8be2836f) (w 0x2b5c0db44559426 0x2df439641b7824a 0x1b6421b44598e72 0xe1c08844378f5a)))))) (q (q (q (q (q (w 0x17f207dc0fb19ae 0x7c40ed80fb163a 0xcca230c77301fe 0x219400d8433059e) (w 0xc4c16385b101ce 0x17dc212401b846e 0xc4e1108666859f 0x20242f680cf059d)) (q (w 0x154411282c10fa6 0x1b843da83130ab2 0xa1414487cf014a 0x38c00d42258e3e) (w 0x1b841448225058e 0x25543e782e10e3e 0x9f405284610f9e 0x1c7c2578a3f0a1a))) (q (q (w 0x111439c87a50f8e 0x6e06281b70a1e 0x116428e82db12b9 0x16d42f8863107b6) (w 0x9f405282d70422 0x3fc0f881db0a1a 0x2f0c0674225862e 0xc54286827d17de)) (q (w 0x18bc2dc859d108a 0x91428e8af90c62 0x28fc112873b09be 0x1cd418b87070b8a) (w 0x143c39786b90e5a 0x89600d80c5036e 0x76c07d8b1d0d6d 0x91607f82db0842)))) (q (q (q (w 0xa3407f80fb0d6d 0xa3438d8a3f1842 0x6dc00d850f01fe 0x2fa163c0c504b2) (w 0x1e8438d83d3014a 0x16dc42287de859f 0x96412283110627 0x1f7a122c50d04fa)) (q (w 0x91416bc2d70be2 0x916286827d07a6 0x335c2d8839b00cd 0x384432841b01f6) (w 0x1c4c11b841d13e6 0x28fa033c50d024a 0xb1c1678067048a 0x894286827d04b2))) (q (q (w 0x6dc00d80c50a1e 0x17c41a9858080cf 0x137c3ef89b513d6 0x8b44f8424587a6) (w 0x91404980dd0072 0x3fc22286b70106 0x1c84170845d008e 0xa3438d8a3f1842)) (q (w 0x3fc14189210ae2 0x143c112850d04fa 0x19c0db801b018a 0x78c16b87208073) (w 0x1144389424587a6 0x9f40338039048a 0x143c00d82250a1a 0x26ec160401b83be))))) (q (q (q (q (w 0xf4c17285510ca6 0x1d1c143828f014a 0x17bc3ef40398d7a 0x19e26f823703f2) (w 0x7f438480390ea1 0x3ec3a984df00ce 0x1afc286827d07a6 0x1c2411b8a3f1842)) (q (w 0x1cfc06280ff0a1e 0x6dc3a687510e46 0x49456b801b0e8a 0x1d413e401b81a2) (w 0xf4c0098b7c8073 0x2f841404013814a 0xdec13a83aa80cf 0x2b2413e8cb902fa))) (q (q (w 0x113c56c803d0a22 0x20dc1b1872b06b6 0x3163968739075e 0x171c045802707d9) (w 0x19cc0be8bf904ea 0x214c17e8019045a 0x171420c82d90b62 0x1ce439680c50e0e)) (q (w 0x24ec395872f0d72 0xd6c22786ff15b2 0xd8c251880304be 0x9e00d83af106e) (w 0x8641068a470501 0x24c165843f046a 0x17a417685b90abe 0x6fc0758c2906f6)))) (q (q (q (w 0x2b242b2817c818b 0x3143cb878b007a 0x2b6449d851104fa 0xd6c2518803089e) (w 0x3161d7883706c6 0x2b6450980b11439 0x128c401835d075e 0x2c606283af089e)) (q (w 0x49c1f980931405 0x9f42d5855d0bce 0x6fc07583ad0596 0x200c12f835b1276) (w 0x8dc1d788370946 0x6242938a60818b 0xb2c16282530306 0x21942d2817d1046))) (q (q (w 0xb6417e85b1045a 0x1b2c3c687970f22 0x9c0588237018a 0x20dc40181bf06c6) (w 0x128c227893b15b2 0x2d5a013c01b075e 0x7ca058c0270036 0x104c01e40fb8036)) (q (w 0x9c00d80fb03fb 0x9c00d8cf11482 0x2cc1ee823c841b 0xa344e8856b0cc6) (w 0x3ac36c87ad046e 0xb2c0c18556844b 0x8f643285a51046 0x134028808d0241))))))))) (q (q (q (q (q (q (q (q (w 0x1361ae836b0222 0x164423783590b69 0x42a883dd006a 0x15ac40e80570a4a) (w 0x1d9c02683750686 0x12b434187a90daa 0x27442248209044a 0xb7416d8237051a)) (q (w 0x2f4c07584c305be 0x14942c88550806b 0x198c11e80430b62 0x8dc3d686d90f7a) (w 0x3ac26182df05ba 0x17c2d885908087 0xb2c29285a50aa2 0x121c1af87a90daa))) (q (q (w 0x26c01a8043095a 0x274416e82df0142 0x2f4c5e580eb0986 0x9c00d80fb051a) (w 0x33c4058820d046e 0xe1201ac0270036 0x151a021c25901c2 0x130c16d841b150e)) (q (w 0xd94167827d0086 0x136520828d075e 0x169c30d84850595 0x146c1ee826e80bf) (w 0x16cc31483150a3a 0x106c2a284dd00be 0x130c16d82dd05be 0x12b436a828d046e)))) (q (q (q (w 0x2941e9894280bf 0x335c13e841b06ee 0x13402f80e10086 0x76c08c8a41051a) (w 0x6c1d78365160a 0x2c401a80fb01fe 0x6c0138cf1004e 0x6d40c68066804f)) (q (w 0x32644e18093080e 0x1c13e83d306f6 0x3ac01e81970a22 0x21942d281e8806b) (w 0x13631d827c8087 0x2a0c26081c90a69 0x6fc11d853e80bf 0xb8452982190426))) (q (q (w 0x7944bc885e80cf 0x16cc2d288531116 0xfda046c2e10b62 0x3ac0468067184a) (w 0x1ce43e787970c46 0x8645d9824680cf 0x14e204dc36314a6 0x169444582c9141a)) (q (w 0x132058c5b10b66 0x8fc200880701c2 0x157431b8539080e 0x1c7c0f685ab0b4a) (w 0x2c45278a530136 0x124424c849b037e 0xb84010806706c6 0x1f0439c87cf0962))))) (q (q (q (q (w 0x11ec00d83af0f6a 0x9f465c82b8809b 0x203428d40678d72 0x126c21285f10fc2) (w 0x864474840d0a66 0x212418a40fb881a 0x14442e280fb031b 0x19e26f840d00ce)) (q (w 0x3ee01e84b91765 0x3fc1c588070d75 0x1b1c65b83ba836b 0x9f465c80a509fe) (w 0x3ec0da85c50e0e 0x19c39583630922 0x1ccc26f84b10042 0x11ec00d83af0e76))) (q (q (w 0x27d20dac027009a 0x246c045840705b6 0x6fc0be89c30d16 0x864116837b08ee) (w 0x9f41528217056e 0x65c0028c451766 0x1e64092803d0a22 0x80441141e99936)) (q (w 0x13642d4859903db 0x80611b8499037e 0x208c26c81a10aad 0xb7411b859d0abe) (w 0x8020d0c4c305be 0x6842f489e506b6 0x8f42d8420188f6 0x19a2104c28d062a)))) (q (q (q (w 0xf7423e81690446 0x102c204846d0a3e 0x8240d082010c62 0xa3426182dd05be) (w 0x840f48721046e 0x326c3dc86e50962 0x6c1d787990f86 0x6d4013804d08f6)) (q (w 0x22c13189f48343 0x65c15b82510502 0x101c25880b50042 0x2ee43c882970506) (w 0x9f41e9838103c6 0x140038c450a22 0x22e170847b007a 0x774510829502b1))) (q (q (w 0x23447187150082 0x10343ff8417069e 0x2d617084df01d6 0x145c2d8844d022d) (w 0x1e44388828d168e 0x2d208bc2e109be 0x68404581171866 0x13423d801b024a)) (q (w 0x5ca045c1b5004e 0x91413e88070716 0xd9a05ac0ff051a 0x19042af82c901c2) (w 0x1c845d482e10a6a 0x126c07d81bf016a 0xd941b184910932 0xebc02681b50116)))))) (q (q (q (q (q (w 0xca026c0270036 0x137c1a781bf09ae 0x1262019c02105c2 0x16c40df8853185a) (w 0x1312045ca53144a 0x157c30e863700be 0x17e2f485e510a6 0x22dc02f833b1851)) (q (w 0xdec04582191766 0xa4c14a808104fa 0x137c3cd86cf075e 0x1c4c019841105c2) (w 0x1e2c1a48021082e 0x1e9c00d879f0962 0x11ec026872d0f4a 0x11ac27b405f804e))) (q (q (w 0x1f8429a851b03ce 0x16cc2da85a51116 0x103c02f8a4f0b62 0x1e2c1a480330822) (w 0xb843d284df08f6 0x12c439680270f4e 0xce00d804d0f3e 0x2c4527809b0ae1)) (q (w 0x124424c849b037e 0xb84010803306c6 0x1cb43cf87a70962 0x9c00d83af009a) (w 0x6c01389770067 0x6c01981f2804f 0x17e08c8020809b 0xd5405081f9086d)))) (q (q (q (w 0x238c2d980e701c6 0x105c28b81e312aa 0x290411b828d168e 0xb8402684df03fa) (w 0x6c0198b57004e 0x9e00d803319e2 0x31438480350e89 0x113c25283630e86)) (q (w 0x6c1d78cdf106e 0x9c3a987510e46 0x38421e85668067 0x6c66f873f006b) (w 0x104503404d804e 0xb2c4df85330142 0x157c2f38637024e 0x188430f88d71012))) (q (q (w 0xa3c0ac4041881a 0x2b1c16589bf0092 0x17b42ce855f10a6 0x24b417282e30bee) (w 0x114c212840d046e 0x14c1be8041098e 0x9f42888709046e 0x1d1c35e840d0702)) (q (w 0x12c425684df0e46 0x18dc29940418e96 0x235416584070b4a 0x126c07d8709046e) (w 0xd8c24c8491037e 0xebc02680410e86 0x1d4401984df0e46 0x1d2c258802119be))))) (q (q (q (q (w 0x9c3a2801b004e 0xce0c18822804f 0x8201cc0a50071 0x95c13b40418c2a) (w 0xcc2a840498286 0x124050852500d6 0x14d2019c0e901ca 0x158a024c43b0872)) (q (w 0x1c9c13f82fd045a 0x9c58282610e0e 0x12c40108b570e72 0xca026c01b0e66) (w 0x166c1888a2105d2 0x1d40ad40338b6e 0x1cbc3958033108a 0x1ccc13087070d72))) (q (q (w 0x1c9c070843d0e72 0x1fcc3ef403396ae 0x1cb403a827d0c76 0x98438385c50066) (w 0x6c39c804d0e76 0xc0c4a24033804e 0x1dcc026c11106ba 0x1d2029c7cf03e6)) (q (w 0x3374026406b804e 0x9c026c4a308f6 0xf0c1e98c888103 0x9f40408cf117a6) (w 0xcc130812500d6 0x9c029801b004e 0x5ac13e40818036 0x2041308c9b00ea)))) (q (q (q (w 0x3842c94081804e 0xddc26e83a88117 0x11fc4a1851d049a 0x8442038631071a) (w 0x9f41e183d30026 0x7f45208075051a 0x2c140ed8cf1024a 0x3fc1f2861306ca)) (q (w 0x20412c801b00a6 0x9ac31d4013804e 0x984390828d07b6 0x17dc2dc88090b3a) (w 0x1d413e87a70fbe 0x9c00d80530026 0x29451c40138066 0x1ac13e82610e3e))) (q (q (w 0x1e5c3d285f301d6 0xcc009852f004e 0x261c1b781c880a7 0x1ad420686fd07d6) (w 0xa5414682930e22 0x1c42040c3d305c2 0xf4c040825b0356 0x1c4c2b881848103)) (q (w 0x14c13080810f16 0xcc009802708f6 0x2902029c06b04fa 0x33c420681fd1462) (w 0x9f402981f317a6 0x4c170801b00d6 0x1dcc21e40538066 0x14e42ac80ce8103))))))) (q (q (q (q (q (q (w 0x125c529849b03ba 0x6fc44585b10bda 0x15b43e98289050a 0x29431d81a5064e) (w 0x98438f807504fa 0x1e941b1808101c2 0xb843da86e103e6 0x22e04581a48137)) (q (w 0x28609380e11071 0x77400180e70591 0x28c11c88210b1e 0x294c54180a1013a) (w 0x17dc2dc88090abe 0x1c5435a88870fbe 0xa5414682930ae2 0xe1b1847b05c2))) (q (q (w 0x1c4c058c4470c75 0x1f4c42287df0ebe 0xc52785b10b6e 0x7ec130807504fa) (w 0xcc00980530136 0x6c246801b004e 0xf4c1e1808a8007 0x1d45a3828d04fa)) (q (w 0xc67881fd1482 0xb8400d81250136 0x9c02980330026 0x9f41e9812a8007) (w 0x9c130870900d6 0xc3a187510e46 0xc2009c0030e8a 0x9c39f81110e7e)))) (q (q (q (w 0xc66f80130006 0xf02001c1df0036 0x55c0c5401380fe 0x21c010401b8346) (w 0x38c00d827a804f 0x28200dc237177a 0xa0c49c40318fe6 0x12f445287df08d2)) (q (w 0x84c0ed81ef03d6 0xa7c38d8a3f045e 0x10f41a685848067 0x1c7c4438033126a) (w 0x9f407f829f0e1a 0x101c1ca83b28067 0x24ac0bb83cd1696 0x7ac2138425070e))) (q (q (w 0x44442280e103b6 0x8bc2cd81950426 0x244c55d817f0666 0x3fc00e8a3f1842) (w 0x28e2029c331014a 0xd34070823f080e 0x14c1b18935087a 0x9f401980a50662)) (q (w 0x14e14f87128067 0xce01980871199 0xddc214845f0809 0x1ae1b184c9098e) (w 0x24d41a68335047d 0xcc1b1833100ff 0x137c4f5403381a2 0x7c425e873b08d2))))) (q (q (q (q (w 0xf4c10981db03de 0x1cd451f822f01fe 0xf4c01840878e5a 0x1cb4018c3630fbe) (w 0xa7c38380a5010e 0xcc39c80d104fa 0x51c5a540338a1a 0x1e6426f8796810f)) (q (w 0xc14025408b898e 0x1c840a88111116a 0x25c4e18407081a 0x1c445da832f06f6) (w 0x49414f870d110e 0xa4406f404b84fa 0x3ac1e981470cfa 0xa7c117819518f6))) (q (q (w 0xef452f409b814a 0x31e41618ba28143 0xe5c44c84a9089e 0x28427683d306f6) (w 0x26c0108a3f003a 0x12c0528125053e 0x336a04dc27d0066 0x29404d872b062e)) (q (w 0x12e019827d0096 0x137c148863d11f5 0x1e5c33e87990137 0x344286804a8143) (w 0x2b1429887a68097 0x15b42d3861b12de 0x3ac1bd88111132 0xf0205ac0a50f16)))) (q (q (q (w 0x2d463c844f18d2 0xcc0258053119a 0x344025872d0aaa 0x2941a48194816b) (w 0xcc02580530aaa 0x12c39680b5045e 0x1c82019c50101a2 0x12e389871110ba)) (q (w 0x8ac11384f1001d 0x3a029c135064a 0x4d44418a631252 0x2d609488cc801f) (w 0xcc010812912ad 0x2eec1808bd4818b 0x165c2d382c5037e 0x19e414182db177a))) (q (q (w 0x31411780530646 0x29409a8125046e 0xdc428829f09fa 0x4fc32840c58066) (w 0xce01980c50e5a 0x342062c1290f41 0x743d040338066 0xdd454b8a8e803b)) (q (w 0x214c2e0837481bf 0x3644f485ed0686 0xcc417840d9881a 0x322c28182ba81c7) (w 0x5c40ed818f02ee 0x8bc13e8213042a 0x3ac5e980ff053e 0x6a07dc033028e)))))) (q (q (q (q (q (w 0x39c0fd805900da 0x51c34180fb012a 0xcc00e84ad0cc2 0x12b40a386828037) (w 0x7400d8195012a 0xa7c5208033045e 0x51c58b401b8066 0x43c1c8806080b3)) (q (w 0x1d9c0a380750332 0x38407584ad17a6 0x6c117801d0066 0x1d40cc86f680db) (w 0xe409387d30bda 0x74019806d095a 0xcc14f8a410036 0x16200dc01d147e))) (q (q (w 0xa7c052827d0352 0x25ec21e405981c2 0xc141e0406d81c2 0x17dc2af81b881cf) (w 0x9f464a83d5084e 0x2841588503114a 0x8bc0a3867d01ce 0x3ac02c823716b2)) (q (w 0x20202cc01b00da 0xff452b406d8062 0x1fc43cb81470cfa 0x66403a827d00da) (w 0x38407580590072 0x6a202cc0330036 0x8bc19288a50226 0x51c29e8b1680db)))) (q (q (q (w 0xa9c04a829f0c46 0x229403684250a06 0x16a42cc8ac70506 0x8540df817f0596) (w 0x294422827d0426 0x6c11b8195041e 0x1b602c8033045e 0x38c0a38b0104f9)) (q (w 0x9f431d87d30bda 0x6c02c806d00ea 0x84c0df83268103 0x29404083c105b6) (w 0x164036807504fa 0x6a202cc22f0036 0xd8c41c406d81c2 0x1b413e80970103))) (q (q (w 0x19c454d80e1024a 0x6c14f8bb5028e 0x201c2c2406d80b2 0x252a050c29f0352) (w 0x13e457c40eb876a 0x51c33840fb9772 0x10345d480fb1536 0xa7c075871f0e42)) (q (w 0xa7c583823281d7 0x28438880eb045e 0x28614f80590036 0x3ae14f815f0725) (w 0x49414f8147012d 0x229416d832681f7 0xe4c56182b1037e 0x9f407580fb0096))))) (q (q (q (q (w 0x2d6411783af0142 0xa7c01980590036 0x3ec4ed40a180da 0x2840cc8075110e) (w 0x16614f805900da 0x84258806f0fe1 0x22cc5f3406d875e 0x1a0c0a88a63023a)) (q (w 0x16401080950962 0x31b409340a18066 0x6c11b806d0142 0x1b601980590042) (w 0x6643e040a180ea 0xc1461e40eb8062 0x30c203840d0f86 0x3ac3c881990f82))) (q (q (w 0xe425880a104fa 0x8400d803300da 0x164010826900b2 0x33c200dc033053e) (w 0x1d7c21e40598066 0x6c02c80e10692 0x2540a3867e80b3 0xa7c389822f032a)) (q (w 0x1e7c51d80590036 0x2772036c0330036 0x51c043867f0672 0x18ec2b785990f4a) (w 0x1d413e829f0e26 0xcc00d879f0332 0x1e7c51d806d00b2 0x15a200dc0330036)))) (q (q (q (w 0x14c19186791612 0x2d409a8125045e 0x29fc5ea40538036 0x4941178b590cf2) (w 0x12c43304059826a 0x4fc02980590042 0x28ea029c01b0066 0x1e7c678805980b2)) (q (w 0x6e019801b00a6 0x14e00d803316ad 0x6c14f80390e0d 0x1b60a386728073) (w 0x32e4018872b04ba 0x66403a873904fa 0x49401c84b10042 0x1cb4019829f0e66))) (q (q (w 0x1ccc02c80530036 0xc6029801b0066 0x84383809500d9 0xa7c01987330962) (w 0xac439c40398036 0x14cc16d84df114a 0x126c39d875b0a72 0xd8c2488837127e)) (q (w 0x39c0294059845e 0x1b4290873a80db 0x222c2f680590e56 0xebc396856d0fa6) (w 0x8418580530062 0xcc00d87330962 0xa44281873880b3 0x10942fb859d04f2)))))))) (q (q (q (q (q (w 0x19cc250840d04fa 0x1cac07381470e76 0x38410a843d02fe 0x8bc01c8059024e) (w 0x1ccc39384b10042 0x1cb414f87070066 0xc602980310036 0xc4066800f1475)) (q (w 0x1cb40198733024a 0x4400a400f8036 0x3162005c3370016 0x3332008c0a70dc6) (w 0x203c1ba83c9015e 0x4b200ac0210262 0x24d200dc1050e0a 0x59440a81310792))) (q (q (w 0x540fd806f0036 0x5607f829f06c6 0x4bc40780d512d9 0x1b7c5f286d08037) (w 0x13c00d4031902a 0x3332019c12f02ce 0x2f5201cc80f09d2 0x8bc0ed86791542)) (q (w 0x741c48a3f0952 0x14e07f800f07ca 0x6c02cca3f0039 0x14c043c01500db) (w 0xe2c1c9405381fe 0xc9449f82b10bd6 0xebc0378b59045e 0xd8c07f800f053e)))) (q (q (q (w 0x157c46b806a8143 0x23f43ef85f70bda 0x1434280827d0d5a 0x3c34a82370142) (w 0x2d6c191406b81c6 0xe2451f8ca1045e 0x3c350806b003a 0x14e07f808700a6)) (q (w 0x113c035c22f08ad 0xf4c26640a182be 0x1434634827d06ae 0x2841d7844518f2) (w 0x11ec34f86a10d1a 0x3c0af86ad0946 0x30c03581b28187 0x19aa035c00f0952))) (q (q (w 0xb6c35689290ab6 0xc8c14182b115de 0x2d6411783250cf2 0x30e35384b10042) (w 0x9f4066c3d30571 0x3c34f868d0a1a 0x140435640d588f6 0x1abc06180d501d7)) (q (w 0x126c4d840c3801e 0x2bbc16d81bb07d6 0x19e4191827d0d5a 0x8bc03a8199064a) (w 0x20b406181b316b2 0x1a84029806b0d5e 0x2c245ad406b801e 0x28fc11783250646))))) (q (q (q (q (w 0x1ae007806b003a 0x11c40278553125d 0xf02027c12f0282 0x2841d7817905fe) (w 0x294406440c38946 0xcc09883a1131a 0x34097898f00a2 0x740368a3f000a)) (q (w 0x1ac029829f01ce 0x8bc594813081ab 0x17e207dc29f0072 0x43e18e86df144e) (w 0x45e40a8be50bf1 0x43c13e84cd0656 0x1e7c20686d50dbe 0x38406c410f8f22))) (q (q (w 0xf4c0988093025e 0x43c0cc88eb0f82 0x12c43e1879f0f22 0x36623d80fb0042) (w 0x34e117888301a5 0x43e36f880f0eed 0x17f436681550199 0x9f423d86df101e)) (q (w 0x1ac2868053021e 0x1624018867e821f 0x1e2c3d387a506f6 0x9f4280810f0063) (w 0x35406c80d10a1a 0x2d0a087c06b00a6 0xe3a08cc59d0abe 0x4642f485f718d6)))) (q (q (q (w 0x3841ad84a1046e 0x9f4049812f06ea 0xc7440a81310056 0x3440698021021e) (w 0x354035805301b2 0x28fc426812e80a7 0x1ac029801d00da 0x1a4c07f808680a7)) (q (w 0x1ae14f8053001e 0x1a4c036c0fb1475 0x290414f8719001e 0x30a043c053053e) (w 0x2a2426640c3916a 0x11ec0618721081a 0x1ac38887130d6a 0x14c286827d088a))) (w 0x34c02c8087053e 0x14e04380d1010e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14315123814493904920648),(1,136352328269855),(4,98967590600839),(5,1925315),(7,12953534495),(8,4125794409231288888138392282597397246993645578),(9,1139539913509126318),(10,8670956109077239038111),(11,80273610948624),(12,20106601917395090568547027024315932697),(13,8633913992244767219850),(14,15705055338),(15,14362787926),(16,1425454),(17,1728663),(19,128655813247022),(23,7305734908138730094727),(24,5111781304272067338687503481364535),(25,579425459663803995565694648479),(26,71031550103853450651754523),(27,1761313),(28,71032878224384720595312774),(30,1035928528602734689),(31,15705235503),(32,1053944579668107310),(33,1022591367418737079345844994074),(34,1414163272303001611),(35,14564114486),(36,208915598712892),(37,41875103883163380187813894444103753750),(38,16980467826),(39,8671010146224715333791),(41,873804443065516064),(47,70730646787499857239875630),(48,76171477274752067051053208),(49,1035911484024823841),(50,1053962170780434567),(51,2765553772382679053106369476846001919439093792),(52,56826809262115181792102282274938617926),(54,8671005648671395274855),(55,1058470171944370350),(56,120410684801138),(58,1761394),(59,869293696008568865),(60,10201079841),(61,8671010166566418759794),(62,12550840467),(63,1058472920723570882),(64,581898012834786702400650739734),(66,87971601784878),(68,76171477274750967002562732),(69,916151800548384033570558787634),(70,6510963002542203947807878729392159),(71,120411087610010),(72,8117526762519073603724),(75,963870386419859479),(77,309521584070576429813651939350),(80,626468692609102396873896099955),(85,74961887300266249642098785),(86,1035933478015516705),(88,708172734943687527151253585951),(89,4746383463504526401794694638403639),(90,15704899617),(91,1135012669817847841),(93,9298127374490807648380),(95,34760196378620094985986070),(98,15704342561),(99,8633945524036879212590),(101,98968060395688),(102,2535600816706494325583344669311008),(103,1010265462141132823407740248096),(104,1892466),(107,16980582616),(109,29319698144463384547164185),(111,1035938977184866474),(113,15772377202),(115,16980467905),(117,127004197191710),(118,14942272559708702466054),(119,986393883255758912),(127,1794187),(129,8080511661237051899962),(131,86869069389854),(136,1736898),(138,1116995523670524024),(139,8486222937268216217702),(145,4746544416868639605415102110752920),(148,794657),(155,37783396492990288788652064),(156,37783174906860529969782809),(157,6509830169),(158,102815948431406),(162,58034343015762250901307456),(174,203417369329699),(175,16980582593),(176,873792345753075846),(177,581900129672843494267743715462),(179,8634112174269348044970),(180,14905419600110310195234),(181,5111781303063953018170733110747162),(182,10671562891),(183,873797843311214726),(185,94018043199622),(186,106115422879904),(189,36573843362474465589395478),(190,98967791960232),(192,139102516641906),(195,93696215596118192817561625),(198,3579082717203257491488),(201,963870935370252352),(203,824254950284402785),(204,2039922),(206,117660295028871),(207,1035927981128999046),(211,71946777714161043026866710741162213408),(212,129207314866330),(214,15503532078),(215,10505725098022843752266862011004689251791003705370),(216,6369444173129812637842476311650351),(219,9150643533478849101855),(225,74962034730069009176444955),(226,1053948428227567776),(227,8539508527287539113596986302324758),(229,1058448728984494195),(233,71031291804385585078034547),(234,1139547606466412574),(235,435600479280990322611738818990461361061918),(236,1053937981860438154),(237,1053944578930204810),(241,309521584070535900715809177632),(242,94905288935630121780789279),(246,11437526296992653131825),(249,136355147202680),(250,8670956105228142829683),(251,4340886313113935552088324729733150),(270,117269494144196338226946082),(276,11879686190),(280,284753715345052498620337020950),(287,1058466873409618054),(288,9150296712870456139806),(289,102816485367922),(292,869290945954390046),(293,127005807804470),(295,819754100241612915),(298,71946777681972486200700469567958466566),(302,19915346241570119168204007144909725310719321382934),(304,1499250),(307,134704470073458),(308,126456051449903),(310,7158183480145334026354),(313,11806681854848652394528),(314,71031254906359749077065786),(318,14362820694),(319,139103992979570),(332,118210050777247),(333,1099002567986659442),(334,129205569806382),(335,1581239),(336,5111736738430579021288643240517664),(337,129208120270962),(338,1135043459901522009),(340,299612622925981818126145421337),(341,7158178972145177116786),(342,15705333875),(343,4766829272729370187430001906024479),(344,9187347845152077373612),(345,129205166882862),(346,1139547609419481246),(348,20771641890459601515178760084308377632),(351,16980467773),(352,963203790936997240536834424849),(364,96723400680084068257685536),(373,5111707018196643132216373019934742),(379,708172733762614003680923615263),(380,100067303481398),(382,626468691428434179221510086688),(388,792358098851377534704755941408),(390,589389831027239135962893374267281216110614),(393,1445722007349682208),(395,1117019713663868986),(396,2535600816706162261670369016897568),(397,139103724642491),(399,139101241573557),(400,120410819158130),(403,18136064199188913963876374),(404,13087801377),(406,1585320400987095065),(408,195),(409,93695994163116321102151711),(410,14832853186),(414,1058470170803527726),(415,9335038907827223019674),(416,136903761871001),(419,4464548950738848653329),(430,16980353218),(432,963886882650996851),(434,1035952173807517870),(438,96722736381093845670412320),(441,129207784497329),(444,1040433776624935001),(447,128658297241686),(448,31904007499654687444016952791397785632),(452,128658296782878),(457,1117019165787865203),(460,2028471242300489109506482273075206),(463,111829918476949987696984103),(465,98967590625448),(466,6936818041063652671602),(469,29319845736440270149992480),(471,15436898419),(480,16980467900),(482,986391135013650600),(483,98967926169768),(484,896316391606640786),(485,1139540462795399282),(493,11806461178467179749408),(496,139104932905062),(498,139103993290946),(499,247613398103517339262421909510),(503,2821381866772867573249833782817338783588368416),(506,139104932946114),(507,6369300612286909530330409959120922),(508,9187347846251589001384),(509,98967590600871),(513,106115489947801),(527,100617126207534),(533,194620672491619),(534,14832836802),(535,98968060436655),(536,86062899969516624201809365889015948418143135778086922),(542,129207314694298),(544,129207314882754),(545,11437526309087280939033),(547,129207314694171),(551,76473708734156024967446643),(554,9335110974217823576160),(557,128108608225455),(561,8670834501989950545984),(566,299613227610234533879222730786),(569,11585613748461541744690),(572,76171477274750966398550184),(574,1824012830304206920),(576,37783211994006760236449824),(581,36574286124867380379582496),(586,129207784300683),(590,3579064702804748009504),(596,2072749),(597,138554371817644),(601,6899902032168378056819),(603,130307765690538),(607,1058456974516346995),(613,1751918947952836614),(614,19109802627395240610011181250072821792),(615,68312389427989571186147442),(616,8080637785666051260531),(617,12618090910408166268950),(618,1135026959375114256),(620,777502511240898437642916806682),(621,1666451723256750181),(627,15089702383366206349318),(628,1058472368484507787),(629,1139531665024450741),(631,37783211994004011390222378),(632,12147998753),(633,15385102504420222361626),(637,252569993078376515249381892130),(638,12214255649),(643,136352327729185),(644,767579045237236939775961128998),(645,12550774830),(667,14020088509750865256508),(669,34760196392146285420027926),(676,309504657079788835163043348512),(678,12953542815),(680,14315123789751604543522),(684,15089887040847405711394),(686,3514655),(687,3547451),(688,37782916774058281973399612),(690,16980132021),(696,1116998272918749241),(700,14351814606019314769937),(708,37783396492984790827851801),(709,134705946779861),(714,10671570977),(716,3449143),(718,3547447),(722,3383611),(723,3416379),(726,14020088512500852293692),(732,3547457),(733,3187043),(734,284755831075917288663650066470),(738,9150449853955188408377),(743,2535600816705977789725482202652727),(746,11437733493362508881970),(747,103367400765086945107173401),(749,284755528881373903497283764246),(752,105563720712225),(755,3514715),(761,1135043460169924701),(762,2040035),(766,1116972981198831736),(772,12953460782),(777,15705358563),(779,9334921798841869369497),(781,3416435),(793,1103488024195801248),(797,10551929453568162258970),(806,1035930730847658123),(839,8633918497494601515146),(840,128653464035358),(863,864771402066083904),(866,1950089428668399638),(872,80273610948704),(879,10738720907),(886,12282028065),(888,118208171556999),(889,136905037275306),(890,126456319918127),(891,12987624847057311547424),(894,309514329630174497402702397472),(897,1121499673859096746),(916,963872582959571002),(928,74051171000361621890990112),(941,986399378061893690),(955,1134987379708313724),(958,3579439765654531617179110517549393493321203744),(959,139104059924635),(964,1035914785915191329),(1000,9150553421901131235448),(1001,3383583),(1003,1117019161626460249),(1007,1585333595798167584),(1008,3449209),(1011,19647258443769736931442730),(1012,309521583664748077784295014425),(1014,4464634536726706454560),(1019,37782916774043986778521632),(1020,235851754438688),(1021,36574286084320138245832736),(1022,15436333103),(1026,1116998272919207993),(1027,129207314866311),(1032,86441553801713007995387935),(1034,87971601784967),(1036,1116980129165262968),(1041,11437526296992653131814),(1042,1053944578527281198),(1043,11806479192865622130736),(1046,1135026963468754974),(1050,309514328670813196232205615135),(1051,139103993348298),(1053,13023964332520536506428),(1058,3514721),(1064,14362001441),(1065,3383643),(1068,2580767),(1069,837756952268292154),(1070,2535585955985303265378411156332566),(1071,12765561280206010277919),(1074,3383607),(1076,36574286084320138514333728),(1079,1445686270402805782),(1083,3449175),(1085,26599578080260235488083990),(1086,3383639),(1088,2547999),(1092,12987052826125444849696),(1093,3416445),(1098,1103511113872875695),(1099,1053968766440915078),(1102,720663361889706131),(1106,106115490054319),(1110,3416411),(1113,12953428128),(1118,8486484121853924925523),(1125,15704260655),(1128,11806208971939372072977),(1131,3383667),(1132,3039553),(1135,118208171557017),(1137,37783211921949166198521888),(1142,102816753819802),(1144,1558296054712647751),(1148,128657491804331),(1150,9298275992726473170974),(1152,8053899350),(1153,9150639008432972570679),(1157,13651153631026661179442),(1159,126458200146054),(1164,1116976274834137143),(1170,118208171557011),(1178,15772377286),(1179,9298140884736309698590),(1181,139103993348266),(1182,12987070831177367224352),(1183,111062486999175),(1186,139104597401820),(1188,7084369466306188484638),(1192,139104597278907),(1194,309519768837001462063827255318),(1201,1058446529491361943),(1205,1121523865061097589),(1206,1053944579131490459),(1207,11585073225236054728730),(1209,8670987639222433071242),(1210,126458199761035),(1211,138554170458236),(1216,1040455769877454919),(1218,1396207697464320022),(1220,10671538315),(1221,91819892490375),(1224,120407194779795),(1226,129204361674891),(1231,100059182391327),(1244,134702725243050),(1247,12765709902292852490266),(1248,96723215973969593341706272),(1252,12550668447),(1260,15638257839),(1273,11437373169657520209951),(1276,36573843362462369485094944),(1282,1035911484024758359),(1288,96768365748270),(1289,139103993299125),(1297,64475265903537215234865257122017591328),(1298,37781330205425513064038426),(1300,102816485294234),(1301,11812519982),(1302,7158178970498392875142),(1304,299610809352780439751368302624),(1310,93465401024551),(1311,1425515),(1312,128658296979510),(1319,11806479192865622130720),(1321,11806479192865622065184),(1329,12953493657),(1332,128655074705455),(1336,138553901154351),(1339,102815948292142),(1340,1414215499172503594),(1342,259998238514953939953316651042),(1344,7158178969948368552070),(1358,106115422822553),(1367,684599924280991799),(1368,19647073926779507122053142),(1370,128657491804298),(1372,1040431580085157911),(1373,873794544776331398),(1377,129207784661162),(1379,11437499272096421175334),(1380,11745435783),(1383,963870386017198219),(1387,12886196257),(1395,53497365842395795596451862),(1400,864790096045736000),(1401,1135035764528513196),(1404,36574286124867380446691360),(1408,106394770266968805148909600),(1413,716157561896435770),(1417,986391685037899935),(1422,127005338452103),(1429,810745251451093022),(1430,36574286124867378299011097),(1431,1139516821147680944),(1434,139104597401788),(1442,9150449851754554531870),(1443,96718677800160054364004384),(1444,117657945710681),(1445,136349643120727),(1448,136353804386393),(1451,128658297012282),(1452,129205569708205),(1454,127004197142558),(1456,1135044010999939241),(1457,91819019944070),(1466,8634112174271495225478),(1467,1139540460647653546),(1469,7158160955549053804682),(1470,12987052816778924843040),(1471,15503638614),(1473,1116991675178483832),(1474,129208053055627),(1475,103371201321300480420937750),(1476,16711598166),(1489,124806650757288),(1495,8043645190834743615543),(1502,11437499272096421175318),(1503,1139539913844580521),(1508,100617059385513),(1509,15705358383),(1511,136354877866031),(1513,128658297274458),(1517,3087360039),(1518,126454038126616),(1522,10671562899),(1524,9150620988537844391975),(1532,7932973744041330139274),(1533,15435825199),(1534,87971601784979),(1536,393702715667657787947958591520),(1537,11812552750),(1538,11409891374),(1540,129207046324394),(1545,7932964730244871307328),(1547,916113412467674390415538610231),(1553,235851754471456),(1554,173179591688224),(1557,96723215973921764250345504),(1563,10670530583),(1564,36574286124865179208646681),(1568,170980568399904),(1569,240186664156269352916145717279),(1574,102814740168800),(1575,126454440779806),(1577,113643491624268673533354039),(1580,111829881506892948957519927),(1582,9298212975316300472413),(1583,126456722620463),(1587,15703859231),(1588,1139535513248047272),(1589,12765664862997775466522),(1591,15704973359),(1596,1139539913844727977),(1598,9150422813660022513722),(1602,9298275989428407902297),(1613,9298140900131283918875),(1615,1139505274328907806),(1618,11879653422),(1620,7896044216647773003834),(1624,1414224295265525810),(1628,1117010367815032890),(1629,8634112172070593200299),(1637,9187577554574280925337),(1638,96217066455174),(1639,11409866798),(1641,7084369463005371957271),(1643,139102919475354),(1647,128658297061440),(1656,15705358432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd202cc4a90141 0x1646348ba30c66 0x134202cc4a918f2 0x1ae006810906d2) (w 0x21e11b8c590115 0x1f5a045c33100a5 0x90461c40a18a1a 0x30e33586ad11fa)) (q (w 0x25c34f83d50101 0x44c28181f704fa 0x19ac06182b1114a 0x39c14f808b02a2) (w 0x12c40108b59045e 0x1a7a040c00f0d4e 0x19ac04b80e304ba 0xf4c007829f02a2))) (q (q (w 0x1d40cc86ad04fa 0x206007808b0102 0x1abc3568ab90135 0x544280866b16ba) (w 0x39c34a808b053e 0x5ca040c00f0102 0x6a45618807020a 0x1134563409b81fe)) (q (w 0x1f0c3e782910a3e 0x1f842fb859d0d16 0x53404040c38be2 0x175c3cc40818116) (w 0x3c1c440d38d16 0x356045814d0102 0x8540c8831f07f5 0x741828a3f045e)))) (q (q (q (w 0x3c34d80d50102 0x2845a840d98952 0xbfc09188a48143 0x8bc10a819107f6) (w 0xa7c06c814f147e 0x354040801d0116 0x116c03040d98952 0x35406c808b02a2)) (q (w 0x20400e8a3f045e 0x146a030c0d50a02 0x8dc26f8ac7073e 0x1840a686a08103) (w 0x82030c00f0116 0x73c010408b83a2 0x3660cd802081ab 0x82071c1fb03b1))) (q (q (w 0x265401040e7839a 0x4164ec802081f7 0x82084c1fb12e5 0x2cac010410f9576) (w 0xbe01780208233 0x8208ecb7b0041 0x7ec2274123927e 0x1be0fd806e824b)) (q (w 0x7d2093cbc90041 0x7ec009412b83f6 0x4b60b180208027 0x8209fc26d0041) (w 0xe940104141945a 0x51e0fd868e8287 0x820a7c17d0041 0x1254010415585f2))))) (q (q (q (q (w 0x56e564802082b3 0x820b1cb1d0041 0x258c010416587f2 0x3be077802082e3) (w 0x820bcc4630041 0x2254010417d885e 0x59e0b38020830b 0x820c5c64d0041)) (q (w 0x454010418f896e 0x6460cb8020822b 0x820caca810041 0x3334010419789d2) (w 0x68614c80208337 0x820d1c96d0041 0x92401041a5838a 0x6ae0fd83648353))) (q (q (w 0x820d9c1d70041 0x7ec03d41b5977e 0x2d60fd80b480f7 0x8200dc01b0041) (w 0x37c01040398072 0xce019802081bf 0x82027c04f0041 0x115401040438086)) (q (w 0x6e601b88508043 0x3c350812900c1 0x18409a806c8377 0x45c031406d8376) (w 0x4d45c2806d0f3e 0x18e0dd8061006e 0x5603081350029 0xce01980ff0035)))) (q (q (q (w 0xa7c03081350376 0x18c00e84af00c6 0x4ec0d4866a80c7 0x1b6030800f0d42) (w 0x4d4031829f009d 0x9a027c06d00c2 0x13e030804f0252 0xc200ac0150375)) (q (w 0x4d402c81b90252 0x34400a806300c2 0x18c28081bb00c6 0x56030804f016a) (w 0xc62148c590545 0x13f4386814d00a5 0x5414f800f0d26 0x4bc079801a801f))) (q (q (w 0xb7c0768168802b 0xb2c12981890306 0x169408c8ac7058a 0xb642d882fd10ca) (w 0x1a341f2869f15ae 0x8dc34b869b0d46 0xebc0928493037e 0x2d1435386ad0d2a)) (q (w 0x128c138800f0006 0x9fc08c82fc809f 0x1a5c56b84b10d36 0x1a9c356804f001e) (w 0x13ba027c00f0006 0x126424881bf0936 0x173c0dc405386c6 0xb8434f882d11c6)))))) (q (q (q (q (q (w 0xebc47e80530d5e 0x1a5435782e1046e 0x9c45a2804f0d2e 0x16600780030d5a) (w 0x18603a87df003d 0x1ab452785b7108a 0xc34b8695168a 0xc3508ad7001e)) (q (w 0x3c00186af001e 0x13e138804f00b2 0x212016c02d1455 0x44c2a340598296) (w 0x16ac2f383f1080e 0x8dc09980e10596 0x1c8c60981790e86 0x2c1f284a3001e))) (q (q (w 0xf1c13a842280c7 0xbf402c8ca518fa 0x1cac16c85b7108a 0x18c396800b07ca) (w 0x20dc1ad893b037e 0x4941c98037032e 0x1b6138804f075e 0x2165de8c370085)) (q (w 0x16c4432806d046e 0x18c01b828d05b2 0xd6c49d81bf0726 0x4941388197106e) (w 0x4ca031c04f075e 0x18c3e881310efe 0x4941c981970946 0x134138804f075e)))) (q (q (q (w 0xe440a8078809b 0x2ff4087403982f2 0x18e09a8079102a 0x2cb2036c0f70879) (w 0x137c0a58675100a 0x19d2076c40d04e2 0x147c226844300b2 0x2012079c00f0962)) (q (w 0x16743f080f300b2 0xf4c5be85f70be2 0x10340768075003e 0x12c40bc80ef0e86) (w 0x1d143a5804f04e2 0x3b6007804d0ea6 0x17b402c8c85084d 0x2ec09980e10086))) (q (q (w 0xcb2021c73b046e 0xa9402c868b0186 0x1cec1388043003e 0x2ee198806c8087) (w 0xa9402c82a90d15 0x1f0c0218075003e 0x13c0cb80ed009a 0xdcc016404384e2)) (q (w 0x1cac21e89350206 0x11ec00783af00ce 0x112c06d402d8662 0x2ec339872b0fd2) (w 0x1d400f872900b2 0x3b41468733005a 0xb60218271009e 0x20402985370f21))))) (q (q (q (q (w 0x14e1d7823709be 0x222c3f0884500c2 0x16d42db886511ae 0x2d1c17085b10b66) (w 0xa341388043005a 0x14c444402d81da 0x222c3f088450962 0x16d42db886511ae)) (q (w 0x2d1c17085b10b66 0x1340168a710dea 0x1a2016c0ed051a 0x21a42d8839d10fa) (w 0x10e14683db1462 0x10f406f81bf14f1 0x11344fc405386c6 0x16433f8b490886))) (q (q (w 0x12c40408075003e 0x16d443288d70fc2 0x1e9c5a382e10b62 0xa34016872d0f3e) (w 0x134027827101da 0x1861948062805b 0x4a40164063832e 0x20545fe86d080cf)) (q (w 0x9c40cb8079026a 0x19c3cf84b10e8a 0xb6027800f005a 0x4cc03a80e107ed) (w 0xb8418885b10b4a 0x65c3e887510f9e 0x1a602c891880cf 0x1ce4031801f00ce)))) (q (q (q (w 0x1d44138804f009a 0x2d2a033c00f005a 0x14c3cb893d00b2 0x16c42db85a5108a) (w 0xb843b987a50622 0x18c03380690f9e 0x13439c804f04e2 0x12c4007802d0ea2)) (q (w 0x1afa016c02d0f82 0x13640a81450152 0x18ea027c075003d 0x3c34b800f006a) (w 0x10ec21a84c6806b 0x1c8c0a4865080a7 0xfd2031c00f0e5a 0x140c01640678016))) (q (q (w 0x1094091875a80f3 0x12443e985ed0972 0x7c39383630162 0x23c41df408184e2) (w 0x2a62f6887d10a6 0x1cac206837b084a 0x19c39d872d0102 0x1ccc258802d075e)) (q (w 0x1e4138801f014a 0x169c26c40818d2a 0x2c421e856d01c2 0xd2058c7530d5e) (w 0x15742d88283149e 0x12d42d585a50a5a 0x9c400f858b08e6 0x1244005802d0882))))))) (q (q (q (q (q (q (w 0x6fc058811106c6 0xebc033800f1586 0x7c0168081046e 0xd6005827100f2) (w 0x1e6464d837b035d 0x2c611b86af0f86 0x30e3a2885d0e85 0x16a40c485990665)) (q (w 0x8dc19382c509ce 0x63c4b540ed814a 0x6fc0f084930a6a 0x1094067855901da) (w 0xc341a085f70c82 0x1e343c587910cfa 0x2c1d7847b0d96 0xa24141813905c2))) (q (q (w 0x7c0528955050a 0x21640f240cf84e2 0x29406180cf1022 0x30e138801f046e) (w 0x124c1ad849b0ac1 0x309416240cf8932 0xdec076c0cf037e 0x1a8449b869f05c2)) (q (w 0xebc03380c30d2e 0x2c4138801f046e 0x19c23d800f006a 0x1e400f802d0102) (w 0x25c2ed403584e2 0x1e600f83cd0682 0x12c40d582a10e95 0x19c0078081006a)))) (q (q (q (w 0x48a01ac02d075e 0x20648784910972 0xbaa04dc3630136 0x7c3398ca90132) (w 0x26c02c872d04e2 0x140c1d78067006a 0x26436240b1805a 0x34c34585df0516)) (q (w 0x1d4c3d380590187 0x2eba079c237001e 0x3c3a18c0100b2 0x140c00f80b101e6) (w 0x19c01a809b04e2 0x176a081c02d075e 0x16433a8cd307aa 0x44c17080ec8227))) (q (q (w 0x2aba076c37b081a 0x3b43a28c0100b2 0x2c411b80f30206 0x9c40078503003e) (w 0xebc03380350136 0x32c43794035805a 0x15842f4849b0abe 0x22f4084835b07da)) (q (w 0x14542818901170a 0x1d2c1708791075e 0x8dc2068733001e 0x1ccc3cf87c30f22) (w 0x19c01a84b10356 0xb40cc802d075e 0x4d401c8ad6805b 0xe625880ac806b))))) (q (q (q (q (w 0xd45fd81290059 0xb60078271005a 0x45a01ac2db1669 0x3bc34b40678296) (w 0x2c656789888137 0x5b4026c14b0099 0x6fc10c87e681db 0x3ea077cccf1456)) (q (w 0x146028808b097e 0x143416c8313003d 0xde40f186af0117 0x1a5413886ad1292) (w 0x3c01681b70d2e 0x3ee18982d881e7 0x2dfc1e981e30d5e 0x1a5c13886ad1292))) (q (q (w 0x6dc34a8ad70d42 0x22a081c00f005a 0x205442d408b84e2 0x1fb2084c14b11be) (w 0x1ce4396810918fa 0x42600782710b8a 0x1cb40848cb90fd9 0x3c13885c50e72)) (q (w 0x1c8c045873b09be 0x3c016872d0e72 0x101c3a08b348213 0x2bc400f8a13060e) (w 0x9c425481b50a1a 0x2ef40268cd2822f 0x18c43a1859d00d6 0xf4c245851d081a)))) (q (q (q (w 0x14343a9801f09be 0x2012026c271022e 0x1d44138804d01da 0x424007802d0e8a) (w 0xd74010404d8206 0x2ff43bb40218116 0x1ae0a5816d102a 0x78c03580bb0185)) (q (w 0x1ae146823707a6 0x1e9c5a3877d03c5 0x84286801f00d6 0xb4146823704e2) (w 0x8602681030212 0x12a40da85651705 0x2b1c0bf80ee80d7 0x8dc52785b110ca))) (q (q (w 0x17f2045c7cf05c2 0x5b440a8819113a 0x1ac04589190296 0xb4084804d0042) (w 0x4a43a240218206 0x4d436f8061009b 0x2c081800f0042 0x314c0bf89808043)) (q (w 0x1f8441183b90062 0x16d4432887d11ae 0x80c2de40618b62 0xb7410e85bb0856) (w 0xdec03083db062a 0xa3411b844508f6 0x3dc1b184d080c3 0x157c0d8882680d7)))))) (q (q (q (q (q (w 0x22e17085b90b3a 0x187a037c42900dd 0xf943a18c590ff2 0x3c39180130852) (w 0x1d0a061c02d06f2 0x30c3a983810176 0x9c43a2850d003e 0x1d44391802108f6)) (q (w 0x3c01681b70d2e 0xf941f7872a8187 0x3be00780130a1a 0xc5c07781370e75) (w 0x3c39c85c50e5a 0x137401a82c481df 0x235c41184c7040e 0xb642d888650b4a))) (q (q (w 0x16e41844035846e 0x7c3cb8c590c42 0x10a401a850d07ca 0x8407780c30026) (w 0x1a8201ac271005a 0x3c01681b701e6 0x18405d879881e7 0x1e9c37287b9054a)) (q (w 0x242a030c271003e 0x255404583b70c42 0x143400f806103c6 0x8dc0168271051a) (w 0x42030c02101e6 0x27c31085a5008a 0x293c4aa808b0b62 0x1fda008c2e1046e)))) (q (q (q (w 0x11f42ac821d093e 0x27e2ff86010b76 0x10ac0438c230c3d 0x441448285013e) (w 0x17cc26683cf07a2 0x143400f80bb0f2e 0x1b843da87a50f9e 0x3bc01a80f300c2)) (q (w 0xb4222847b04e2 0xc3a008c0210186 0x1e2c2de8203057e 0x18842dc857107ca) (w 0x4a41f2878b0062 0x840098429009a 0x3c00880630372 0x1e2a018c271005a))) (q (q (w 0x188460b84c700de 0x4a43d384df0116 0x13411b81b9051a 0x4401080630062) (w 0x4a43d24021801e 0x34400580110042 0x1404016400b805a 0x164058400b8016)) (q (w 0xe9c04183608023 0x8620d8cd7023e 0x4bc04989850345 0xb609a800b0262) (w 0x8c2018c1a30265 0x2014286801f19a6 0xde404d874301da 0x1d44391827119be))))) (q (q (q (q (w 0x2c00780030d2e 0x337a01ac00f0e8a 0x3c005803501a2 0x3c005874d095e) (w 0x5fc5738c02806b 0x44005882503b6 0x143400f80618132 0x18c5ab80590ce6)) (q (w 0x2c01a84a904e2 0x1be00780030d2a 0x28ac0bf8c410a11 0x143400f8379168a) (w 0x2c1c482710d5a 0x1272043c00f0006 0xde456b80870432 0x1a845a286ad0712))) (q (q (w 0xd4007800304e2 0xf2447c40878016 0x76c00680ff1312 0x12a400582711806) (w 0x8dc4328084801b 0x1640064085851a 0x2142d883150432 0x2c01a81f3051a)) (q (w 0x76a006c08700de 0xc5410c8c030022 0x9c428680850b62 0xd4146800b0952) (w 0x46006808700de 0x7c02c80610d11 0x9c400680110a1a 0x3604380350952)))) (q (q (q (w 0xa45b1816d0191 0x4c409780730346 0x21c0068135006e 0xf2a006c00b04e2) (w 0x300c0b381110972 0x2c13883311976 0x3403a80d10952 0xc0058690801b)) (q (w 0x82008c00d001e 0xb6c3c9814b01ee 0x26451884cd0d0a 0x2fc059850d003e) (w 0x240c06886d904e2 0x1cd43e383790f8e 0x2f2c25784b11196 0x3401a800b001e))) (q (q (w 0x3400580b50022 0x460b68066801b 0x25400f83e30d09 0x8dc1388bbd13e6) (w 0x35c1e68b571882 0x2c1f084ad0332 0x24c0184021801a 0x2c5638bbd02fe)) (q (w 0x12a401081d51882 0x35c1e68b571796 0x86006800b0332 0x8414583410d09) (w 0x33c425680d70ed6 0x2c0078cdf07c2 0x14040064021801a 0xf82010c0210063)))))))) (q (q (q (q (q (q (q (w 0x3400580c5095a 0x3002006c0310042 0xc0f98389051a 0x3c66f800d12ee) (w 0x2b1a010c00b16ae 0xe24432883517b6 0x2f2c5278c010b62 0x3c66f800d12ee)) (q (w 0xc60058b57046e 0x16c443283331711 0x10c201ac27114a6 0x6fc51e406180ae) (w 0xd42d885a5058a 0x1ef4331806114a6 0xb845e587ad0db2 0x8842a44035846e))) (q (q (w 0xb02030c2e10382 0x13ec2bc827b1102 0x1ea433080610aa2 0x2f2c01a84ad0daa) (w 0xd61448285046e 0xe2414580590d09 0x2d5c0108031006a 0x344bb800f19be)) (q (w 0x1a0a030c00b1796 0xe2403084ad0022 0x84018828b006a 0x25dc6788cdf16ae) (w 0x46005800d001e 0x2c008812919e1 0xb414685068023 0x112c23580428043)))) (q (q (q (w 0x28c462983d3082a 0x441f48075003e 0x1242da87e119e2 0x4d45a385b31116) (w 0x2f2c00183890066 0x2d5c17081f304e2 0x344bb800f19be 0x2df4027402d8016)) (q (w 0x443de802d18ba 0x2d1c2db884519e2 0xc1c48033026a 0x344bb82711796) (w 0x7cc5ab800f19be 0x1d437b402d8016 0x2d1c2db88450022 0xc1c48033026a))) (q (q (w 0x2d5c0f982711796 0x344bb800f19be 0x66401684ad0016 0x3c01040118022) (w 0x7c20681128043 0x12bc04d850d0e86 0x1d343a986970e8a 0x44006800b04e2)) (q (w 0x4da016c00f0006 0x1ce42e2872d062e 0x4400682710e76 0x17b43ef4031801e) (w 0x1abc2868085003e 0xce13887a70f9e 0xe6201ac50d0021 0x242c240837107ae))))) (q (q (q (q (w 0x70c26f85ad03c6 0xb14022805302ae 0x235c4458ac712de 0x16cc05388650b4a) (w 0x2c52789550b62 0xb8411b800f0006 0x10c0348b448087 0x9c40198035003e)) (q (w 0x3c0018011001a 0x78a019c031005a 0x1f243e3890306f2 0xc401984af1196) (w 0x34005800f005a 0x5405b402d8022 0x2d409a800d001e 0x384279400d8016))) (q (q (w 0x2b5c010812f0b2e 0x18c026800d05c2 0x2c0168135016a 0x140400880d1001e) (w 0x17c350400b8022 0xc00586930d5a 0x2c0aa400d801e 0x4744c8810e8023)) (q (w 0x4c200ac33101fe 0x25d4097402182e2 0x6e01b81350036 0x3c34985030005) (w 0xd8c040402d8016 0x18dc5114031875e 0x217c04684cb10a6 0x103404e80a300ae)))) (q (q (q (w 0xc4388804b06f6 0x1c5435a802d04fa 0xfd439082e10c9e 0x1c1c38686930006) (w 0x2c389800f0e12 0x3c34980030332 0x140400581550016 0xc0088692805b)) (q (w 0x2c007802d0023 0xb40058a40805b 0x3c2808010805b 0x1592008c02d0016) (w 0xf420f81190d36 0x111c34f402d8d5a 0xb435782b9144a 0x333c1e98219037e))) (q (q (w 0xf40c8827d083e 0x1ab423d80110a22 0x1a3434d86950d2e 0xc350800f0006) (w 0xe240088505001e 0x44282800f0006 0x25d40558cf0805b 0x54288804116ea)) (q (w 0x3c40cd40158082 0xb40b8813300a2 0xdcc01740318022 0x107c0ad80590076) (w 0x4401683af0062 0x14140168011002a 0x143c00882610022 0xf435040118022)))))) (q (q (q (q (q (w 0x4d401086ad0dda 0x5400d800c802b 0xc005801109fa 0x4427e850f001e) (w 0x4427e85050016 0xc627800d8016 0x2c1344003801e 0xf43cf4011801a)) (q (w 0x3425880158f82 0x52c341401b8022 0x64c0988661068e 0x1f0400380050a22) (w 0x2f400684b10f3e 0xe001801b0022 0x8fc39084070631 0x34095836307ca))) (q (q (w 0x1c34383800f0e12 0x2c38f800306f2 0x131446c8c2a8023 0xf0421484dd05b6) (w 0x1c842038013128a 0x1c4415c84cd06f6 0x34286827d0022 0x3c384847b088a)) (q (w 0x1c7c00183790d6a 0x69c2fb40118016 0x1bf449e821b03fe 0x4c388872105c2) (w 0x3400882a300f6 0x1c54383800f0e12 0x2c38f800306f2 0xa007c00b0e26)))) (q (q (q (w 0x3e00780118a1e 0x2c38d84af0019 0x13f2007c011001e 0xc005800f0a1e) (w 0x3428082688007 0xc28280030016 0x2e01e86d08007 0x37a006c2bd0005)) (q (w 0x98400180d506c6 0xc1b1833d075e 0x461598002801f 0xa009c2430005) (w 0xbcc001401b85ea 0xb606a80028043 0xa017c2ab0005 0x4040014031821a))) (q (q (w 0xd608580028067 0xa01bc2d10005 0x3d4001403b81fa 0x10e17780028083) (w 0xa022c0f90005 0xb54001404985a6 0x13617d80028097 0xa028c13d0005)) (q (w 0xb34001405381ce 0x16630b800280af 0xa02fc9b90005 0x2cbc00140619626) (w 0x19e0068b0a80c7 0xa034ca770005 0x3134001406f91da 0x1ee096800280e7))))) (q (q (q (q (w 0xa040c13f0005 0x50c00140858282 0x22e4e48002810f 0xa046c54d0005) (w 0xf14001409b828e 0x27e5bb8002813b 0xa051ca9d0005 0xdb400140a7853a)) (q (w 0x2c60e980028157 0xa05ac7030005 0x12cc00140b782ca 0x2f626780028177) (w 0xa05fc9510005 0x31c00140c3830a 0x3260c58002818f 0xa06ac19d0005))) (q (q (w 0x45400140e79452 0x3be0ca800281db 0xa078c50b0005 0x5d400140f38342) (w 0x3de0d2800281eb 0xa07cc31b0005 0x3412a407d80fa 0x40617b800281fb)) (q (w 0x62081c1cb0005 0xabc001400d801a 0x66602814e8007 0x37a073c0e700d2) (w 0x144406a40df86b6 0x42e19f83928213 0x10940f9883b12ed 0xe4c1c183ff080e)))) (q (q (q (w 0xb6c01681110216 0xcc0168cf10096 0x42c03880bc8217 0xa6a038c02d0c26) (w 0x444004832104ce 0x1c4018817302b6 0x184c02980f10216 0xcd41ff4071805a)) (q (w 0xe4c08883830217 0x2842086c071006e 0xbc009808702fa 0x1c401b8057021a) (w 0xcc073403780a6 0x29c56b4037806e 0x3dc25680ac80a7 0xdc09a8053018a))) (q (q (w 0xad40478110806f 0x54c08d405782be 0x84025826501ba 0x2dc0cf8029004a) (w 0x12f41d185291456 0x9607380f116c2 0x1bc27a84bb0a59 0x1540128ca5078e)) (q (w 0x15c088808f0956 0x3fc00780f101ce 0x272007c033006e 0x33c2012c02d024e) (w 0xa608481f3007a 0x3e00780250a0a 0x28aa005c00b0bf9 0x27c00c402580ca))))))) (q (q (q (q (q (q (w 0x300a01bc02d0946 0xebc249802d0972 0xc0274057805a 0x29c3a1828d009f) (w 0x24f40b540658e22 0xf4c08087d30bda 0x3c401b8075003e 0x15c03280e701c2)) (q (w 0x1be007802d01da 0x17b442980df137d 0x103403a801f16fa 0x384032806f0e42) (w 0x3c401b805701ce 0x15e01680ed001e 0x2df41ad8c09003d 0x16dc4298845137e))) (q (q (w 0x2d1434b81b30b62 0x1abc07380e1014e 0x15c349869f126e 0x3c401b802d01da) (w 0xb6c05a4057801e 0x14b426e805f0a6a 0xc1418baf0682 0x1bcc24d87990e86)) (q (w 0x4042b6888b005a 0x1f0c1a284ca8007 0x3a41e8840d0002 0x5741df83ed01ca) (w 0xc1bd8c6b09a6 0x22b430d887709b6 0x294080856d0ade 0x17d424c835b0a06)))) (q (q (q (w 0x30c6654001805a 0xf5405a86710007 0x103406783ab05b6 0x1c44023872106f6) (w 0xd6c281801f0332 0x11e01685f50932 0xf5405a80030cd5 0x1e406783ab05b6)) (q (w 0x1a7c49b86af06f6 0xd6c05380470002 0x1bcc24c801f031e 0x15c0cc85f50a06) (w 0x3c0788037005a 0x1044207846c8003 0x222c3f085330a36 0x16cc2da82e905ce))) (q (q (w 0x15c43a280ab0902 0x124c26f849b014e 0x1e9c367879f075e 0x3b43c580f1006e) (w 0x13c3a24003805a 0x1c4c00180a70ae2 0xd441a283e68007 0x3940748411081e)) (q (w 0x31ac1f68b87077e 0x15b42b788ad10ee 0xd6c052810106f6 0x17d42818499003e) (w 0x1e2c3d380030332 0x1a843cf879b0d9e 0xdc01680010e26 0x6029800f01e2))))) (q (q (q (q (w 0x1ea43c8800d0d05 0x1c6435387c10daa 0x18c1418059095a 0x1824013815f003a) (w 0xe00080f1001e 0x1674025823503d9 0x282013c2db008a 0x48201bc685095a)) (q (w 0x101c2a283b1010a 0x9c2fb8047884a 0x9402a80ef0222 0xf6c18a82db0432) (w 0x11c0884027851a 0x1092023c02500aa 0x32941d184eb080e 0x16dc422804d008e))) (q (q (w 0x3c40648cdf004e 0x6c00c402783e6 0x8d42ea8cce8037 0x16c4432801b0092) (w 0x3b466f828d04e6 0x3c52080f1004e 0x442001c0010006 0x2fa00dc04d0302)) (q (w 0x9e06b8523085a 0x4013800319e1 0x6f404180dc8007 0x2bcc23c808901de) (w 0xd2c44b4027804a 0x32941d18ab500fa 0x632013cbf9004e 0xdc0138c030432)))) (q (q (q (w 0x2be41bf83cd07be 0x103466f828d0916 0x2f4c4bb80c709be 0xc06480f103e6) (w 0x4520800f0002 0xf4c03a837e804f 0x8640128080806f 0x16e41ed831505b6)) (q (w 0xa345e9893d0bee 0x25dc0638cdf006e 0x400781f317a6 0x290401380030192) (w 0xdec05440258002 0x664281801f014a 0x10945e9840d1482 0xe245e98977081a))) (q (q (w 0x3c0008003004a 0x2b5a001c00119e2 0x4001813501ee 0x42401e80ec8003) (w 0x1cc03d4003805a 0xebc000810902b2 0x413080010006 0x42401e81f2801f)) (q (w 0x40078028804b 0xe4a000c0010a0a 0x53a007c00101e6 0x2f4009802f02b6) (w 0x3fc09980690046 0x3c01a80110c26 0x104008400f8002 0x10409940138002)))))) (q (q (q (q (q (w 0x2ad40798b750056 0x400780130192 0xe0018024801f 0xc033801119e1) (w 0xe00780010212 0xd409980230215 0xac5ba400f8002 0x3240998011156a)) (q (w 0x104007800101e6 0x141400140018002 0x5bc00c40018002 0xd3408284668007) (w 0x1f41d1400f81b2 0x3c0778051035a 0x3e01682ad0002 0x4600080d101ce))) (q (q (w 0x3e000800f01a1 0xe022803b0005 0xa009c00f1805 0x440b180130452) (w 0x122000c001001e 0x1ff400040038196 0x462588000801f 0x2009c99f0d25)) (q (w 0x66000869118ce 0x143434e87df0d41 0x327c16c85b7108a 0x6407c86970952) (w 0xfd400c4023801e 0x9e286800e804b 0x3e4000805b0ca5 0xb62014c023001e)))) (q (q (q (w 0x82c333828d10de 0x7c052802900b6 0x40118025004e 0x4e00080130032) (w 0x3c00cc36300fd 0x1d1406687508047 0x5a012c6bd0e86 0x24d421e834d0062)) (q (w 0x33432e401781fe 0x199c32d86490cd2 0x143400f805b002e 0x3c000847b0a02) (w 0x240c62140178026 0x82c10288cb0e9a 0x1404286801f095e 0xa600780170002))) (q (q (w 0x5c01484af0039 0x33407540178002 0x4c357868d0d42 0x9c34e847b001e) (w 0x1a4400b80230d3e 0x92a00bc001002e 0x1c4c00c8711019a 0x143400f87210d6a)) (q (w 0x4c00b8a6908f6 0x143c007c001001e 0x5e282800e8027 0x1d4a00cc511001d) (w 0x4c00a401d804a 0x35400084b1002e 0x1da007c00f0032 0x4e09a80f509e2))))) (q (q (q (q (w 0xf0200acad7001d 0x4c00a4017809a 0x58405d400f801e 0x5605889250027) (w 0x2ec127817701c5 0x5400740198136 0x2e287800a802b 0x4e00780b10025)) (q (w 0x2e4005850f1709 0x4cc00785050182 0x2d440e3400b801e 0xfa011c093015e) (w 0x1c8200ac001002a 0x16c426f887d01a6 0x135410f88d10ff6 0x110c32240258be6))) (q (q (w 0x2344101864f0cce 0x17dc2dc859d1382 0x2d4440280250846 0x7c257801d17ca) (w 0x16245f2867e804b 0x1e2c3d287a706f6 0x140400b80250e26 0x9600f8001001e)) (q (w 0x2812013c3f50725 0x1f0c20684cd17ca 0x1e4436a879f004e 0x3c009843d004a) (w 0x7c00084af0962 0x12a40714013802a 0x137c03080ff0f92 0x133424582db0f26)))) (q (q (q (w 0x1f1c1e980b31462 0x1b643a685011206 0x4c5e588cb0e36 0x12c40078015003e) (w 0x2c009c001095e 0x2e000801318de 0x176c2f880230e21 0x7c05780931602)) (q (w 0x1e941bd817a8027 0x24420380130f16 0x11a423a80090042 0x119c0508805003a) (w 0x7c049898b0a02 0x15405786f101aa 0x26099802b000a 0x1e443cf853b0d05))) (q (q (w 0x40c00b848f0012 0xdd400c80bb00d6 0x444057802b003e 0x4cc37880d50126) (w 0x3c0058005000e 0x10400084af0962 0x1042ca4005801e 0x160078005000f)) (q (w 0x16002808d001d 0x14068400980ea 0x3e00281988017 0x4e0058c5f0001) (w 0x56102820b1561 0x3841a18b5110f5 0x98400f843d126a 0x25400a4017800a))))))))) (q (q (q (q (w 0x425887190d06 0x14130800b0026 0x140838000802b 0x562f080150033) (w 0x2ac200ecbcb0001 0x865f48667043e 0x219442281870ded 0x8416c85b10b6e)) (q (w 0x19fa010c01f0132 0x7c010868901f6 0x2c007800100ea 0x86009800504c2) (w 0x1c7c32783470e25 0x3c00080210ce2 0x2f2c009800504c2 0x2010c00b0002))) (q (q (w 0x29f44e04023979e 0x17dc1a984e50b72 0x1fa449e80db0916 0x1b543e18791081a) (w 0x12c43cf83d90002 0x24036801f0002 0x4c0108023002a 0x984005800f100a)) (q (w 0x2c0008bdd000a 0x984005800104d2 0x40058bcb000a 0x5a003c015000e) (w 0x3c003829f012e 0x1e44148800c8027 0x1ea436a87c10f3e 0x2400984b10d06)))) (q (q (q (w 0x2f2c005800f0002 0x4083800b0002 0x40058269000a 0x1c0468007053e) (w 0x3440088788801b 0x1c046800d000a 0x36019843c800f 0x3f2009c0050035)) (q (w 0x24f42fb805d0416 0x1e7c3c887c307a6 0x405280110f82 0x2400f8269000a) (w 0x4c00680010016 0x141308019001e 0x40058038800b 0x2c00e4001800a))) (q (w 0x52c04540018002 0xa000c001000e 0x22cc53184030146 0x4003804302a2) (w 0x662 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h55 h59 h61 h78 h95 h103 h104 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u102 := (R u120 (R u104 (R u103 Z2040 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2043 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2045 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2047 103) 104) 120)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577098 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u7 Z1135 7),(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨(R (R Z484 u2 2) u14 14),(R Z1388 u95 95),Z2706,Z3933⟩,⟨(R u78 Z654 78),(R u78 Z1540 78),(R u127 (R u123 Z3049 123) 127),Z4031⟩,⟨Z922,Z2089,Z3498,Z4118⟩⟩,⟨⟨(R u1 Z103 1),Z1196,(R (R Z2457 u40 40) u47 47),Z3841⟩,⟨Z529,Z1423,(R Z2776 u56 56),(R Z3972 u112 112)⟩,⟨(R u78 Z722 78),(R (R Z1655 u95 95) u128 128),(R u123 Z3099 123),Z4049⟩,⟨(R u18 Z971 18),(R u98 Z2145 98),Z3585,(R Z4136 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1267,(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨Z557,Z1455,Z2921,Z3990⟩,⟨Z787,(R (R (R u98 (R Z1745 u66 66) 98) u100 100) u102 102),(R (R Z3224 u125 125) u128 128),Z4068⟩,⟨Z1032,Z2200,Z3637,Z4156⟩⟩,⟨⟨Z406,(R u82 Z1316 82),(R u123 Z2635 123),(R Z3912 u72 72)⟩,⟨Z618,Z1504,Z2968,Z4013⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1875 u39 39),Z3341,Z4088⟩,⟨(R u18 Z1083 18),Z2252,Z3733,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u55 (R u7 Z1145 7) 55),Z2330,Z3800⟩,⟨Z495,Z1399,Z2732,Z3938⟩,⟨Z659,(R u78 Z1546 78),(R u127 (R u123 Z3056 123) 127),Z4035⟩,⟨Z937,Z2100,Z3525,Z4123⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1212 120),Z2488,Z3859⟩,⟨Z539,Z1432,(R u120 Z2794 120),Z3976⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 (R u1 Z1663 1) 34),(R u123 Z3106 123),Z4054⟩,⟨(R u18 Z983 18),(R u98 Z2154 98),Z3593,Z4141⟩⟩,⟨⟨(R u1 Z213 1),Z1274,Z2598,(R Z3898 u72 72)⟩,⟨Z562,(R (R Z1471 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨Z797,(R u103 Z1789 103),(R Z3229 u128 128),Z4072⟩,⟨Z1053,(R u123 Z2216 123),Z3647,Z4161⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1325 82),Z2647,(R Z3917 u72 72)⟩,⟨Z633,Z1515,Z2992,Z4017⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,Z3439,Z4093⟩,⟨(R u82 Z1103 82),Z2276,Z3741,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1178 u71 71) u119 119),Z2337,Z3820⟩,⟨(R u78 Z504 78),Z1404,(R (R Z2747 u119 119) u125 125),Z3963⟩,⟨Z670,(R (R Z1629 u31 31) u64 64),(R u127 (R u123 Z3063 123) 127),Z4040⟩,⟨Z950,Z2112,Z3560,Z4127⟩⟩,⟨⟨Z158,(R u120 Z1223 120),Z2538,Z3864⟩,⟨Z544,Z1438,(R u63 (R u55 Z2824 55) 63),Z3981⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),Z3196,Z4058⟩,⟨(R u82 Z999 82),(R u98 Z2163 98),Z3614,Z4147⟩⟩,⟨⟨(R u65 Z238 65),Z1286,(R u55 Z2606 55),(R Z3902 u72 72)⟩,⟨Z575,Z1490,(R u123 Z2942 123),(R Z4000 u112 112)⟩,⟨(R u78 Z815 78),(R u34 Z1801 34),Z3323,Z4077⟩,⟨Z1065,Z2228,Z3697,Z1065⟩⟩,⟨⟨(R u65 Z440 65),Z1341,(R Z2670 u56 56),Z3923⟩,⟨(R u78 Z645 78),Z1530,Z3003,Z4021⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3465,Z4099⟩,⟨(R u82 Z1113 82),(R (R Z2300 u47 47) u61 61),Z3760,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1182,(R u78 Z2362 78),Z3833⟩,⟨Z522,Z1414,(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨(R u78 Z713 78),Z1643,(R (R Z3092 u59 59) u64 64),Z4044⟩,⟨Z961,(R u34 Z2122 34),Z3575,Z4132⟩⟩,⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),Z1259,(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨Z550,Z1442,(R u120 (R u104 Z2901 104) 120),Z3985⟩,⟨Z783,(R u34 Z1714 34),(R (R Z3201 u61 61) u64 64),Z4063⟩,⟨(R u82 Z1009 82),(R (R Z2191 u47 47) u59 59),Z3619,Z4151⟩⟩,⟨⟨(R u7 Z305 7),(R u18 Z1297 18),Z2624,(R Z3907 u72 72)⟩,⟨Z598,(R (R Z1499 u95 95) u125 125),(R u123 Z2953 123),Z4007⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1824 u40 40),Z3328,Z4083⟩,⟨Z1072,Z2233,Z3718,Z1072⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1366 u31 31) u59 59),(R Z2697 u100 100),Z3927⟩,⟨(R u78 Z650 78),Z1535,Z3013,Z4026⟩,⟨(R u82 Z912 82),Z2067,Z3491,Z4114⟩,⟨Z1126,Z2311,Z3765,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u55 Z1136 55),(R Z2327 u125 125),Z3793⟩,⟨(R u78 Z486 78),Z1394,(R u55 Z2712 55),Z3934⟩,⟨Z656,Z1541,(R u127 (R u123 Z3050 123) 127),Z4032⟩,⟨Z926,Z2091,Z3505,Z4119⟩⟩,⟨⟨(R u65 Z116 65),Z1199,(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z530,Z1424,(R u120 Z2781 120),Z3973⟩,⟨(R u78 Z723 78),(R (R Z1656 u95 95) u128 128),(R u123 Z3100 123),Z4050⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3587,(R Z4138 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1268,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z559,Z1464,Z2922,Z3991⟩,⟨Z794,Z1746,(R (R Z3225 u125 125) u128 128),Z4069⟩,⟨Z1038,(R u123 Z2204 123),Z3639,Z4157⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1319 82),Z2636,(R Z3913 u72 72)⟩,⟨Z630,Z1507,Z2971,Z4014⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1892 103),Z3385,Z4090⟩,⟨(R u18 Z1087 18),Z2259,Z3735,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u55 (R u7 Z1148 7) 55),Z2331,Z3813⟩,⟨(R u78 Z497 78),Z1400,Z2733,Z3939⟩,⟨Z660,Z1606,(R u127 (R u123 Z3057 123) 127),Z4036⟩,⟨Z940,Z2103,Z3546,(R Z4124 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1213,Z2511,Z3860⟩,⟨Z541,Z1433,(R Z2804 u102 102),Z3978⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 (R u1 Z1666 1) 34),Z3111,Z4055⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z3595,Z4142⟩⟩,⟨⟨(R u65 Z225 65),Z1280,(R u55 Z2600 55),(R Z3899 u72 72)⟩,⟨Z563,(R (R Z1473 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨(R u78 Z804 78),(R u103 Z1790 103),Z3317,Z4073⟩,⟨Z1058,(R Z2218 u111 111),Z3651,Z4165⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1329 82),Z2655,Z3919⟩,⟨Z634,Z1527,Z2997,Z4018⟩,⟨(R u82 Z901 82),(R Z1903 u102 102),Z3460,Z4094⟩,⟨(R u82 Z1107 82),Z2285,Z3756,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2341,Z3821⟩,⟨Z512,Z1407,(R (R Z2748 u119 119) u125 125),Z3964⟩,⟨(R u78 Z700 78),(R (R Z1630 u31 31) u64 64),(R u123 Z3068 123),(R Z4041 u112 112)⟩,⟨Z951,Z2114,Z3561,Z4128⟩⟩,⟨⟨Z159,(R u120 Z1226 120),Z2539,Z3866⟩,⟨Z545,Z1439,(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3982⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R (R Z3198 u61 61) u64 64),Z4059⟩,⟨(R u82 Z1000 82),Z2166,Z3615,Z4148⟩⟩,⟨⟨(R u65 Z239 65),Z1288,(R u55 Z2607 55),(R Z3903 u72 72)⟩,⟨Z588,(R (R Z1495 u95 95) u125 125),Z2946,Z4002⟩,⟨(R (R Z828 u72 72) u112 112),(R u34 Z1802 34),Z3324,Z4078⟩,⟨Z1069,Z2229,Z3703,Z1069⟩⟩,⟨⟨(R u65 Z443 65),Z1344,(R u120 Z2678 120),Z3924⟩,⟨(R u78 Z646 78),(R u78 Z1532 78),Z3004,Z4023⟩,⟨(R u82 Z907 82),(R u104 (R u103 Z1985 103) 104),Z3467,Z4100⟩,⟨(R u82 Z1115 82),(R (R Z2302 u47 47) u61 61),Z3762,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1184,(R u78 Z2365 78),Z3835⟩,⟨Z524,Z1418,Z2753,Z3968⟩,⟨(R u78 Z718 78),Z1644,(R (R Z3093 u59 59) u64 64),Z4045⟩,⟨Z962,(R u34 Z2128 34),Z3578,(R Z4133 u112 112)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u100 100),Z1260,(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨Z551,Z1444,(R u120 (R u104 Z2904 104) 120),Z3986⟩,⟨Z784,(R u34 Z1719 34),Z3221,Z4064⟩,⟨(R u82 Z1011 82),(R (R Z2193 u47 47) u59 59),Z3620,Z4152⟩⟩,⟨⟨(R u7 Z308 7),(R u18 Z1299 18),(R u123 Z2629 123),(R Z3908 u72 72)⟩,⟨Z612,Z1500,(R Z2963 u125 125),Z4008⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z3333,Z4084⟩,⟨Z1074,Z2235,Z3719,Z1074⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),Z2700,Z3929⟩,⟨(R u78 Z651 78),(R u78 Z1536 78),Z3015,Z4027⟩,⟨(R u82 Z914 82),Z2076,Z3493,(R Z4115 u112 112)⟩,⟨Z1129,Z2320,Z3767,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u55 (R u7 Z1139 7) 55),(R (R Z2328 u111 111) u125 125),Z3794⟩,⟨(R u78 Z491 78),Z1395,(R u55 Z2713 55),Z3935⟩,⟨Z657,(R u78 Z1542 78),(R u127 (R u123 Z3051 123) 127),Z4033⟩,⟨Z934,Z2096,Z3521,Z4121⟩⟩,⟨⟨(R u65 Z117 65),(R Z1205 u56 56),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3854⟩,⟨Z531,Z1425,(R u120 Z2783 120),Z3974⟩,⟨Z724,(R (R Z1657 u95 95) u128 128),(R u123 Z3101 123),Z4051⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),Z3589,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1271,Z2594,(R Z3895 u72 72)⟩,⟨Z560,(R (R Z1469 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z3992⟩,⟨Z795,Z1766,(R (R Z3226 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨Z1046,Z2211,Z3641,Z4159⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1322 82),(R u123 Z2640 123),(R Z3915 u72 72)⟩,⟨Z631,Z1509,Z2978,Z4015⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1893 103),Z3412,Z4091⟩,⟨(R u18 Z1089 18),Z2265,Z3737,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1156,Z2332,Z3816⟩,⟨(R u78 Z498 78),Z1401,Z2736,Z3961⟩,⟨Z663,Z1617,(R u127 (R u123 Z3061 123) 127),Z4037⟩,⟨Z948,Z2109,Z3553,Z4125⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1215 120),Z2525,Z3861⟩,⟨Z542,Z1436,(R u63 (R u55 Z2817 55) 63),Z3979⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R Z3123 u128 128),(R Z4056 u112 112)⟩,⟨(R u82 Z997 82),(R u98 Z2158 98),Z3596,Z4143⟩⟩,⟨⟨(R u65 Z227 65),Z1282,(R u55 Z2601 55),(R Z3900 u72 72)⟩,⟨Z564,Z1478,(R u123 Z2940 123),Z3998⟩,⟨(R u78 Z806 78),(R u103 Z1791 103),Z3318,Z4074⟩,⟨Z1063,Z2223,Z3654,Z4166⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1332 82),Z2656,Z3921⟩,⟨Z637,Z1528,Z2998,Z4019⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),Z3462,Z4097⟩,⟨(R u82 Z1108 82),(R (R Z2297 u47 47) u61 61),Z3758,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2343,Z3823⟩,⟨Z518,Z1412,(R Z2749 u119 119),Z3965⟩,⟨(R u78 Z701 78),(R (R Z1631 u31 31) u64 64),Z3071,Z4042⟩,⟨Z953,Z2116,Z3572,Z4130⟩⟩,⟨⟨Z160,Z1235,(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨Z546,Z1440,(R u120 (R u104 Z2897 104) 120),Z3983⟩,⟨Z777,(R u98 (R u65 Z1694 65) 98),(R (R Z3199 u61 61) u64 64),Z4060⟩,⟨(R u82 Z1007 82),Z2170,Z3616,Z4149⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R u18 Z1290 18),(R u55 Z2613 55),(R Z3904 u72 72)⟩,⟨Z590,(R (R Z1496 u95 95) u125 125),Z2948,Z4005⟩,⟨Z830,(R u34 Z1813 34),Z3325,Z4081⟩,⟨Z1070,Z2230,Z3706,Z1070⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),(R u120 Z2680 120),Z3925⟩,⟨(R u78 Z647 78),Z1533,Z3007,Z4024⟩,⟨(R u82 Z909 82),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3488,Z4101⟩,⟨(R u82 Z1119 82),Z2307,Z3763,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1187,(R u78 Z2374 78),Z3837⟩,⟨Z525,Z1420,Z2761,Z3970⟩,⟨(R u78 Z719 78),Z1646,(R (R Z3094 u59 59) u64 64),Z4047⟩,⟨Z966,(R u34 Z2134 34),Z3579,(R Z4134 u112 112)⟩⟩,⟨⟨Z194,Z1262,(R u98 (R u82 Z2577 82) 98),Z3876⟩,⟨Z555,Z1447,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3987⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),Z3222,Z4065⟩,⟨(R u82 Z1012 82),(R (R Z2195 u47 47) u59 59),Z3632,Z4153⟩⟩,⟨⟨(R u7 Z317 7),(R u18 Z1303 18),Z2630,(R (R Z3909 u72 72) u112 112)⟩,⟨Z615,Z1501,Z2965,Z4011⟩,⟨(R u18 (R u1 Z840 1) 18),Z1860,Z3337,(R Z4085 u112 112)⟩,⟨(R u18 Z1077 18),Z2240,Z3722,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z452 65),(R u123 Z1376 123),(R u55 Z2701 55),Z3930⟩,⟨(R u78 Z652 78),(R u78 Z1538 78),Z3017,Z4028⟩,⟨(R u82 (R Z916 u66 66) 82),Z2083,Z3495,Z4116⟩,⟨Z1130,(R (R Z2323 u111 111) u125 125),Z3769,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u55 Z1142 55),Z2329,Z3799⟩,⟨(R u78 Z492 78),Z1398,(R u55 Z2716 55),Z3937⟩,⟨Z658,(R u78 Z1545 78),(R u127 (R u123 Z3055 123) 127),Z4034⟩,⟨Z935,Z2097,Z3524,Z4122⟩⟩,⟨⟨(R u65 Z118 65),Z1210,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3858⟩,⟨Z532,Z1428,Z2788,Z3975⟩,⟨(R (R Z747 u31 31) u47 47),Z1659,(R u123 Z3105 123),Z4052⟩,⟨(R u18 Z981 18),(R u98 Z2152 98),Z3591,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1273,(R u55 Z2595 55),(R Z3897 u72 72)⟩,⟨Z561,(R (R Z1470 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨Z796,(R Z1769 u39 39),(R (R Z3227 u125 125) u128 128),Z4071⟩,⟨Z1051,(R u123 Z2212 123),Z3642,Z4160⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1323 82),(R Z2643 u119 119),(R Z3916 u72 72)⟩,⟨Z632,Z1513,Z2989,Z4016⟩,⟨(R u18 Z890 18),(R u103 Z1894 103),Z3417,Z4092⟩,⟨(R u18 Z1094 18),(R (R Z2274 u100 100) u112 112),Z3739,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1177 u95 95) u119 119),Z2335,Z3817⟩,⟨Z501,Z1403,Z2745,Z3962⟩,⟨Z664,(R (R Z1628 u31 31) u64 64),(R u127 (R u123 Z3062 123) 127),Z4039⟩,⟨Z949,Z2111,Z3559,Z4126⟩⟩,⟨⟨(R Z139 u71 71),(R u120 Z1217 120),Z2537,Z3863⟩,⟨Z543,Z1437,(R u63 (R u55 Z2821 55) 63),Z3980⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z3177,Z4057⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3613,Z4144⟩⟩,⟨⟨(R u65 Z237 65),Z1285,Z2604,(R Z3901 u72 72)⟩,⟨Z565,Z1481,(R u123 Z2941 123),(R Z3999 u112 112)⟩,⟨Z809,(R Z1796 u100 100),Z3321,Z4076⟩,⟨Z1064,Z2224,Z3670,Z4167⟩⟩,⟨⟨(R u1 Z426 1),Z1337,Z2667,Z3922⟩,⟨Z638,(R u78 Z1529 78),Z3001,Z4020⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z3463,Z4098⟩,⟨(R u82 Z1109 82),(R (R Z2299 u47 47) u61 61),Z3759,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2361,Z3825⟩,⟨Z519,Z1413,(R (R Z2750 u119 119) u125 125),Z3966⟩,⟨(R u78 Z707 78),(R Z1632 u64 64),Z3087,Z4043⟩,⟨Z960,Z2117,Z3574,Z4131⟩⟩,⟨⟨Z175,Z1248,(R u34 (R u18 Z2557 18) 34),Z3873⟩,⟨Z547,Z1441,(R u120 Z2898 120),Z3984⟩,⟨Z782,(R u98 (R u65 Z1695 65) 98),(R (R Z3200 u61 61) u64 64),Z4062⟩,⟨(R u82 Z1008 82),Z2174,Z3618,Z4150⟩⟩,⟨⟨(R u7 Z302 7),(R u18 Z1293 18),(R u123 Z2622 123),(R Z3905 u72 72)⟩,⟨Z597,(R (R Z1497 u95 95) u125 125),(R u123 Z2952 123),Z4006⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),Z3327,Z4082⟩,⟨Z1071,Z2231,Z3716,Z1071⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),(R u120 Z2691 120),Z3926⟩,⟨(R u78 Z648 78),(R u78 Z1534 78),Z3010,(R Z4025 u112 112)⟩,⟨(R u82 Z910 82),Z2064,Z3489,Z4102⟩,⟨(R u82 Z1120 82),Z2309,Z3764,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1190,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3840⟩,⟨Z528,Z1421,Z2773,Z3971⟩,⟨(R u78 Z720 78),(R (R Z1654 u95 95) u128 128),(R (R Z3096 u59 59) u64 64),Z4048⟩,⟨Z967,(R u34 Z2137 34),Z3582,(R Z4135 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1264,(R u98 (R u82 Z2583 82) 98),Z3878⟩,⟨Z556,Z1453,Z2912,Z3988⟩,⟨Z786,(R u98 Z1742 98),Z3223,Z4066⟩,⟨Z1023,(R (R Z2196 u47 47) u59 59),Z3633,Z4155⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R u18 Z1306 18),(R u123 Z2634 123),(R Z3911 u72 72)⟩,⟨Z617,Z1502,Z2966,Z4012⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,Z3339,(R Z4086 u112 112)⟩,⟨(R u18 Z1081 18),Z2242,Z3724,(R u18 Z1081 18)⟩⟩,⟨⟨Z455,Z1381,(R u55 Z2704 55),(R Z3931 u112 112)⟩,⟨(R u78 Z653 78),Z1539,(R u127 (R u123 Z3045 123) 127),Z4029⟩,⟨Z917,Z2086,Z3496,Z4117⟩,⟨(R u55 Z1133 55),(R (R Z2325 u111 111) u125 125),Z3773,(R u55 Z1133 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
