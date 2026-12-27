import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241279011) (lf 155655) (lf 155655)) (lf 12416524455) (lf 6241787981) (lf 66528305946681)) (node (node (lf 44531361898509) (lf 15435874405) (lf 44531361898509) (lf 44531361898509)) (lf 3288719401) (lf 6241853525) (lf 3309867)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 53332555702301) (lf 3318163)) (node (lf 1318945) (lf 811075) (lf 8121032745) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 113261912113206) (lf 110511187435657) (lf 110511187435657)) (lf 10994736874783114616866) (lf 44535523139599) (lf 3195139)) (node (lf 7674638256168252850316) (lf 63225878470707) (lf 14564352151) (lf 3277107)) (node (lf 10671595675) (lf 12416622745) (lf 53332690051161) (lf 3359083)) (node (lf 10805829785) (lf 13893181639) (lf 129758144512170) (lf 10201096216))) (node (node (node (lf 1663147) (lf 128655343566906) (lf 1663147) (lf 1663147)) (lf 7315234859) (lf 1712209) (lf 3293453)) (node (lf 116560313385109) (lf 4094107701) (lf 14564368537) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 103366643826858) (lf 128658297356515) (lf 3424627)) (node (lf 1482925) (lf 15638012103) (lf 7047094321) (lf 113260167282716))) (node (node (node (lf 43433863553039) (lf 128656685744206) (lf 43433863553039) (lf 43433863553039)) (lf 25841409253391) (lf 114912791167120) (lf 3522847)) (node (lf 48929945346057) (lf 1499191) (lf 990912328639266970) (lf 3195211)) (node (lf 1302559) (lf 12685107357) (lf 1612345848116068390) (lf 3506557)) (node (lf 127005875314855) (lf 120410416455883) (lf 133605831098546) (lf 10603986974)))) (node (node (node (node (lf 1543626759) (lf 11677491246) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 14027432139) (lf 1693419988130136120)) (node (node (lf 82209907429036952849072136) (lf 16241279077) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702701) (lf 7852433429) (lf 3457325)) (node (lf 7969822190145161560200) (lf 31339772715033) (lf 121510733389981) (lf 3473761)) (node (lf 18144022437905) (lf 1679561) (lf 128108407095464) (lf 9664503824))) (node (node (node (lf 109961364504713) (lf 15369420854) (lf 109961364504713) (lf 109961364504713)) (lf 129204361732267) (lf 100948774286038799349235726) (lf 3293443)) (node (lf 1812111379) (lf 102816619602099) (lf 118761350283414) (lf 3408183)) (node (lf 14698127515) (lf 33539064487979) (lf 53332287299617) (lf 3506539)) (node (lf 10805813393) (lf 1646665) (lf 1941613) (lf 10201374744))) (node (node (node (lf 11611021453) (lf 14630469699) (lf 11611021453) (lf 11611021453)) (lf 11879686315) (lf 5436465225) (lf 3490065)) (node (lf 17044108140551) (lf 93091568025198314593337364) (lf 51133398278171) (lf 3547567)) (node (lf 121506572230805) (lf 102816283967642) (lf 827491) (lf 3252619)) (node (lf 1368103) (lf 14027399305) (lf 202317119488048) (lf 15369207836))) (node (node (node (lf 9961593105863934074886) (lf 14630559834) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1360112928808026126) (lf 63228026183699) (lf 3195173)) (node (lf 84122774184073) (lf 30239992635415) (lf 120410617757850) (lf 3408207)) (node (lf 10551960966121102983190) (lf 851282596235411612) (lf 127558852821190) (lf 3408255)) (node (lf 126456052383911) (lf 14698520779) (lf 66528306159669) (lf 128653464518686)))) (node (node (node (node (lf 4764917767) (lf 11677769774) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 14832771277) (lf 7315628093)) (node (node (lf 114910844559503) (lf 128658296356966) (lf 114910844559503) (lf 114910844559503)) (lf 11879686289) (lf 14295916693) (lf 3457327)) (node (lf 50029859676187) (lf 66524279021593) (lf 121510666272924) (lf 3162467)) (node (lf 53328528777241) (lf 125358554317000) (lf 1630362445917470794) (lf 133050571571216))) (node (node (node (lf 1269901) (lf 12214796342) (lf 1269901) (lf 1269901)) (lf 12550791339) (lf 114912858300615) (lf 3449251)) (node (lf 5570224147) (lf 102266796671155) (lf 1777753) (lf 3211577)) (node (lf 120409073901723) (lf 1414163272303001642) (lf 12986944728738332016672) (lf 3408241)) (node (lf 352291) (lf 5973352521) (lf 893005) (lf 133051108442136))) (node (node (node (lf 112710479126669) (lf 15704342595) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 6510223437) (lf 3490073)) (node (lf 10256632912558071889926) (lf 16443154611) (lf 12765570287955625001034) (lf 3260741)) (node (lf 121506572181645) (lf 33539064438813) (lf 1876195) (lf 3449251)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 1666395641519816754) (lf 10469965852))) (node (node (node (lf 113810124972175) (lf 133055537627226) (lf 113810124972175) (lf 113810124972175)) (lf 792729753094504590) (lf 16309199059) (lf 3326245)) (node (lf 119307280507017) (lf 1396146124410372118) (lf 6510321755) (lf 3162451)) (node (lf 88521357615255) (lf 12416589985) (lf 127008761233574) (lf 3539327)) (node (lf 3825541159) (lf 15772278987) (lf 8121131061) (lf 12214255651)))) (node (node (node (node (lf 40133852274697) (lf 133052584837166) (lf 40133852274697) (lf 40133852274697)) (lf 58827026571307) (lf 14832738445) (lf 208914457788476)) (node (node (lf 114910844690577) (lf 15704457322) (lf 114910844690577) (lf 114910844690577)) (lf 32439284441139) (lf 16443482325) (lf 3211569)) (node (lf 50029859659795) (lf 101717107974297) (lf 6510338079) (lf 3424615)) (node (lf 88521357631641) (lf 56629748359175) (lf 130307900334283) (lf 10200834072))) (node (node (node (lf 1400975) (lf 12483035194) (lf 1400975) (lf 1400975)) (lf 1053944579064430763) (lf 936862535504150670) (lf 3383707)) (node (lf 15944596496403) (lf 1482805) (lf 66526963769417) (lf 3359035)) (node (lf 33537319477275) (lf 103916399648939) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 10773348927599370633250) (lf 5973286921) (lf 130307833233580) (lf 95667980976156))) (node (node (node (lf 17043571204103) (lf 13825212494) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488486540) (lf 114912858316945) (lf 3359007)) (node (lf 12282224791) (lf 12685058197) (lf 121510733439179) (lf 3211591)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 1892455) (lf 3375485)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 133605898215603) (lf 102265185058846))) (node (node (node (lf 13892968591) (lf 15435874400) (lf 13892968591) (lf 13892968591)) (lf 96768768655502) (lf 1744981) (lf 3326247)) (node (lf 119307280490633) (lf 100617327796375) (lf 6241869853) (lf 3391835)) (node (lf 87971601793174) (lf 103366442483872) (lf 7047274537) (lf 9663963152)) (node (lf 7046832169) (lf 5436448843) (lf 134706416615604) (lf 786467))))) (node (node (node (node (node (lf 1161964990027153414) (lf 983075) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 11342766217) (lf 7315529805) (lf 66527500640313)) (node (node (lf 44532435656719) (lf 15436914790) (lf 44532435656719) (lf 44532435656719)) (lf 3288719377) (lf 7852466261) (lf 3326251)) (node (lf 7969822190145161576596) (lf 1515577) (lf 6510321693) (lf 3375457)) (node (lf 18144022470681) (lf 696393) (lf 128108608430249) (lf 113259361976336))) (node (node (node (lf 110512261177481) (lf 119858981978166) (lf 110512261177481) (lf 110512261177481)) (lf 10994736881380184383522) (lf 44535523106831) (lf 3227907)) (node (lf 7674638256168252850312) (lf 63225610002451) (lf 14564253847) (lf 3309875)) (node (lf 102815008792731) (lf 12416524441) (lf 53332555800657) (lf 3391851)) (node (lf 10805829777) (lf 15503794375) (lf 129758144315562) (lf 113259898847256))) (node (node (node (lf 909820593553129612) (lf 133053390143546) (lf 909820593553129612) (lf 909820593553129612)) (lf 4094042157) (lf 53331750412365) (lf 3326221)) (node (lf 116560313417877) (lf 3825639445) (lf 14564270233) (lf 3244349)) (node (lf 85837127663781805736280076) (lf 103366643826842) (lf 133056343867619) (lf 3473779)) (node (lf 1876141) (lf 13490512009) (lf 202317388120144) (lf 119857237147676))) (node (node (node (lf 25840603750407) (lf 133054732320846) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417126) (lf 114912656949392) (lf 3178785)) (node (lf 84628054144109948558278664) (lf 31339772796967) (lf 120960977617050) (lf 3244363)) (node (lf 18144022454287) (lf 103916399599773) (lf 1612345298024710182) (lf 3539325)) (node (lf 127005875364007) (lf 129206509478091) (lf 2007157) (lf 10604027934)))) (node (node (node (node (lf 2617368583) (lf 113261375242286) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 14832738507) (lf 1693419987324829752)) (node (node (lf 79724190736521) (lf 16242221170) (lf 79724190736521) (lf 79724190736521)) (lf 97318524526737) (lf 14564368595) (lf 3359023)) (node (lf 1269787) (lf 66524279136297) (lf 121510666338508) (lf 3490145)) (node (lf 53328528793625) (lf 1745097) (lf 1925227) (lf 15369109520))) (node (node (node (lf 109962438246537) (lf 126456051843126) (lf 109962438246537) (lf 109962438246537)) (lf 12550774955) (lf 12322848423588720623630) (lf 3326211)) (node (lf 3422724115) (lf 133602945179827) (lf 14497235094) (lf 3424567)) (node (lf 120409073885339) (lf 33539064487963) (lf 12986944728738600517712) (lf 3539307)) (node (lf 10805780625) (lf 5436416071) (lf 893035) (lf 15369175064))) (node (node (node (lf 11611119757) (lf 786499) (lf 11611119757) (lf 11611119757)) (lf 12684992683) (lf 6510223439) (lf 3522833)) (node (lf 30238650343447) (lf 12416622771) (lf 51133398212635) (lf 3178821)) (node (lf 103914386186381) (lf 1548349) (lf 860261) (lf 3375481)) (node (lf 30239724216359) (lf 15638143177) (lf 1990771) (lf 126454307012636))) (node (node (node (lf 10671497359) (lf 15369715802) (lf 10671497359) (lf 10671497359)) (lf 97318524510375) (lf 12470404363979179180050) (lf 3227941)) (node (lf 101715094462613) (lf 1396146674501828646) (lf 1810525) (lf 3457359)) (node (lf 10551960966121102983182) (lf 1548473) (lf 127558852821158) (lf 3441023)) (node (lf 126456052433063) (lf 15772262603) (lf 7852679253) (lf 133051511095326)))) (node (node (node (node (lf 4765048839) (lf 15369355310) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 15906513101) (lf 208914994790492)) (node (node (lf 97316510998665) (lf 133056342933606) (lf 97316510998665) (lf 97316510998665)) (lf 11879653521) (lf 14832836821) (lf 3506479)) (node (lf 32437539397651) (lf 11511025036863824265240) (lf 121510263619740) (lf 3309923)) (node (lf 53328528777233) (lf 1630279) (lf 1630362445917470762) (lf 9664659472))) (node (node (node (lf 1400973) (lf 12482797626) (lf 1400973) (lf 1400973)) (lf 129205167055019) (lf 114912858267791) (lf 3482023)) (node (lf 3422773267) (lf 133053122248883) (lf 66526963769429) (lf 3277113)) (node (lf 14698373275) (lf 1414163272303001626) (lf 12986944727638820388896) (lf 3441009)) (node (lf 417827) (lf 7047094345) (lf 892973) (lf 10201530392))) (node (node (node (lf 112711552966797) (lf 16241279043) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 5436448785) (lf 3522841)) (node (lf 100615985504407) (lf 12685090997) (lf 12765570287955625000986) (lf 3293509)) (node (lf 121508719730837) (lf 4094124077) (lf 1908965) (lf 3506553)) (node (lf 56628540203047) (lf 1663051) (lf 1666395641519685682) (lf 10603487262))) (node (node (node (lf 113811198713999) (lf 14630715482) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688294) (lf 133605361361107) (lf 3162407)) (node (lf 119309428007063) (lf 101717107957927) (lf 53332555816989) (lf 3277139)) (node (lf 88521357615247) (lf 1515697) (lf 1908841) (lf 83572547584016)) (node (lf 2751782921) (lf 15772377291) (lf 112434528969722038816768052) (lf 12482723875)))) (node (node (node (node (lf 9740205143287027277830) (lf 11677925422) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 58827831877675) (lf 15906480269) (lf 3129438)) (node (node (lf 6493974569610265067656) (lf 16241328242) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610018867) (lf 14832803989) (lf 3244337)) (node (lf 50031738740763) (lf 12416639145) (lf 6376087631) (lf 3457383)) (node (lf 88521357631633) (lf 56630151012359) (lf 130307900334251) (lf 95667712540696))) (node (node (node (lf 1663119) (lf 12483076154) (lf 1663119) (lf 1663119)) (lf 1417261) (lf 114363102478478) (lf 3178761)) (node (lf 10182981059645553156114) (lf 3825639475) (lf 53332287234073) (lf 3391803)) (node (lf 51129505521691) (lf 103916399648923) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 1417385) (lf 99135754527527676485877768) (lf 130307430383788) (lf 100066027552796))) (node (node (node (lf 25839664226311) (lf 13825253454) (lf 25839664226311) (lf 25839664226311)) (lf 1433647) (lf 114912858284177) (lf 3408159)) (node (lf 100066162573463) (lf 16443220149) (lf 121510733439131) (lf 3342663)) (node (lf 8117414157133615939724) (lf 11658617006051033448476) (lf 57731273482279) (lf 3391869)) (node (lf 88859811120682653817520134) (lf 12175256455500821782594) (lf 134156727894226) (lf 10603749406))) (node (node (node (lf 113811198828687) (lf 15704342624) (lf 113811198828687) (lf 113811198828687)) (lf 96218677297294) (lf 5973385299) (lf 3424553)) (node (lf 119309428007061) (lf 101167352135846) (lf 6510321749) (lf 3473755)) (node (lf 87971601793166) (lf 581699) (lf 66527500755017) (lf 95667175669776)) (node (lf 7046897705) (lf 6241755211) (lf 134705476960436) (lf 1876003))))) (node (node (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (lf 15637749927) (lf 5436448781) (lf 1693419988130267224)) (node (node (lf 44533509529617) (lf 15704342629) (lf 44533509529617) (lf 44533509529617)) (lf 3288702993) (lf 7852499029) (lf 3375405)) (node (lf 7969822186296669536392) (lf 31339772813337) (lf 6241755165) (lf 3408225)) (node (lf 18144022470673) (lf 696397) (lf 128108541542600) (lf 119856431841296))) (node (node (node (lf 110512261243017) (lf 12214599734) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 43435743043599) (lf 3260675)) (node (lf 7674638256168252833928) (lf 92487031301390908245950482) (lf 14161600663) (lf 3424565)) (node (lf 120407194837147) (lf 833265998702641304) (lf 53332555800609) (lf 3441003)) (node (lf 88521223381137) (lf 15503843527) (lf 1062978719843958954) (lf 119856968712216))) (node (node (node (lf 1207006483456327693) (lf 12483231802) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 7315267629) (lf 5436465229) (lf 3211535)) (node (lf 1237015) (lf 7852204085) (lf 119311240331416) (lf 3309885)) (node (lf 86322065875085) (lf 103366643761306) (lf 133056612303075) (lf 3539315)) (node (lf 1876149) (lf 14564335817) (lf 202317388120112) (lf 10469769244))) (node (node (node (lf 43432789794823) (lf 13825409102) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417102) (lf 1728595) (lf 3277089)) (node (lf 84628054252200188107210772) (lf 31339772796951) (lf 120960977551514) (lf 3342667)) (node (lf 18144022421519) (lf 12685058205) (lf 128108608643271) (lf 3359103)) (node (lf 100067236446375) (lf 13893214411) (lf 8121131123) (lf 15369224222)))) (node (node (node (node (lf 4764852231) (lf 119858445107246) (lf 4764852231) (lf 4764852231)) (lf 12416524425) (lf 15906480331) (lf 7852630109)) (node (node (lf 97316511015053) (lf 983141) (lf 97316511015053) (lf 97316511015053)) (lf 11879702697) (lf 14832804051) (lf 3408175)) (node (lf 17044376608787) (lf 66524279136281) (lf 995415378645057692) (lf 3514795)) (node (lf 53328528793617) (lf 1745101) (lf 59930565173291) (lf 126453501706256))) (node (node (node (lf 109962438312073) (lf 128655075131446) (lf 109962438312073) (lf 109962438312073)) (lf 129205167038635) (lf 12322848423588720590862) (lf 3350935)) (node (lf 1812127763) (lf 133603213615283) (lf 14497136790) (lf 3473719)) (node (lf 12550660251) (lf 33539064422427) (lf 12986944728738600517664) (lf 3285391)) (node (lf 725166411895472272) (lf 5973286983) (lf 7315742765) (lf 126454038577176))) (node (node (node (lf 13758603405) (lf 1876035) (lf 13758603405) (lf 13758603405)) (lf 15906218155) (lf 53331750412305) (lf 3277077)) (node (lf 30238650327059) (lf 12685058227) (lf 52232909905995) (lf 3195205)) (node (lf 121506840682637) (lf 33539064504349) (lf 893029) (lf 3408249)) (node (lf 56628003282983) (lf 14564270217) (lf 64329148424243) (lf 128653330300956))) (node (node (node (lf 11745239183) (lf 126458467762266) (lf 11745239183) (lf 11745239183)) (lf 97318524510351) (lf 12470512450370236071954) (lf 3260709)) (node (lf 119307280507029) (lf 1396146674501828630) (lf 53332555817045) (lf 3490127)) (node (lf 10551960966121102950414) (lf 1548465) (lf 1044962122311188646) (lf 3473791)) (node (lf 1384489) (lf 129207314800843) (lf 7852679221) (lf 10604183582)))) (node (node (node (node (lf 1122313) (lf 126455514972206) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 14027432077) (lf 208914994790460)) (node (node (lf 114910844559501) (lf 15436021862) (lf 114910844559501) (lf 114910844559501)) (lf 797232803100295312) (lf 16443449557) (lf 3522863)) (node (lf 50031738724379) (lf 11511308765289616048152) (lf 6510338139) (lf 3342691)) (node (lf 53328528744465) (lf 56630151028807) (lf 1630362445917274154) (lf 85772107743256))) (node (node (node (lf 1663117) (lf 113262180548666) (lf 1663117) (lf 1663117)) (lf 15772016811) (lf 113813078204559) (lf 3514795)) (node (lf 5570453523) (lf 133053390684339) (lf 53332287332377) (lf 3309881)) (node (lf 981886983952629915) (lf 1414163272302936090) (lf 1859683) (lf 3457393)) (node (lf 811043) (lf 5436416009) (lf 130307900154029) (lf 86871887822876))) (node (node (node (lf 918828892453732493) (lf 983107) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 6510223433) (lf 3244315)) (node (lf 10671562903) (lf 12416622741) (lf 12765570287955624935450) (lf 3342661)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 1941733) (lf 3187075)) (node (lf 56628540137479) (lf 50033081294923) (lf 1666395090623021106) (lf 95668115193886))) (node (node (node (lf 11745353871) (lf 827488) (lf 11745353871) (lf 11745353871)) (lf 792729753094504590) (lf 16309248211) (lf 3211559)) (node (lf 119307817394325) (lf 101717107957911) (lf 6241869909) (lf 3342675)) (node (lf 720663361889681550) (lf 1515681) (lf 8121032807) (lf 85771570872336)) (node (lf 7046766631) (lf 1053962173398221003) (lf 134706483601589) (lf 13825064995)))) (node (node (node (node (lf 9740205152083657170950) (lf 102266795671606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827831894059) (lf 8707854109071898132620) (lf 3162371)) (node (lf 7674566190327676371080) (lf 63225878454323) (lf 16443416725) (lf 3326257)) (node (lf 50031738707987) (lf 12416639129) (lf 6376087583) (lf 3506535)) (node (lf 10805829789) (lf 12027628456416746422278) (lf 129207851638955) (lf 100065759117336))) (node (node (node (lf 1400987) (lf 15369453626) (lf 1400987) (lf 1400987)) (lf 3288703019) (lf 114363102445710) (lf 3211529)) (node (lf 99516339658901) (lf 4094074931) (lf 66526963769369) (lf 3473723)) (node (lf 51129237069837) (lf 103916399583387) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 1482921) (lf 14027399367) (lf 7315726417) (lf 102265050841116))) (node (node (node (lf 25840603766799) (lf 15369617486) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 114912791199944) (lf 3473695)) (node (lf 1253401) (lf 16443154581) (lf 121510733373595) (lf 3424585)) (node (lf 8117414155484147122316) (lf 12685107381) (lf 1612345848116297798) (lf 3416479)) (node (lf 100617059377319) (lf 12175328513094859710530) (lf 134156727894194) (lf 113260301500446))) (node (node (node (lf 927837191354318991) (lf 16241279072) (lf 927837191354318991) (lf 927837191354318991)) (lf 1450033) (lf 6241820755) (lf 3162411)) (node (lf 119309428007049) (lf 101167352135830) (lf 53332555767837) (lf 3490139)) (node (lf 87971601760398) (lf 614467) (lf 66527500754985) (lf 100065222246416)) (node (lf 89464347826477860678582280) (lf 7315497035) (lf 66528306077785) (lf 15435874339))))) (node (node (node (node (node (lf 2617319431) (lf 102266258800686) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 7315628109) (lf 1693419988130267192)) (node (node (lf 82209907429036952849072140) (lf 15705350250) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11215841098488869093392) (lf 6241820693) (lf 3391789)) (node (lf 7969822190145161576584) (lf 66524279136309) (lf 121510733455517) (lf 3440993)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 128108541542568) (lf 9664462864))) (node (node (node (lf 92369178460297) (lf 12214640694) (lf 92369178460297) (lf 92369178460297)) (lf 11745468587) (lf 12322848423588720623686) (lf 3285391)) (node (lf 1543675923) (lf 92487031319405306755432466) (lf 14497235142) (lf 3359031)) (node (lf 12550643867) (lf 1531963) (lf 53332555735073) (lf 3457387)) (node (lf 10805813401) (lf 126457663258823) (lf 129207784521898) (lf 10201333784))) (node (node (node (lf 10537279629) (lf 13825065027) (lf 10537279629) (lf 10537279629)) (lf 90673421238059478307651596) (lf 53331750412361) (lf 3244303)) (node (lf 17044108140563) (lf 7852236853) (lf 1794139) (lf 3350935)) (node (lf 103914386186389) (lf 846779546229620890) (lf 1876069) (lf 3309941)) (node (lf 125356406571176) (lf 15638077641) (lf 202317387923504) (lf 10469810204))) (node (node (node (lf 43433863667727) (lf 14630518874) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 63228026200147) (lf 3178789)) (node (lf 84628054252200188107210760) (lf 31339772698647) (lf 990912328639266970) (lf 3359055)) (node (lf 17044242358287) (lf 12684992669) (lf 127008828350631) (lf 3383707)) (node (lf 126455515512999) (lf 129207314784459) (lf 66528306159701) (lf 126454441230366)))) (node (node (node (node (lf 2617434119) (lf 11677728814) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 13758980237) (lf 7852499005)) (node (node (lf 97316511015049) (lf 1876088) (lf 97316511015049) (lf 97316511015049)) (lf 11879702673) (lf 16443416787) (lf 3440943)) (node (lf 32437673631771) (lf 66524279119897) (lf 121510666338460) (lf 3539297)) (node (lf 18143888220177) (lf 1876173) (lf 59930564976683) (lf 128652524994576))) (node (node (node (lf 1171597) (lf 133053121708086) (lf 1171597) (lf 1171597)) (lf 15772000427) (lf 12322848423038629232654) (lf 3416479)) (node (lf 3422740499) (lf 133603213631667) (lf 14094483606) (lf 3522871)) (node (lf 14698143899) (lf 32439015923739) (lf 12986944728738600452128) (lf 3375473)) (node (lf 319523) (lf 7047028807) (lf 7315742765) (lf 128653061865496))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 5436465169) (lf 3211543)) (node (lf 30238650327047) (lf 12148170901) (lf 50033349713947) (lf 3227973)) (node (lf 103914386137229) (lf 4094124085) (lf 958565) (lf 3424633)) (node (lf 56628540153895) (lf 15638012041) (lf 1666395641519816786) (lf 133051376877596))) (node (node (node (lf 13892722831) (lf 128657491050586) (lf 13892722831) (lf 13892722831)) (lf 97318524477583) (lf 14698586323) (lf 3309861)) (node (lf 101715094462601) (lf 1396146674501730326) (lf 53332555817037) (lf 3539279)) (node (lf 10551960965571011592206) (lf 1548449) (lf 127558852591782) (lf 3506559)) (node (lf 3288670247) (lf 14698537163) (lf 8121131093) (lf 11677319203)))) (node (node (node (node (lf 22541666230281) (lf 128654538260526) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 15906611405) (lf 208914994659388)) (node (node (lf 114910844559497) (lf 133056611369066) (lf 114910844559497) (lf 114910844559497)) (lf 1466419) (lf 14564368533) (lf 3178801)) (node (lf 32437673615379) (lf 12416639157) (lf 6510338127) (lf 3359079)) (node (lf 10625756950164750401552) (lf 43435608825863) (lf 1630361895557480490) (lf 86871619387416))) (node (node (node (lf 1269903) (lf 119859250413626) (lf 1269903) (lf 1269903)) (lf 15772115115) (lf 114363102478534) (lf 3547567)) (node (lf 1220629) (lf 133053390700723) (lf 66526426865689) (lf 3326265)) (node (lf 1286173) (lf 1414162721943142426) (lf 63229100089443) (lf 3482023)) (node (lf 434221) (lf 7047159881) (lf 130307833233612) (lf 10469269532))) (node (node (node (lf 1171471) (lf 119860592590926) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 6510223377) (lf 3490077)) (node (lf 12282175639) (lf 16443187381) (lf 12765570287405265141786) (lf 3162439)) (node (lf 8117288054694580748428) (lf 4094074909) (lf 2007269) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 134706483716275) (lf 100066161770526))) (node (node (node (lf 13892837519) (lf 1876064) (lf 13892837519) (lf 13892837519)) (lf 96768768688270) (lf 133055538430163) (lf 3309863)) (node (lf 101715094446217) (lf 101717107859607) (lf 6241869901) (lf 3359067)) (node (lf 720663361889681550) (lf 1450145) (lf 7047274569) (lf 86871082516496)) (node (lf 3825606697) (lf 1679437) (lf 134706416615636) (lf 14630469667)))) (node (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 10994520702001000833058) (lf 1695823) (lf 3187075)) (node (lf 7674638247921714299016) (lf 32439284424723) (lf 14564352199) (lf 3162419)) (node (lf 10404369013426366930962) (lf 101717107875993) (lf 6375989279) (lf 3539303)) (node (lf 88521357598865) (lf 12027736542807803314182) (lf 129758144512202) (lf 102264782405656))) (node (node (node (lf 1663131) (lf 126456320278586) (lf 1663131) (lf 1663131)) (lf 4094009387) (lf 113813011087502) (lf 3260685)) (node (lf 117108525703317) (lf 7852171315) (lf 66526426767385) (lf 3506491)) (node (lf 51131384569883) (lf 102816351084699) (lf 133606435250403) (lf 3391859)) (node (lf 1876137) (lf 14564270279) (lf 7315726385) (lf 10469531676))) (node (node (node (lf 43432789811215) (lf 126457662455886) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 114912791199888) (lf 3490079)) (node (lf 48930482233367) (lf 9002857885867424759956) (lf 120960977617098) (lf 3162443)) (node (lf 8117414157133615890572) (lf 12685107373) (lf 1612345848116297766) (lf 3473789)) (node (lf 127005338443943) (lf 12175328519691929477186) (lf 134156727763122) (lf 119857371365406))) (node (node (node (lf 1187857) (lf 983136) (lf 1187857) (lf 1187857)) (lf 3288719405) (lf 7852433491) (lf 3244331)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 6510321741) (lf 3539291)) (node (lf 87421510402190) (lf 680003) (lf 8121032777) (lf 102264245534736)) (node (lf 11879653543) (lf 5167996941) (lf 66528306077753) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203a44ec475094d 0x109a44fc7870506 0x1572450c44b0a2e 0x157a451c37b0702) (w 0xe42452c1af036a 0xef421d48a7878a 0xe4c25348a9887e 0x22b602e82649157)) (q (w 0x1962457c7670e2d 0x1d4434746598ece 0x21fa459c7191163 0x1eb245ac8790aea) (w 0x22e62ba88b7897a 0x21e245dc4590875 0xd0a45bc895116e 0x1d443a748bd8216))) (q (q (w 0x1d3c3a88732917f 0x230608d88388e67 0x15a2461c3c50989 0x130c1c848c58a7e) (w 0x1a2e3b3868a918f 0x1d3e3a787510e0d 0x15d430248c98a62 0x21b408d883e9197)) (q (w 0x233e32c8702919b 0x1dbc30d48d182da 0x197c469c6350edf 0x186a46bc16d11ab) (w 0x1d2c46cc6390eca 0x23763b3874a91b7 0x237e38187670ec9 0x238e29888e18c36)))) (q (q (q (w 0x1574472c8af0e95 0x1ae2473c5751196 0x23ae38188e98ece 0x1dda476c4570f19) (w 0x1c0433748ef88ae 0x23c61c381b90da6 0x1c6a479c8db0c11 0x23de2b188f58c66)) (q (w 0x1a9a47cc20105f9 0xfb426f48dd91ba 0x23f6102858891f7 0x137a47fc8db0c0d) (w 0x1024453490188ea 0x1cba482c43d1207 0x17243b289078ece 0xe42484c5750c36))) (q (q (w 0xe42485c45908b6 0x18dc330490d883a 0x192638686488cc3 0x98a487c23304f5) (w 0x1a2c397491183a6 0x245615783409227 0x245e34887370cb9 0x24663ea82330fb1)) (q (w 0x14c248dc0c505f9 0x5aa48ec457032a 0x241421f491f8236 0x10fc01b84e4920b) (w 0x1f7a491c3ef1243 0x1f82492c5150a32 0x249649288670a3a 0x1f64493c21d04c9))))) (q (q (q (q (w 0xe9443649298faa 0x1a7e3aa869e9257 0xa960dc82a50cce 0x176a496c0d902fd) (w 0x24be23884ab092a 0x1852498c2d70bf5 0x1712499c5f1069e 0x12b249ac2810b02)) (q (w 0x1c5a49bc3bd078a 0x24e62e18907920e 0x24ee2d585750ac2 0x9dc49ec03b0b45) (w 0x250648b816a927f 0x250e0c580cb02d9 0x99a4a2c2cb0561 0x5b432e86330d22))) (q (q (w 0x25260f1856a928f 0x1c124a5c321038d 0x5e24a6c75b0eba 0x3540be494f81aa) (w 0x254e4a787d492a3 0x20124aac07b02f5 0x18e43ac495780ea 0x256e386870a92b3)) (q (w 0xbc2375c7370dd5 0x6844a7495d865e 0x1bb638686ec92bf 0x258e21689618d26) (w 0x14ba4b2c6310d55 0x1d9c37b4967919e 0x1afa4b4c7030def 0x1d7435d496b8c6a)))) (q (q (q (w 0x1bf24b7c65b12db 0x4a441b496b92d6 0x6644a74971824e 0x25d637b875892e7) (w 0x186a4bbc3a5086d 0xc8c4a549798ed6 0x231e26088c69297 0x1a424bdc07710ad)) (q (w 0x1dc42c497d8c66 0x2606345875892ff 0xbba4c1c7670d4d 0xa5c199498591ba) (w 0x172431b873a930f 0x262639b876c8e77 0x99c348c61b0d22 0x263631b86949317))) (q (q (w 0x1d6a4c7c22704ed 0x18d432f49918eba 0x197e03b817a8c6b 0xa240e34993825a) (w 0x265e03d8276932b 0x19b415386270d41 0x1a8636583868c4f 0x18b60dc862d0ce1)) (q (w 0x1392338c07904f5 0x1d40bd499987de 0x15442ab85dc9337 0x267e252843e933b) (w 0xf41a049a189d2 0x238429749a38686 0x99c3458702934b 0x26a6118880e934f)))))) (q (q (q (q (q (w 0x26ae31c86e70859 0x1c0a4d6c2330b45 0x25b435449ab9356 0x14ca4d7c2f10666) (w 0x14fc2d049b1929a 0x1b9e3b386e69367 0x1d7437c49b58e06 0x26e61d0843c936f)) (q (w 0x10f24ddc6eb0cb9 0x22c435549bd80f2 0x126c0a980c29163 0xec21b49bf85b2) (w 0xfbc26f49c1887a 0x27160f1856e9387 0x1f9a4e3c5750ac1 0x1fa24e4c8790a32))) (q (q (w 0x27363f589cb8a6e 0x21f44e7c53710f5 0x30a4e8c9cd0a32 0x146443b49d3859e) (w 0x14240ab49d58fca 0x1f14088886693af 0x15442ab85da93b3 0x1e4118827693b7)) (q (w 0x277e204846293bb 0x278621e843f078a 0x15124f1c6330e69 0x219a4f2c03f0b46) (w 0x168a4f3c7c509f2 0x16ea4f4c24b04aa 0x118a4f5c5550826 0x18224f6c38b071a)))) (q (q (q (w 0x1d9c39049ef8bca 0x170c399860a93e3 0xd5410e83348e67 0x6ec0e0832493e7) (w 0x27de48985c493eb 0x26a3a0c7510e81 0x1cf24fcc0330072 0x18dc3a249fb8ece)) (q (w 0x208c0e9886c8e8b 0x27fe4fd872e93fb 0x280639f875d0d51 0x185c4acc9590e79) (w 0x28163a785329407 0x10f2503c74b0c15 0xb4c1a14a098882 0x26443a642d38596))) (q (q (w 0x282e4c187588e9b 0x219a506c8b104d1 0x1872507c8590a36 0xc3338a118eaa) (w 0x285610c8a138372 0x20d43ec80710efd 0x286625e8608942f 0x1cfa50dc5e50fd9)) (q (w 0x2804176473f8eba 0x8741344a018ba2 0x257c18687a6943b 0xd2c30a4a1f90fe) (w 0x288e1e6802a9443 0xa512c1a10f45 0x5ea30ec61f0c3a 0x1c842c9461f833a))))) (q (q (q (q (w 0x264439847218c72 0x289e2f285d28e63 0x1aec514c75d0d19 0x211410e881a9457) (w 0x21f428b8862945b 0x209428b8820945f 0x21fc28b88649463 0x145428b88569467)) (q (w 0x74c1774a0f941e 0x12a61c984a8946b 0x167a31bc6370d81 0xc3450c46c187da) (w 0x281625e8a051433 0x158a51bc0c502fd 0x15442a14a3983a6 0x28ee47487588a87))) (q (q (w 0x140c3094a3d8666 0x290631986ac947f 0xa5c15083491071 0x291601f85a69487) (w 0x6843d34a47807a 0x10fa524c87f061a 0xec2d34a4b87da 0x1d3c3054a4d8072)) (q (w 0xa0c2e44a4f8a66 0x15d43054a5188ae 0x145c28c87dc94a7 0x216428f87e094ab) (w 0x24941f68a5594aa 0x2966119827694af 0x1f5a52dc4570b91 0x175252ec8250a32)))) (q (q (q (w 0xe40bd4a5f8542 0x4bc2744a61807a 0x227c4fb826494c7 0x1d543334a65901e) (w 0x1f52533c1b90de2 0x1fa2534c80f0a32 0x1c9a535c87b0a32 0x29be35e8a6d8e6e)) (q (w 0x29c6125824f04ed 0x1c6a539c1ff04ed 0xa841994a419482 0x29de10e859494eb) (w 0x29be2ca8a6f0669 0xcc253cc75d0e45 0x244c1324a7b8c6e 0x1c8e51487229227))) (q (q (w 0x20e2514c0771461 0x25ea53ec8350a2e 0x283c20f897f0a2a 0x20dc28a883892f7) (w 0x21e428a886c92ff 0x21ec28a886e94ff 0x21e428b885e9503 0xc3428b8a249507)) (q (w 0x1bc2512ca331492 0x2a1636586f18eaa 0x293e22b8575149d 0x1b2c36fc7550dbd) (w 0x171a543c38707b6 0xf041094a8984fa 0x7241774a8b8786 0x2a3e2d58618951b))))))) (q (q (q (q (q (q (w 0x171a548c47509d1 0x1d4438c4a938b56 0x27de4fb8266952b 0x10fa47cc8f903cd) (w 0xdc21d4a97874a 0x9dc01e817a9533 0x2a7624983909537 0x2a7e20889370956)) (q (w 0x1752550c07b0875 0xbc429b86af0e8a 0x2a8e01e82768e8b 0x138a552c3bf0955) (w 0x16342e24aa78816 0xe422c6c2630abe 0x98a554c495079a 0xa5c18048b19162))) (q (q (w 0x18e439e85ce9557 0x2ab624683908e7b 0x1714131855b0b25 0x18cc397868d0e4e) (w 0x1aec35e86390c5e 0xd542d583350d72 0x1dc4cf455b843a 0x1ae614b83488c5f)) (q (w 0xa841aa8a030ba5 0x1aec3ae86e88e4f 0x280e52082ee933f 0x1c6c2c64aaf8ac2) (w 0x18c4319872f0d1e 0x1a9c35586ad0c72 0x74c186857505de 0x172448385608b1b)))) (q (q (q (w 0x18ce11a827a8c63 0x186231cca6d0b29 0x8742d582651302 0x1a9e03d843e8d1f) (w 0xc0234ac73b0d29 0x284436546ab91f2 0x284a365c3870006 0x17ea39dc299053e)) (q (w 0xd9c0aa48f985b6 0x1ac0bd49078096 0x284615783489303 0xbc2558c35f0689) (w 0x1502458c1d31162 0x8c1c845418aa2 0x145c43d4023837e 0x145c4074ab390c2))) (q (q (w 0xe342884ab59016 0x115c298450f8a1e 0x2ade01f843e8a23 0x12aa55cc70d0e71) (w 0x12642ed4abb88ea 0x2afe23984e3157b 0x12ba560c3ed086d 0x1743be4aa5954a)) (q (w 0x189c0dc4ac3900a 0x2b1614782768c4f 0x13a2563c8cf0a59 0xabc2f04aa7954e) (w 0x2b2e2b385429593 0x23ca566c75d0cb5 0x23842964acf8bca 0x2b4e4db876895a3))))) (q (q (q (q (w 0x13c456ac61b09a2 0xc440734ad78a2a 0xf543654017802e 0xf1c1de856e95b3) (w 0x2b7601f84de95b7 0x16ac2c84adf89c6 0x2b8e1e1802c95c3 0x46c0b4420d841a)) (q (w 0x1be656686f895cb 0x2b3608d84d515ca 0x2b9e1ec811109a9 0x2ba616882db0681) (w 0x5a2575c8cf0a61 0x23243054aed821e 0x292464c575097a 0xe942574aef805a))) (q (q (w 0x2bce27884d495e3 0x2a62539ca7304f5 0x25a42964a99807e 0x1b1c372496989a6) (w 0x2bd600183dd0c56 0x1c2a0cfc19f02f9 0xabc2ee4ab99572 0x15dc22a85c295ef)) (q (w 0x2bee092817a95f3 0x177a57ec4751019 0x5a257fc2d70596 0x112c2e14b0195d6) (w 0x1f5409087b89607 0x2842582c18b0322 0x111c2984a11846e 0x2c2625e852c960f)))) (q (q (q (w 0x5d603581a302e9 0x186a585c8d515c9 0x140c5684b0d8ed2 0x1f545858806961f) (w 0x2c4e2788ad09623 0x1da63ad875d0ed1 0x2c5e3098b158c36 0xe1a58cc5e309e2)) (q (w 0x1d6430a46d58daa 0x2b2429a88e69637 0x14740c58b1091cf 0x239c4078ac98faa) (w 0x12f440748e7902a 0x35c06c879b11ce 0x129c2558393018a 0x239e40d85e3092a))) (q (q (w 0x135c469c8d30df9 0x11b44b484ef15ea 0xc31586c70dea 0x2b240c580c9018e) (w 0x202425584c10f36 0x145423c858b0fde 0x2c4640387d50236 0x31406b8ac90f35)) (q (w 0x68c2314b119622 0x1dc06c817d0876 0x2c4620f838d1622 0x157430d89890e35) (w 0x35c3cd471b8aea 0x2c4425884bd0956 0x239c2ef82af101e 0x2c62473c5cb1036)))))) (q (q (q (q (q (w 0x262640785a90a2a 0x15d42ae88e50c15 0x1dc0bf48e5902a 0x12bc1c988e49623) (w 0x1dc21f4b19861a 0x2c6425180db163b 0x201425884c10f36 0x2c664c485db0a6a)) (q (w 0x20523b6c76d0c35 0xe4c28a8b1f8e36 0x176c29a8b19094e 0x2034473881b1312) (w 0x24e649c855c91cf 0x1cca473c8e7101d 0x201418685750896 0x2b22399c79b0b52))) (q (q (w 0x206c39982af01b2 0x130440785df0f36 0x129c06284b1092a 0x24e2399c815095e) (w 0x18624c4c5750896 0x1dc2564c61b0ed2 0x2c6630d83370c6e 0x1c6430985fd0ab9)) (q (w 0x1dac3b387510eb2 0xe9c39947658eca 0x1cce40688e71016 0xd5419988eb0a5d) (w 0x4cc54c88070882 0x129c2ef83a7052e 0x4a43dc81870216 0x1862473c12f0faa)))) (q (q (q (w 0x2c861aa83331476 0x12644078a6911cd 0x4bc26f84eb0926 0xe9a399c73309d2) (w 0x1254473c4a707e2 0x166639985990bb6 0x1dc4357c6c90d5d 0x186a399c61b05da)) (q (w 0x1da430a47658eca 0xd5419947698c36 0x170c55c852a9647 0x2c9e12685ba964b) (w 0x1d6c3ae86e91141 0x203c2d484f10c26 0x202c59385a707a6 0xe342538393074a))) (q (q (w 0x176c24a85e31026 0xbc2374c5990a7e 0x1ba44064b278d5e 0x1ba456e8abe8dd3) (w 0x166429f85db0932 0x1ba61d384a68b33 0x176c2f082d10bf5 0x1db256ec813157f)) (q (w 0x1c6c40d4b298e6e 0x1c6e40a84370726 0x2c941c984b1094d 0x112c40d85751312) (w 0x1c6e40a871b1016 0x63429788cf02d5 0x1f543bd811b08ae 0x10ec02b807700de))))) (q (q (q (q (w 0x1c6a4c4c8070a2a 0x1c6e29a84f10a2a 0x2b72595c75d1619 0x104c20685a90e36) (w 0x1c6e40985990722 0xbea46dc8db1195 0x1c6c4074add83ce 0xbec0de81e68e37)) (q (w 0x1c6c26f880c965b 0x16641c88417081a 0x14fc55f471b9026 0x204c2cc871b165f) (w 0x1c6e23883908b33 0x14d422b87651649 0x8dc03785a70ef6 0x10dc21d83931312))) (q (q (w 0x13c420985150b52 0x1cd23b2c8150aea 0x26262e187359652 0x16a43b2880b0896) (w 0x205440d85750a2a 0x2ca61d384ac8ecb 0x204c38d8765101d 0x103438d47658b32)) (q (w 0x2bf42cc88130eca 0x15d42ae471b8b32 0x2cc618d82fa8ecb 0x14aa367c6cf070d) (w 0x2cd62258b3391c2 0x13c428a89771016 0x14bc0c08102966f 0x1d742b48705094a)))) (q (q (q (w 0x184c0de875b0b12 0x178c49885fb05ba 0x170c39886128eb7 0x15ac15581e48e63) (w 0xac259cc589038e 0x15ac0f08b3b846e 0x2cea59ec1bd0a7e 0x8142b884a505fe)) (q (w 0x2ce40de894b167a 0x202c225875b0bba 0x12c425e89770f36 0x16d42d384f1166e) (w 0x204c1c8840d0826 0x1c6c29f85990b52 0x166423885151036 0x15a447e85708e37))) (q (q (w 0x166438d8afc8eb7 0x1aee59586ba8b33 0x1664407471b866a 0x23f61f585a48b33) (w 0x2bf610a83d30b45 0x1352595c11b066d 0xe44824b378236 0x1c642ae8393094e)) (q (w 0x204c30d876b0ea2 0xf8c2cf85350b46 0x14542cc88130722 0x1c66407881b0aea) (w 0x1c64406803d154d 0xe442cc83e30b46 0x1b4c1c347199026 0x157438083950da7)))))))) (q (q (q (q (q (q (q (w 0x176c0dc85350cde 0x178c2f785f103ee 0x1ce4465860b0b92 0x1c2c38687530e3a) (w 0x15d4592852b0b66 0xf9c26f43958896 0x13ac278880d0e17 0x2ad437484b1072a)) (q (w 0x202440787191016 0xfdc40a88110fde 0x1c6640d88130722 0x176a38ec51d0c35) (w 0x1dae2f187538a6a 0xabc06b831d05f9 0x1d3e3a786049673 0x17c21589b50a5d))) (q (q (w 0x2a1654283869677 0x1bf24d5c9ab0a61 0x124c26f46fd8e1a 0x2cfe09984e8967b) (w 0x42c19f8b19100d 0xa5c2d184e9042a 0x175c473859e867f 0x201e46d88148baf)) (q (w 0x239e26f83ed0dd1 0x167a592c5b11649 0x2d0e2d08b418082 0x205235dc6bb0665) (w 0xe4c58f4b458eca 0x176c29a881b094e 0xe542258b24968f 0x5d43bd43958aea)))) (q (q (q (w 0x1c0c296891d160a 0x1c5c402876701b2 0x5d64728b45061a 0x5d41c983f11639) (w 0x1f540c58b1282eb 0x20241ca880b02ea 0x205440d88110fde 0x231c3cd880f09e2)) (q (w 0x176c29a8b470962 0x5d638c838d1026 0x17841c98535163d 0x5d424a85d7094e) (w 0x5d640d87190b32 0x1ba424983f309bd 0xe5638c8175101a 0x16641ca83ed067d))) (q (q (w 0xcfe2ef8175101a 0xcfc24a849911cd 0x5d638c8175101a 0x145440683ed14c5) (w 0x5d455a880f14d2 0x1c7446f852e82eb 0x2b4c269433f89e2 0xd841a143958c36)) (q (w 0x1c5e1d284a68baf 0x1c664d9853f1681 0x157a0bac59902ea 0xdc0be471d8392) (w 0x5aa46fc1790ecf 0xe4c21648e580be 0x17de2ab85f691cf 0x24c22fcc5570bf1))))) (q (q (q (q (w 0x155c2fd49318aae 0x161e2a985868bf7 0x16222c2c5530b09 0x15542dd45898aa6) (w 0x16de2aa85b68b77 0x24922dcc5550b71 0x155c554497b92f6 0x23e624c88f894c7)) (q (w 0xe7a110c1b10441 0xdf41ef439f86f6 0xf761be83dc87bf 0x88a1edc37d07b5) (w 0x153c2f942238362 0xa9e0d982a68be7 0x11aa0ebc1af03ad 0xdfc236446b86fe))) (q (q (w 0x87e0d8821e88db 0x7620edc1af03b5 0xdec1ce41d9835e 0x14ee0da853a873b) (w 0x14f229cc1b50a71 0x14644a1453d836a 0x28a65148a5c9287 0x18ca554c51d15c9)) (q (w 0x14545794ad380ea 0x28965128a5495cb 0x2bd2152c1b30549 0x6c450a4af386fa) (w 0x2b661be8ad8942b 0x2c0257ac5151625 0x14544b44b018a32 0xcfe28c833e92d3)))) (q (q (q (w 0xa314c6290005 0x1884001462b8c56 0x188e31180028c43 0x6e2001c6250005) (w 0x19a40dc46258cce 0x19a633581b88ccf 0x6e2335c66d0371 0x19ec0fe41b98cde)) (q (w 0x19b6344824683fb 0x91a337c687048d 0x1a9416442478d0a 0x19ee36683868593) (w 0xeea1c3c6d1070d 0x1dc430d43bb8dba 0x19be3ae866e8c37 0xb220fec75103f9))) (q (q (w 0x1d441dd42c98ea2 0x19b639b866c8777 0x195a328c70d0ca1 0x1b2432546578e1a) (w 0x194e36486528c97 0x1b5a342c7550e21 0x1d5433946878eaa 0x19f63aa867c8ce7)) (q (w 0x1882344c7570dc1 0x1d5c33346218eae 0x19ee3ab867a8ccf 0x19a2311c7490c45) (w 0x1d2436746698e92 0x18fe396863e8d4b 0x19aa001c72d0005 0x1cb41c3466b8e5a)))))) (q (q (q (q (q (w 0x19063808640870f 0x1b4a314c7010c51 0x1b1c32146c98e02 0x19e636386788c87) (w 0x1a72341c6c70d05 0x1b1c35b469d8d8e 0x18ae363862a8d6f 0x14e229dc3810a75)) (q (w 0xe0429e45398702 0x14ee2a4853a8a7b 0x14f229cc5490a71 0x15442a2453d8a92) (w 0x1b1e2ab88f88a8b 0x2792366c51d1599 0x25b419946cf807a 0x1b4e08a8b228da3))) (q (q (w 0x23c236bc3b111e1 0x171a36ec57b0afa 0x31425546e18e6a 0x1a8e31486a28e03) (w 0x2af2368c6d10cb5 0x123c2f0470d891a 0x29b43b647118bba 0x1cde40b8ae10e5b)) (q (w 0x45430c897509a9 0x55a3a4c35509f2 0x1d46090817b005e 0x1d4a3aac4f915cd) (w 0x278c2e3475388ca 0x1d762fd85de8eaf 0x55c0ad82d90181 0x1dc623285de85b3)))) (q (q (q (w 0x23e62b981c90add 0x25d640b85ab1591 0x5a2370c5ab0dc1 0x134a4f2c76f0c6a) (w 0x2af630b86d30b9a 0x169c564c24d0b75 0x150c573c59f159b 0x2c1625387170862)) (q (w 0x23c2589c0c50959 0x24cc2bf85810486 0x1d642e185c70c2a 0xa5c48d4b1d8e5e) (w 0x2c8e2d486c09237 0x2b7a592c03f09c5 0x14dc40a4b4188de 0x205c2a287370eb6))) (q (q (w 0x137c47d83d30862 0x1da25a2c8191026 0x3140be47698b56 0x16cc2d888f0968f) (w 0x2d2e2d585c29693 0x12aa573c3ed15cd 0x45455e4b4d88ca 0x13e42694abd89f2)) (q (w 0x1b641cf4b4f8222 0x2a16542846c96a3 0xe7a56ac3d915a9 0x3542554b53801a) (w 0x2d540b187d496ab 0x119426a842b0a5e 0x2b544db86ed12b6 0x2d5e1ec8b0d0ede))))) (q (q (q (q (w 0x11942cf83d309a1 0x2d4a5acc1750a7e 0x19ec21584270db2 0x2c5a5adc4b90a46) (w 0x16a42cc88190bca 0x17240fb860696bb 0x15d429c4b5f8b02 0xaf416085d10c0e)) (q (w 0x1b243898b5f0372 0x184c30b85b30b62 0x26444f184b90966 0x1db459a8741117e) (w 0x112c2f28979161a 0x2cc18382ec96c3 0x75c56c81b9015a 0x157c2d9839b03de))) (q (q (w 0x14f42e185c9163e 0x205433a87130aea 0x2d64269867b0d92 0x278c25c84b307aa) (w 0x2b5c3578a95136e 0x25e4586876d166a 0x11945ae844b0c36 0x13c45b0881902ea)) (q (w 0x205c40888090fde 0x2d762d5861296b3 0x264427885e516c2 0x20243f7881b161a) (w 0x11dc2534b639022 0x2d9e29a85d096cb 0x2da6085846509a5 0x2dae3ea895316aa)))) (q (q (q (w 0x205429f83a30ad1 0x205c2e185730aea 0x112c3b68b5713c6 0x17c4183860696db) (w 0x17240f781d70372 0x2c7c2ba839b0abe 0x2a543f78811102a 0x1db44f18979117e)) (q (w 0x1b2429a853f0cea 0x16cc2d88b430cf6 0x205c5ac8b6d0b52 0x112c404881116ae) (w 0x206425984b90962 0x206c25e879b16c6 0x10ac5a9842683af 0x75e0eb8b3496a7))) (q (q (w 0x167a5abc5ef0c25 0xe8c2564b598a7e 0x125423885da96c7 0x75e27881d696db) (w 0x2d9a5b7c3a30add 0xec2724b71852e 0x171c121861496e7 0xaec0dc85b316eb)) (q (w 0x1b2438985390ba2 0x2b3c5af86050afe 0x25e445f87410bca 0x1db44f18b0d1322) (w 0x2de6306860496ef 0x2c74160824306b5 0x2c762f28acf0c2a 0x11aa5bdc933043d))))))) (q (q (q (q (q (q (w 0x2df62e885cf016a 0x13925bfc7130a71 0xd940e34b818252 0x2e1623a8ade9707) (w 0x2c742e34b8789d6 0x2ddc35285ab0d86 0x181422588cb0afe 0x13ec5c388190bca)) (q (w 0x2024408850309fe 0x75c406881b0fde 0x26444bc88bf11b2 0x2c763b689e3161a) (w 0x2d6c5bbc3d31701 0x13ac25988091022 0x2e261f98b8096b7 0x13ac5ad8537102e))) (q (q (w 0x140c3dc84ff101a 0x1dbc3a086ed16fa 0x179435086f112f2 0x12e4404881109fe) (w 0xe4c25646f18966 0x101c1fd859096b7 0x2c740eb86f09717 0x13ac5c288191036)) (q (w 0x144a378c1d7101a 0x2cd258eca910252 0x25342964b858de2 0xe2c58e4b8d8c2e) (w 0x11d40ba83f30712 0x20442c58b60963b 0x1bc440d87ef1012 0x17945ae4b619032)))) (q (q (q (w 0x20645b0881716bb 0x1bc458689911036 0x2e3e0948a9096c3 0x22840c383d30f72) (w 0x129c5aa83930faa 0x256c2978b6108ea 0x1bc4225876f0dda 0x1e6c0eb880d0962)) (q (w 0x75e40d8b85097a 0x4cc378c3f309c9 0x2e1600f821296c3 0x10aa5c8c9d30209) (w 0x178c2ee4b9387a6 0x15c41e0856a972b 0x2e660dd81e4972f 0x2cb62fd89311659))) (q (q (w 0x12ba5cdc2db0bf5 0xb341594b9d818a 0x2e861a48345173f 0xd125d1c96702d1) (w 0x2e9e11b8ba5824e 0x138c2ef810b130d 0xd7c11683449753 0x2eb62d885c29757)) (q (w 0x2c5430b4baf888a 0xe2c1d18b649763 0x2d360628b4c9767 0xbea5dac3d309c9) (w 0x14d45ca4bb7855e 0x30e0618108972b 0x14ba0ebc1d7101d 0x141c1c84bb98a06))))) (q (q (q (q (w 0x105c5644bbb8a12 0x882564c59f0b4e 0x1dea5dec6690cfe 0x5ec3cd806b032a) (w 0x254e0c087d512a6 0xd54297894d0c31 0x124416c494d8a06 0x2efe0f2856a85b3)) (q (w 0xc0417f82cb0569 0x12b402b88e69783 0x240a5e1c17f11cf 0xf42d34bc58916) (w 0x124c20888a6978f 0x224070816c914f 0x2f261f48b8081c3 0x87a5e5c2b30681))) (q (q (w 0x173a5e6c6250cfa 0x15a25e7c9790e82 0x7c0834bd18ae6 0xabc116834097a7) (w 0x2f5e065816897ab 0x2d2a5ecc4110721 0x13c04d4bdb8896 0x2f7e1578adc97bb)) (q (w 0x2af25f0c16709a5 0xe942b44abd86aa 0x2f96038817a97c7 0x15725f3c48b11f5) (w 0x10fa5f4c3930a6e 0x1b7c1ee4beb80de 0x23442974bed8d42 0x126424788fa97df)))) (q (q (q (w 0x2014151862a891f 0x119406b86db0baa 0x4c25384ad073a 0x15742af8393075a) (w 0x10f25f8c7ef1012 0xe945f9c9770076 0x2fde22089a497eb 0x13925fccab90b8d)) (q (w 0xa6c2e84bfb9776 0xfc44bb45ed8bda 0x169c01c843a97fb 0x14d439e4bff87e2) (w 0x14ac3ad84650e06 0x11041e288a7168a 0x12c440383a512ee 0x17940eb880b1026))) (q (q (w 0x2f9a39ec81b1032 0x2fd44054b458926 0x1bc4f64be783ae 0x2cca600c3a516ca) (w 0x75c4058c010962 0x30064078be70882 0x202c60083f1152d 0x2ffc4054c0183ae)) (q (w 0x30162a181d71807 0x170c2d483f10b3d 0x23643978c050882 0x300440a85430aea) (w 0x30060eb880b1036 0x168c56d8b990b75 0xe406b841108c6 0x12f43cd892300de)))))) (q (q (q (q (q (w 0x203c39e8b33095a 0x110454b83a51036 0x202c60083ed12ee 0x27ac5ff473d83ae) (w 0x150c2cf85a7049a 0x202c60083ed0e7a 0x2a64272473d83ae 0x2cce1f789769247)) (q (w 0x1d6a5ccc5e50c2d 0xf1c3ad4c018796 0xe945f18bf5180b 0x15140eb880b1026) (w 0x1b641ce4c078e7a 0x179c2af867b0026 0x201c2ba845508a2 0x75c4048811163e))) (q (q (w 0x14ac4bc8a95102a 0x1b622f3c8d90e06 0x15d45f84b1f8cf6 0x1d0454a881503ae) (w 0x12f43cd84b112f2 0x301c40a85370bce 0x206c407873d102e 0x73c2af45e79032)) (q (w 0xf4c21d473d8afa 0x119456b806f17e3 0x301e4e083a102ea 0x17ca0bac3a102e9) (w 0x2a722f9c6c90e8e 0x30145f347478816 0xe94409853f118a 0x27025f3c1d71016)))) (q (q (q (w 0x2364381852b0882 0x75c40583a5101e 0x3026220852a980b 0x171412181f7050d) (w 0x1a7440b89750b56 0x11543bd86d5180e 0x182c220845708a2 0x1c0c397874b0a56)) (q (w 0x204440388d90bde 0x15d40eb880b1012 0x2c7447d469d902a 0x178c4034b1d88ea) (w 0x11d458e85410bb6 0x75c405869d101a 0x301440785e71036 0xb1c24185f28d3b))) (q (q (w 0x17ce1f8843a858f 0x115c3bd880780de 0xb1c3094c058882 0x5d425342c78c32) (w 0x204c4858c0682eb 0x1dec0c68952980f 0x42c602852f180e 0x5d4232847109a6)) (q (w 0x2c74406876f0dfa 0x179c40781d71016 0x5d6470869d0962 0x184c39785fd0b85) (w 0x254e2d58b1511b2 0x2fd42208be7102e 0x2daa58ec1d71016 0x44006880d02da))))) (q (q (q (q (w 0x15841c9839d113a 0x6e436c81ef0356 0x17c43bd86c90cf6 0x14a422b84510486) (w 0x2a542e185c50c26 0x1cbc3ac86350dfa 0x23643b7897912ea 0x20440ba88170b56)) (q (w 0x12cc25c87ef1012 0x75c25884bd0f36 0x1a7458e88150aea 0x5d640d880f0bce) (w 0x5ea1f1c3e31175 0x1a7621f85e7807e 0xac23bdc3a11381 0x102c55647ef859a))) (q (q (w 0x170c55c85309177 0x278c57c8a8692eb 0x204429b876d0e6e 0x205c2d581d71012) (w 0x20461f68b808e6f 0x2fd41e38bc90721 0x1cdc40a8be31682 0x13ac40988110a8a)) (q (w 0x140c3dc84ff09f6 0x203c0ba84f1101a 0x2e1c40c81d71016 0x203c0ba84f1101a) (w 0x75e245847682eb 0x14c239bcc010ad1 0x104c1c8474f8e9e 0x204655c85c89017)))) (q (q (q (w 0xcd2409c36502a9 0xe8444e481792d6 0x2ab61d084a6950f 0x144234fc69f054d) (w 0x2e3258ec45717f2 0x157a5a0c5030326 0x1c40be4b6b8a6a 0x17c42f78b48970f)) (q (w 0x2f9e08a84d29793 0x16ea5fcc53f0eb5 0x5fa600c5fb0382 0x208c09783ef1342) (w 0x26865148a310a2a 0x16a42d585a31059 0x171c21583d3180b 0x1e72603c9e30dd6))) (q (q (w 0x302e0d08831097a 0x1e724a7c94f0f39 0x302c4a74c0d81aa 0x253a605c831097a) (w 0x302c58e891d0302 0x11346028c070e12 0xdc3be88210506 0x1ac03b803b0072)) (q (w 0x253e514882500ae 0x12bc25883931355 0xd224d5c5170956 0x253c4ab4a298466) (w 0x255e25e8af4929f 0x301e3dd81251045 0x256c29681911819 0x301430c4c0b8ec2))))))))) (q (q (q (q (q (q (q (q (w 0x3032602cc0b06aa 0x3014605c831097a 0x1eec01f89a109e6 0x207409788230242) (w 0x169a602c12d007a 0x30144124c0d8a7e 0x303e1478278980b 0x5f2608c3550c31)) (q (w 0x253c3be8c050346 0x140c2788c06980b 0x15fc2c08b48980f 0xa0c55188049827) (w 0x2a8e602894f04fa 0xd5c41784671825 0x2f24415861716b2 0x17242d4857f0aea))) (q (q (w 0x209c3f8881f0b8e 0x17242c08a93105a 0x1c244f188311546 0x13541e987051322) (w 0x42c097882309a6 0x115c29787030dee 0x1eea551cc07180a 0x208a551caa30242)) (q (w 0x20945518515025e 0x1eec0c988249547 0x2a8e6028aa30242 0x2fe431483991055) (w 0xeec07183930172 0x20b40dc83a90032 0x16cc5e4882f1826 0x17bc2f285f10b56)))) (q (q (q (w 0x207c4148b410c32 0x264438388270fe2 0x1c3c32980170e0a 0x1eec28184570a66) (w 0x3140d0879d033a 0x302c41881a30efa 0x5ec0c0817f104a 0x2a4a00bc94f1546)) (q (w 0x20b440280198506 0x2e61a282370462 0x2e440e8355002d 0x14cc38489e306de) (w 0x140c0d1877d08ae 0x5fc605819d0f76 0x253c551817b0302 0x5e41289a1104a))) (q (q (w 0x18aa05cc0790875 0x4643144399822e 0xd1416683488777 0x253e41481c68e0f) (w 0x2f424d0c12b0689 0x14fc5b64aa38a6a 0x2f4603c843e9683 0x301653981e904f5)) (q (w 0x172c5654c07846a 0x30560ef856a9817 0xd0260bc0170fad 0x26d42154c19855a) (w 0x1f5c0c588249837 0x2841048ae2983b 0xd944a74c1f813a 0xf3c5774c2186ce))))) (q (q (q (q (w 0x2b32611c0a50422 0x184a566cb590a7e 0x1d4c5704c258bfa 0x309e0ef82728ea7) (w 0x253a614c11513e5 0x5aa615c3210646 0x13a2616c1110a3a 0x10d449284a5006e)) (q (w 0xdac1a24c2f94aa 0xbfc18082cb056a 0x2a4453481d314ba 0x249401c803700f2) (w 0xe944e484350392 0x168a21acc2f14aa 0xdc21f4a5d882e 0x1ed2617ca55074a))) (q (q (w 0xa5c51e4c318326 0x16a451ec5df0c32 0x9d2582c5a3160a 0x2a4c53481c904fa) (w 0x22bc4f189f30ac6 0x1d643af89d111d2 0x29ac2a08a8f0e1a 0xf43ec8355160a)) (q (w 0x27241c984330266 0x42c61784a70f6a 0x13ac24984991776 0x11bc22084df09d2) (w 0x275452a89250722 0x116c4928a5507de 0x2a3a219ca5508b2 0x2c161aa89f31476)))) (q (q (q (w 0x2954619c06f0875 0x13a449244338866 0x30de0e48266986b 0x157a4c2c98514a5) (w 0xfbc2194a53952a 0x1382219c92514aa 0x10dc21f88a7006e 0x29544ea8c3987de)) (q (w 0x2a3a61dc4a7124a 0x118a4d8c4571362 0x30d454c8c3d8822 0x295461d83a10866) (w 0xfbc4928a551386 0x170a61aca55124a 0x286c2ba85cf13fe 0x140c4d84c3f8fda))) (q (q (w 0x263461b49b186aa 0x115c2d58c3e986f 0x119423a87eb13a2 0x1f844928a6b186a) (w 0x2ffa61ac4330eee 0x27541d083910826 0x30fe52b8a550b3e 0x93461f89eb1581)) (q (w 0x11bc2a1859f0b4e 0x295c4928a5508ea 0x2b0445384a69883 0xd5451e4c4391f6) (w 0x168c3ec85430b52 0x123c01e81330b4e 0x42c27584110722 0x2eec3da8a5709d2)))))) (q (q (q (q (q (w 0x295447d8c430742 0x13a454c89d5124a 0x295461a8a571882 0x175251ec559124a) (w 0x16a42e346b98d72 0x30d634585a30e5e 0x2f8c14182670a8a 0x29541f78924988b)) (q (w 0x105c5dd8512988f 0x310c2d184e508de 0x275456d85710a8a 0x24946178a9112ee) (w 0xe94623843f0072 0x310e52a8a3d0fce 0x311261acc3504cd 0x13942088391078e))) (q (q (w 0x10fc02b89770882 0x1ddc4ea8a91074a 0xe44928c2f0866 0x311c21f807914d2) (w 0x295451e87e7074a 0x1c5a219cc430392 0x10cc2378c2f9872 0x275451e87e7074a)) (q (w 0x30ba219c92514aa 0x29544ea8a3d874a 0x104454c4c2f924a 0x30e61f08aa709be) (w 0x2c82621c92514aa 0x4cc2d188390b52 0x42c3e28297007a 0x2a4427585070bbe)))) (q (q (q (w 0x249452b88fb091e 0x30ec1d08c430722 0x10cc28c89d514aa 0x311638689c29643) (w 0x310c1c88b210a82 0xe84617892513aa 0x158a590ca551876 0xd543e24a419482)) (q (w 0x13ac28386171887 0x138428387c4988f 0x299a624c10b021e 0x2df410d829d0afa) (w 0x27ec19a83330aba 0x1d641aa8637115e 0x141c62387c50ec6 0x1fe443a8925098e))) (q (q (w 0x179423c84330a32 0x20e4624887f1386 0x29ac4e883ef167e 0xe4c61789c9124a) (w 0x2c8443e8a551876 0x13a22bec4330a32 0x15f452b85a7007a 0x30bc5908543124a)) (q (w 0x15f461c83908afb 0x24944ea8c3b0742 0x9742c9457d94aa 0x23d453685c50abe) (w 0x1a5413348af93c6 0x2a4c10e89128d2b 0x295449089249227 0x16ac45a89389243))))) (q (q (q (q (w 0x27444e484330a32 0x27242a18c3f14d6 0x11044908393074a 0x15f4237847514aa) (w 0x249452a8923124a 0x24864928a5507de 0x20e2491c06f14a9 0x85410e87430d72)) (q (w 0x21f42328a65115e 0x2744535892109b6 0x11d421985191882 0x29a44e489250afa) (w 0x99a35cc92300ae 0x29a438f898d113e 0x248c21a80790ac6 0x10dc21d839300ae))) (q (q (w 0x25dc4e48c4113a2 0x11d4219851914aa 0x24942be892109b2 0x10cc28c88b4886b) (w 0x1c7c2d586b88e3f 0x13644548c4114d6 0x2484208839114aa 0x15f421a89d508de)) (q (w 0x72461a46b9924a 0x11042b48adb0a8a 0x22a401c86b9078e 0x227c1d084d908ea) (w 0x116c3c38a6900ba 0x11bc49084110722 0x10d44ea89250afa 0x2f44219851914aa)))) (q (q (q (w 0x10d420883910742 0x15f4237892109b2 0x10ce4ea8a55124a 0xfa4507443580ea) (w 0x15f61bb827889b3 0x1ae6219812f141d 0x283c43b8bbb1885 0x13ac2f287268e3f)) (q (w 0x2a9c2728a3308ca 0x28bc0bd819d0f8a 0x3645188a0f1522 0x10d426c86b902fe) (w 0x106402147278866 0x1c9c41c89a909ca 0x283c12d84d90d72 0xddc13b44d9886a))) (q (q (w 0x11bc27480410e4f 0x5ec43b84d90722 0x4bc2198435141e 0x139226cc433141e) (w 0xddc13b85130082 0x5ec26c838b0712 0x10cc21a86b9141e 0x10d435c817b033a)) (q (w 0xbe41a444d98866 0x24860eb84ac915f 0x10cc491c12d02f5 0xddc4ee49259072) (w 0x10d4492883909b2 0x13942468bd8924b 0x270e1de89a989d2 0xfbc09786a71542))))))) (q (q (q (q (q (q (w 0x272626c88770866 0x17842ed82d10561 0x275601e8c0493a3 0x5fc0be803d0e4d) (w 0x9ea52ac4350866 0x2f142564a57807a 0x15f40bd4a65887a 0x10d4219827b007a)) (q (w 0x16be2d7861494cf 0x10cc534c1210c3d 0x8543934a6b886a 0x45421a896d066a) (w 0x24944338a6b0f8a 0x292417747279392 0x299c0e487270d52 0x295406280d9104a))) (q (q (w 0x29ac3e283550866 0xe946024727924a 0x5ec01f803d0d4e 0x295406c8727124b) (w 0x10d6219843509b2 0x10cc26cc12f02f5 0x10cc03a8727941e 0x12ac1df83a69393)) (q (w 0x11d42f043a7895e 0x176c16885e094cf 0xac42f042d188ea 0x2722535c47505a2) (w 0x15f621980750afa 0x145c0ce89b10f81 0x28944f749b18302 0x159c2a049ef9466)))) (q (q (q (w 0x2c86535889d1543 0x27be51984bd13dd 0xd541788a0b151d 0x67451787c10542) (w 0x26c425885211642 0xb844e48a0f0f06 0x5fc062857d0392 0x20d435c843300ea)) (q (w 0x148655984350a2e 0x14822bec4bd149d 0x148621989c90346 0x105c129814d00a9) (w 0x168c13b84e50086 0x68c29083f3046a 0x1ae403a89c9141e 0xdbc1a240558866))) (q (q (w 0x154290c231029b 0x24b202ac9c90d72 0x15451886b900ea 0x78c17f40558866) (w 0x272625284e89363 0xfbc353807b02fe 0x2812505c43300aa 0x282a502c5e508ae)) (q (w 0x17ea505c433025e 0x1046024a4f892a 0x2c8621e843b074a 0xa8429b8a4105e1) (w 0x6f415885e110e2 0xe9425281e90a82 0x21bc35383931256 0x20dc0e482350082))))) (q (q (q (q (w 0xddc4ee827904ee 0x36441180c500f6 0x10d428a8a0b14aa 0x364492843300aa) (w 0x10cc02a807b14aa 0x10d603b869c80ab 0x1a7650783a50866 0x15a42b8820503c9)) (q (w 0x3644bd817c8d4f 0x15d443949258866 0x115c14186951417 0x1c43c2880d03a6) (w 0x219c507843300ae 0x208c34e8a7f00aa 0xdcc04d4a41924a 0xc3425e898494ab))) (q (q (w 0x3543d2898590e6 0x74c520817d018a 0x1a7453f89251046 0x1542198867101a) (w 0x2df61d284349483 0x10d41868393155d 0x5f406280d50f4e 0x74c43f88b512f6)) (q (w 0x1a7453f8925104a 0x14544078a0f0866 0x144a34ec0551482 0x16ea492c5a3082e) (w 0x28ac198497b882e 0x1ac02a889e9457 0x21e2520c4330e4e 0x151410e88b10d4e)))) (q (q (q (w 0x31402a880f1566 0x13a42528a2f1486 0x2a445d088391482 0x364518803b0072) (w 0x1a74219872702f2 0x287c2f28a009163 0x22c42d385351466 0x28c45178a43018a)) (q (w 0x1c9c01c803b1522 0x1a74219817901b2 0x1c9e219869d025e 0x22c621984d90d39) (w 0x22c2391c7230b29 0x1c9e219872700ee 0x280635c81790865 0x13ac5178a051465))) (q (q (w 0x1e0c2728a91032a 0x5c3d1806b0076 0x1ae450080d901aa 0x1c9c28b869d0866) (w 0x1c9e1d285708d3b 0x1a72500c32506f1 0x158a34ec43300ee 0x270c21d4a058726)) (q (w 0xe8c1c849c3887e 0x1a7634e88b0943f 0xbf2458c3a50d4d 0x6f41008a41856a) (w 0x1e12521cbc103ce 0x25f413181a30506 0x203434e84330d7a 0x8744f9851500aa)))))) (q (q (q (q (q (w 0x1454406810b10de 0x282c49c4aaf80aa 0x169c2d185350b52 0x24ac0e98aaf1273) (w 0x2a6421f84410726 0x1f0c406803f007a 0x4bc28a88370242 0x282e219812d00aa)) (q (w 0xbfa49cc4411271 0x24e455781c906ea 0x2a6421f83931256 0x4843e1803f007a) (w 0x282c411812d106e 0x10cc34e8171025e 0x68c44f492b8a2a 0x15434e84331273))) (q (q (w 0x203c085855a9417 0x4b441c81210f8a 0x24ac505843300aa 0x74c45a86308ab7) (w 0x15645058055101e 0x1d5c35e46318882 0xa5c2d186d30b52 0x15431888250d56)) (q (w 0xfc01e869d02e2 0x20e409087c510ce 0x15645058433025a 0x10fc1c98a990882) (w 0x4bc01f855b10f6 0x2a5c53f892b0866 0x156e219812f007e 0x14ce5498ab90a65)))) (q (q (q (w 0x2ffa318c2830efd 0x157c43d84410a6a 0x21fc45a858d0b92 0xbbc35689e311ea) (w 0x20940e98a0b0ab2 0x154407855b125a 0x10cc06a87a7018a 0x24b4412869d1492)) (q (w 0x156c0bf84330ab6 0xc342be458d8866 0x1e940e989848afb 0x163428a8055101a) (w 0x156c0bf80d5018a 0x2c7c1ce458d8866 0xe8461e475786f6 0x68c495c43f0876))) (q (q (w 0x156c34e83ef09ca 0x5c2c689858866 0x1636219855b125a 0x98a505c73f0ba5) (w 0x14543c24aaf931a 0x14544064ab98f0e 0xa841754b1f901e 0x154c5f188829783)) (q (w 0x6455c4bc58aa2 0x1cbc34e84330346 0x25fc10e859713e2 0x10f422083d3029a) (w 0x2a0429a80410d3a 0x156c49686a707e2 0x2a5c02a83a50866 0x156e2c6898514fe))))) (q (q (q (q (w 0x26142ad8055163d 0x2a5c5328af08ab7 0x127c482458d874a 0xf9421d449f8916) (w 0xe042a48a1292ff 0x284e1d2856e930b 0x299642e851710ed 0x29fe1e583c10959)) (q (w 0x99a540c1d30a71 0x1ae40bf4ab980c2 0x227235cc55b0866 0x18241c884b10746) (w 0xa5c2ef85e30932 0x29945198a2505da 0x138c06c8a31018a 0x5c42ad8a0f154e))) (q (q (w 0x22fc34e84330d72 0x165c39587250d5e 0x36453585350a82 0x2ad410e832707a6) (w 0x13a41f98ab300aa 0x10cc35c869d02e2 0x1e9a304c55b141e 0x1c7a392c7a30a2e)) (q (w 0x1a9a38fc69d13de 0x14dc541871f0746 0x25b43a585970662 0x1ab4354898314da) (w 0x15141508a2505da 0x2ad410e8609145e 0x36451880c500aa 0xf4c27180d50e4a)))) (q (q (q (w 0x5c427483f31566 0x283c21986b90d3a 0x53453e46098ab6 0x283c27480410c12) (w 0x10cc35c869d02e2 0x74c3a246098ab6 0x1ab43538a828d5b 0xd1411b8ab30a8a)) (q (w 0x2ad414b82b3059a 0x1a740b880c500aa 0x119421980d91462 0x11d451786b9094a) (w 0x1ab62ad8a0f0c12 0xd2c35489911731 0x2e643a686068e3f 0x7242b685730bca))) (q (q (w 0x28cc512871f05de 0x15b6275834b0d3a 0x15b438f8a351505 0x2ad434e8a33144a) (w 0x151427284eb00aa 0xd241a182370082 0x1a740b880c50d5a 0x129421980d91462)) (q (w 0x182423a8a2f0d72 0x289a0b8c55b141e 0xbb4354856d8e7e 0x31434e8a33144a) (w 0x5c453e82a108ca 0x3645188475145e 0x283c30484330d72 0x145c3e241718ab6)))))))) (q (q (q (q (q (q (q (w 0x10cc1aa819d0f82 0x2b24272455b8d3a 0x139420b85a48c13 0x9542dd43e787ce) (w 0x1aa651582688b4b 0x181a356c4b116b5 0x145c3c146b98bca 0x156c347471f8f0e)) (q (w 0xdbc559834514fa 0xe402b819d124a 0x2ad4035871f0506 0x5cc27284eb00aa) (w 0x10cc34e803b141e 0x156e2b985c480ab 0x5cc274846f00a9 0x1a740b88a0f0076))) (q (q (w 0x29fc2c240558866 0x1a7626284aa8d1f 0x15238fc9370ef5 0x156219817100ee) (w 0x13920b8c44117e1 0x2f1c272443389d6 0x74c43c47259592 0xa641a783308e8b)) (q (w 0x1dee0e48aaa8e9b 0x1852492c259038d 0xb3415a49838b56 0x188433a81da93df) (w 0x289629b85d0941f 0x28ae2d0840d0b4d 0x28be03080670eed 0x28bc3ee805d0f05)))) (q (q (q (w 0x28c622785c8945f 0x235a4bac44b12e9 0x1d144124a3380ce 0x112c60d85308e8b) (w 0x29f602880a494cb 0x1f02541c4750bb5 0x2aae41a87dd021e 0x28ba559c44b0855)) (q (w 0x16941a24ab5813e 0x186a2d2ca2b0b42 0x18a43404a7b94f6 0xa3c3c84b1f843e) (w 0x2f6644581c6978f 0x71a4cac28d1329 0xdc13b4bf1907a 0x30be09681789837))) (q (q (w 0x89461acc1b0689 0x11da61cc7e5038e 0x71a26dc4db091a 0x1c444984c3b8fca) (w 0x25645cc4c3d8bba 0x15c2620c5d1187f 0x14fc2b54c438a7e 0x81c1008272988f)) (q (w 0x89453883449893 0x312e096883894e3 0x31363e884bd0f29 0x313e43984bd0f49) (w 0x2322628c4bd1089 0x1ef2629c19508ae 0x14ea62ac83909e6 0x109a62bc62d0e2a))))) (q (q (q (q (w 0x13c44b44c5987b2 0x3176098834498b7 0x1a7262fc2b30685 0x1a761c4838d08ee) (w 0x1f0a62fc2d318bd 0x218a630c4f10a06 0x17943c84c638bca 0x319e2f2887098cb)) (q (w 0x4b40bd80390689 0x31ae159834898d3 0x2a42636c5371055 0x178c3b84c6f8076) (w 0x279e63089e68ee3 0x2c72638c5ab0fd1 0x12aa639c4bd032a 0x1b413b4c7581b6))) (q (q (w 0xf1c22e4c778462 0x70461c4c798826 0x31ee12a82530376 0x7dc16084010dad) (w 0x185430985c30486 0x1c00e46d78b8a 0xe24230401d8772 0x112c29743b988be)) (q (w 0x312401c827888bf 0x1712103c2070402 0x8408044618aea 0x1dbc376842a9893) (w 0x1f7a63ec51b07b2 0xf6426a4c7f87b2 0x320e09584e29903 0x16224c4c5ab1311)))) (q (q (q (w 0x8742c94c858796 0x322627887de990f 0x322e1e583bf1189 0x95c12a815d0f69) (w 0x1d262d485bb0e92 0x1f6463d82af177d 0x168461d85890e92 0x28ac1c887110e1a)) (q (w 0x16ea3a4c53f0fca 0x17d424e87490376 0x146c01f84710bb6 0xe8c1c883f30fbe) (w 0xf4c02085a11456 0xe943ee853f0fca 0x32361c68acc8e93 0xaac647cc3d05f9))) (q (q (w 0x32460de8589177e 0x7842b5820f05fd 0x17ec61d85dd0562 0x323455f84a51922) (w 0x9343f28235046e 0x14fc3a485a716b2 0xe2456647498746 0x15c410280410b12)) (q (w 0x2b363a488c50a7e 0x1c462ee87110bf5 0x7040f18c7b0561 0x28bc14189f698f7) (w 0x29341f8809f0eee 0x15c40e488c50ae6 0x16842d485a70e92 0x31ec3ea853f159a)))))) (q (q (q (q (q (w 0xf1c1e785fb0bba 0x15c410285890716 0x94c0e08749118a 0x168451585bb04ae) (w 0x10ea3a4c53f159a 0x23dc3b649f787da 0xf1c2c448f78a6e 0x31ee25e8796959b)) (q (w 0x1852646c72f0b85 0xf04374495992b2 0x23d42af4c91894e 0xe413947438e86) (w 0x325615a82fa9927 0x1e5c3f684bd0fc1 0x68406988de992f 0x1ed422b8bb881a7))) (q (q (w 0x6040d581a70eee 0x326606b82fe9773 0xd9461d4c9b83fe 0x1e45904c9d86ce) (w 0x24fe11a893e9643 0x1fa2649cc9304f1 0x24a4132842b15fa 0x1ddc3ee8a2f089a)) (q (w 0x1faa3eac0550faa 0x81413c4afd8e92 0x4b44964c9f8416 0x2f5e0c18bd69943) (w 0x328e27584e313cd 0x12b408383c30055 0x2f24185860a994b 0x185c30c84550b7a)))) (q (q (q (w 0x231c084460b8a56 0x32a62258820994f 0x32ae1488293129d 0x422656c4130b45) (w 0x19c4104caf817a 0x30ae18e8c2a9963 0x2cda00ec1f30039 0x154436741f38a3a)) (q (w 0x2cde28e8b4e8d9f 0x1d52472c51f11c9 0x147448f47558a36 0x25d628b8974923f) (w 0x2afa4c2c1b51309 0xdfc5424abf93b6 0x2d3e1be8bec950b 0x2c7a2bec1950af9))) (q (q (w 0x15345a44b1f8362 0x2fb62a58c129693 0x1b725e4c54d1791 0x145c55946dd8a96) (w 0x117e28b845e9567 0x2cd2532c51714c9 0x146c56a4b358a2e 0x2ee60d08bb895ab)) (q (w 0x304e311864700d1 0x157a659c4eb09c5 0xfb44e14cb58a6e 0x1dd422687c0996f) (w 0x32ee18b81c69973 0x72413c4cbd8636 0x15545a14cbf80ae 0x26445474cc18aa2))))) (q (q (q (q (w 0xf460d4cc38e0a 0x15ac5cb8588998b 0x15cc1c989c4972f 0x199c3588312938b) (w 0x331e020843a8d63 0x1d4664c12102f5 0x2a6e03a8a9a9997 0x2162666c5d90a85)) (q (w 0x2e62667c787089e 0x28ac2dd4cd186aa 0x15d444d4cd38b42 0x15d444c4cd59126) (w 0x223c0e34cd79122 0x336e2d58b1c99b3 0x337630b8bc90c31 0x30d266fc3d90b2d))) (q (q (w 0xf3c0164ce18466 0x33961ae89a299c7 0xbf2673c31111e1 0xabc61e4ce981ae) (w 0x1c440f0854099d7 0x33be1578bb719db 0x2eda678c1a90f69 0x32f2679cbdf03fe)) (q (w 0x17944454cbd8aa2 0x33de0e38cf5911e 0x71a67cc551038d 0x113c4314cfb8552) (w 0x27fc2e24cfd8f22 0x27fe29b85750ba2 0x1b0e33486c306b5 0x1faa67fc5e51061)))) (q (q (q (w 0xfc1a24d019436 0x341654b8c049a07 0x30d2683c5750c0d 0x4343154d0986ee) (w 0x342e064862a821b 0x169a686c12b09c9 0xfcc59f4d0f87e2 0xa441498cfa9a23)) (q (w 0x12bc1df8a9c9a27 0xd7c6694d158956 0x34664ca82729a2f 0x16824ffc5ab13fd) (w 0x1dda68dccd304a6 0x11946594d1d8506 0x331e01c8cc69967 0xbf417f81e119f5))) (q (q (w 0x165c26685ce9a3f 0x1d644f889fb11b2 0x173a266c4f91732 0x139423284eb187e) (w 0x286c26687df167e 0x1fa467787eb139a 0x1fb410a82370082 0x2e62266c1e10fce)) (q (w 0xcf426645cf962a 0xc6c1b087b50696 0x13361af835d1876 0x1dc626987710c2d) (w 0x1dbc46c86fd0eb2 0xd2c690c055187f 0x348e1b087b509f2 0x2734692c5750abd))))))) (q (q (q (q (q (q (w 0x349e02a85ce939b 0x42c1a58d230fd6 0xd2409987df09f2 0x1fb41b087b5099a) (w 0x348e220842c899b 0x30ec18d84cd05f5 0x1fb2266c35f06ba 0x1f842818d298b9e)) (q (w 0x133415787eb00aa 0x13361b087b50696 0x6e2695c28d184d 0xe4c44e4d2d8be2) (w 0x1d2c3ac860a9a5f 0x1f4c3ed88d90e06 0x1d6466e460b8fc6 0x1f6c30584b911b2))) (q (q (w 0xd7461d81ed0fa6 0x140c3f687d706be 0x13341a583610f6a 0x1fa2266c7e100aa) (w 0x33763f5860b8e92 0xbb2698c2331a55 0x25642e84d338542 0xf40208a9092b3)) (q (w 0x34de01d84e89a6b 0x71a69cc7ab038d 0x33e43884d3b910e 0x71a69fc31b1a7b) (w 0x74c4104d4190ba 0x43c3e14d4390be 0x351e0b5891f1a8b 0x1c8e10e8723124d)))) (q (q (q (w 0x219a537c21d14dd 0x35126a4c85907b2 0x7a46494d458236 0x353610a82729a97) (w 0x8744164d4f8392 0x12f45684d51903a 0x15441c879f1aa7 0x21f46a987b09aab)) (q (w 0x6443b94d5380aa 0x46c3da41938326 0x4443de4d57822a 0x74c06587ac9ab3) (w 0x6240c587869ab7 0x99448b891e9abb 0x358606c817c9abf 0x71a6b1c4bd0a55))) (q (q (w 0x220c0e34d6590ee 0x35a61e985949acf 0x357a6b5c29715b9 0x15c4964d5f80ba) (w 0x2abe557861a9adb 0x11d45538d1509c5 0xf041e5889c9adf 0xef41e2889c8783)) (q (w 0x15941f78c908797 0xe443a3870d113a 0x138c5538a910782 0x19c46843c188ea) (w 0x33341a4456588be 0x2cfc09982370b4e 0xc5c5ea8d3e9923 0x8841984ccd86d6))))) (q (q (q (q (w 0x106e20d85ba9ae3 0x153c0f882c50371 0x35d603388589ae7 0x17da6bbc067128d) (w 0x1442854d79892a 0x24926bdc15902aa 0x2242492c039005e 0x99c493882d03a6)) (q (w 0x35fe2d58c869afb 0x36061a082f304e5 0x24561af822b1229 0x1b826c1c2af0bbd) (w 0x205c26a4d85889e 0x95c12980a0902f 0x36260e48b969b0f 0x5aa6c5c4eb02b5))) (q (q (w 0x357a6c6c11b00ba 0x13ec3644d5f843a 0x2eb62288bac9b1f 0x1b526b4c2151ad1) (w 0x169a6c8c4ff09f6 0x88c1314d9387e6 0x1c4411b8ae89b2b 0x2c1a574caf7055e)) (q (w 0x13fc6c74b078972 0x365e389853a9b1f 0x36662f285f118ad 0x98c132800b03b5) (w 0x36766c78d969b37 0x2e5a6cfc00f03b1 0x14aa64fc56b193e 0x36866c78c25984a)))) (q (q (q (w 0x368e18583070c59 0x324a6d2cd8f0c25 0x25240f18b970416 0x17142ff86149293) (w 0x36a602381549b4f 0x19ce31286731b35 0x9da338c2350ce1 0x36b65268dab846a)) (q (w 0x263a390c7210e95 0xd2c1bc498f80da 0x36c653685929b5f 0x9da6d9c4f10a5d) (w 0x18ac6c84db580f2 0x18ac36d839e9b6f 0x27164e2842c9b73 0x2d5a6ddcda30da9))) (q (q (w 0x2eb422a86c91b1e 0x2d5e3ac872f0b86 0x2d5c2e0857f1b41 0x24cc0dc4b578eb2) (w 0x256c3ac8b571b43 0x16ac6bf872913e2 0xfcc6484b5784fe 0x36f6033816a9923)) (q (w 0x34226dfc1211301 0xa2467c4d0986de 0x16ac6d8876c9b83 0x371622689a49b87) (w 0x163e30c858f09a9 0x1dc64c889b70ee1 0x36ca6e3cd8f0371 0x33c30e4db388ae)))))) (q (q (q (q (q (w 0x241d886ca9b93 0x185c2028489014e 0x5ac0b4852d0a5e 0x256c3ac81430282) (w 0x1afc47486570c6a 0xd5408785030666 0x13c45d140a78a32 0x2f9a0a0c5190236)) (q (w 0x115c2e3414389e6 0x12261a88624880b 0x269232bc8d511c9 0x198448f46bf89e6) (w 0x372e16d837891ab 0x373618581cb05d5 0x373e134816705e1 0x2e566438b950c29))) (q (q (w 0x18946e8c1170c39 0x373c1a981d10396 0x263458c83310e9a 0x374e30d86370d5e) (w 0x157a6e4c0cd1b91 0x72c39d4dd58a7a 0x14aa6ebc21703a2 0x87453d4dd98972)) (q (w 0x376e1408bc894f7 0x377631286850a71 0x17426efc29714f5 0x1c4c0dc85390bd2) (w 0x15ac2d4855a9bc3 0x378e03186288ab7 0x1dc26f2c1ab06f1 0x270a6f3c4f10236)))) (q (q (q (w 0x37a62d38a4d007a 0x261e08d89871bcd 0x379e12482530b45 0x324a6f5c21d0661) (w 0x14dc6e14ded83c6 0x37c6033891e9bdf 0x325253bc3d914ed 0x31417f4df383ba)) (q (w 0x9a46fac16d0392 0x37e62f287ce9bef 0x21ca153c6a3054d 0x234429846a389e2) (w 0x37f61188ba49bf7 0x47a6ffc3930add 0x9a208fc6230caa 0x193232ac16d122e))) (q (q (w 0x2cc153464d8006 0xe4c21c42a78366 0x380603c8a72922f 0x168a701c4f10c2d) (w 0xf3c0154e058b6a 0x115c2258782879f 0x382622b89a49c0f 0x215a705c05f11ad)) (q (w 0x14b429884f1089a 0x2ec62788bb09c1b 0x5b2658ccb10fad 0x8dc6874e0f80ce) (w 0x262e0e9898a9a1f 0x11ec1fc80630d95 0x134c26a8c2d08d2 0x2b444db83b10cc2))))) (q (q (q (q (w 0x13cc58689a50c36 0x276c44544698222 0x112c408845e9c23 0x384e27887849023) (w 0x13f628084fd0da9 0xdfc4248ad510a1 0x31461b82fe8a03 0x1aea61bc8d70c36)) (q (w 0x78464a4e15852e 0x153c2a586049c2f 0x386e14b8ce89c33 0x26944db83f909a9) (w 0x2e8a70ec4ef161a 0x13c0ad4e1f8882 0x388e00f809a9c43 0x2072712c27d0141))) (q (q (w 0x80c17f4e278236 0x28b651688989c53 0x9a2715c3991b21 0xc7c5e948b39166) (w 0x34632780d0863f 0x193e18c82ab19d1 0x71c18c80bd0205 0x2aba18cc88f063e)) (q (w 0x2fb42e44e2d842a 0x283650682f09c5f 0x3762718c2a10d75 0xab41a14dd9888e) (w 0x38d60f582129c67 0x23c271bc5ab10c1 0x38e643487f71092 0x96271dc4f110dd)))) (q (q (q (w 0x38a40834e3d8826 0x139e27584e69c53 0x38fe14b8da30e65 0x2caa720c38917f1) (w 0x9240e34b2b843a 0x39160c387bc9c87 0x5aa723c1d31969 0x1f340338187021e)) (q (w 0x392642088610fd2 0x1f0c03381871a8d 0x392e41b88570fbe 0x393641f8d071089) (w 0x259e27989671859 0x393e10581ff0ad5 0x39460c3818d0ee9 0x3472729c1e5172d))) (q (q (w 0x2634330826702d6 0x1f4461488729cab 0x392a614c8451132 0x6343bf4c2d985a) (w 0x333c03089129caf 0x33a272cc8590f0e 0xa525c8c0d71722 0x1dda72dc1bd0382)) (q (w 0x1f62618ce511862 0x1f6272ec83500ce 0x8743544e5f9226 0x398614187828d53) (w 0x1f143f0810f11c9 0x23960c081a70342 0x2bb2731c555038d 0x30b43de4e65830e)))))))))) (q (q (q (q (w 0x1e2a734cd471ccf 0x6143e24e6b831a 0x30b436987d89cdb 0x256c725852f1972) (w 0x1a34349896d0c6a 0x30b65178267145e 0x1f141aa86d11a8d 0x30b441c87e113b2)) (q (w 0x1e12368ca2f13ce 0x36324b3c77512ce 0x18d40f98e13031a 0x6340a04c2d8dfa) (w 0x1e7c6f887969a8f 0x34e2737c7a30f4a 0x6340c587730522 0x62c0c387949ce3))) (q (q (w 0x1e5c0c887b49ce7 0x12f44324e759ce6 0x37c43c24e778f46 0x6bc5074e798efe) (w 0xa0c2e482670b02 0x211273dc8c9141f 0x71a73ec8730236 0x37c46284e7f90d6)) (q (w 0x39be6278e771cde 0x1dca6facdf504cd 0x39dc2268793097a 0x382740c52d0a5e) (w 0x1dd2070c6610c96 0x64e0c98795032a 0x3a0e606824d16b1 0x399e3ec8e5d1ccd)))) (q (q (q (w 0x1f42628cc510f3d 0x140c3e04e858a06 0x3a262788e809d0f 0x20cc42283bb1a59) (w 0x5ac48f80c90fe6 0x39da696c54f02da 0x3a2e296852f0896 0x3a360c681950f2d)) (q (w 0x3a343bb818b0ee5 0x3a4629988989d1f 0x3a4e42b80610f09 0x1e14749828304cd) (w 0x3a561798b969d27 0x1f0274bc4f11669 0x1e9274cc7a30322 0x3a6e709819509e2))) (q (q (w 0x217a74ecacf17b1 0x1e8c432878318a6 0x3a8671b86189d3f 0x5540ad849b0181) (w 0x13c45638aa89d47 0x11540318e2a9d4b 0x1fd442d88d713ca 0xa441bc4ea7908e)) (w 0x2f62755c1a91d53 0x16f43024ead86ca 0x3abe4bc88bf162e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(11,12215115830),(12,1657383492113522705),(14,1188999232510689289),(17,954875282531164297),(42,95),(83,2028481140682241370808809882378269),(92,114363102478511),(97,534854176828936409132123234440),(104,14462490561363849658374),(105,12282224793),(112,71946372038738822158159953003133673486),(134,123615100178952994481725446),(143,222849156487367541195838472198),(160,29319808793396580555415574),(161,104575662488404121520398365),(166,102815747023002),(184,113808983597131),(186,11677712430),(201,702645114417979425),(207,716156463458951310),(220,14905419600110310195234),(235,133055538471123),(236,10847144907794660253702),(237,10847144912192706764806),(249,12765561280205473407007),(254,127243279689435022388150280),(259,12416573609),(262,109413823348873),(271,1342104577880981547),(272,1342130966160048171),(273,1342130966965354539),(291,124523344187269095199424524),(338,282280554095039643588122443794),(339,34456821090472030252523526),(355,63140763971218915807341201539184787522),(356,127243722429311588778786836),(360,133605831172277),(361,102816753819802),(364,544757394026217246045731201164),(396,4381453612432853169435125130338424),(399,65288746528717261354746001),(415,436899197002973215),(451,14794739153262386675778),(458,423388948615282714),(460,123615100291544634567647238),(462,1468216364308684806),(463,1468229558448218118),(467,126457931743382),(476,14027440272),(477,122407096840658888262115334),(480,1094502817858281626),(485,133605361328329),(487,128104380104841),(493,1486237360290627659),(494,1486246156383649867),(495,1486246157188956235),(497,1058459725644046478),(499,8670987648569556943002),(514,1657384043010195473),(525,15906209933),(537,120410080493661),(538,113812742340767),(559,1585320401323024416),(560,1657391190574424112),(564,156546506101205496428658877759851008876573),(565,1522266157712302098),(566,1522279351851835410),(580,960671695881713977011655163933),(583,1103511116020621519),(591,1026940026213752974),(596,118761349890119),(614,103916399476766),(620,120407261962382),(621,133055739748507),(627,986403780672307293),(638,123314123386407213708361757),(640,1053962165746786371),(647,14832844956),(648,12986944728738331623441),(656,102816082567322),(665,32342344757421179675213856),(668,194620672491619),(669,194621209362531),(670,194621209395299),(672,15705358563),(673,16242229475),(674,16242262243),(685,13577871118370677768240),(690,240188780772681436889826451478),(694,1878067572785168434),(702,36573806509521461783502865),(706,15638249672),(707,15638249640),(708,15638003880),(710,1040456872140914830),(711,7708172336237054321208571025776666),(716,8966185102140568354862),(722,1058470169796755610),(727,1711431637256339501),(731,15906717900),(732,15906717868),(733,15906472108),(743,544998783139414076),(747,102816283861146),(755,111611168940174),(758,1666395090622799925),(761,129206576603278),(763,16443654356),(764,16443654324),(765,16443408564),(772,1058470171944501402),(773,1094501713648107550),(781,3539038),(782,1751936541212688390),(783,87421711761550),(784,1769950939722170374),(785,1787965338231652358),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(788,1823994135250616326),(789,1842008533760098310),(790,15089887040847405711394),(791,950373334385942679),(792,837748699420827695),(793,129204361674894),(794,3514655),(795,3547451),(796,1914089222441615402),(799,3285261),(800,3318029),(801,3350797),(804,3514641),(805,3547409),(806,1247533382947192838),(807,133602945179801),(808,3514649),(809,3547417),(810,232746933813729620145547165710),(811,3468343687822224605201),(812,3383583),(815,113810192195738),(816,3547423),(819,14499591230488700059682),(820,14647165183078376472610),(821,14794739135668052885538),(822,128452353101016640017219596),(823,126034501461787381667807244),(824,129206509232294),(825,411078048925814595148352666896638757109794),(828,3350823),(829,14499591248083033849922),(830,3186987),(833,3350827),(834,3187043),(835,3187015),(836,3219787),(837,3383599),(839,15638249622),(840,2482270),(842,3837283081693209870350),(846,1089990970349650070),(847,14352080331592878678034),(848,14315123807345938333762),(849,119854821285981),(850,14647165200672710262850),(851,1040455772025569454),(852,32340979549720044529565710),(853,1035928531555958934),(854,10067058759),(855,3547447),(856,247605237042488134778759692312),(859,3350841),(860,1693419988063158328),(861,423371354281492506),(863,3579091738697773875229),(864,1062978719844098255),(865,247606446115881701997610811420),(867,16443482301),(868,14942313105852063088706),(869,247613398103517356855681761286),(870,27808651491856696322809878),(871,133056746512539),(872,2431061650217936684718775176093557647393210400),(873,1414180314733232157),(874,15052993570294320398402),(875,517290344560659511102323449399971143950370),(878,2454431560583041301546289728946210),(879,3187019),(880,58830180974640),(883,3383631),(884,1035946675645563080),(885,3481935),(886,3514703),(888,129207382007962),(891,3383643),(892,2842911),(894,3514715),(896,14497234967),(899,102816485294234),(901,1058466873409683661),(902,133605831188693),(904,133605830852786),(907,127008090243279),(908,133606502392039),(909,423371354281426970),(910,1612380482799722594),(911,13893181590),(912,1697916440328028202),(913,32644945066125572801159182),(914,129207784661194),(915,127008761307302),(918,2973790),(920,522476937382953040),(921,423369154989801494),(922,3022942),(923,1040456873416532166),(925,2028404386284037923462673126932486),(926,13208413748962376736809),(927,3416435),(928,3449203),(929,1670892643272114214),(930,1035927976296177703),(931,1026942225639629000),(932,1094503917570736158),(934,1414162722278776874),(935,299616552193190518950048956448),(936,990879889623326868),(937,13356541721272637874250),(938,12765628834200219279389),(939,30226244894692669781499910),(941,1040456873416392902),(942,1094491271777910962),(946,1612355193965133894),(947,87971601801366),(948,63778855829564),(949,133604756594787),(950,3473502),(951,3506270),(952,1032515441575013017177448480794),(957,100615380688935),(1002,454667425350373421740721181635997675683870),(1015,103916332564659),(1027,129206576603281),(1029,1067478470241165512),(1032,3837359667078278545440),(1033,6678442016945235722380),(1035,232760536037143348928926007322),(1102,133605361385670),(1103,95667176079409),(1104,1504255607157899334),(1105,196819561537603),(1106,196819561537571),(1107,125359158403281),(1108,113813011112078),(1109,14497235015),(1110,11142049619144025038865),(1111,6899906535768877908119),(1112,1040455772629549230),(1113,1616818107568144398),(1114,15435898976),(1115,126454038577241),(1116,8486186887577254764633),(1117,1026942225236975816),(1118,103366643826715),(1119,3449209),(1120,837722313356206107),(1121,119311240405144),(1122,1094503917638443206),(1123,125358889861273),(1124,299612622926008835875686055961),(1125,1693419988130259032),(1126,8486484160886587252763),(1127,2892063),(1128,13023824671998182866958),(1129,2842718),(1130,15975290227836303171598),(1131,423355959239426062),(1132,3383390),(1133,544999333499224152),(1134,3088695),(1135,10738720918),(1136,2891870),(1137,436900846807679008),(1138,86444136643141245315014673),(1139,100953275606879944110112847),(1140,3383611),(1141,2892091),(1142,1035907085978312785),(1143,711647912471961630),(1144,2028448957264014187371642338213922),(1145,544999332895195192),(1146,3481959),(1147,4243233078744483151910),(1148,127006881423399),(1149,1058466873409683663),(1150,1062978719843983530),(1151,544999333566332984),(1152,133605428519114),(1153,1026940026280878283),(1154,8412692695292820635790),(1155,779210707002671252),(1156,544992186069549104),(1157,1026937277300465809),(1158,584376615431939793531317059724),(1159,1058448728514674830),(1160,11142297321521979711530),(1161,3947963552182848315406),(1162,133603213631661),(1163,936862535503691847),(1164,8670739917045080899614),(1165,101167351095319),(1166,12986944728738331566097),(1167,10551947470165694996494),(1168,1089990970752680086),(1169,102815075917966),(1170,71335035919336430667890831),(1171,11142315338119512449038),(1172,747772005199160331514836926478),(1173,995409330659524750),(1174,100615985512590),(1175,133605831123094),(1176,16443408569),(1177,1711434386102509621),(1178,1657391190573965353),(1179,14027399318),(1180,783714856519598129),(1181,4464594007628058247206),(1182,129758144053391),(1183,129758144102575),(1184,11179150264627227738126),(1185,10551974489564368805902),(1186,102266998014131),(1187,232747236229651964539936358414),(1188,127008761110703),(1189,125356742115481),(1190,32644576221327636767703069),(1191,819754099772031030),(1192,87971601784974),(1193,4464594002681061384272),(1194,932341340871843994),(1195,544988887332945945),(1196,4280162598437968642098),(1197,3514721),(1198,93693927983656080322551830),(1199,10671571097),(1200,2744623),(1201,11179150291018728390670),(1202,3449143),(1203,36224627297593178430878243514126303246),(1204,29319845736440270149648410),(1205,2842939),(1206,3416379),(1207,2580767),(1208,86322065391674),(1209,87421711761561),(1210,3984965147614729855008),(1211,127007553347786),(1212,3440734),(1213,15906611372),(1214,3481903),(1215,114363102503054),(1216,87971601793169),(1217,208914994782268),(1218,3652689537967054798854),(1219,8458542304513240418926059231600671),(1220,58830852178000),(1221,3800452647788931833870),(1222,3547439),(1223,96768768712849),(1224,3416445),(1225,113812004143263),(1226,125356406612143),(1227,932341891634380959),(1228,120960977592474),(1229,96218006151322),(1230,16309330098),(1231,2744635),(1232,986391685037899933),(1233,12617998514),(1234,436900847076114464),(1235,1589797059895279630),(1236,8412701700842472407194),(1237,63474139989883294159470606),(1238,1062978718233223343),(1239,18136064257745605194104854),(1240,1040432681274695830),(1241,1094504467595583658),(1242,2892111),(1243,3416411),(1244,114363102470286),(1245,2744607),(1246,114363102445743),(1247,14832607381),(1248,13960339654),(1249,8412701699742960402574),(1250,6774896791232620848010111700557838),(1251,1612355193964904486),(1252,986399382424469655),(1253,8633787858466026315806),(1254,886438216774206823657403367454),(1255,1053905541636317280),(1256,1094498968359354550),(1257,116560246309013),(1258,1035927981598662798),(1259,66196252509633430609363084),(1260,981870487116439579),(1261,16309330130),(1262,113812004274351),(1263,114912589840528),(1264,977394931881607310),(1265,3481969),(1266,423355959239458838),(1267,14631010397),(1268,129206173802669),(1269,15906513068),(1270,14295900304),(1271,133053592060083),(1272,3383659),(1273,11585037195888474431514),(1274,101717040799896),(1275,1058466322915647630),(1276,792727553399988360),(1277,3383667),(1278,8486484158686758821927),(1279,36574286205940421083152432),(1280,56826228947475102713512088),(1281,1616823056242884630),(1282,1612398074918617126),(1283,1855549573910167608),(1284,113812742193233),(1285,1878064824006098994),(1286,16624574905800796888285198),(1287,4103748197735517591823216520890924904577351686),(1288,1094503914618151066),(1289,127558852665510),(1290,2170465435547780508135207559380998),(1291,6862832853051513225232),(1292,13872496542762679066649),(1293,86869271273502),(1294,11142315338119445266446),(1295,1040456872476901575),(1296,208919893803116),(1297,119308287082633),(1298,13651113095330943262770),(1299,1666398390298755122),(1300,1058448728716075162),(1301,129207784546474),(1302,1053944579064004651),(1303,927828394320977935),(1304,1657381842778980369),(1305,3468343696068628963350),(1306,11437445227251558113302),(1307,87421510336535),(1308,13208332681418425950255),(1309,3121467),(1310,1040456872946712783),(1311,1711431637323751453),(1312,8929061902373466046614),(1313,8929260061856581927062),(1314,129207784259739),(1315,15772434587),(1316,725166957623975991),(1317,1058466322848465038),(1318,15772434575),(1319,16443449524),(1320,1657381843986931729),(1321,1896072624640639014),(1322,6826015962937036996744),(1323,96218408771726),(1324,1058448728581857422),(1325,1657381843986939921),(1326,1058467422225907882),(1327,13651108582383788974135),(1328,11476926623),(1329,134704738697353),(1330,3579064710502537232398),(1331,133605831172274),(1332,10671595662),(1333,1094498968963334326),(1334,3481963),(1335,32644945066126123295170586),(1336,842269349196808334),(1337,96218677321870),(1338,11585073225236054728730),(1339,109411771653779054783848495),(1340,3416427),(1341,3948026603128125538351),(1342,62871706577752443885592712),(1343,15638012054),(1344,13060772240176380764199),(1345,134156727894235),(1346,34458075586179676921987090),(1347,1094495120471482569),(1348,202322018664528),(1349,7416487435123968778406),(1350,1396207697464320022),(1351,208914390679612),(1352,133605361270938),(1353,202317320814640),(1354,3449191),(1355,127007486197902),(1356,13960339611),(1357,96768768606367),(1358,1026942225639637192),(1359,1026942225169916054),(1360,128658095792295),(1361,127006881423459),(1362,14094508182),(1363,120410617782426),(1364,10551947470165694996502),(1365,7600896314770914394139),(1366,118761350357193),(1367,423364756406353958),(1368,102815948423322),(1369,1504255607157899278),(1370,4219251282054298898613384639799311),(1371,113812742299790),(1372,11142189231282564939793),(1373,133605361385622),(1374,940939013525358918276846411805),(1375,133605831114962),(1376,1058466322915647686),(1377,6715398548333900587023),(1378,96218677125262),(1379,10588867999156358807584),(1380,129207784677578),(1381,133056142303399),(1382,15638077608),(1383,544998783139381304),(1384,436900847076180000),(1385,129204361674911),(1386,481935743771099215),(1387,53332421525578),(1388,2028466290842674116885172300431366),(1389,127007620407462),(1390,8486331036855090659496),(1391,14765744338),(1392,199018786078794),(1393,109412682498185),(1394,1558298803491651610),(1395,1058470171944542412),(1396,1094503917235429559),(1397,10588867999156090306592),(1398,86441664356061815668711446),(1399,515043509127709532471063355532),(1400,127007687565462),(1401,32039412254177977467813894),(1402,53332421574688),(1403,1099011914909311159),(1404,1657384043413250121),(1405,986376289995956366),(1406,1058472916629209118),(1407,133604757151925),(1408,29319698112917294823981078),(1409,1657384043480358991),(1410,3948017595378309505050),(1411,106389936675054051289276448),(1412,106389936675054052161355801),(1413,3468397745861227175958),(1414,3407966),(1415,436900846807285789),(1416,113810125045910),(1417,14497136663),(1418,3121246),(1419,63778922938460),(1420,423370803921633306),(1421,226507180834876),(1422,32644576221332034076016657),(1423,19949416053143706691321862),(1424,114363102314671),(1425,1058470171944542317),(1426,120960977617099),(1427,1950088878576943126),(1428,1035946675377078422),(1429,94904624852840169098043423),(1430,9039940540592490430638),(1431,8966176092744169717970),(1432,100617260703910),(1433,127008291553487),(1434,53332488683599),(1435,1558295504352436253),(1436,133603213631641),(1437,1967626492089843368627883596832785),(1438,986407629701660874),(1439,120410617757883),(1440,1094503917571219669),(1441,15839617250),(1442,1058466323519676623),(1443,87971601694743),(1444,32946327961798488759795746),(1445,202317321011280),(1446,14496194583),(1447,32040223946947669793529928),(1448,1765467133854670854),(1449,827042477460491789297842208840),(1450,118761349963929),(1451,1349340741981482725366659368187015916937347106),(1452,1094504467595583690),(1453,14496743495),(1454,1711434386572664924),(1455,13873608934620693921833),(1456,129207382007995),(1457,127008090169494),(1458,1089990971088339142),(1459,1666456664482406450),(1460,12766097243746845032539),(1461,1612413468148555814),(1462,133605831155925),(1463,127558852616358),(1464,1666456668710273139),(1465,120960977158287),(1466,14021182884461054394413),(1467,120960977182795),(1468,13872496538914858442840),(1469,940924499295048782534463029291),(1470,127007485853855),(1471,222108463186019),(1472,120960977551517),(1473,1026924630433398941),(1474,70124486732194071539032209),(1475,932333094467453073),(1476,129207382007965),(1477,1630361895557636173),(1478,35062427860563494133268512),(1479,133605361270941),(1480,65289816507440175504367752),(1481,12323339323644752551950),(1482,7708211991424888445345533073514543),(1483,127008760987814),(1484,1711434386572542012),(1485,16443408573),(1486,14094483479),(1487,133053592027315),(1488,1089973926376063130),(1489,240188780772685932243049463830),(1490,103366643761309),(1491,129205234262173),(1492,777500098112323837167787278395),(1493,129205167038618),(1494,202317119627341),(1495,202317119479885),(1496,522470889397903420),(1497,1089998118048170185),(1498,120960977158219),(1499,1094477526137757862),(1500,12987232991550680842270),(1501,1026942225773822109),(1502,262473513392659557448776220706),(1503,8560329705972183711912),(1504,11437499272096421175334),(1505,827009234103651465859982557263),(1506,15369625702),(1507,1089968428347703312),(1508,36574323072387726801436706),(1509,8929070911221921120426),(1510,247605539200129040543652315170),(1511,522480785271013458),(1512,113813011087535),(1513,65288783422205408773849233),(1514,8966176069101918019757),(1515,86441664338046867269173273),(1516,1089970077414260850),(1517,1657383493724545103),(1518,53199119357155448965939336),(1519,73450729886136926427529384),(1520,856682920336854876226505072655),(1521,127558852821199),(1522,932333094467485841),(1523,104575551798932480008347677),(1524,13208765036330985783399),(1525,113813011087505),(1526,36574027906474746008993826),(1527,240188780772685932243049431054),(1528,837768498281513018),(1529,127007553347782),(1530,15503851727),(1531,941305654743367712),(1532,8966176092744169619654),(1533,8412701696994047139994),(1534,129208120115407),(1535,129207784571087),(1536,134706080940236),(1537,8670987642520161861678),(1538,1035927981598785678),(1539,1058472368484507790),(1540,12987449133546267705432),(1541,124807925784691),(1542,1094503917571096746),(1543,96218408689806),(1544,1711427238203187229),(1545,193138595101796551330933891078),(1546,1044962122311000233),(1547,12214255646),(1548,1094478076094881962),(1549,96768768688283),(1550,819741997224173593),(1551,62871485144761566481203340),(1552,851280396406726710),(1553,70427603630808318149271692),(1554,7708187195749282681807231766986832),(1555,1040428282691272873),(1556,94909310897861870102708271),(1557,101716369547318),(1558,71284273195815760982332002146124685343),(1559,102815075917974),(1560,711654512695975969),(1561,114363102478481),(1562,846779546095444138),(1563,455617246281471394927800999950),(1564,465521978694990563564387024926),(1565,810742502202261534),(1566,133605830893746),(1567,73448811005867911578877978),(1568,36574286205935472542711858),(1569,1094503917571063974),(1570,8966135553749446967503),(1571,1094503917638443174),(1572,65289410570967669760229521),(1573,87421577068602),(1574,702645111263797276),(1575,981868288160776281),(1576,837753100084912186),(1577,36573806509522561362239505),(1578,837755298839748666),(1579,282281160255261575416230772770),(1580,100949253964441708053258310),(1581,3579078226249758539802),(1582,986391685037899935),(1583,8929070911222122463386),(1584,119857237205085),(1585,1089984367642452046),(1586,1089950282781990928),(1587,1089990964712218714),(1588,103366643679391),(1589,8929066404873380380826),(1590,8486321992267675230262),(1591,133605360877711),(1592,128653464543262),(1593,36573990976963297920884753),(1594,972892980448051352),(1595,102816149790865),(1596,130307765969102),(1597,5829855740962542395422),(1598,481935193277063182),(1599,8043492043707663343646),(1600,104576031423286146071388186),(1601,990912328639144093),(1602,15638143144),(1603,13355929156955920621615),(1604,981871586695684126),(1605,1094503917571219657),(1606,226506643931216),(1607,1094498966547349654),(1608,129208053096635),(1609,11812593830),(1610,8929061902373466046630),(1611,86871619870750),(1612,101167352037529),(1613,828762948629766297),(1614,851272699154243614),(1615,1040455770481934478),(1616,102816619421838),(1617,115459191160925),(1618,65288783417701809146478736),(1619,68916298818366239090573448),(1620,927841585306673206),(1621,819754100107386934),(1622,1058460825156141226),(1623,65288783476248604570755208),(1624,7600878300365559554063),(1625,120406858768467),(1626,13208386729564038815782),(1627,8670996655768945770638),(1628,7600761199081552486428),(1629,1026922432148373672),(1630,124806986391724),(1631,96768767614991),(1632,1925349),(1633,194070983704636),(1634,11812593819),(1635,13960339627),(1636,87971601817742),(1637,96218006151325),(1638,8966176068552027988146),(1639,113259362123857),(1640,14020070494802264154141),(1641,129207784276138),(1642,133056342933609),(1643,128658296356969),(1644,98967590600824),(1645,32342344766428376782340113),(1646,1040418382992457758),(1647,13355924648408021327914),(1648,1058449279075877039),(1649,128104380170377),(1650,12550840498),(1651,164713282643592123120496281013406914592793),(1652,101167352135833),(1653,1094498966815842487),(1654,73450877442072918235619495),(1655,73450877460089516103991465),(1656,725166411156275228),(1657,73450729886136926427553966),(1658,16242221173),(1659,1089970077414260853),(1660,124806650757288),(1661,8412557571359201657000),(1662,1089984369185931345),(1663,100063410806838),(1664,133051511119902),(1665,111613048217770),(1666,7637861873707786780814),(1667,1693419988130259000),(1668,102816082641057),(1669,123615100178952994213257234),(1670,990912328102273181),(1671,129207784562875),(1672,129207314825403),(1673,8412557571359201697937),(1674,1026942225169875094),(1675,1058470169931112618),(1676,1026919682832416934),(1677,129207784317098),(1678,711647909250457630),(1679,69823878640316744065187990),(1680,8965919311140156309530),(1681,12323366345242449592334),(1682,1612355193965133862),(1683,66528171753532),(1684,5829689092932586930206),(1685,127005338452137),(1686,389313934681730285355462545382483314286606),(1687,133605361385543),(1688,1058472918575866025),(1689,11437499272096421175318),(1690,16309248171),(1691,120410617364623),(1692,810742502202212376),(1693,1053941280395296874),(1694,1094473677444317352),(1695,8965950886371300622508),(1696,927840490828922958),(1697,8486430115490425069607),(1698,981870484633411611),(1699,29319808793396580488232977),(1700,981897975645864011),(1701,1035927981665935528),(1702,96768768655403),(1703,96768767647783),(1704,8633913996085943459883),(1705,8928908745346887942176),(1706,6862873409089941487648),(1707,711654509138894875),(1708,6862891406993494630427),(1709,69518842685763405895426071),(1710,79167052046361),(1711,264946673646399610962649014289),(1712,100616052662414),(1713,106389936675054052161749017),(1714,98967590600800),(1715,1035926881885814886),(1716,1630414677014839403),(1717,8486331036854822174771),(1718,100615985512463),(1719,1094500068474699926),(1720,777516413555760094553181634604),(1721,14905496164052754554914),(1722,927794302950825999),(1723,232756605441688001758707834902),(1724,16443654361),(1725,539805937133561809179447034001),(1726,747786514375139103323181146126),(1727,1630361895557357615),(1728,56826413437437686773571754),(1729,1099011913835569335),(1730,481936842477142033),(1731,8744693534779314937998),(1732,127008760987687),(1733,6936696433977169379421),(1734,708130115585571620661728894993),(1735,14942313113000029519938),(1736,15052993577442286829634),(1737,129207784661162),(1738,747805852612901954708832616486),(1739,222109000056931),(1740,299616854350871959857212489762),(1741,747804643539490373091471999016),(1742,282281160255261600158530994242),(1743,10847144907794660253719),(1744,8195034350879122730738467935158306),(1745,123617129618052973334986786),(1746,1002846284054152481282351235138),(1747,114861530212022954393804848),(1748,6936696433977169445009),(1749,129204428857486),(1750,129207784308911),(1751,101166882226237),(1752,1914089222441812010),(1753,12986944728738532950033),(1754,113811266068650),(1755,247617327739620402906624311302),(1756,30830265051111517839310854),(1757,20106601885204116591857456178595725346),(1758,86441664446142054620454938),(1759,87971601817745),(1760,1022416083339305128),(1761,58830449524778),(1762,3579091739247462580241),(1763,2028481148842970340620963707944994),(1764,14351864157160289329175),(1765,1103483075923673248),(1766,11437526291494759424041),(1767,6288294709540321106910483858055195),(1768,117570471193471488694116358),(1769,16617256657240110539194005292897812511),(1770,108211921663782136115421222),(1771,2028404386284037923464322595741730),(1772,106389936675054052161740873),(1773,299616854609000257957973581858),(1774,262474119626695491017844785186),(1775,6604416315229221642287),(1776,549957784193497929607120731413282958934050),(1777,122406174417886809864421391),(1778,846777896827822225),(1779,129206173704365),(1780,8670996659618042208458),(1781,11585037196439035723823),(1782,127005875372207),(1783,517972787932676138),(1784,86441553765684210439553055),(1785,73146875104243433854066857),(1786,50184158065644464861331360367251808270),(1787,50184158065644464861326854018845368334),(1788,1089956879851757596),(1789,240188780625111979653373018126),(1790,103366643802269),(1791,127558852329543),(1792,113811198918825),(1793,1711431636585504828),(1794,1058458625931321514),(1795,113259362132049),(1796,436900847075721233),(1797,3468343687822224572433),(1798,871575681714572170034147491857),(1799,86441664446142054620454934),(1800,15369650290),(1801,981863890114289680),(1802,806196014372839450),(1803,73148535320217816925634729),(1804,206716307021912),(1805,101167351930931),(1806,3579091738697572548634),(1807,517488256340816844282700972054),(1808,66497856833787026402918545),(1809,53198971783200660266270860),(1810,7674566190327676370993),(1811,6863008500583537827867),(1812,65288783485260751829147798),(1813,16617317571321613030398454394714808326),(1814,770167216548470822),(1815,7464226348579649775866399840141346),(1816,4243174508307478405146),(1817,1094478076094881946),(1818,574473698252265859756737241224),(1819,128656685768782),(1820,539769061058762446553242501160),(1821,1053962166686457949),(1822,63173938086708093874684044),(1823,8295948747001293185058718603296790),(1824,8966176092744169660614),(1825,1026919682966642856),(1826,6862891410292029530143),(1827,108203104088588605979025455),(1828,47524647443245514013252806691600973871),(1829,47524322924691855586526018587576713263),(1830,13872987473606244515896),(1831,127008761061545),(1832,702640713216827423),(1833,1040455770951762088),(1834,8782674590958385179438610970263566),(1835,6862837367096501084191),(1836,62264992854384571494826031),(1837,99517682008208),(1838,7600896314764337471503),(1839,460561451131999786250342219790),(1840,927820693310414895),(1841,130304208896168),(1842,86441775194167088290963478),(1843,389319253399075680964821144269426287566880),(1844,3189303323845227978463814813855134099427287054),(1845,1031403486014873631),(1846,702614320642777105),(1847,389319253399075680964673570314087093764127),(1848,54408192786748712834834463),(1849,702645111263338527),(1850,711654513232846881),(1851,927825092632322126),(1852,5801308944721869797232466093924368),(1853,18481638854143565000317802788249361933814439559655349133885446),(1854,981886981401468955),(1855,981883686357368922),(1856,871572052945076637018148798496),(1857,1094503917571096749),(1858,85769960824925),(1859,927827291655610446),(1860,871572052945076637018148790304),(1861,106393072869246211692658720),(1862,711652310518079505),(1863,711652313672720417),(1864,579392209739229137377283145760),(1865,91281943089141334170525734),(1866,8523413677286706536616),(1867,53332421574735),(1868,7600761203479598972961),(1869,8043465042452072341537),(1870,599217387022443343984284336184),(1871,569514683359443849942762373176),(1872,14020579451587936239676),(1873,56826155070416369027842188),(1874,240188780735828487736123449366),(1875,280408789139078970072969540776513927110678),(1876,846777896626552977),(1877,846777896626528401),(1878,8929075406574271570034),(1879,4464634535077707710545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac61b383651cfd 0x3a9641a8ea510ad 0x37ee5178e071bf5 0x384c71d828319b5) (w 0x3ace02e878499b7 0x2f52574c53f15d1 0x344c56e4eb586be 0x13a42ec8ac89d6f)) (q (w 0x385c2a14eb989ca 0xbe45334ebb837a 0x14fc5cb8b2f125e 0x3a2a75ec47513b6) (w 0x42c2758169119e 0xfcc75c8ebf89be 0x3af456e83a7018a 0x96c06e818b08ea))) (q (q (w 0x3afe75f84e89d83 0x37ec0d484930a25 0x37ec461809d0962 0x12c424a8adf14c6) (w 0x22741f4803b006a 0x177c06285671d7e 0x11d417e82fb0bc2 0x5a40338aaa8a27)) (q (w 0x1c3c5dd866102da 0xbe42b78e8b0746 0x2b7c6b783c109d6 0x11d44ed8ebf007e) (w 0x159c5b68abe8783 0x31417f8abb095e 0xf0623a85130782 0x144e1c584950dd1)))) (q (q (q (w 0xf042a08a83157e 0x62c760847514c7 0x2db42624ec181ba 0x144e28989309d87) (w 0x144c2ef82f5074d 0x2b7a762c4750a27 0x238a763c9310932 0x3af47624ec98896)) (q (w 0xfc59e84c49d8b 0x35bc25784ab0746 0x176c2ef854105ea 0x11d44ed8ec51d8e) (w 0x334a59ec0dd1d82 0x3b060dd853f1a6a 0xe9c06283f31d7d 0x298c75fc4751d82))) (q (q (w 0x37459e831b08ea 0xa0c4894a638316 0x2a6259ec05d08ae 0x79c17f80c51c3e) (w 0x123c4984e1f8216 0xbd454f8a98891f 0x13ac70f848f0bbe 0xfb447d8a911d7a)) (q (w 0x2afa247c47513b6 0x28f454fc541188a 0x123e23a89db091e 0x2a64622c9eb0b45) (w 0x2a7c1f68a911a6a 0x276c24781bb147a 0x62c12d8a6308ea 0x399c5548e4a94c7))))) (q (q (q (q (w 0x1b3254fc70f0cc2 0x1b3673f8bf109e2 0x2a7e4f38a9f1d15 0x12c12c837102bd) (w 0xa0c73c437186ce 0x263433082671c3f 0x381c74f85310e1e 0x2f847254e67945e)) (q (w 0x1c0c33086f71cd2 0x279c54f8e8b0e1e 0x14c47448c4e97c3 0x381c0b586590e06) (w 0x57c08581a9145e 0x105c47e4e4b82ba 0x12c1178e4b0a16 0x50462748fd86ce))) (q (q (w 0xf643664e6998a2 0x3b0673f8d411a76 0x3a247098c4f1c19 0x2c246144e0d9d02) (w 0x196c32c896d0e06 0x12f44b44c2993ce 0x2fc466c84f10236 0x10a744c18b1cfe)) (q (w 0x10b47304ec58816 0xa440d48aee9d8f 0x12947208c0095df 0x14fc23882fd0bba) (w 0x30447e4c018aaa 0x155460082ab038e 0x3906238853f1686 0x3b2e51788d11c19)))) (q (q (q (w 0x3b02752ce771d49 0x9f41bc836706ca 0x3b2c0d48ea51aee 0xbf417d80c50392) (w 0x381c76382669aef 0xe4c5778ec1945e 0x1c0c3ad898d0dce 0x104474583890e1e)) (q (w 0x12c72584eb0a16 0x2e5c0e183670392 0xaac2ec8e890182 0x2f842388e411aee) (w 0x3740c58a6308ca 0x13c5668c2295df 0x3142528ecb0ade 0xe2428543018602))) (q (q (w 0x12b402584c51c96 0x30f418082f70ace 0xc0623883170182 0x3a2418085d91d29) (w 0xc5c1ba837306d6 0x3742328be115de 0x2a7a180c18b14c6 0x1784062853f1aee)) (q (w 0xbe45cb4aef85fa 0x3906597853f125e 0x12ba725c3671d55 0x3b1e17f8eab8ace) (w 0x3b3654f8e4b1d95 0x12ac76383a31d85 0x71c76680c5095e 0x2bbe4ed8aef0556)))))) (q (q (q (q (q (w 0x31449280a31d95 0xb42db845d0956 0x24c41c5838d092a 0x276c61e85df0a7e) (w 0x20d446a88569263 0x381c70689ab0e1e 0x117449280a3145e 0x2b8c262838d0b6e)) (q (w 0x390425784ab0746 0xdcc1b5893105ea 0x276c577831706ea 0x62c53180dd0602) (w 0x211469688da8603 0x399c08d81f7107e 0x39bc0b58e9304ce 0xbfc4c686610392))) (q (q (w 0x28bc70680c50e1e 0x3a24725823b1d9a 0x23560c580dd17c2 0xe9c0e380c51d99) (w 0xaac46a846513b6 0x298c06e825b15ba 0x142a46ac3010316 0x8bc0af803f1c0a)) (q (w 0x314765804f1af6 0x96c61e85410d56 0x3a42492c3170182 0x336c141837b1cf6) (w 0x278c7378e79085a 0x3244c686610dce 0x1c3c3818709018e 0x381c7068ecb1d3e)))) (q (q (q (w 0x24c60c580dd145e 0x142c2088d8704b1 0x35ec0af803d006e 0x176447e8931009e) (w 0x2f8474480c1124a 0x374170846508e2 0xc0c180818b14c6 0xdac1b98375062e)) (q (w 0xc0446a851311aa 0x176425285708603 0x15bc2208c228a27 0x15c625884a30a62) (w 0xe4c46ac44b0859 0x1c0c2898571094e 0x5b432e86590dd6 0xa4c02380670352))) (q (q (w 0x2cc47658ea5153e 0xc6c0f082ff018a 0x26c4f5893c8ae3 0x6a447ec047014a) (w 0x15041348215153e 0x2cc438881c90406 0x3b2c14981bb037a 0x19c0b6865d12fa)) (q (w 0x13c44b849259d4a 0x1ba2498c10b0666 0x3041c58471092e 0xde41a5893102ae) (w 0x2a7c27581a9008e 0x1c0c49282971d16 0x5b432d865912da 0x3b2c752829300ce))))) (q (q (q (q (w 0x15c418d81bd018a 0x99c70f8e60924b 0x3834387898d0cc2 0x230c5944931945e) (w 0x6a402380a5126e 0x11942388be11262 0xe9c0e4820303fe 0x15c418d892505fe)) (q (w 0x62c06e83010ae3 0x115c709430194c6 0x24c6298852d124b 0x1e143bf8b2b0f1d) (w 0x198431b816d00ba 0x1e4a49ec9310e1e 0x12f44d5c899167a 0x62c06e893d18a2))) (q (q (w 0x31447328c4c927b 0x279c6148ad1153f 0x21040a0886e95df 0x14bc02e8e129653) (w 0x19644be870304d2 0x2aa47594be18cba 0x2f8610e8be102da 0x1dfc66d82830a65)) (q (w 0x23145948be118a2 0x7244e08441159a 0x96c56e82fb074a 0x15bc56689c08a67) (w 0x176425348c5874a 0x10fc4f68a4d1186 0x1e4a5f0c3f11382 0x37425e8c4f1b66)))) (q (q (q (w 0x361e02b88d69a5b 0x8bc70284630be6 0xe8425289db038e 0xaac49e83f117c2) (w 0x62c06e8533052e 0x14ce5318301018a 0x11c42ef84950e2d 0x10f4204845b0722)) (q (w 0x2f141d2806f152e 0x321438b4e1f8ab2 0x387c17c85130ade 0xdbc04d4c85874a) (w 0x16dc016829104b2 0x10401a845b0d9a 0x10f41e983f10812 0x27a22dc06f087e))) (q (q (w 0x392c02489e717ee 0x2b8c4ed81c70522 0xaac037845b094a 0x3142998c8515ba) (w 0xc040c580dd04b6 0x1cdc256453394c6 0xe945e285d90d9b 0x79c5fbc55915e2)) (q (w 0x96c29982fd05fe 0x37457745338602 0x12c0ae4aef8316 0xdc61b8803d06ce) (w 0x238470fcd2d1261 0x276a720ca630316 0x399e0e38e8908ca 0xb410683cd0959))))))) (q (q (q (q (q (q (w 0x1bc024809e841b 0x279c2964e6f841a 0x1264381815d1a5a 0xe442ef8659093a) (w 0x15c1d084a502da 0x62c2f989c11532 0x279c5f7449d818a 0x142c454815f00ae)) (q (w 0x11044f684630182 0x38142d18257093a 0x23142a083f1045e 0x1544062818b01ba) (w 0x124571809a893b 0x34fc24e845b00de 0x31417a82f7187a 0xdd418b818b01ba))) (q (q (w 0x1aaa17bc36b06e6 0x26a22dcc8f0a7e 0x399c106806f0092 0xdcc17b8e4101ba) (w 0x298c299831706ea 0x15c46842f78602 0x14ce2788836893b 0x1743c2811b0efd)) (q (w 0x1d72462c16d02d2 0x17cc21f89ed094a 0x62c6c3875d87e2 0x2692468c0c5037a) (w 0x10540af8bef93ce 0x11044f684630182 0x361c1f885f31256 0x1614109837706da)))) (q (q (q (w 0x2f841d083a50052 0x62c06e88d105f2 0xc6c0de830114c6 0x1932014c2f7018a) (w 0xb0c05d87f31066 0x38c19880630152 0x194c31b816d01ce 0x14c4580870f0cc2)) (q (w 0x80c59882971cd2 0xde404d834b002a 0xcc5f781370352 0xe442d18479042a) (w 0xf8c454844113d6 0xa4149806f0be6 0x62c06e80c507e2 0x6fc0dd830114c6))) (q (q (w 0x12aa00ac2f70636 0x27ac2628b430bb2 0xe34262402993da 0x168c25585bb0177) (w 0x17cc5ff80390bb2 0xfc45f083a10052 0x27e40d48bee8053 0x17cc22089eb0b46)) (q (w 0x7fc1f8802900de 0x5417e82ff0406 0xc04531818b01ba 0x5617b831b0376) (w 0xa60de8ced1661 0x17240b6825f0b2d 0x1c2461489f113c6 0x14c459481a90e06))))) (q (q (q (q (w 0x84425884410136 0x14d41e980350ae6 0x2a5c2b784a7087a 0x62c1d285130e4e) (w 0xa5c49e806f0526 0x10c402140e3818a 0x2db458084a70216 0x11640118e6908e2)) (q (w 0x11c050809b0882 0x38c2a08aef0352 0xbe449e829300de 0x298c0c580dd018a) (w 0x96c0dd82390602 0xbdc00a8029052e 0xe4422c897e81c7 0x1504720892f00de))) (q (q (w 0xa40718bf70e3e 0xc0417b81bf002a 0x38e18b8d3e802b 0x2e8c04d875d1c0d) (w 0x4cc018803713ce 0x80c1b783610216 0x33cc4d18a11037a 0xbf40628ae915ba)) (q (w 0xabc75a80e3176e 0x1c4448a8cf88587 0x33ba17bc2af19ca 0xbde67282f70636) (w 0x96c00a82af0586 0x43c58240158316 0x1bc54b43018a06 0x5b47348aea8863)))) (q (q (q (w 0x2a5c4bb80570882 0x3a7466c464d87e2 0x23461b38b828ebb 0x1e4249ec12909c1) (w 0x1d724bfc863089a 0x1f423aeccd9097a 0x2154401888d014e 0x112c7434a63908a)) (q (w 0x2992575c52d0a62 0x2b3c4314a6580ce 0xe945e286cc95df 0x26ae4d588448d9b) (w 0x1104525849d0a61 0x37ec1d289c10c9a 0x13ac5c08e84893b 0x115c696852f07e6))) (q (q (w 0x127425e879311c2 0x21ca24ec18b01ba 0x13ac2788e851712 0x10c61f884308c9b) (w 0x2c06326856510ca 0x2ca62258ea71069 0xe94598c06f0879 0x14b429884411652)) (q (w 0x127458088e1097a 0xfc45f5449d8316 0x2f8c566843c9603 0x15c0338865074a) (w 0x195612d8a2d0caa 0x23842968b290a61 0x2b345998bb29653 0x2f145f187370eb6)))))) (q (q (q (q (q (w 0x2ca2566c559074a 0x72432a8acd097a 0x62c24e8545172e 0x12d436a449d818a) (w 0x18c1cc845108aa 0x2794381852f15a2 0x223446c864d11ae 0x62c42288551006)) (q (w 0x1c961f687248cab 0x2ca4471844117fd 0x150c0c58655097a 0x22645168dee8cab) (w 0x272599c89b112a 0x138c70f81a9008e 0x10f42528ae31946 0x13ac02b810b12b6))) (q (q (w 0x235c4f2876f0882 0x12f459488e315a2 0x31424e86551666 0x540c580dd04b6) (w 0x2eec1d4839e893b 0xe6427287d10db6 0x324439810b021e 0x5b46f8816b085a)) (q (w 0x1c3c38186610dce 0x112c532853107a6 0x223c42a818b00ce 0x46c62d439f9006) (w 0x122c4618ac110e6 0x2bc41d28465095a 0x62c06e839f10ca 0x324715439f8ab2)))) (q (q (q (w 0x1c0c0b6816b1d16 0x10b437786e70cc2 0xe9473b80670896 0x12c425d84ad0726) (w 0x2154401888d073e 0xe7e0c580dd108a 0x216c3fa88471b6d 0x14b4298844b08aa)) (q (w 0x195606380c911c2 0x12f4532c18b1652 0x11da1cfc49d073e 0x12b424588c31582) (w 0x3741cf8af1074a 0x1b321cfc49d002a 0x258c13446cd8ab2 0x28b4033844b0726))) (q (q (w 0x12c425e8e77095a 0x2e5c0e486cd14ca 0x37412d839f0a8a 0x290a1cfc49d002a) (w 0xe7c24e801504b6 0x12760de8e16873f 0xd470f81a9183d 0x10ec25284e31946)) (q (w 0x5a402b810b087a 0x62c06e80c502da 0x18d44ad8a4309d6 0x238c3b78ad10882) (w 0xc6c24e818b14ca 0x258e12d8015073e 0x27ac13485f31569 0x2d0c10a80390066))))) (q (q (q (q (w 0x186c4c68b3319a6 0x32540e4820303fe 0x3aec24e8963097a 0xe7c0de81bb0636) (w 0x21921cfc01504b6 0x28cc57749639466 0x2ad61548ce494cb 0x2192594c22b0689)) (q (w 0x279c5634aef95de 0x2eac085813302d2 0x2b1e0628cf91c96 0xbe44d182371a2d) (w 0x2b1e55a8ac7172e 0x268a599ca331a81 0x2e5c17c8b3306be 0x37ec5638545156a))) (q (q (w 0xbd44d14ac7818a 0x169217acac706d6 0x3b1a563cbab19f2 0xfc2d38acb1242) (w 0xaa411b8ac70266 0x15a2490c2fd05fe 0xe4c68f8b338aa6 0x42c76082151562)) (q (w 0x263472a86e704d2 0x381c298870f0e06 0x2db617f81c9145e 0x16da5f0cec91a81) (w 0x2ac412c81330d3a 0xd7c148822b0092 0x24842a28b6d17c2 0x2ca22dbc2fd0552)))) (q (q (q (w 0x1c3c330816b0216 0x2bbc033844b0a62 0xc0c18b836b0eba 0x541cf82f50b6e) (w 0x2b1a17ac0dd0316 0xfc411b8a97006e 0x16de5668545156a 0xbd61cf801505ea)) (q (w 0x1a765d5822d1489 0x2916594810b13c9 0x3141548be106be 0x2b741818a649653) (w 0x62c06289631652 0x96c17a8015073e 0x79e0f382fe94cb 0x3b245774b2984b6))) (q (q (w 0x62c5328b290606 0x220a532c2f5002a 0x336467d8cf71196 0x31944654aef8552) (w 0x220a594c79311da 0x336467d8cf711b6 0x3145224b6d8552 0x2db40f38a4586be)) (q (w 0x39bc5944beb95ba 0x236422084570e96 0xdcc3ae8a4511c6 0x29945f58303062e) (w 0x62c06e825b05ea 0x14b217ac39f002a 0x279a3aec5031986 0x6a41bc49999332)))))))) (q (q (q (q (q (q (q (w 0x23845754a4586c2 0x37ec1498a4514cb 0x8dc622897697d7 0x2fbe393854507e2) (w 0x78468f80c517d6 0x30a618d81bf0376 0xbd418d865517d5 0x328a32ac18b073e)) (q (w 0x2ca42528293148a 0x42c02b805d087a 0x279446b84410e96 0x3144718ad111b2) (w 0xd404f4beb8636 0x15c02e843b1652 0xd844cc4c5b8882 0x316c1348215068a))) (q (q (w 0x13ac4c6874b1532 0x2b4430d88d90882 0x72410181ff11c6 0x30a432a8beb05fe) (w 0x540c582f50636 0xfe436542f5873e 0x12b41c9842f085a 0x19c06280c70192)) (q (w 0x12c40c58e7712c6 0x215406e84bb096a 0x195625e888d1006 0x25c43758b9309c9) (w 0x13c4742865d189e 0xc9c2b2816d09d6 0x47a4b1c44b00ce 0x5ac745850309e2)))) (q (q (q (w 0x1bbc37386610e06 0x3242568393085a 0x112c4b180c5018e 0x21544018e7700ce) (w 0xe7c193818b01ba 0x266617a84bd0962 0x26625c9c3a50959 0x16de1cf80150b6e)) (q (w 0x158c2e384510ead 0x16ac2c9826104be 0x8dc66949998a6e 0x266444c869d17d7) (w 0x223406288d700c6 0x2c3453c88d90e5e 0x266620f8979152a 0x175429b869d1131))) (q (q (w 0x1194355829719f6 0x1cfc32a89990956 0x226c3b78b0d0dda 0x16dc2a188b7111e) (w 0x540c580dd04b6 0x12ec25a84b1073e 0x21922dbc2f5097a 0x347c062896317de)) (q (w 0xc6c0df81bb03c2 0x258e11b85a68d57 0x72447b8d0f1131 0x266425682ff0726) (w 0x226c3b786ed0caa 0xc6c3558543116e 0x12d425d84bd0b6e 0x541cf82f50962))))) (q (q (q (q (w 0x1aa200ac18b01ba 0x236450342f580ce 0x397408d8856873f 0x16de0b6816900ce) (w 0x12ac25783bf0989 0x1aa62ba839e8cab 0x2412355c27d0b91 0x315441b4999874a)) (q (w 0x2fbe0d48158940f 0x1f72614c2931d6d 0x367262ac0151d92 0x262459a8dc30afe) (w 0x1d243f4821d0896 0x1fb43f187db0ab2 0x18346464c5b8b96 0x15d446d8b3511b2))) (q (q (w 0x316c3f34c8d8896 0x543ec87ed191a 0x323e74a8c3c98b7 0x32745f68a8906f1) (w 0x1cbc3a5849d0c0a 0x2364181830f09f6 0x1fac50d8acf166a 0x1fb464687e718b6)) (q (w 0x31540c08e750896 0x1f743e987db01ba 0x12f43f64a89802a 0x2a2600a8a8918ab) (w 0x2a3c30983531b31 0x278c4c88d7f126a 0x1c0c384870513e2 0x28f262dc5ab0a5a)))) (q (q (q (w 0x316c6448a3d88ea 0x1f4c3f287490fd2 0x330e2ac87ed0fc6 0x2d2430a83530371) (w 0x115427d87591b1e 0x2b4446c8311061e 0x1f6c50d8acf11c6 0x1fb425e87e30fa6)) (q (w 0x363c13f81b899cb 0x1154397831108c2 0x23641cf85f10c1a 0x15d446d88e315a2) (w 0x33943f58cc30fce 0x12f43f187d30fb6 0x2fdc17e4cc38fda 0x9fc6cd4c85990a))) (q (q (w 0x24cc38a86790c5a 0x1cbc3ac853b126a 0x186c46c8dc3131a 0x1d243f485ab043a) (w 0x1f8c3e982e10b96 0x14aa672c5590fda 0x33b63b7895b1d5e 0x13ec2938b490b8d)) (q (w 0x15fc1bc827d19da 0x1d2c24e8605193a 0xc0c188830f0e5e 0x1fac50d8acf11b2) (w 0x12f43e987db19ca 0x330c0c08e750fda 0x37400a87d91512 0x2b741558c3a99cb)))))) (q (q (q (q (q (w 0x10f46448c089a1f 0x14d43b283931496 0x30261f185bb1686 0x30243f48ddf0051) (w 0x343c14983790696 0xc0c3f58e4b00de 0xe7c50d895b152a 0x15d446d876f12f2)) (q (w 0x3a343bb8ce50fce 0x12f466181811cea 0x37412d8a890fda 0x268a544c0150fb2) (w 0x366a604c2af099a 0x185433b827f047e 0x13ec6c78b490372 0xc3c4c6875908aa))) (q (q (w 0x23644718ad10622 0x1fb450d8acf0c36 0x1f6c06e82e1192e 0x30243f587e30fa6) (w 0x330e2ac80151512 0xde4672cd131345 0x3a341b087771a2f 0x37466181811cea)) (q (w 0x330e54480150fca 0x31543f68a1b11b5 0x30243f58cc30fce 0x1faa62ac0151512) (w 0x30ec1818acf122a 0x12f4544831b062e 0x5600a8c550fda 0x24565ea854119d5)))) (q (q (q (w 0x2a2669c83651ce9 0x269a5eac1e11931 0x269e02e85110506 0x2d0c1558c010bc1) (w 0x29a600c53f1a72 0x392c3888795052e 0x269c3b98c010382 0x1ea429f8b970392)) (q (w 0x31563cf87a10f32 0x13c43d2848f0781 0x96c62a87af18b6 0x1e7c3cc87a90ab2) (w 0x15c2247c0150f66 0x78429f87271d7e 0x1e9451e83c08ae3 0x15c43d78c5b09e2))) (q (q (w 0x1e643d48559091e 0x543cf87b30f56 0x321422587a2891f 0x98c345872f1526) (w 0x9f417d821d0392 0x30041bc82ab0f5e 0x543cf8a891a72 0x1a2e73a8e4b0302)) (q (w 0x2d0c0198c791845 0x14fc66987270ad6 0x144c3b54a8983c2 0x29b43ac8d7f0c2a) (w 0x16ac6f586bd11d2 0xa5c1a58a890f5e 0xa4c17f82fb06f2 0x1dcc725868b03c2))))) (q (q (q (q (w 0x123c0c0818d1cea 0xa52247c0150f3e 0x23441bc451384a6 0x193c0e346bd834e) (w 0xa0c4b3476b8aaa 0x1af47038a2f0da2 0x1b462aa825b0a26 0xa5c36882911bc9)) (q (w 0x3a0c38883f107e6 0x2d0c3b581c104aa 0x1b4629f8b970392 0x34ec0e38b3d0f15) (w 0x7244d348e997e2 0x56a4b3c0d705fe 0x316c2758cdb0252 0x1e3c3bf87890ef2))) (q (q (w 0x69c1b3804b12ce 0xc043bf49a78ab2 0x269c4b3878f0eea 0x1b444d5864f11d2) (w 0x2a0c43549a7891e 0x151c3fd8c5b09e2 0x2fc469d81c70aae 0x15643278cd919f2)) (q (w 0x3922611c48f0da2 0x1c3c33086371bd6 0x33a4642829715d6 0xde41a58e4b0da2) (w 0x269c0d58c230522 0x1d743de4c55891e 0x392c3688c551082 0x308c14883790696)))) (q (q (q (w 0x1d7624789a70356 0x1dac12a825306f1 0x36223b5c53f1686 0x8746e18aaf0a6a) (w 0x381c5178912934f 0x9f406b8ce917ee 0x1e3c3bf878b0d7a 0x6043b5818d1ca2)) (q (w 0x1a3453c8a769847 0x19c54182691cfe 0x7242ab821d0b56 0x71c67c8d3b1a82) (w 0x35c3278c8505fe 0x2fc2346c76b1c96 0x1a36725868d0c9e 0x1d6453c82971729))) (q (q (w 0x2e5646c8b0d14f6 0xa5c3e081c905e9 0x35c6748c8505fe 0x71c14883790696) (w 0x1f343de87c90c9e 0x61c3b58c230d1a 0xbd6247875d0302 0xbd2346c36906f1)) (q (w 0x33a217ac48f17aa 0x16ac6f0448f859a 0xc4c0db8933053a 0x16046c786b50ebb) (w 0x1d6439f86050afe 0x23645868ced0e96 0x1ec43d985e5159e 0x1ea43cc87a10f3e))))))) (q (q (q (q (q (q (w 0x381c56089309847 0x236447187030882 0x92464a8d1b1596 0x315612d82951cb6) (w 0x57c1f5803d14b9 0x3fc463809302aa 0x2f444780d70632 0x279218cc49d19b2)) (q (w 0x24c08580ff018a 0x2f8252ec15f02b2 0x297405e8cf917fe 0x2b4447184eb0882) (w 0x12741bc8c551c96 0x398c5a14be1834e 0xd941b38c5599f2 0x308c24e8be118b7))) (q (q (w 0xb8400a855905ea 0x99c1f68a2e97c3 0x724676897d1c26 0x379c64a85e50eda) (w 0xa5472d87910f26 0xde263cc27d04b6 0x69c24e8c5b0632 0x2a6443143199c96)) (q (w 0x110459a8ced0bca 0x13ac46c87030a56 0x330e023815f02aa 0x63463c80bd0632) (w 0x69c62d837917c2 0xb8400a85591846 0x346a18cc2f5093a 0x325467c81c91c5a)))) (q (q (q (w 0x9f463c8e4b0632 0x69c24e8c5b06f2 0x542ac82f51846 0xc665f0818d05c2) (w 0x1dd4632850319d9 0x3a145684be192ce 0x27da5f0cc3117c2 0x23643818aeb00de)) (q (w 0x238c2208ad113ce 0x1564611831917c2 0x31e617a82e1002a 0x1cbc66dce2f0b8d) (w 0xae446c852709f6 0x1efc6fc81c719da 0x61c3e887c90f6e 0xde413e829118f2))) (q (q (w 0xc645f081ab093a 0x542ac82f51846 0xfcc4f34c7985c2 0x123c1b489e915a2) (w 0x34fe14e8de099d7 0x15fc2d98bed1b1e 0x1cfc3028b5f0c2a 0x2c34397874b0eb2)) (q (w 0x173c29384fb11b2 0x1edc3e387bf1bf2 0x61c3e887cf0f7a 0x308c63c834b19d6) (w 0xb8400a855905ea 0x56a18cc3190b16 0x110470384eb1532 0xa544718ad104a2))))) (q (q (q (q (w 0x8745f8425184b6 0x13ac52e80bd1a76 0x9447258ad1155e 0x2e5c0e4837904fa) (w 0x69c24e83190a8a 0x542ac82f51846 0x33dc3b4425185c2 0xd2c1b283671a76)) (q (w 0xc6424e825114bb 0x269c3c7425185ea 0x2f46614c798efe 0x34ec4d38bf09987) (w 0x28b463c8e4b1986 0x96c1bc827d155e 0x12742a28b970392 0x94452e818d034e))) (q (q (w 0x156417a8c23093a 0x94618c82e1002a 0x140c3e689a70f79 0x123c06b8a40945b) (w 0x28b413e8379091f 0x2f840d5849d15a2 0xbd4611831904a2 0x28b617080150ab2)) (q (w 0x9f43ac8a2106f1 0x37e42d589a711b2 0x61c3e887cd0f7a 0x9445f081ab145a) (w 0xbd424e8c230632 0x9462ac801505c2 0x37da17ac0d71949 0x27ca18cc18d00ba)))) (q (q (q (w 0x30b2510c65b12da 0x1ce474187a507a6 0x15c42e38c011d7a 0x1dcc0c684570506) (w 0x545a185a90f3e 0xa4c54445718a7e 0x15c472581a91802 0x3c5074571802a)) (q (w 0x5ac46b8267015a 0x63402e84570506 0x2364397855905c2 0x186c4c6876f0c6a) (w 0x2ff42948e8a941f 0x9f466d84410a46 0x34e415c836506f2 0x283c3b98e4b0352))) (q (q (w 0x12cc46c87030e5e 0x9442b8849d0f66 0x15c600a87a10f32 0x2e8c3d1844117f9) (w 0xa5c17e80c50aca 0x1e54281810f014e 0x1e843cf85711ce6 0x159600a87a90f32)) (q (w 0xad22b8cbd50ed5 0x35c6748103017a 0x12c40d385710ed7 0x6045ea86d0941f) (w 0x1e4a368c5650ae2 0x412516ce851c12 0xe8c15a802b059e 0x290606b8ce9095a)))))) (q (q (q (q (q (w 0x127412885650962 0x12444e946d18da2 0x35c67484ab0206 0x283c36881ab13a7) (w 0x159612884b10aca 0x1e7c3d78b3d0ee5 0x69c0158b908da3 0x11c40f082f50746)) (q (w 0x35c25582ff095a 0x35da507c4b10da2 0x34e434583c10556 0xc046268e4b190a) (w 0x94450787af0f3e 0x29ea1e0c0150aca 0xa41bc82970696 0x31340d483c10526))) (q (q (w 0x283c3cf87af0602 0xc0600a82510aca 0xf64217899f1655 0x35041c98e7f00ce) (w 0x2aec14b8d3b17e2 0x33a43278c85095a 0xf0672584b101ae 0x12c41e080d7063d)) (q (w 0xc040d589d30356 0x9442588015141e 0x290436843018aca 0x368218fc49d0962) (w 0xa0413f87591b1e 0x17944d388d9162e 0x1ecc3d885ab0972 0x1e643d0879f0f5e)))) (q (q (q (w 0x9f41bc43c18f52 0x6ac258876a8d17 0xc7c1e081ab13a6 0x12c42b28301093a) (w 0x28c2128c01504a2 0x2942180c2830e6a 0x2364397831f8aea 0x543d987730f5a)) (q (w 0x159606b8a428783 0x24c20f3c0d703cd 0x2364703870307da 0x96c0f3476b91c6) (w 0x2a642728930933f 0x1104703870309d6 0x1dac47188d915a2 0x24c61f98b8e8ed7))) (q (q (w 0xf4c1f68c2d0f09 0xde46f381c6941f 0x290656e8c5b0556 0xd4c13f85b3048d) (w 0x18fc3358045042e 0x29040f683130d66 0x17c43c18bad141e 0x1dbc46d8c8d13c6)) (q (w 0x15d41cf876d11b2 0x1de43c587930efe 0x1dac0c6878d0f12 0x4dc12d801505c2) (w 0x18fe12883c1034e 0x12c44cf80d71c51 0x9441e081a70c7e 0x2b4428187748c7f))))) (q (q (q (q (w 0x18fc618876b92ce 0x2e424b3c2510782 0x12ac17f84710406 0x12c40f38a0f81ae) (w 0xf0412d863f12ce 0x92468d463f84a2 0x259e62d8379052a 0xc663c982150631)) (q (w 0xf0412d863f0ac9 0xaac69c43c184a2 0x16cc57c463f95ba 0xc4c359866b070e) (w 0x232c1cf85ef0be2 0x1cbc2ba8bad0e96 0x24c43d2431391b2 0xa4c1bc834b130e))) (q (q (w 0x2c3472581a90c7e 0x39921c3c61b0c6e 0x39cc3ca80a71236 0x1ace3d087990f52) (w 0x12cc36b85a91685 0x15d42f288db0c0e 0x1acc1c385430f62 0x1cbc3a587590c6a)) (q (w 0x1ecc3d688d90ede 0x1ea43cc87a10f3e 0xf04128801504b6 0x2b741558c54870f) (w 0xa4c4fc88fc9483 0x392c0d58a41003e 0x61c53148fd84b6 0xa4c3464a438fa2)))) (q (q (q (w 0x27a2346c1bd0376 0x1a340f34a5187e6 0x6ac128825b11fa 0x2b7252ec3c1070e) (w 0xf40aa42b5856a 0xd9405e8cd30066 0xa4c4fc8cd294c7 0x392c53182b5003e)) (q (w 0xcda544c5430356 0x17cc0338e5d1556 0x27ac4c6863704ca 0x2d0c30d82150072) (w 0xb341bc827d1a36 0x2b7415a82970382 0x29742a18a890d1a 0x94412d83870356))) (q (q (w 0x5436882b58782 0xa4c6d78b94870f 0x6a431f83c18b56 0x1e7c12d83871c96) (w 0x94400a82b50f5e 0x1acc0878a20870f 0x37bc3d8463f8f2a 0x1eb410e863f070e)) (q (w 0xad400a879f0f5e 0x2cf43c6438784a2 0x118231fc83f1122 0x1b463c786b38b56) (w 0x18fc46c872f063e 0x26ac1b3837904fa 0x96c56e82ab11d2 0x29ec3c748e9834e))))))))) (q (q (q (q (q (q (q (q (w 0xde41a5831f0efe 0xa5c46c872f1936 0x23a431f80291356 0x1a2c230463f834e) (w 0x236453d872f0696 0x34ec5f888830b56 0xa5c1558cd9038e 0x2242345c25b15ba)) (q (w 0x2262474c83f14f6 0x34ba4d5c84514f6 0xc4c216886f0962 0x1ffc44288610236) (w 0x1bb453d833310a2 0x23a430d86370ede 0x15d44c443139356 0x23a44d583131082))) (q (q (w 0x29402b806f0882 0xa5c023834b0136 0x7c149802906f2 0x18fc725868b03da) (w 0x94400a82e1034e 0x1f2a15ac387056a 0x1ff44278881014e 0x29c3e44313907e)) (q (w 0x2fc42a387fb109a 0x267a31fc297038e 0x283a474c38704a2 0x30c4474876b0962) (w 0x267a3b5c2b5070e 0xe1c3b581ab0d1a 0x159215ac251056a 0x17944c1456584b6)))) (q (q (q (w 0x23a644988910ed7 0xad41c382510ac9 0x28bc06b858c84a3 0x1ddc22b8e5f00ae) (w 0x71a15ac7e51a3a 0x35c32782ff03c2 0x1e5c3f282b51c96 0x9443a487e9002a)) (q (w 0x18dc70d8dea856b 0x140c1aa8a8f0ec6 0x1d243f482b50f6a 0x9443ec80150f2e) (w 0x1f7c1978ae4856b 0x7241e983ed155e 0x14d464a8de70ba2 0x396c28982950faa))) (q (q (w 0x25f450d825b12ce 0x1dbc37e876d0dd6 0x269c3f48b0d0e7e 0xde413e87d90fd6) (w 0x1e5c24e8c9d034e 0xe1e12882b5002a 0x5540af897b0d9d 0x30ec05e8a63008e)) (q (w 0x269c3f483871c96 0x69c64e837904fa 0x9443ec80150f2e 0x34a21c3c2b5093a) (w 0xe1c3da850306aa 0x9443ec82b50fd6 0x343c1e087e8856b 0xc7c3bb8e4b11fa))))) (q (q (q (q (w 0x69c3f688d90e5e 0x1f6400a879704b6 0xe1e12882b50fce 0xde43698a510fbd) (w 0x343c56e8291052e 0x2a3c3bb87e90d1a 0x1d6431b8bb9063e 0x236430d87030e5e)) (q (w 0x1ed428183550fda 0x543cb825b070e 0x94415a87e70fb2 0x542b28796870f) (w 0x94612882b5070e 0x24d44998b570ce5 0x27c44c6872f0eb2 0x8742d58d7f0e56))) (q (q (w 0x323c29a853f0f5e 0x1e643d482e10ab2 0x34e411d87b30f42 0xc743cf831b062e) (w 0x6a15ac01504a2 0xa040fe8267000a 0x17c431e81b9039a 0x2eb4303867b0d92)) (q (w 0x263425984b9063e 0x25e41cf872f0e96 0x1eb42ba88d90c36 0x1e643d48303056a) (w 0x34e411d87b30f42 0x94418e831b062e 0x34fc5a4401b802a 0x17942e786151b1e)))) (q (q (q (w 0x2c3439f88d90eb2 0x6e45a48da483fb 0x24cc2d581fc856b 0x15d42c082b5069e) (w 0x12e43a587590c0e 0x179456788d90966 0x1ea4181801b0f62 0x8ec3d987a10f32)) (q (w 0x1e7c18d83171a72 0x6e00a8251063a 0x7f65768aa90f85 0x1fb2128c4b113a5) (w 0x543d942b5863e 0xe1e2d58b1685c3 0xde41a28d130631 0xd840d381271346))) (q (q (w 0x94218cc88f063a 0x3a145168ad10356 0x186c31a898d0632 0x6c170831d0ede) (w 0xd846728a4485c3 0xc7444787d10f26 0xf066148a448633 0x61c0c683190f65)) (q (w 0xb8600d801505c2 0x1e9218cc2af1345 0x119427584f11906 0xa5c3d785d3070e) (w 0x2c3439f89a3174e 0xd8418c87b10bca 0xbda2b2c0150036 0x18f615782f795d2)))))) (q (q (q (q (q (w 0xfb44bb46738036 0x1c0c22087af1d16 0x23644d283870f4a 0x19cc3d885e508d2) (w 0xb842b287950a06 0x543d087990f52 0xc7c1e087728acb 0x6c12d88d90e5e)) (q (w 0xf0600a87ad0f56 0xabc5ef82c30051 0x1ebc3608e8a8053 0xe1c3d287030b52) (w 0x179423488d9162e 0x140c01487b10a86 0x96c2b283c10f2a 0x1e643d482e10036))) (q (q (w 0xd0a014c0150f42 0x2e5c27882f312e2 0x2e9c3d78545070e 0x179447f42c3864e) (w 0x15d4234c9150f62 0x34e41af85650f5a 0xa418183170636 0xa600a82e10036)) (q (w 0xabc2b2c1270685 0x345a339ce7306c2 0xc6c16146c186c2 0x19cc3d885e50d82) (w 0x6040c687730f56 0x34e2161ce7306c2 0xc0c18b831b08d2 0xb0c3d685750782)))) (q (q (q (w 0x540148e7306c2 0x2ac2014c2e10036 0xf0611582c3824e 0xe1c09380471b15) (w 0x11a614a8cf71a76 0x19ce0f0820b0ad5 0xde423482490585 0x19cc12d8ab506c2)) (q (w 0x69c1bc8ba70a8a 0x2482161c31d06c2 0x2b1c08589e5018a 0xc7431e8ab5046e) (w 0x1f22234c01b0052 0xe1c0e386738a06 0x28ba395ccf71a76 0xa4405047498d9a))) (q (q (w 0x26943a484410356 0xdc099816b13ce 0x2ac417c810b0062 0x1cac1af822b1346) (w 0x15143b78b970c6a 0x18f41618469156a 0x347a234c01b0052 0x6ec0df874981ae)) (q (w 0xa418e801b08d2 0x71c3398b5c88d3 0x992339cbd91a76 0x1f240e347639282) (w 0x238c22b8b288fab 0xa523f2c8d90e96 0xde247ecd1b045a 0x79a4a0c361034e))))) (q (q (q (q (w 0x6ec5f541e7863a 0xa423481e692e3 0x23b454941e784b6 0xc7464d894092f7) (w 0x260e01481e70036 0x80c5c884910209 0x35c25882ff0956 0xc740f389830fca)) (q (w 0x6c01484691672 0x79e1b08ba6820b 0xc74148825115dd 0xce466949838356) (w 0x79c4c1837906be 0x267e0d58543063a 0x33dc69d8a251105 0x29147258d1317b2))) (q (q (w 0xde24d5c2a9052e 0x26ac339898306be 0xc7456e82a9133e 0x110405146738356) (w 0x94453288e300de 0x19cc149801f1282 0x1d6439f81050356 0xc7446c8b0d0e96)) (q (w 0x96c00d80291672 0x3aa2082c2e108d2 0xdc04d425186be 0x2844728803108d3) (w 0x33cc2a082031282 0x2ad431e871117be 0x60418e82af176e 0x1b444b888fc8c7b)))) (q (q (q (w 0x1cbc16185430f1a 0x30c44a0827d11b2 0x41431e818d063a 0x96c00d82e10052) (w 0xb0c3e487488ce7 0x94412d863d030e 0xc7408281810ce6 0x1aaa3a4c01b0052)) (q (w 0x23642ba8a450e5e 0x2db444187c90a52 0x6041288add19f6 0x1da2355c25b0036) (w 0xde43e68df90696 0x1aac14989711282 0x18f433987490a86 0xc740828181030e))) (q (q (w 0x6c12d82e10052 0x41620287928053 0x2d0c11b86cf0689 0x1cbc3f485c70b52) (w 0x347422b88d90dc2 0x6c6048777099a 0x2ad461d42e18052 0x94426683790526)) (q (w 0x1e5c170831d0356 0x5600a801b0052 0x2b4447185031971 0x3a042818c4c8037) (w 0x236438181930036 0xa62d58c728037 0x381a170c4570ee9 0x197a202c441087a))))))) (q (q (q (q (q (q (w 0x2c3c170463d8242 0x1dd400c87cc8ce7 0x19ce33988e28033 0x210442282830051) (w 0x1b4a014c79f0efe 0x1aae627814312d6 0x1d2625e831f0ee5 0x5e200cc2e10031)) (q (w 0x67406c87698242 0xfc74148fd802a 0x29342aa892d038e 0xbfc15581e11686) (w 0x25c629f80d905fa 0x1dc2f94983802a 0xe9c32a89ed133f 0x64c33949ab81b2))) (q (q (w 0xa5c35549d391fa 0x26ac17e8abb08ca 0x12c46268c5101b2 0x23f400a898313a6) (w 0x42c4438d6e8d57 0x1b4c1998deb10de 0xa5c014801906aa 0x1c244f1863705fa)) (q (w 0x2fdc70385310e1e 0x64c00a80d905fa 0x1b4a00cc6ab11fa 0x2fdc6278e0d11d6) (w 0x36417e8abb052e 0x642588c4d18a2 0x6647e8193002a 0x313c369896b17cd)))) (q (q (q (w 0x279c0148673189a 0x2afc14b846508ea 0x150406c892f05fa 0x23f40c986ab0032) (w 0x16a44a64019802a 0x159c1d28b431c0e 0x314406c82ff095a 0x5433984b1189a)) (q (w 0x6a014c8fd0326 0xa42a280d90d9a 0x6e00c801511fa 0x1f945168749116d) (w 0x1db44f188fd0326 0x136200cc0190036 0x1ac2f3401b80d6 0x13662f288da8053))) (q (q (w 0x3a622f3c06b1ac1 0x179a339cad1166a 0x34c00c80150346 0x14fc6474019802a) (w 0x179e03b858c81a7 0x35ba355cd551089 0x1c2623a812f13b6 0x237a00cc3750031)) (q (w 0x6400a874981b2 0x2841e4802c8033 0x844671402d8136 0x95e12b841a91d7) (w 0x263a20dc1af1ae5 0x220c4ca428b8516 0x24be28d8c5891fb 0x39920a1c5150285))))) (q (q (q (q (w 0x66c6df494d8a32 0x25ae28b8b068337 0x2f324c1c5151b65 0xabc666498f8362) (w 0x283e0d98dd693a7 0x29a28cc5191745 0x6cc39d40a7830e 0x288628f8a328e77)) (q (w 0x352a516c1bd19dd 0x147c32b4a338376 0x3860c480e08a3f 0x176a0c4c515130d) (w 0x6844a846578a7e 0x29460ce8afa930f 0x320228bc5171bb1 0x14746c6451b8a36))) (q (q (w 0x145628a8bb08a3b 0x53649680390299 0x5360a681731941 0x646178019002a) (w 0x71a00cc01501b2 0x277c21f424d849a 0xc7c439492d887a 0x21ea4efc86d0f0a)) (q (w 0x16b40dc4a5d8b56 0x227c02e8df494c7 0x6ac544c25b0f0e 0x1852563c181063a) (w 0x2b762d58b5d027e 0x2a22574c12b0bad 0x1db43b7897d0c6a 0xa0c3c74aef8fc2)))) (q (q (q (w 0x1cd42304afb843a 0x2af44334b078b56 0x138601d84e09653 0x21fc43e89e70b9d) (w 0xd7c1ae8cd88b9f 0xd7c1ae8bd89673 0x26861b089a0967b 0x2bb25abc3651ac9)) (q (w 0xd941bc4b6d8306 0x72464a8e5b171f 0x1740c282670f8a 0x96c3c3889f1512) (w 0x15fc22988f09513 0x152462b44538b02 0x16ac6bf89351266 0x2e46227891291e3))) (q (q (w 0x16ac4d3846110f1 0x269e3b689e310fe 0x21fc3fc88f110f5 0x6e428286c891e3) (w 0xd745168d649747 0x20e2516c36b06be 0x21ec2d58a2d172a 0x334a516c0190696)) (q (w 0x1b4c4334b9584aa 0x222c4ff88829763 0x221c14b8cfb19ea 0x136443c49ff99f6) (w 0x14dc39044d990fa 0x2b3c66a47218b56 0xd544744bcd873e 0xd7c1198cd291d3)))))) (q (q (q (q (q (w 0x185427c8df897ab 0x2f7e30a8c670c32 0x30c43c38e6d0fc1 0x2f9e1a58b9897c3) (w 0xe4c1e8892d199d 0x17242b0844108ae 0x1f2a496c6d10aea 0x238c58788ed0352)) (q (w 0x21ea5f5c18110f2 0x2c1e43c887f160e 0x2c1a5fec05d186d 0x1dac43d4b078032) (w 0x1d6400c876b90fa 0x4c3ab4c0191b2 0x60c3e24c098abe 0x179445a88fe9847))) (q (q (w 0x1c4247fc87d10fe 0x2ad61578541156a 0x30a64f38c3f10cd 0x2f7a616c2830f19) (w 0x2f7e2d58a8f0866 0x33f42f2853712b1 0x25662d585750b86 0x174c4368465167d)) (q (w 0x217c3e585e50eaa 0x27ec4f189591126 0x2f7c3ac875f0dee 0x23f43598d3a8eab) (w 0x1f9a4acc28d04fa 0xa244ac49cd939a 0x181c2ba8d6692b3 0xe4c58949fb99ee)))) (q (q (q (w 0x1cd639a89589627 0x1f2a4acc8b717d5 0xe72474c83f11d2 0xd9c3e646db8db6) (w 0x2f7e4208d3b15da 0x108c1d585ef0ead 0x2a3c4c486150802 0x1f32211c00d0b56)) (q (w 0x21045ef8aed06ca 0x158446b85490846 0x7240ee89cd0abe 0xbf417d80c501b2) (w 0x186c330857513de 0x25e454a88d90eb2 0x31343e244238696 0x12f422b8772939b))) (q (q (w 0xb444ad8d2c93df 0x2a4c58e8cd90e72 0x16ac13e8289051a 0x1f1239cc79308ae) (w 0x170a58ec87d1652 0x229430385c91bb6 0x3752594c5751146 0x1b243168713039a)) (q (w 0x2ebc30385f10daa 0x12dc4f188f50e96 0x8ec3b688d9097e 0x216442587f90d52) (w 0x21d46b287a7116a 0x115c3a741cd90f2 0x1dfc2f28575097a 0x210c41f879f1072))))) (q (q (q (q (w 0x2fae0de8df297bf 0x12fc25b8b490dad 0x1f82188c311061e 0x67444f878717fa) (w 0x1b5e00c81810352 0x2f8c39382051599 0x1dac1ab862c959b 0x1cbc3ac86d5126a)) (q (w 0x236425f84b70a0a 0x1794567823b070e 0x1fe43d38d650b56 0x1f1443e88751096) (w 0x2c543b5450590f6 0x1dae3e2883906aa 0x127258ac2831721 0x179c72c449d8636))) (q (q (w 0x24e443b883910f6 0x24022f3c0d90346 0x29bc27589e707a6 0xd5408785ab160a) (w 0x1f1441c87e110f6 0xd5408783329723 0x21646c2878697fb 0x18a46f04c5590f6)) (q (w 0x181c10b832f0b02 0x31c493826502d6 0x1d2c39f83030192 0x30dc46b898d0cc2) (w 0x179430d88d9161a 0x357c51e8866986f 0x315644f8c5498b3 0x30da62dc98d124d)))) (q (q (q (w 0x1e9c43e889f1aba 0x20e443a884b0ff2 0x46c28f4c3782ea 0x20e472c887a98cf) (w 0x1ddc6e287dc98e7 0x1b9c4e24c798fc2 0x381c75287031022 0x319c42c48119c1a)) (q (w 0x204441c878710ce 0x13e4668481198f2 0x4545338866938b 0x87453d871b052e) (w 0x20e43e2887b06aa 0x319e0ba80190a82 0x11d456f870d157d 0x19d400081da98f3))) (q (q (w 0x60d98667054a 0x42a4854d190d 0x9a412182bd03de 0x8744938b2b066a) (w 0x19744b68a7912fa 0x2faa000c11b0cb6 0x236c3f341db8636 0x24a43f442a58fda)) (q (w 0x219c14b8b2a857b 0x181c2f18a830bba 0x186c4bc8637117e 0x21fc43d87e1116a) (w 0x1752333c5411072 0xa5c23281c90e86 0xc7467484ab05fe 0x1e7c29b857501ae)))))))) (q (q (q (q (q (w 0x1d0e421883f1082 0x12b43d88be90f5d 0x1572494c0d90342 0x2bb429b80c516b6) (w 0x27343cb87b10f5e 0x7244e34b2b8962 0xc7425682ff0726 0x382c3ab4b5b81ae)) (q (w 0x26942568b8b018a 0x27bc3b983930026 0x14dc0d4855d0abe 0x1ec43d787a91656) (w 0x15d44948b5b0f2e 0x12cc25e81810962 0x29e43b786350972 0x24a64bc8a95161a))) (q (q (w 0xe4c2ea877b0ac5 0x1dee25584ad08ca 0x603380011be1 0xb0424083b11745) (w 0x30044c483870f8a 0xa0413f88b50bca 0x21ec36b88ff09b2 0x21fc43a884b0ff2)) (q (w 0x27be00c8b0710fa 0x12f43dc81a70f35 0x604398874f0a06 0x27be4f781748e63) (w 0x6ac188c3110f4d 0x1db4577899113c6 0x22d42f284d9161a 0x21d442587f911fe)))) (q (q (q (w 0x60400c887d10fe 0x8dc2d04b0786ea 0x1cc640787310b52 0x1cc4220844b1805) (w 0x206440785750bca 0x27bc583881b102a 0x5361ba8543029a 0x2484650807718a9)) (q (w 0x3640d182ff03c2 0x2162398c01906ea 0x21ec5668add1b7a 0x1dbc31a85e50a8a) (w 0x21f443f8b0d1322 0xa5c11b8340901f 0x2056586873f0ba2 0x28840b580c90219))) (q (q (w 0x2b3438a885900ce 0x162c40a85350a72 0x18d43e287a7101e 0x2bbc3b781a90356) (w 0x1fe42f287310fc2 0x6443e887f1096 0x15641ba836f0302 0xdbc18c8175029a)) (q (w 0x278c5ad83108193 0x1db42588991152a 0x23fc26c8b0d12f2 0x212c3fc88b50bca) (w 0x21e443e887f10ea 0x5360ba8019021b 0x2162188cbe115dd 0x60c4078a210862))))) (q (q (q (w 0x347c06280d70f4e 0x21dc3e2831104a2 0x2bba128c0190fc2 0xb0c36087a71aba) (w 0x643f0887704a2 0xd045b8869c84a3 0xbcc1a142c3845a 0x1514282856b024e)) (q (w 0x181c6b285730586 0xc5c18e831b06d6 0x1cfc45f82510606 0x17943a48b0d12f2) (w 0x32400c887d10fe 0x30a2128c175029a 0x16ec1c485990032 0xd2c1b0810b0b46))) (w 0x8dc6488a11007e 0x3ad44e98cf306f2 0x94415780c9156a 0x32612882af05ee)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,1805979736741134342),(10,824245599737724975),(11,12215115830),(12,100611824271407),(13,120407261962385),(14,1188999232510689289),(17,954875282531164297),(20,111611168940177),(22,53198934889711963091353740),(42,95),(83,247617326743437667335059791901),(92,114363102478511),(93,119310770569368),(97,534854176828936409132123234440),(100,102816619544670),(104,14462490561363849658374),(105,8966176092741283799208),(112,8782516118010110126727959729545230),(113,1094476426558980268),(130,13577452222574517559344),(134,1089997565942562910),(143,222849156487367541195838472198),(160,29319808793396580555415574),(161,12765583798204147130397),(166,1089997565943201886),(184,113808983597131),(186,11677712430),(196,1032536902406401416674587140127),(201,702645114417979425),(205,10671595665),(207,716156463458951310),(220,14905419600110310195234),(230,2564866120412402240914868198131996595732283439),(235,133055538471123),(236,10847144907794660253702),(237,1089973376687399081),(243,15772115101),(249,12765561280205473407007),(254,708167594684214036332414230550),(259,12416573609),(262,833258300242051209),(271,1342104577880981547),(272,1342130966160048171),(273,1342130966965354539),(291,124523344187269095199424524),(294,1067478468093370536),(299,1941645),(325,11745468561),(338,8486213906425501646878),(339,34456821090472030252523526),(346,111227005039597267378749457),(350,747786512751789650465547075598),(355,63140763971218915807341201539184787522),(356,127243722429311588778786836),(360,133605831172277),(361,102816753819802),(364,544757394026217246045731201164),(368,702640713217220636),(378,65288783485260202073333904),(384,468426043595022353),(392,455617248643141078452989050927),(393,569508638877730578199262527519),(396,133603280773303),(399,13577348630436500594705),(415,436899197002973215),(440,8707854096425366560916),(451,63778855829596),(458,423388948615282714),(460,123615100291544634567647238),(462,1468216364308684806),(463,544992735825428536),(467,126457931743382),(476,14027440272),(477,122407096840658888262115334),(480,12550774941),(485,133605361328329),(487,128104380104841),(493,1486237360290627659),(494,1486246156383649867),(495,1486246157188956235),(497,1058459725644046478),(499,8670987648569556943002),(514,891791900586811473),(525,1819518574713471015),(529,2698708711536782113328357095477849535185403936),(536,129208120107153),(537,120410080493661),(538,113812742340767),(553,20106703336868634291022364547228123153),(557,8966176066352534896790),(559,1585320401323024416),(560,1657391190574424112),(564,6493974575108024533128),(565,1522266157712302098),(566,1522279351851835410),(580,960671695881713977011655163933),(583,8929075414271926919321),(590,1089998115900416169),(591,1026940026213752974),(596,118761349890119),(614,103916399476766),(621,133055739748507),(624,990912328638873743),(627,986403780672307293),(638,123314123386407213708361757),(640,1053962165746786371),(647,14832844956),(648,12986944728738331623441),(649,1067450430144184464),(650,63778184716348),(651,12987052816778924777545),(652,29319845686869884500394006),(653,12765628834750780792858),(654,86441553675605619815735313),(655,355801964828901393),(656,102816082567322),(665,981886979858473018),(668,194620672491619),(669,194621209362531),(670,194621209395299),(672,15705358563),(673,16242229475),(674,16242262243),(685,13577871118370677768240),(690,103366643826845),(694,1878067572785168434),(696,73450914551736047127232665),(702,36573806509521461783502865),(706,15638249672),(707,15638249640),(708,15638003880),(710,1040456872140914830),(711,7708172336237054321208571025776666),(722,1058470169796755610),(727,1711431637256339501),(731,47524322924691855586246767918727815190),(732,15906717868),(733,15906472108),(743,8929206002162539937852),(747,102816283861146),(755,4746655831774443629016751035645999),(758,1666395090622799925),(761,129206576603278),(763,16443654356),(764,16443654324),(765,16443408564),(772,1058470171944501402),(773,1094501713648107550),(781,3539038),(782,1751936541212688390),(783,87421711761550),(784,1769950939722170374),(785,1787965338231652358),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(788,1823994135250616326),(789,1842008533760098310),(790,15089887040847405711394),(791,950373334385942679),(792,837748699420827695),(793,129204361674894),(794,3514655),(795,3547451),(796,1914089222441615402),(798,113810192195741),(799,3772973898799130300159669892808735),(800,3318029),(801,3350797),(804,3514641),(805,3547409),(806,129200670122077),(807,133602945179801),(808,3514649),(809,3547417),(810,116562326651030),(811,1099011915513651410),(812,3383583),(815,113810192195738),(816,3547423),(819,4929204959145838999245956342808623),(820,14647165183078376472610),(821,14794739135668052885538),(822,128452353101016640017219596),(823,126034501461787381667807244),(824,129206509232294),(825,62265435778904875860721752),(828,3350823),(829,14499591248083033849922),(830,3186987),(833,3350827),(834,3187043),(835,3187015),(836,3219787),(837,330793345231443673427520899065747526631471),(838,6863017550670860615825),(839,15638249622),(840,2482270),(842,3837283081693209870350),(847,14352080331592878678034),(848,14315123807345938333762),(849,119854821285981),(850,14647165200672710262850),(851,1040455772025569454),(852,544992186069614648),(853,837753099749113888),(854,10067058759),(855,3547447),(856,247605237042488134778759692312),(857,1657391190507315248),(859,3350841),(860,1693419988063158328),(861,423371354281492506),(862,8412544056711290527897),(863,3579091738697773875229),(865,247606446115881701997610811420),(867,16443482301),(868,14942313105852063088706),(869,247613398103517356855681761286),(870,127008761307286),(871,133056746512539),(872,111229809129357253850562576),(873,1414180314733232157),(874,15052993570294320398402),(875,55617339994318776117739567),(877,1837511533753065478),(878,2454431560583041301546289728946210),(879,3187019),(880,58830180974640),(883,3383631),(884,1035946675645563080),(885,3481935),(886,3514703),(888,129207382007962),(891,3383643),(892,2842911),(894,3514715),(896,14497234967),(899,102816485294234),(900,133605360918678),(901,1058466873409683661),(902,133605831188693),(904,133605830852786),(907,127008090243279),(908,133606502392039),(909,423371354281426970),(910,1612380482799722594),(911,13893181590),(912,1697920288618766378),(913,32644945066125572801159182),(914,129207784661199),(915,127008761307302),(917,599233707816174086898689253470),(918,2973790),(921,423369154989801494),(922,70730646760474964564844638),(923,1040456873416532166),(924,330792014928452932745662405750843125268505),(925,247607957310063223078939590662),(926,13208413748962376736809),(927,3416435),(928,3449203),(929,4908922549543294259615051798757400),(930,1035927976296177703),(931,1026942225639629000),(932,12282232991),(934,1414162722278776874),(935,299616552193190518950048956448),(936,990879889623326868),(937,13356541721272637874250),(938,22107777130753974802435752446123303260657157554207),(939,30226244894692669781499910),(941,1040456873416392902),(942,302343405468571769997891916100250750170841983794561048),(945,232747236229669978938445873166),(946,1612355193965133894),(947,87971601801366),(948,87971601817750),(949,73148646000666861858717790),(950,3473502),(951,3506270),(952,1032515441575013017177448480794),(957,916183835901854593781913673826),(1002,810742502202245148),(1010,73148498237530650427719712),(1015,103916332564659),(1027,129206576603281),(1029,1067478470241165512),(1032,1416189025545741430237841948929624152945311417951383109646),(1033,6678442016945235722380),(1035,232760536037143348928926007322),(1102,133605361385670),(1103,95667176079409),(1104,1504255607157899334),(1105,196819561537603),(1106,196819561537571),(1107,125359158403281),(1108,113813011112078),(1109,14497235015),(1110,11142049619144025038865),(1111,6899906535768877908119),(1112,1040455772629549230),(1113,1616818107568144398),(1114,15435898976),(1115,126454038577241),(1116,8486186887577254764633),(1117,1026942225236975816),(1118,103366643826715),(1119,3449209),(1120,837722313356206107),(1121,119311240405144),(1122,5801308944721869864786460504481814),(1123,125358889861273),(1124,299612622926008835875686055961),(1125,1693419988130259032),(1126,8486484160886587252763),(1127,2892063),(1128,125357010518173),(1129,2842718),(1130,12322861942084184096782),(1131,423355959239426062),(1132,3383390),(1133,544999333499224152),(1134,3088695),(1135,10738720918),(1136,2891870),(1137,436900846807679008),(1138,86444136643141245315014673),(1139,100953275606879944110112847),(1140,940907578503087850663820861542),(1141,15637610633),(1142,1035907085978312785),(1143,711647912471961630),(1144,63145794622856962587026691533763371052),(1145,544999332895195192),(1146,3481959),(1147,4243233078744483151910),(1148,127006881423399),(1149,1058466873409683663),(1150,1035926882221416550),(1151,1089997560104075320),(1152,133605428519114),(1153,1026940026280878283),(1154,8412692695292820635790),(1155,779210707002671252),(1156,544992186069549104),(1157,1026937277300465809),(1158,584376615431939793531317059724),(1159,1058448728514674830),(1160,11142297321521979711530),(1161,3947963552182848315406),(1162,73450729890642175456633005),(1163,936862535503691847),(1164,8670739917045080899614),(1165,101167351095319),(1166,12986944728738331566097),(1167,10551947470165694996494),(1169,102815075917966),(1170,981863890114289745),(1171,11142315338119512449038),(1172,40213893409475677753484026599596302395),(1173,995409330659524750),(1174,4103824439763690372492711724858131501589856294),(1175,12322906976431257542726),(1176,133606435152029),(1177,1711434386102509621),(1178,1657391190573965353),(1179,14027399318),(1180,783714856519598129),(1181,4464594007628058247206),(1182,990912328639266973),(1183,129758144102575),(1184,842274297200484505),(1185,10551974489564368805902),(1186,102266998014131),(1187,232747236229651964539936358414),(1188,127008761110703),(1189,125356742115481),(1190,10551974491763392094230),(1191,819754099772031030),(1192,87971601784974),(1193,4464594002681061384272),(1194,932341340871843994),(1195,544988887332945945),(1196,1035916435182633054),(1197,3514721),(1198,93693927983656080322551830),(1199,10671571097),(1200,2744623),(1201,129207784521915),(1202,3449143),(1203,581900129562122493580952182928),(1204,29319845736440270149648410),(1205,12987052816778052313120),(1206,3416379),(1207,2580767),(1208,8966176092741216690335),(1209,87421711761561),(1210,3984965147614729855008),(1211,127007553347786),(1212,3440734),(1213,111229661555396967526047792),(1214,3481903),(1215,8929151952371149709393),(1216,87971601793169),(1217,1585320401255530513),(1218,3652689537967054798854),(1219,10671562894),(1220,58830852178000),(1221,3800452647788931833870),(1222,3547439),(1223,30225285546890752019488808),(1224,3416445),(1225,113812004143263),(1226,125356406612143),(1227,932341891634380959),(1228,8523422702080093708430),(1229,96218006151322),(1230,16309330098),(1231,129206576603295),(1232,120409073991837),(1233,12617998514),(1234,436900847076114464),(1235,50778832459443444415594543),(1236,8412701700842472407194),(1237,71032878350489908141031568),(1238,1062978718233223343),(1239,18136064257745605194104854),(1240,1040432681274695830),(1241,1094504467595583658),(1242,2892111),(1243,3416411),(1244,114363102470286),(1245,2744607),(1246,114363102445743),(1247,14832607381),(1248,13960339654),(1249,8412701699742960402574),(1250,14020070494802197045277),(1251,1612355193964904486),(1252,986399382424469655),(1253,8633787858466026315806),(1254,85772108242972),(1255,1053905541636317280),(1256,1094498968359354550),(1258,1035927981598662798),(1259,66196252509633430609363084),(1260,981870487116439579),(1261,16309330130),(1262,113812004274351),(1263,111229661888683680580976687),(1264,977394931881607310),(1265,3481969),(1266,423355959239458838),(1267,14631010397),(1268,129206173802669),(1269,15906513068),(1270,14295900304),(1272,3383659),(1273,11585037195888474431514),(1274,101717040799896),(1275,1058466322915647630),(1276,792727553399988360),(1277,931004058041005668197806841912),(1278,8486484158686758821927),(1279,40213893525849901751875847478066487344),(1280,56826228947475102713512088),(1281,1616823056242884630),(1282,1612398074918617126),(1283,981886983817895994),(1284,113812742193233),(1285,1878064824006098994),(1286,16624574905800796888285198),(1287,247607957310063223079140941863),(1289,127558852665510),(1290,2170465435547780508135207559380998),(1291,6862832853051513225232),(1292,13872496542762679066649),(1293,86869271273502),(1294,11142315338119445266446),(1295,1040456872476901575),(1296,355810211233259542),(1297,119308287082633),(1298,13651113095330943262770),(1299,1666398390298755122),(1300,1058448728716075162),(1301,129207784546474),(1302,8966171566051777298479),(1303,927828394320977935),(1304,1657381842778980369),(1305,1035927981665935533),(1306,11437445227251558113302),(1307,87421510336535),(1308,13208332681418425950255),(1309,3121467),(1310,1094501718346653903),(1311,1711431637323751453),(1312,601709891970928209919810568360),(1313,6862891422939030634527),(1314,842274297200484497),(1315,15772434587),(1316,725166957623975991),(1317,1058466322848465038),(1318,15772434575),(1319,16443449524),(1320,120407194837134),(1321,1896072624640639014),(1322,6826015962937036996744),(1323,96218408771726),(1324,1058448728581857422),(1325,1657381843986939921),(1326,15704367200),(1327,13651108582383788974135),(1328,11476926623),(1329,122105529653225754527596578),(1330,7600761173242827964448),(1331,133605831172274),(1332,10671595662),(1333,1094498968963334326),(1334,3481963),(1335,32644945066126123295170586),(1336,842269349196808334),(1337,96218677321870),(1338,11585073225236054728730),(1339,109411771653779054783848495),(1340,3416427),(1341,3948026603128125538351),(1342,62871706577752443885592712),(1343,15638012054),(1344,13060772240176380764199),(1345,134156727894235),(1346,34458075586179676921987090),(1347,1094495120471482569),(1348,3367801848218801504271328642633807456341712927),(1349,7416487435123968778406),(1350,1396207697464320022),(1351,208914390679612),(1352,133605361270938),(1353,202317320814640),(1354,3449191),(1355,127007486197902),(1356,13960339611),(1357,96768768606367),(1358,1026942225639637192),(1359,5801229707492707114780968733630486),(1360,128658095792295),(1361,127006881423459),(1362,14094508182),(1363,120410617782426),(1364,10551947470165694996502),(1365,7600896314770914394139),(1366,118761350357193),(1367,423364756406353958),(1368,102815948423322),(1369,1504255607157899278),(1371,113812742299790),(1372,11142189231282564939793),(1373,133605361385622),(1374,940939013525358918276846411805),(1375,133605831114962),(1376,1058466322915647686),(1377,6715398548333900587023),(1378,96218677125262),(1379,6125995857319572493613857260298271),(1380,129207784677578),(1381,133056142303399),(1382,133056410960079),(1383,544998783139381304),(1384,436900847076180000),(1385,129204361674911),(1386,481935743771099215),(1387,53332421525578),(1388,2028466290842674116885172300431366),(1389,127007620407462),(1391,14765744338),(1392,199018786078794),(1393,109412682498185),(1394,1558298803491651610),(1395,1058470171944542412),(1396,120409074057373),(1397,106393072887260610202107936),(1398,86441664356061815668711446),(1399,455617248643087008869046935584),(1400,127007687565462),(1401,32039412254177977467813894),(1402,53332421574688),(1403,1099011914909311159),(1404,1657384043413250121),(1405,8633724777281293246507),(1406,1058472916629209118),(1407,133604757151925),(1408,129206509420689),(1409,1657384043480358991),(1410,3948017595378309505050),(1412,106389936675054052161355801),(1413,3468397745861227175958),(1414,3407966),(1415,436900846807285789),(1416,113810125045910),(1417,14496096279),(1418,3947959048583153590286),(1419,63778922938460),(1420,423370803921633306),(1421,226507180834876),(1422,7708172398804426290000738437021755),(1423,19949416053143706691321862),(1424,114363102314671),(1425,1058470171944542317),(1426,120960977617099),(1427,1950088878576943126),(1428,7627097243045267550776388003233839),(1430,9039940540592490430638),(1431,8966176092744169717970),(1432,114363102445713),(1433,127008962789574),(1434,53332488683599),(1435,1558295504352436253),(1436,103916399558776),(1437,1967626492089843368627883596832785),(1438,1089975026223218802),(1439,120410617757883),(1440,1094503917571219669),(1441,15839617250),(1442,1058466323519676623),(1443,87971601694743),(1444,32946327961798488759795746),(1445,202317321011280),(1446,14496194583),(1447,32040223946947669793529928),(1448,1765467133854670854),(1449,827042477460491789297842208840),(1450,118761349963929),(1451,851274898848587872),(1452,1094504467595583690),(1454,1711434386572664924),(1455,13873608934620693921833),(1456,129207382007995),(1457,127008090169494),(1458,1089990971088339142),(1459,1666456664482406450),(1460,12766097243746845032539),(1461,1612413468148555814),(1462,86441664356061265778647062),(1463,127558852616358),(1465,120960977158287),(1466,14021182884461054394413),(1467,120960977182795),(1468,13872496538914858442840),(1469,940924499295048782534463029291),(1470,127007485853855),(1471,222108463186019),(1472,120960977551517),(1473,1026924630433398941),(1474,70124486732194071539032209),(1475,932333094467453073),(1476,129207382007965),(1477,1630361895557636173),(1478,35062427860563494133268512),(1479,828761849050955933),(1480,73450877455571621012832303),(1481,127008090218646),(1482,1067482319471222954),(1483,127008760987814),(1484,1711434386572542012),(1485,16443408573),(1486,14094483479),(1487,133053592027315),(1488,1089973926376063130),(1490,103366643761309),(1491,129205234262173),(1492,777500098112323837167787278395),(1493,129205167038618),(1494,202317119627341),(1495,202317119479885),(1496,11585537115788883148829),(1497,1089998118048170185),(1498,120960977158219),(1499,1094477526137757862),(1500,12987232991550680842270),(1501,1026942225773822109),(1502,262473513392659557448776220706),(1503,8560329705972183711912),(1504,11437499272096421175334),(1505,827009234103651465859982557263),(1506,15369625702),(1507,1089968428347703312),(1508,36574323072387726801436706),(1509,8929070911221921120426),(1510,8929260026116480630840),(1511,522480785271013458),(1512,113813011087535),(1513,65288783422205408773849233),(1514,1058470169931112623),(1515,86441664338046867269173273),(1516,1089970077414260850),(1517,1657383493724545103),(1518,53199119357155448965939336),(1519,4908912632722434588385225839427616),(1520,86871888756769),(1521,127558852821199),(1522,932333094467485841),(1523,1711471770370728028),(1526,36574027906474746008993826),(1527,8117414155484147122321),(1528,837768498281513018),(1529,127007553347782),(1530,15503851727),(1531,1094501716937040022),(1532,8966176092744169619654),(1533,8412701696994047139994),(1534,1414162721943052317),(1535,129207784571087),(1538,1035927981598785678),(1539,1058472368484507790),(1540,59485062437019639940388342522091995207),(1541,124807925784691),(1542,1094503917571096746),(1543,96218408689806),(1544,1711427238203187229),(1545,193138595101796551330933891078),(1546,1044962122311000233),(1547,12214255646),(1548,1094478076094881962),(1549,96768768688283),(1550,819741997224173593),(1551,62871485144761566481203340),(1552,851280396406726710),(1553,702614320642777113),(1554,7708187195749282681807231766986832),(1555,1040428282691272873),(1557,101716369547318),(1558,1035907085977919535),(1559,102815075917974),(1560,711654512695975969),(1561,114363102478481),(1562,846779546095444138),(1563,2698643369512814497570922381859950305602691086),(1564,465521978694990563564387024926),(1565,810742502202261534),(1566,133605830893746),(1567,73448811005867911578877978),(1568,36574286205935472542711858),(1569,1094503917571063974),(1570,1058460824954568874),(1571,1094503917638443174),(1572,65289410570967669760229521),(1573,87421577068602),(1574,702645111263797276),(1575,981868288160776281),(1576,837753100084912186),(1577,36573806509522561362239505),(1579,282281160255261575416230772770),(1580,2709855000415702262443073005474430424927428625),(1581,15975362285431414972430),(1582,986391685037899935),(1583,8929070911222122463386),(1584,119857237205085),(1585,1089984367642452046),(1586,1089950282781990928),(1587,601709589739482313461771501662),(1588,103366643679391),(1589,8929066404873380380826),(1590,8486321992267675230262),(1591,133605360877711),(1592,128653464543262),(1593,70729761343762877026533423),(1594,972892980448051352),(1595,102816149790865),(1596,16309305563),(1597,5829855740962542395422),(1598,481935193277063182),(1599,8043492043707663343646),(1601,990912328639144093),(1602,73450766869697066393993361),(1603,13355929156955920621615),(1604,981871586695684126),(1605,1094503917571219657),(1606,4464575989931953553487),(1609,11812593830),(1611,86871619870750),(1612,101167352037529),(1614,851272699154243614),(1615,1040455770481934478),(1617,115459191160925),(1618,65288783417701809146478736),(1619,68916298818366239090573448),(1620,927841585306673206),(1621,819754100107386934),(1622,1058460825156141226),(1623,65288783476248604570755208),(1624,7600878300365559554063),(1625,120406858768467),(1626,13208386729564038815782),(1627,8670996655768945770638),(1629,1026922432148373672),(1630,124806986391724),(1631,96768767614991),(1632,1925349),(1634,11812593819),(1635,13960339627),(1636,87971601817742),(1637,96218006151325),(1639,113259362123857),(1641,129207784276138),(1642,133056342933609),(1643,128658296356969),(1644,98967590600824),(1645,911160442019496553499058372642),(1646,1040418382992457758),(1647,13355924648408021327914),(1648,1058449279075877039),(1651,164713282643592123120496281013406914592793),(1652,101167352135833),(1654,4464634536727109402712),(1656,725166411156275228),(1658,16242221173),(1659,1089970077414260853),(1660,124806650757288),(1661,8412557571359201657000),(1663,100063410806838),(1664,133051511119902),(1665,111613048217770),(1666,7637861873707786780814),(1667,1693419988130259000),(1668,102816082641057),(1669,123615100178952994213257234),(1670,990912328102273181),(1672,129207314825403),(1674,1026942225169875094),(1676,1026919682832416934),(1677,129207784317098),(1678,711647909250457630),(1680,8965919311140156309530),(1681,12323366345242449592334),(1682,1612355193965133862),(1683,66528171753532),(1685,127005338452137),(1686,871575679427175904894230200345),(1688,1058472918575866025),(1689,11437499272096421175318),(1690,16309248171),(1691,120410617364623),(1692,810742502202212376),(1693,1053941280395296874),(1694,1094473677444317352),(1697,8486430115490425069607),(1698,981870484633411611),(1699,29319808793396580488232977),(1700,981897975645864011),(1702,96768768655403),(1703,96768767647783),(1704,8633913996085943459883),(1705,8928908745346887942176),(1707,711654509138894875),(1708,6862891406993494630427),(1709,69518842685763405895426071),(1710,79167052046361),(1713,106389936675054052161749017),(1714,98967590600800),(1715,1035926881885814886),(1716,1630414677014839403),(1717,8486331036854822174771),(1718,100615985512463),(1719,1094500068474699926),(1720,777516413555760094553181634604),(1722,927794302950825999),(1724,16443654361),(1725,539805937133561809179447034001),(1726,747786514375139103323181146126),(1727,1630361895557357615),(1728,56826413437437686773571754),(1729,1099011913835569335),(1730,481936842477142033),(1735,14942313113000029519938),(1736,15052993577442286829634),(1737,129207784661162),(1738,747805852612901954708832616486),(1739,222109000056931),(1743,10847144907794660253719),(1745,123617129618052973334986786),(1747,114861530212022954393804848),(1748,6936696433977169445009),(1749,129204428857486),(1750,129207784308911),(1751,101166882226237),(1752,1914089222441812010),(1754,113811266068650),(1756,30830265051111517839310854),(1757,20106601885204116591857456178595725346),(1760,1022416083339305128),(1761,58830449524778),(1763,2028481148842970340620963707944994),(1764,14351864157160289329175),(1765,1103483075923673248),(1766,11437526291494759424041),(1767,6288294709540321106910483858055195),(1768,117570471193471488694116358),(1769,16617256657240110539194005292897812511),(1774,262474119626695491017844785186),(1776,549957784193497929607120731413282958934050),(1777,122406174417886809864421391),(1779,129206173704365),(1780,8670996659618042208458),(1782,127005875372207),(1783,517972787932676138),(1784,86441553765684210439553055),(1790,103366643802269),(1791,127558852329543),(1792,113811198918825),(1793,1711431636585504828),(1794,1058458625931321514),(1795,113259362132049),(1798,871575681714819895502048051232),(1799,86441664446142054620454934),(1800,15369650290),(1801,981863890114289680),(1802,806196014372839450),(1804,206716307021912),(1806,3579091738697572548634),(1808,66497856833787026402918545),(1809,53198971783200660266270860),(1810,7674566190327676370993),(1811,6863008500583537827867),(1816,4243174508307478405146),(1817,1094478076094881946),(1818,574473698252265859756737241224),(1819,128656685768782),(1820,539769061058762446553242501160),(1821,1053962166686457949),(1822,63173938086708093874684044),(1823,8295948747001293185058718603296790),(1825,1026919682966642856),(1826,6862891410292029530143),(1827,108203104088588605979025455),(1829,101166680875153),(1830,13872987473606244515896),(1831,127008761061545),(1833,1040455770951762088),(1835,6862837367096501084191),(1836,62264992854384571494826031),(1838,7600896314764337471503),(1840,927820693310414895),(1844,4422025853233438528453320995233814),(1845,1031403486014873631),(1848,54408192786748712834834463),(1850,711654513232846881),(1854,981886981401468955),(1855,981883686357368922),(1856,871572052945076637018148798496),(1857,1094503917571096749),(1858,85769960824925),(1859,927827291655610446),(1861,106393072869246211692658720),(1862,711652310518079505),(1863,711652313672720417),(1865,91281943089141334170525734),(1867,53332421574735),(1869,8043465042452072341537),(1872,14020579451587936239676),(1873,56826155070416369027842188),(1877,1040456322586566806),(1878,8929075406574271570034),(1880,981888633891168346),(1884,8966176086145354850458),(1886,8966176092743565500584),(1890,8154384211972057055372),(1892,436900846807670816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7240978d6d04cd 0x67449c82ff163a 0x5d400c883901b2 0x2db448d8bfc84a3) (w 0x2b1c0d487a70f8a 0xdd412887e115de 0x18d43b6897d0302 0x186c31b876f0dfa)) (q (w 0x6441c8b0d1322 0xfcc2d1425182ea 0x185419a85a9042a 0x2c743b58355021e) (w 0x1dbc37e85e50f8a 0x2c344c8861b0c6e 0x2e5a161c83910fa 0x9940e4832f16ce))) (q (q (w 0x2164033826702de 0xbde43e80c50862 0x15c033858d10b1 0xbdc17f81c904ce) (w 0xde413e89a710f6 0x2a247258d6506ca 0x1db44be85e510ee 0x2c3439f876f0c6a)) (q (w 0x6441c887f10fa 0x17461b42f7893a 0x3a8a218c1750f0e 0x1366062816f0216) (w 0xe940528d2310b1 0x1364256820d0726 0x10c4027802d00ae 0xdac4798d650962)))) (q (q (q (w 0xc0c18b8373063a 0x1d243f082c305ee 0x5342ac849d04a2 0x1db43b786eb0c6a) (w 0x6443f887d0bca 0x2ec20a6c0c902ea 0xbf44d5829708ea 0xdd406c81a30342)) (q (w 0xa5c062845a841b 0x8343f08bfd15da 0xdd436b8c670f8a 0x1dbc31a814d0302) (w 0x6441c861b0c6e 0x35aa106c0c902ea 0x1f141888bfd0d1a 0x1f8441c861b0c6e))) (q (q (w 0x1e9a128c1750032 0x99c6ae81c91932 0x1e1c44f8aef00ba 0xa4c1bc42c38fc2) (w 0xc46516868b05ef 0x219c218c3f31521 0xbea22dc10b0236 0x15c14b809b0406)) (q (w 0x11c22d816f0666 0x116c35d449d818a 0xd2c24e82fd052e 0xc44520829306f2) (w 0x25f412882c31c96 0x18dc3b786350eda 0x643f088390c36 0xe4c3b2425182ea))))) (q (q (q (q (w 0xfc429a84370587 0x2ca40e6844117fe 0x199c3d384bf0b16 0xc5c18e831b0d52) (w 0x8343a482510606 0x25e44f188f5117e 0x6443f88790eda 0x5342e580c902ea)) (q (w 0xdd44b885e6839b 0x26442d48c10841b 0x3140fe865b1686 0x2ff44b78df084a3) (w 0xbf4366829710b2 0x219c4f3825184a2 0x2e443e2853f18f2 0x1f841ba81811072))) (q (q (w 0x640a681cd041a 0x31ca188c0c902ea 0x20e443b887b18b2 0x278c2ad445b8f0e) (w 0x251c32e81c91686 0x147224ec0c502da 0x3af434988670c6a 0xbfc0e481e104ce)) (q (w 0x17422d853f093a 0xc440d48787113e 0x6041ba820d0fc2 0x3240ba80191072) (w 0x942106c1cd029a 0x1e9c43389e70306 0x1f1429f857118f2 0x1d243f088391722)))) (q (q (q (w 0x640e6814d041a 0x116a0c1c0c902ea 0x2162128c89f1aba 0x5b44338067147a) (w 0x112188c8771552 0x19bc38983ff0c82 0x23c429d835304fe 0x26444f18d7f0b2a)) (q (w 0x16ac32d865d14f2 0x29ba1ffc87b043a 0xf4c01f8ea30696 0x21646428a97037a) (w 0x11c0b7805700ce 0x1c8c1e58e2488b7 0x138c1e9803b1776 0x46c43384751522))) (q (q (w 0xc4422d810b02c6 0x94403f804707fe 0x5d406280d70f4e 0x15642e5883910ee) (w 0xc4643d85ab026e 0x71c725889f1cb1 0xbf40f08bf70556 0x5d443d831105fe)) (q (w 0x1272188c83910ee 0x1e1c44f8d5d00ba 0xe2460f8bf88797 0xf2c72585bb13d6) (w 0x21dc5268b4304ae 0xf2e00c87a70a7e 0xaac0e38e4b12cd 0xf2c17f82fd03c2)))))) (q (q (q (q (q (w 0x60c188853f0ae2 0x8343a487e110ee 0x5d400c81cd029a 0xdc75141838192) (w 0xc6c18e8317005a 0x1e9c5c88251009e 0xc6c65d80d306d6 0x1f840c18373063a)) (q (w 0x5340e6820d0e92 0x3240ba801910ee 0x34e1188d088193 0x53667d89ff111d) (w 0x8cc0c1cd1b06f1 0x306c45741cd97aa 0xd02106c2311926 0x27ea128c2fb04d6))) (q (q (w 0x336469d8d670e42 0x360410a822517b2 0xdcc18d836b19c2 0x34f2188c303062e) (w 0x7744d1835d06be 0x38a1e5c2af176e 0xabc1e5836b122a 0x9440e6814c8797)) (q (w 0x9f41bb8289051a 0x5361bc83cb0a86 0x2ce469d82970ea9 0x306c0ee82fd0076) (w 0x2774649820d04ee 0xd7c2668c770462 0xd2c1b6836106ba 0x34c0e68749029a)))) (q (q (q (w 0x53606483cb0a86 0x3240a683cb0621 0x37b41548994829b 0x36020e6c1e305f6) (w 0xdcc1b58cbd044a 0x5344a48551039a 0x16ac082414d8192 0x340415241059132)) (q (w 0x296c36841cd992e 0x25ec448420d8aea 0x1db44f18105041a 0x41411a8d1a820b) (w 0x324147854304fa 0xa2439a8cd8820b 0x24b44484251851a 0x1db454a89e31526))) (q (q (w 0xa96147827d12f2 0x1e4c3d98e8d0e71 0x9bc20282a51132 0x9c25084a50392) (w 0x193c17e85e105f6 0x15043a482510556 0xa342c3828f06ee 0x296a013c1050192)) (q (w 0x15d43b6878b13c6 0xaac47e8cd9038e 0xa34147828904fa 0x11042f98e0684a3) (w 0x22dc45c855e854b 0xaa64bc88e3152a 0x17ca188c9a50c9a 0xc421e5c3f1188a))))) (q (q (q (q (w 0x334c29a82a51d1e 0xbec0e4826f04d6 0x9c3a4825119d2 0xddc144828f020a) (w 0x36b43a140278192 0x179406e874f0962 0x210c5ef857508ae 0x150c422883f0efe)) (q (w 0x23a40d387ac820b 0x6043f284bd1252 0x9460a68b0d1322 0x60408285431b5a) (w 0x534064802706f2 0x226429b877a820b 0x12c46498dad05f2 0x41444a889b0fca))) (q (q (w 0x2c344bc873f152a 0xde42a181810192 0x230c5984105804e 0x12bc258848b14ca) (w 0x2a542b08393095a 0x324c0e482f912f2 0x73452183130aea 0x4140d481a30356)) (q (w 0xde40c080c9052e 0x2112082c14d004e 0x37bc44c426f97be 0x9dc10a82511136) (w 0x9bc46b895900ae 0x33a406c81cd1b5a 0x9c1bc81810192 0xbf40628543029a)))) (q (q (q (w 0x270c6304251820a 0x71454f852d15d6 0x1dbc395863512b6 0x36b413b803d0082) (w 0x6ac0e6828b00da 0x31412881a90346 0x76c2a1810505fa 0xde40c080c9029a)) (q (w 0x10413b4105804e 0x381c03c843b039b 0x24ec71d42518882 0x279c6d681a712b2) (w 0x12ac55d83930bb2 0x238c4d284b1095a 0x324c17c81c90302 0x9c082825106f2))) (q (q (w 0x233c48f426f8192 0x35bc3f688731306 0x9dc60d805700ea 0x21143c98cd9044e) (w 0x77417c826f111e 0x3240a682ab1926 0x41401383790302 0x14d45338e6884df)) (q (w 0xbe647182a9192e 0x299c09484310a81 0x21143f6814110e6 0x3640d6825105f2) (w 0xbec06281c919d2 0x3240a6826f05fa 0x41401383790302 0xa2c31f8c3a835b))))))) (q (q (q (q (q (q (w 0x2384745426f8556 0x31842f084a5087e 0x8d469a80410a82 0x9bc17e806d04ee) (w 0x68c0d58c9303ba 0x60408281ad0352 0x534064802706f2 0x327473581c6804f)) (q (w 0x36b4211410583ba 0x12c425e82f50f5a 0x150c0ed836f0fca 0x3240a6802706da) (w 0x26944688e84835b 0x6b4447879308ae 0x9c0a680c903b6 0x9dc60d8c6e835b))) (q (q (w 0x18dc0c441db9a6a 0x1e9419f879684df 0x238c25884bd05ea 0x774128836f0e92) (w 0xdb40d681db1926 0x1c1217ac0c9004e 0x1fb44c1870f04de 0xbd443988450f26)) (q (w 0xd2c0a681ad03b6 0xdbc3a480c906da 0x41417f41ad804e 0x3a3c1b3836501ae) (w 0x3243a481ad17c2 0x36aa082c02706de 0x123c01641ad80da 0xdbc03682770066)))) (q (q (q (w 0x9be1b68c9303ba 0x2fc473f811b0e35 0xcc016864f1876 0x1b40ed8277042a) (w 0x324c0ee826f0516 0xdb41b781050e92 0x53406480270696 0x1e42f9887a804f)) (q (w 0x11842208ccf0b56 0x26f4667402d8b92 0x36b443d89890882 0x271c2af83930a6a) (w 0xb413e8c930392 0x165405c8d48805b 0x262410a80410882 0x76c43d82770b56))) (q (q (w 0xb414781ad00da 0x2c3453c88d90e5e 0x434016c979152a 0x9c43f8879116a) (w 0x35c40840278192 0x16ec20b84e518c2 0xec0aa85a317c2 0x19c402b802f006e)) (q (w 0x5343198ad3046a 0xa241bb827d018a 0x1514167836d051e 0x26c42a889950556) (w 0x78c4a482fb1bda 0x2c3205cc0270192 0x21f42f285d10e7e 0x265415580b910fe))))) (q (q (q (q (w 0x37b414b85350aa2 0x9c0f182fb1292 0x15d435c40278192 0x12f445b874b0f62) (w 0xc741818bcd11b2 0x3a3c15440b9804e 0x38c29a828b04a2 0x2a6c0e482f3187a)) (q (w 0xdd41b980c91926 0x2e605c8027063a 0x3a1402581291d45 0x24740ca8d2d134a) (w 0xdac1ba879308ae 0x1ecc18d831719b2 0x23643818027063a 0xc5c66c80c90516))) (q (q (w 0x2e605c80270636 0x32405c83731bd9 0xb447f40b9804e 0xc0c0648879116a) (w 0x37b405c887f004e 0x9e064802706e6 0x27aa016c441122d 0x9dc2d1843b04a6)) (q (w 0x2e611a83f100f2 0x3263ff88511691 0x2f2206bc2c11691 0x236c23085c908aa) (w 0x1cbc2ba88a3114a 0x38e4bc8a9511b2 0x24ba082c12917f5 0x6946d4410d8896)))) (q (q (q (w 0x77611a8d92829b 0x3fa128c1a502a9 0x272137c1031446 0x12c4380428b8042) (w 0x6cc0da85d48553 0xbd668d827685e7 0x13cc3e542f9949a 0xbe611a82f885f7)) (q (w 0x142a17ec3ab0ac1 0xfe436e42ff8e1a 0x17c42f7852b15ca 0x23cc1cf8703136e) (w 0xc4627888d9161a 0xc4e1f4813309c9 0x20d218bcb330e6d 0xc6e3ee87c117fa))) (q (q (w 0x29d218ec465144d 0x2374699437586aa 0x2afc45d8ac886ef 0x18458a43ff8e1a) (w 0x3262d580c8880b 0x1bc2211c47315bd 0x287c44e4431825e 0x1eec4f9881c88b7)) (q (w 0x8c46024473905a 0xef61de84a6891f 0x168a24eca4d02f5 0x102c1fa425784ae) (w 0x1366547886e87eb 0x1f7c3ee8ad50fd1 0x15408d84d28a0b 0x1e9c6ae87e08a3b)))))) (q (q (q (q (q (w 0x3984489455b9d1e 0x3324703817500ae 0x2184090819b1336 0x205a2b8c05510b2) (w 0xf6402a811506aa 0x146c1968a8e8b0f 0x29b437e87590b2a 0x16ac3b6876f11b2)) (q (w 0x385461f459980aa 0x8742c345e180aa 0xe241c5850a8b0f 0x17ce2328ad48bcf) (w 0x18fe0cc80d50ed1 0x9a2320c6f90a35 0x193602a81d30d22 0x1c6429f841705fd))) (q (q (w 0x193e08d85e085ff 0xec42598a850a39 0x2bd470e89b7019a 0x46c5868b0b067e) (w 0xf642cc43b180aa 0xd5408a85e08b33 0x15c60ce85708cbb 0x1e0c147894506f1)) (q (w 0x20841d88181031a 0x34621d8c85b064e 0x8541d882ab03c6 0x15046438dc302ea) (w 0x11942ed85df0a6a 0x178c2b887dd0a3a 0x21947508b170696 0x216442e8e3710c2)))) (q (q (q (w 0x264453c89b70b96 0x239a0f1c055161a 0x358c3d7898701aa 0x166443d88990896) (w 0x1543b7895b0dda 0x5bc03382208763 0x2d405886831632 0xf541a98a850daa)) (q (w 0x7cc28e81890966 0x1fa459a85170236 0x166443d88851132 0x256c0f185010762) (w 0x1dbc3308637136e 0x1542e5861b161a 0x2cd205ac4eb0a1e 0x78e02a844b12a6))) (q (q (w 0x215c439886f10ce 0x2d627580b50763 0x168a1eac1d5138d 0x13441e9819d14c2) (w 0x2c344db86e908ca 0xe6c1ea450180aa 0x323428b84b315b2 0x1f9c3ee87d30fae)) (q (w 0x105c28087e10fc6 0x134c268850b023a 0x1ba4232848d0a3a 0x179c28784eb004e) (w 0x1dbc4ad8b0d136e 0x2d417f8979152a 0xe6c56c43d580aa 0x1ecc21684b50976))))) (q (q (q (q (w 0x2f0c0bd80d500ae 0x13443f6810b023a 0x1ba4232851d09a6 0x2254432888d1006) (w 0x2cd422f818100aa 0xf5443f88650896 0x1dbc4db86ed12b6 0xbfc2f384eb161a)) (q (w 0x181a1eac055016a 0x2f245a486170582 0x1a1429e855f03de 0x145c2e484b30d42) (w 0x219c2258c8d1606 0x1cbc3a58a95175e 0x23644bc899112b6 0x172c2758b0d0ede))) (q (q (w 0x1fdc43488490b16 0xbfc436857510ae 0x1541ea8873016a 0x2f6c1c98aa2816b) (w 0x27c44f1892f0b22 0x112c3ac875f0dce 0x7be1ec8a8f0b56 0x7ca0c4c96d0311)) (q (w 0x74c4ae41f391a6 0x193c3f043d58c9a 0x42c4db851a8a03 0x131406a8179161a) (w 0x21ec42c819d00aa 0x15c40f987e08ae3 0x21ec1ec849309d6 0x143c433805510b2)))) (q (q (q (w 0x372471f41f38bce 0x115435086d50bbe 0x14ac2f185ef08ca 0x256c1a98ced0a3a) (w 0x2c343b785e1136e 0x21943ee88210236 0xfdc42d88470fea 0x131431f80270a16)) (q (w 0x143c0f985e70926 0x15427580b50962 0x2d425881f3166a 0x2cd442b457189d6) (w 0x12c427585710b33 0x29da0f9c0b503e6 0x2da40bc45718b56 0x193e02a80d5074e))) (q (q (w 0x2c2c0b7805f032d 0x19ac31286651b92 0x119455f85350e7a 0x46c28e834f06a6) (w 0x2a5432787e10a02 0x1dbc4bc89b70c6a 0x21e443f8825161a 0x21d442587f910b2)) (q (w 0x15401380dd10ce 0x14ac22588568a03 0x1dbc4db895b0c9e 0x38a327c055161a) (w 0xc0c185837904fa 0x17841a583530622 0x15408d87f5108e 0x21943ee885f1042)))))))) (q (q (q (q (q (q (q (w 0x14043278599166a 0x12c42628027034e 0x7cc17f8055026e 0x124c275850f0bce) (w 0x37c43f040b5816a 0x2c243d740e390ce 0x2b544ad887b1132 0x2b420f9c0550ede)) (q (w 0xc4602a8867189e 0x32ba280c44b0fb9 0x221a2ccc2b1128a 0x178642e89db0be6) (w 0xabe57b82af1659 0x2b5453c85e30ea5 0x1541ec8b0d070e 0x1e340e9877c8be7))) (q (q (w 0x19962268b3a8c9f 0x2882333c0550d21 0x154332466b8196 0x154320816a8ccb) (w 0x19be2598a848c83 0x19c61b0819d18d1 0x1cbc3ac8c2517b5 0x16ac39489f112b6)) (q (w 0x21ea345c0550896 0x38dc2c9468d8be6 0x15446a469190c2 0x1a744b082648d3b) (w 0x20d42f988408d3b 0x1c54341821e8be7 0x2b842ca853b047e 0xf642d581ef0d16)))) (q (q (q (w 0x20d442088451072 0x96c2ac85cb09d6 0x87e1b08dfc83df 0x1cb434841ef83de) (w 0x28bc34e468380aa 0xe4c4a0827d0526 0x85463a84a70646 0x1540ba8361068a)) (q (w 0x28bc1c9869c8d17 0x3b413e8293095e 0x69c19181551282 0x1a343458493098a) (w 0x13ac29a85d90d06 0xd841a282150686 0xeea262c05502ea 0x1c4c2698dcf03a2))) (q (q (w 0x14ec4db896512fa 0x1a0c58689790eda 0x211c3fa87dd1042 0x69c0f943bb80aa) (w 0x393c4a041f38302 0xd140198ea30646 0xd840938343055a 0x2afc23283bb03e6)) (q (w 0x172c27584c50e1a 0xd1401982150ab2 0x5d40938343052e 0x1541b083190ce2) (w 0x7cc2f081c683e7 0xab41a2822b09d6 0x17cc1b081270686 0x13ac05a85e703de))))) (q (q (q (q (w 0x7be27583b10a1e 0x20e20f9c18d0cc9 0x134437d89e317b6 0x211441f83d90aea) (w 0x15427588351082 0xc6619189408457 0xeee6a18dcf1041 0x19c448864d1059)) (q (w 0x85414b83bb15aa 0x134c08583450686 0x1db44db896512fa 0x14140ba8b0d12f2) (w 0xd84338821f055e 0x143c05a84eb0456 0x15043868abf08ca 0x13ac1d8805503de))) (q (q (w 0x15f431f879e83df 0x87e41c819b0efe 0x19ec2d98699050d 0x2ebc2e185c90e7a) (w 0x1cbc54a84b30972 0x23644bc8b35031a 0x207410f87d9067e 0x112c12d88331076)) (q (w 0x9c02a85751072 0xbfc1ff883f0a6a 0x7bc28784eb0bce 0x2d44228835107a) (w 0x124c374421f80aa 0x9fc6dd422b891a 0x242459484b3055f 0x142c1fb844b166a)))) (q (q (q (w 0x1d2c54a85170456 0x23644bc895b0e5e 0x20fc00c881d0ede 0x5d42f382ff1072) (w 0x20ec4198845043e 0x2d427587f3106a 0x26b210fc05503de 0x15921d8c4170816)) (q (w 0x79c0f743bb86c2 0x360a0f3c50f043e 0x157a10fc48d0932 0x8540e980671166) (w 0x102c1d885a3101a 0x15d429a850b082e 0xffc3ef886d0456 0x21cc33885e705fe))) (q (q (w 0x215c43581ef0a1e 0x79c41180b5106e 0xec400c880c8457 0x8ac10f88670a16) (w 0x2d40f781e7106e 0x3ac0aa401980aa 0x67e06a819e816b 0xe520f3c1d30f75)) (q (w 0x31fc3f441ef80aa 0x8ae6318864843f 0xbfe4e28a3b0da5 0xe561998a3b1731) (w 0x5b20b4c05502d1 0x154298416d80aa 0xffe02a852c8763 0x5ba0b5c05502d5)))))) (q (q (q (q (q (w 0x15448e416f80aa 0x135602a84d4898b 0x1342269c05509a5 0x15429744d180aa) (w 0x143e02a852a8a0b 0x10aa26bc05509ad 0x154216442b80aa 0x10a602a8428885b)) (q (w 0x10ba213c055084d 0x15446b442f80aa 0x14b602a8ad08a57 0x2b3a288c0550a21) (w 0x154576452f80aa 0x15f602a88c88a63 0x23622f0c0550e65 0x15447945f380aa))) (q (q (w 0x186e02a861a8ccb 0x2c32341c05512f1 0x1543b7468b80aa 0x1a4602a876c8d1b) (w 0x2c6234cc05516a5 0x1544f2469d80aa 0x1b0602a8abc8d73 0x238a0bac05502e9)) (q (w 0x1544c446cd80aa 0x1b5e02a88f68da3 0x314a36ec055179d 0x1544d246f180aa) (w 0x1c0602a88da8df7 0x2ee238cc05517ad 0x15458b472180aa 0x1aee02a86ba8e47)))) (q (q (q (w 0x370a394c0551b09 0x1542c7472b80aa 0x1cb602a8a7a8b1f 0x1dc2370c0550dc1) (w 0x1546e9473180aa 0x1cd602a8c248e67 0x2aba35fc0550d7d 0x1544c5473780aa)) (q (w 0x1d0e02a8e1c8e73 0x3a0238dc0550e35 0x154745474980aa 0x38602a80e08e9f) (w 0x1d8a3a9c0551c61 0x15400a475580aa 0x1aa602a86a8802b 0x32321c3c055070d))) (q (q (w 0x154180475f80aa 0x173e02a85ce8603 0x23120fec05503f9 0x154706476380aa) (w 0xe7e02a839e8ed3 0x2c3a2dbc0550b6d 0x154339476b80aa 0x9e02a80268ce7)) (q (w 0x3b223b6c0551719 0x154484476f80aa 0x1dee02a8b0a8ee3 0x1a3202ac0551c1d) (w 0xd5441f478b8dfa 0x2aa46ac47e58f96 0x17c0b6480d82d2 0x204613a8174901f))))) (q (q (q (q (w 0x55a40acb130859 0x12ec36a4817808e 0x37fc21644b5896a 0x141420385c68977) (w 0x101e22887030e5e 0x141240dc0670859 0x222446c44309de 0x13ac547408988ae)) (q (w 0x22be087816a9147 0xec2459c43910c5 0x112c461c6590e06 0x2a436548c580aa) (w 0x26d428240a9890e 0x1b2e4ad850e890f 0x654464c0d50f61 0x2322467c19b0f22))) (q (q (w 0x232646787cf0322 0x158418a81f90e6d 0x2bcc1ce88cb043a 0xe141c1847b08fe) (w 0x1ad436c86f308da 0xa646f186210006 0x74c17882ef053e 0x18c4318a971126)) (q (w 0x23d40b784d500ce 0x18d437e86af0e96 0x1a3430d85f30d22 0x214c00a882f03de) (w 0x42c3f580c51002 0xc565628790802b 0x26c725829317b1 0xe0e07480eb017a)))) (q (q (q (w 0x541b284eb02bd 0xe0c148829317b2 0x3bc35e40158f62 0x206400a809b003e) (w 0xf44218871062a 0xdc0938129007e 0x1e443d8888b008e 0xc561908bd8802b)) (q (w 0xc521c2ce9710c5 0x543e743158646 0x1ad602387ce802b 0xd945ec82931c45) (w 0x1ad41c1815506ce 0x229c08443838f9e 0x29b42b846b582ae 0x1394348889710e2))) (q (q (w 0x27ac40c88630b46 0x1b403780390076 0x222c05286b5137e 0xd945ec801f005e) (w 0xc5452283791086 0x2f6405e88128ae3 0x2362b8808d0526 0x13c1b380b51c95)) (q (w 0x1f3c00a8383011a 0x6340c387b10f22 0x60446487eb0316 0x23649b8390802b) (w 0x126c07b80a50822 0xd9c725815b02aa 0x2d64458291009e 0x26a422c838510e1))))))) (q (q (q (q (q (q (w 0x12c41e289030722 0xa4c00f8107014a 0x222c05f80bd17b2 0x3ab21c1c0b5062a) (w 0xe0c07f8155003e 0x2f621c1c0b5062a 0x2f40a782f785ee 0x2e3c5ec4385862a)) (q (w 0xe1407f801f0126 0x1f3c05a83150706 0x1fac0c681870f22 0x2d600a818102f2) (w 0x5141bc809301fd 0x2cd443141458296 0x25c27587470876 0xd941bc815f011e))) (q (q (w 0x7c01084b117b2 0xc5444580ff0206 0x51c05e82f68297 0x51618a81450296) (w 0x2920a5c0f708d1 0x12aa17bc101114e 0x57c26d82f701fa 0x13c1b38e4b0296)) (q (w 0x1f3c44581450522 0x6040c681870f22 0x15ba0a2c0b5002a 0x1d9c3f5414b8ae6) (w 0x540c080b5028a 0x1e44035817c816b 0x1ec40c581950fd6 0x560c08015016a)))) (q (q (q (w 0x186a05ac09502bd 0xc560b781458cc2 0x2921c1c9910d15 0x21f21c2c15701f2) (w 0x8cc5394015802a 0x15c60de858888d3 0x125c16780f50181 0xd0c019815d02b6)) (q (w 0x1a7207ac127068a 0x26d4216415d843a 0x2b0224bc44b0762 0x22b21dfc3c5077e) (w 0xd2c45143c58506 0x1be637c84d68b13 0x1d9e377866102d5 0x31aa409c2a105e1))) (q (q (w 0x1d9c21548a38082 0x22b602e816a8ecf 0x35f441f87391039 0x7f440688369193) (w 0x20363a0868283fb 0x13ac28248cf8ba2 0x23564f1869091a7 0x1cc232ec4f90cb9)) (q (w 0x282c345473189f2 0x1c66088871891af 0x13a246cc1850a3d 0x18e434848db87da) (w 0x237627883fe8c73 0xd120f9c3d903e5 0xa2461a48e186c2 0x1a42471c22506be))))) (q (q (q (q (w 0x17cc58d48e794da 0x12ea478c5ab11d3 0x309c13d820b00ae 0x7a413944bb83be) (w 0x23de278845e91e7 0xec247ec4570a09 0x13cc26a48ff8896 0x2426376868c9207)) (q (w 0x1bea31cc3d90c71 0x2bec318491589e2 0xf6a48bc26704d2 0x111436a43db87f2) (w 0x10421f43f98892 0x112628186fa888b 0x1c8a481c1151205 0x239c2cb491b8bca))) (q (q (w 0x239e593861a8b2f 0x1e4a48ec2a10d39 0x1632490c773061a 0x169a494c88b018a) (w 0x292496c3f1046a 0x37a249cc0a3005e 0x694624493b87da 0x160e2c183d0928f)) (q (w 0x3fc08183cd1539 0x15f6225857c879b 0x10ba04cc0990169 0x6ac05240b580ce) (w 0x254e52986829293 0x1eb24acc44b0dc1 0x25763f388790316 0x1f724b0c9cf10f1)))) (q (q (q (w 0x32b24b3c7e917b6 0xfac2d1496f8812 0x11764b7845c92e3 0x2d24b7cc890fc1) (w 0x333a05ac0551376 0x25bc37d49799c0e 0xe0e1c18a8e92f7 0x1c9c54b83f10a89)) (q (w 0x26260a2891e8e4f 0x1f120f9c4f103e5 0x219c43d88590b0e 0x10b22c3c9e71072) (w 0xf4c570498b889e 0xeac1d785c2934b 0x269e01e8d048757 0x68c1478cc512a9))) (q (q (w 0x10fc204843c9357 0x26d60d18b869363 0x306a4ddc05d0fc1 0x1554126433d867a) (w 0x11d47558540849b 0xc8c1bc455594ce 0x16da4dec1ab0526 0x6c45de45b782c2)) (q (w 0x228e01f88a2938b 0x10ea4e7c0bd1c85 0x16ba405c8a91016 0x4543e245af86a6) (w 0x1e1c44f8ab893a7 0x219c32e87c493b7 0x25844a949dd9072 0x26a24a9c87910fa)))))) (q (q (q (q (q (w 0x1e9a4f2c0370076 0x2d0a4f7ce751846 0x255c3f649f18b76 0x255e3cb87df0fc2) (w 0x27ce3d280cb1045 0xc344fdc0cb0bc1 0x27fe3f087a710fe 0x4d4505c03102bd)) (q (w 0x28461868664826b 0x288e60a820b184d 0x1f7442b811b1069 0x28ee4ff8824945b) (w 0x2432114c22911e5 0x32c35c490d87a2 0x18e251ec8250f4e 0x219c42c887b14ba))) (q (q (w 0x1e0c0c6833e8c73 0xa9a3c1c7dd10ae 0x290617882ef0576 0x22fc33288b90c0d) (w 0x341c3f648b98d06 0x256c3464a438fce 0x2acc6674a538e9e 0x87466f4a5b8856)) (q (w 0x1f743ef87d90c16 0x230e461816a8c17 0x1f824bdc97b0fc1 0xc342be4a619aea) (w 0x4d609a81588afb 0x38da532c4f110ad 0x299e2e485c50896 0x9362cf824d0b4d)))) (q (q (q (w 0x12dc25f830f19cd 0x12e406b8e02896f 0xfbc08240d78966 0x10e41c98560820b) (w 0x24440e980570b82 0x2b8a25fc4410c9a 0x27e050809f034a 0x24022cfc83b0c4d)) (q (w 0x111c6c84a7587e6 0x31da53bc3ff0762 0x39d43f04a7b851e 0x2a26258839e950b) (w 0x146a17fc2a105fd 0xf64215451b8f16 0x41c16a81008f17 0x2a7e01b8344953b))) (q (q (w 0x2a8e0888d570f79 0x24e2557cd45106e 0x208a011c2930046 0x30242ae49399c4e) (w 0xc3401387ba8abb 0x2ae65488018956b 0x134255acab50f29 0x7c42af4abd88ca)) (q (w 0x374431d4ac583f6 0x5ac044801d001e 0x192c070826702da 0x174141898d0cc2) (w 0x23f409e8086803b 0x21e22b864912b6 0x22623884c10955 0x3864208537107d))))) (q (q (q (q (w 0x244209ecc6d1059 0xefc1c8463b843a 0xed40544649968a 0x88e34082228153) (w 0x30621dac35d1c65 0x283c38d464b86ba 0x8441e74ac78d76 0x2b3e1f88bd0879f)) (q (w 0x322c1c84ad1874a 0x6543664ad39682 0x23542e44ad9889a 0x290e50d8a4295bb) (w 0x224c44d86b3112d 0x96420b815a8d67 0x11f4236405380a6 0x2bcc37e84d709aa))) (q (q (w 0x123a236c7430d1a 0x1b443e6448f80f2 0x13ac2728c6095c7 0x2bb602b852a95d7) (w 0x9f42d4893f0f99 0x112c2e48b031696 0x9f46624aef8f8a 0xf4c1ef84e50dc2)) (q (w 0x1f4457785750d32 0x152579c7c50896 0x4bc5b94af79b92 0x5d457b87b5130e) (w 0x1a8434386df15e6 0x318427f84fb189a 0x1b344b584eb09e2 0x1efc3db87c70df6)))) (q (q (q (w 0x1f1422587bb0fa2 0x18d434886eb13c6 0x2bde013868d12b6 0x28c413388f90f95) (w 0x1dd41c98283063e 0x1f4402b806b085a 0x313247cc7c50896 0x2cd423284b116aa)) (q (w 0x4bc3e189e703de 0x1f1447c817b0216 0x1a44375897d13c6 0x10a47ccaf70302) (w 0xf7c551823704ae 0x42c1e987b50f9a 0xd242ec8ba084af 0x129c5268aa30072))) (q (q (w 0x12c43e683df04ae 0x42c5758b3503c6 0x1edc36f8dc9062a 0xe4c3dd87d10f7e) (w 0x2acc1e9844b1036 0x1f1447c87b500ce 0x95e01386910dd6 0x1b7e27d84b31669)) (q (w 0x12e42bf8b790755 0x95c3504a318a2e 0x28c436f87bf0f8e 0x1bac47c87b51036) (w 0x22fc346895b0896 0x1f1434889e30d06 0x1cd45d742578fa2 0x2acc12b83fb07fa))))))))) (q (q (q (q (q (q (q (q (w 0x1f4447c87b500ce 0x1a2c4c887c50896 0x256c34886eb13c6 0x12ec6e042578d1a) (w 0x8d417c893f0572 0x1cd43e685a917da 0x112c3df87b703c6 0x256c375868b1322)) (q (w 0x1f2c3e286df0d1a 0x95c3dc8aef0aea 0xbe63e8869113c6 0x1a9436c86e315e5) (w 0x13c463084ff0cf6 0x2bbc2bf82f909d6 0x1bac36f82570f72 0x1efc3e3869113c6))) (q (q (w 0x5d212bc7c50fa2 0x36d46c8862d04fe 0x7e42bf87351266 0x1b44381875904fa) (w 0x1ef43e285f30dc2 0x10ec01e81330882 0x1edc3e387c91386 0x95c3e087d10f7e)) (q (w 0x11d43e742f98b56 0x139427484eb1236 0x1f442d582f9006e 0xe4454387ce85f3) (w 0x16a420b891b0c92 0x13942d184eb091a 0x1f2401b803911b6 0x1f3412b87c10fa2)))) (q (q (q (w 0x371c39a43fd85f2 0x24d42e189330afe 0x17cc381872f0eb2 0x94c6da81750f8a) (w 0xf2c3de85a90476 0xf409984410b46 0x1f241fe89c30876 0x1f443df87b70f8e)) (q (w 0xbe43e682570f82 0x2f84170833e84a7 0x1bc03b87b50f8a 0x94c3e182570f82) (w 0x79e01381e684a7 0x1f4434888f5138e 0xbe454b87ca85f3 0x2b8a17cc43f0726))) (q (q (w 0xe943e580b90aea 0x10fc22082f90f72 0x1f043e882530876 0x79c0ba425384ae) (w 0xe4c4e381c904f6 0x23d43688441087a 0x1f443e585750d22 0x79c2208bf483cf)) (q (w 0x10401d83f10f9a 0x79e12b87c104a6 0x1f144f385ab0e69 0x1d640f386d10fa2) (w 0x1f341f785f30e06 0x95c3e0825307e2 0x94e2588b4c83cf 0x368a12bc46511ad))))) (q (q (q (q (w 0x1b7c6c88bed16ea 0x1cbc183844b166a 0x1d2c302857f0eb2 0x16f448d42f98be6) (w 0xcfe2f987030a1e 0x365a1fecb950b41 0x87449389111bc6 0x378c326853a8977)) (q (w 0xa0431281b90d0a 0x8746bf84bb04fe 0x1fbc36385de8977 0x1a961e98a968b7b) (w 0x1ba2363c9b10721 0x2f1436343bd877a 0x1c5c23886c7874a 0x1ee60ce8cca8f6f))) (q (q (w 0x265417a864b0a85 0x226217ac23314b2 0x292441247bf897a 0x6d466f87fe8f8f) (w 0x146c42c48f98362 0x1646e849b190f6 0x19a2518c16d02d2 0x14ec2c981b116f6)) (q (w 0x1a5c34d86850cfa 0x7e42a58575050e 0x1b4453689910486 0x16ac348868b0dc2) (w 0x1b3422a8d90850f 0x235466d46698a5a 0xff468d8ce08d2f 0x2364459469b8466)))) (q (q (q (w 0x18cc3f589eb1596 0x4b401b803f0d9e 0x2f1c08581270f9e 0x34c459e8ce1068a) (w 0x1a6c2a1823311c6 0x22ce22b84488d9f 0x68c43e87cf0f22 0x236600a8c690ce2)) (q (w 0x296603881a302f5 0x2362543c1a31301 0x226a46cc027173e 0x9c41789fb061a) (w 0x27ee46c87eb052e 0xf143aa80870d25 0x854043c05d0506 0x69c3c887cf1742))) (q (q (w 0x543f580270356 0x2e5c11b85448d27 0x1cdc0e481d31126 0xde413e8ba1042a) (w 0x27ec3d8887d0d26 0x2e7c46c882f1032 0x9c15982cb037a 0x218c04b8a988d27)) (q (w 0x6ac033837901fe 0x32c33087b102d6 0x20bc35c861b018a 0x1d5600a810b004e) (w 0x1d543c881451159 0x2e7c46c87eb1032 0x9c15982cf0596 0x1a4e00a86930216)))))) (q (q (q (q (q (w 0x2e120c2c1851159 0x2cf41b5875586da 0x163434781eb1346 0x15c03380c510c6) (w 0x1e4400a816b02d2 0x9c40c888b030a 0x1f3a0c2c1450d26 0x61634981850776)) (q (w 0x21c3c8801f13f1 0x2cf41b7836d042a 0xd0c1a4887d0f9e 0x61408580150bae) (w 0x257a043c6931032 0x21c3f58185825a 0x20bc065852a810f 0x18721ddc7b1004e))) (q (q (w 0xbbc35080ab000e 0x115422880e501ce 0x284432986af090a 0x186c29686cd0bc2) (w 0x226c43e84bd061a 0x20bc44488531002 0x1e04387b1004e 0x1e4403881a31245)) (q (w 0x256c22f88fd10c6 0x115c36640ab8d1a 0x12f461781a30f22 0x1c062887d1136) (w 0x21c3d883bb0fd6 0x48c30f4007802a 0x5405585030f9e 0x2ae003887d00ae)))) (q (q (q (w 0x1f3c1b088bd0d71 0x1a4c30d86610e32 0x54013882f0196 0x21c3d880ab0fd6) (w 0x42c35c412390e2 0x264421986188777 0x225c34585ab1146 0xd0c65b834b06ba)) (q (w 0x1a4c44581230776 0x9c41780cb00ae 0x1fac033801510c6 0x1ec440c80070156) (w 0x120c3ab4007810e 0x13c42d586130972 0x226c33489c708da 0x18ac44986f303a6))) (q (q (w 0x2406689290006 0x1d0c54a899100ae 0x1a0c34589890d72 0x22244298801002a) (w 0x46c4318027105e 0x210c3f5887d1032 0x261a043c871000e 0x48e43180ab80ee)) (q (w 0x2bd41ddc4bd1135 0x48e09187b1002a 0x21c21ddc3bb0f61 0x21e43e80870246) (w 0x107c0cd897f1229 0x13cc22f4123802a 0x256c00a81230f9e 0x546f841238d1a))))) (q (q (q (q (w 0x18d443880071086 0x10ce40c80870d1a 0x21c21981230fd5 0x25ca043c87110fa) (w 0x140c3e78123824a 0x1bec36683bb010e 0x1a821ddc44b002a 0x206c24083fb075a)) (q (w 0x112c3b78ab308be 0x33c0b58dd100ce 0x14ac31a86ed12b6 0x1fac03380150d1a) (w 0x222442988010776 0x1c4218027105e 0x197a1ddc87d1032 0x48c3f54433825e))) (q (q (w 0x1444224801d0f9e 0x76429880108ae 0x1514091c06f1495 0x1cea236cacd074a) (w 0xa04326873300c6 0x225c359821d04fe 0x11b444985431276 0x1e440d584330fd6)) (q (w 0x22244298801003a 0x54013882f1116 0x21f404383bb10c6 0x210c34889e30c36) (w 0x1c40c868d12b6 0x85c022866c803b 0x24d432185c10c5a 0x13143668669073e)))) (q (q (q (w 0x13fc2f8860d0c1e 0x286425e830d0a06 0x22fc00e87b11aa6 0x1a3434189e312b6) (w 0x5443e889b0d22 0x9c41780071086 0x206444488531002 0x13b422386d4800f)) (q (w 0x223425a852d0d9a 0x224a00ec68d12b6 0x2ed45594045874a 0x2c426b408789d6) (w 0x1a3437e81190d72 0xe160d283848777 0xf4c27584870855 0x137a219c4e909c6))) (q (q (w 0x19641e9870311a6 0x10cc085816b0ece 0x1c0cc8cca8867 0x11842c08c568333) (w 0x112c224446d8b8a 0x1c22b8bc6890b 0x1fac02f898a890f 0x2f8c0cc828710c6)) (q (w 0x15a43d888f10726 0x226c66a84bd0bfa 0x112436887cf0ae6 0x1c12d8545112e) (w 0x5436686910dd6 0x6e41a788428333 0x18541a5824319c2 0x222440081f90b7e))))))) (q (q (q (q (q (q (w 0x2fb444d4287800e 0x20bc4218d710532 0x18442d980270d9e 0x96c42988010b8e) (w 0x25b42f9872f000e 0x226a25ac58b0d16 0x1d6425a82870bfa 0x66436684810be6)) (q (w 0x1bec4298d8f0d02 0x35c2143c889002a 0x1b3c41788430532 0x162c003825b004e) (w 0x226a25ac68b12da 0x183425a862d16be 0x170c2e48611048a 0x363c6c88681050e))) (q (q (w 0x22fc44488531002 0x1bec2f9872f0d06 0x226a0ccc199002a 0x5436681990972) (w 0x171c15c8bec8333 0xa241468bd90b92 0x9f400388531002 0x1bec24085f30e5e)) (q (w 0x226c00a86cd0332 0x542258862802b 0xe4c4e380448333 0x1cc13c843d0392) (w 0x11043418a95000e 0x66400a889b090e 0x1c22b8790800f 0x2052003c87d002a)))) (q (q (q (w 0x5ba00ac80f00be 0x16241a240458236 0x164c1e9821509ca 0x1cda0ccc5ab15c2) (w 0x1a4447a8cb50b7e 0x4ec09c8b98848b 0x4ee23a8ba88273 0x23c2143c3551a4d)) (q (w 0x86c2c944878bca 0x12342ef44b58b5a 0x242449744c58932 0x16261aa86ba89bf) (w 0x349c3a984c911ad 0xcc2264c5e50542 0x1a307cbc11a9e 0x13bc35046119886))) (q (q (w 0x87439944ed89da 0xa6414f84ba8c3f 0x187c4c68a6d0542 0x280225dc61b0d22) (w 0x190e01381811ce2 0xb7616e812917dd 0x125623a849518e9 0x9c16e85f90bf6)) (q (w 0x12542fc42dd8336 0x9c16e83651736 0x24c43d742dd8336 0x13ac28385f7070e) (w 0x345216ec5e305ba 0x1eac23a849581b6 0x2cd43d145f9804e 0x31d21dfc4b1077e))))) (q (q (q (q (w 0x1e7c150865384ae 0x1eac5dd83bf000e 0x19663d3879d09d6 0x4ac1a182970ca5) (w 0xe1c3d783bf0cb2 0x66c2fc80070bca 0x13ac01387b30f4e 0xefe28487ab1776)) (q (w 0x14942598bed0e69 0x179429786070a52 0x17cc3ac874b0e06 0xe1c5c487ae8a4b) (w 0x13ec34b45f98bca 0xde413e85f90a4e 0x1e843cc85250606 0x17e63d380070302))) (q (q (w 0x17e423a812909c5 0xefe15c87b3077e 0x12522fccc831289 0x11d42ef85f90a12) (w 0x2d9c2b544958f56 0x22e43a0829b0bf3 0x1c2f286830a4a 0xc0c100820f092a)) (q (w 0x1ecc321829306f2 0x1e743d08799077e 0x6040cd8797004e 0x4ea1dfc2dd0f4e) (w 0x4ee1a584750b7a 0x349c2e9810b1965 0x1c2f282a10ea6 0x1a0c31b87410276)))) (q (q (q (w 0xd843cf87b30c36 0x1e7416e83bf0696 0x289c3d9413b804e 0xa843a084e908ca) (w 0x1c5d0879f0d06 0x49401c803b1522 0x1e7409d855b14a2 0x6c0c9413b804e)) (q (w 0x60409d8e7505bb 0x9f456e413b8f4e 0x23ac04e809b0882 0x137c3d743bf8ae6) (w 0xe8c60f844108ba 0x11763d1856f0726 0x11740e48355135d 0x1e7400382a1152e))) (q (q (w 0x146c3d7445d804e 0x1eba24ac4f30b4e 0x26ac3cd85a702ba 0x11742a184950f46) (w 0x31401e810b0052 0x4b43cf82a102fa 0x9c3ce8007077e 0x1e9c035817b0062)) (q (w 0x4b432e879e82fb 0x1ac3d2817d02f6 0x1e9c0c087951cea 0x12a440d417d8276) (w 0x119437684b1018a 0x7bc3468b35062a 0xefe3cb80670896 0x1aec17582c10c49)))))) (q (q (q (q (q (w 0xa0411e873b1b92 0x1eb46ad87390c9a 0xc5406280cf15e2 0x1abc3d487a10f32) (w 0x271c3d9445d8c36 0x1eb40e9843f0726 0xf4c22e8057152e 0x2a5423286fd09aa)) (q (w 0x1e7434181ef0d1a 0x4ec3d2811b004e 0x46c3d383bf0f46 0x66c3cb813b0f4a) (w 0x62400343bf82fa 0x46c22ec7530313 0x12a6103879a892b 0x1c2548aff1a71))) (q (q (w 0xde418189f50a4a 0x119424a834b069e 0x1e6c14784f103de 0x1e5c08d87a10f32) (w 0x4ec3d2868b0336 0x1e9c3ce817d0f66 0xefa24ac181004e 0x1e943d3849509e2)) (q (w 0x17c43243bf8276 0x1b343f044958f26 0x1e4c0c6887e8953 0xc7c3d646438fda) (w 0x22c2329c7b30ee6 0x1cec198465984b6 0xd3414e83328cbf 0x19b60338044853b)))) (q (q (q (w 0x1a349c711000d 0x4bc4cd45dd8bba 0xe9401f8bd08d2f 0x1aee0a2816a8d67) (w 0x1ace3598027091d 0xd1466c824f1b69 0x1e4a127ce010e0e 0x1acc12746cf851e)) (q (w 0x226463e8872849f 0x1fb4321852a8d67 0x1aee03386ba8e23 0x6f465783c90055) (w 0x6cc0d78a0c8793 0x16c439147198362 0x17d432b44f789ee 0x2eec49e45b1965e))) (q (q (w 0x98447345f587de 0x1a32bc91d0542 0x31ec3f647239366 0x11d623a80068e67) (w 0x1a155c2ab000d 0x176c00342ad855a 0x177e2ef80068bb7 0x17da29fc53f000d)) (q (w 0x172c2a245f78b96 0x17662ec80068a8b 0x11da159c5cb0565 0x11c400344778b96) (w 0xade2e582b688e3 0x150a39aca91000d 0x2afc00345438b96 0x1e462e58b648ecf))))) (q (q (q (q (w 0x1a386c70d000d 0x172c5d9479b96b2 0x1eae44e80068f43 0x1a3d8ca6b000d) (w 0x172c5d042d185a2 0x136e2e584da8f9f 0x1a3f5c5cb18bd 0x172c6324801987a)) (q (w 0x20be54180069033 0x33da421c5cb19e9 0x274400348538b96 0x21c669a800690c7) (w 0x1a43ecd21000d 0x35bc00348899576 0x224e60680069117 0x2b3244bce83000d))) (q (q (w 0x2fdc003489b8b96 0x173e2e585ce913b 0x1a45cceb9000d 0x6400341db83b6) (w 0x108e21180068033 0x1a45ec901000d 0x1974003445b88b6 0x8ae2e5822a8cbb)) (q (w 0x228a469c5cb1795 0x311c00348a38b96 0x23ae2e58d7891b3 0x75a398c731000d) (w 0x172c4a941d78b96 0x15562aa80069203 0x1a384c709000d 0x172c393492393ba)))) (q (q (q (w 0x1c9e4ce80068b97 0x1a305c60b000d 0x2ae4003492994ea 0x24c64988006925f) (w 0x1a1dac3b5000d 0x2b4c003464b8c96 0x16f62de8006927b 0x1a3dbc7b7000d)) (q (w 0x131400340898112 0x1e2d88006898b 0x248a2d8ca2f122d 0x25b441c81370d82) (w 0x219c3458991136e 0x14844cd46c18f8a 0x146e27c851a8a43 0xcd2290c12d0a41))) (q (q (w 0x45427c83550b1e 0x163e03a8c06866b 0x34cc0e4887104f5 0x254e0978a3705de) (w 0x36c24b9c2a10bc1 0x21844bfc6910a6e 0x1b5c41f498b90be 0x23bc2e3499d9082)) (q (w 0x50c3e849af8fc2 0x15d465a49b390fe 0x277602b8a0893a3 0x210441f8e471039) (w 0x20e43b7883493f7 0x1f340c387e89403 0x2836150815c9413 0x1daa535c4eb0a59)))))))) (q (q (q (q (q (q (w 0x12c42964a758322 0x1e72541c7bb0a06 0x61c0c887d7030a 0x61641287bb1506) (w 0xa1a05dc3890175 0x20944188a838a06 0x6163dd8185103a 0x56406082cf0685)) (q (w 0xd8424581850256 0x62c53581851906 0x122e41284b10f3a 0x2fec207836102b5) (w 0x20a446384c30a12 0x103e24581850256 0x1812245c4f11049 0x122c67f833f867e))) (q (q (w 0x1d2c41888250962 0x1f5c20788230be6 0xd4c1a786b0881f 0x14bc693860503f6) (w 0x12c43f8882719fe 0x1d2c245c18b1062 0x12c427585f30a5a 0x103c40e87d7104a)) (q (w 0x12c4245852c8d63 0x122e2f9874b104a 0x18b41a985b30c29 0xc3c36683b30daa) (w 0x207c3f888270316 0x1d2c30281fb0eb2 0x1d72187c4b10be6 0x15fc36a86c90d6e)))) (q (q (q (w 0x18140fd830f0e02 0x33fc29784ff09f6 0x207c3f888270916 0x1d2c41888250962) (w 0x1a0c3a085f30eb2 0x7ee207881d0fae 0xc3e412818d182d 0x5c41281870fad)) (q (w 0x20a465343b38f76 0x2f4655440f8302 0x28c028840f0917 0x28e1d98181013a) (w 0xecc0c0814f06f1 0x6044148ca7081f 0x32aa04ac095082a 0x424453809906ca))) (q (q (w 0x122c1d981811052 0x60405180950136 0x349c43e40998766 0x139441184f10236) (w 0x20743f788310076 0x29141a58153028e 0x24403587d706f2 0x6041d988250132)) (q (w 0x24401b86b48123 0xecc0c08829012a 0x1ac449740918132 0x1bc01d803702ae) (w 0x604084806b008e 0x292035c0990766 0x1ac0488181081e 0xecc03580bd1956))))) (q (q (q (q (w 0x308417b815e80d7 0x20a419083231956 0x3ec07983b30302 0xecc41488c700a2) (w 0x13c615409180d6 0x55204ac06b0766 0x32ac610809b006e 0xecc0c083210646)) (q (w 0x26604a806b01d6 0xe401b80530119 0x32ac61080a50136 0x2a7405f83231856) (w 0x24404a80990202 0xecc0c0882900d6 0xe4401c805280d7 0x6044148155017e))) (q (q (w 0x2361d98c210766 0x253c05e836504a1 0x8401b83b3011a 0x1ac045808f003e) (w 0x7c61083b28117 0x3a40a6408d80d6 0xecc0c0812102ee 0x23e046808b00d6)) (q (w 0x2a640858cb10629 0x24c1478155100a 0x3bc0748379012e 0x60404787d7018a) (w 0x24603583b3011a 0x23c35884db0955 0x2341d981550122 0x102c21d408f8302)))) (q (q (q (w 0x6404483911216 0xecc5dd808b011e 0x24403580211052 0x13c61583cc8043) (w 0x604414802100a2 0xde2010c0910766 0x60405e80f71956 0x30ac1bc408b8766)) (q (w 0x840af804f0126 0x604035808d0116 0xc3c3be40218766 0xa5c2ef40218042) (w 0x1e7400b8c1c80d7 0x11d464140218042 0x23630686fa8117 0x1ce2047c10b0ea5))) (q (q (w 0x26cc439409180ba 0x2564e988668127 0xbbc05782bf0c4d 0x367c175409985d6) (w 0x287c35340a385da 0x5de32b8314829b 0xafe3e1818710cd 0x18940e5828104cd)) (q (w 0x174217bc1651b92 0x52c56e430f9502 0x1c3423a87668297 0xecc09984e28767) (w 0x22f21d9c4750f62 0x1aa207c475164a 0x1db4199806b8bc6 0x4cc010881d06aa)))))) (q (q (q (q (q (w 0x1d1c3dd892f0216 0x18dc27584751776 0x103c41288ff0e1e 0x8425888211052) (w 0x13ac0108a52882b 0x103c20a84c3104a 0x1cd221dc3ef082b 0x20a4453843b1532)) (q (w 0x1f5a20ac415081e 0x2a6409784410a32 0x150441288db0216 0xecc23a80210e2e) (w 0x2224062840f09d6 0x2644608443b882a 0x168c29885a90cb6 0x21c440e87d70f76))) (q (q (w 0x1374688812f1262 0x31420784eb0042 0x122e23a84151112 0x122e24583f30e69) (w 0x185c3b0895b08bd 0x10ec41084eb0042 0x2eec3dd8355104a 0x1eac1d985410746)) (q (w 0x136e2078829082a 0x177c14b80a7182d 0x209c40e84db0bc6 0x1eec23a881f0fe2) (w 0x15041d188251776 0x20a420a87ab0766 0x2012053c48b081e 0xf4c01d80b504f6)))) (q (q (q (w 0x5c3eb8b3f10e2 0x122c2a08567014e 0xe4c1d984750042 0x105444480c50f56) (w 0x2092053c43b1042 0x12c441180b595ea 0x115c3be43b38042 0x1b340c281fb0352)) (q (w 0x105601084b1104a 0x6740bc84a109c1 0x13ac20a812514a2 0x61401084b10a5a) (w 0xaca0c2c3b3104a 0xece1a18159059e 0x183a20ac4eb0e91 0x179c015443b8542))) (q (q (w 0x71c05e8caf02ae 0x21fa245c033044e 0x16ac4bf44db8d46 0x13860e4856a89bb) (w 0x14660e282b10e4d 0x15a442e83930219 0x154c2a88883178a 0x1b24362835a821b)) (q (w 0x2be41eb81110486 0x2b5c0f78c3b08c2 0x38442328521021a 0xe0c5ae85f10bde) (w 0x151c43584f1070e 0x1cbc4478327109a 0x1a4437585f30eb2 0x7140e181bf0b56))))) (q (q (q (w 0x15445ae882e821b 0x17cc3ac888f0aae 0x34346b483448487 0x140c3e483610256) (w 0x1a2c53c824309d6 0xabc17542438b56 0x118457c8297175a 0x17bc393857503a6)) (q (w 0x2efc1c38b5d1ace 0x21ac08684f102ea 0x151c2a885ab0486 0x20a442687fb0aa6) (w 0x7140e181bf004e 0x17cc3ac872f111e 0x221a086c61b0d5e 0x1742086c10d1982))) (w 0xa845e2853710a6 0x1d0441e88290a32 0x9c0e1810d0d06 0xdfc1bf038a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,1805979736741134342),(3,8671010171515831754866),(10,827030392408090240864179445777),(11,12215115830),(12,121510666289266),(13,120407261962385),(14,1010189298781438891347935494169),(16,12214255649),(17,7822356348136871690385),(19,183),(20,111611168940177),(22,932356183070220359),(34,10551947470165627813902),(41,507612242114560930430376452250),(42,10551893420373096783894),(53,115456573587507),(67,100953386305333496042348558),(68,117108257243250),(69,990912327095394418),(70,526981086296277024),(71,698121168188039223),(72,3800277003555106447377),(73,12766128769495737188411),(74,981870487116668955),(76,421969577253844349444863903249165602570274),(79,515043206896254627164032450700),(81,767611684168065468537604784168),(83,120408737988662),(84,16617236411973846406574652797659193350),(85,13892837529),(90,819705165866516512),(92,15772278959),(93,14564303000),(97,534854176828936409132123234440),(100,8633567165039774171176),(104,14462490561363849658374),(105,12550791329),(107,517249304646292125588873889388710750126114),(112,8634112156672665083962),(113,708167594758010030823435526176),(122,990911227651121309),(130,1026941125456887965),(134,15369461857),(143,222849156487367541195838472198),(145,1058466322848465041),(154,544759510679549847462653173908),(156,14020070494798304485403),(157,120406724059160),(158,8634112154473641828406),(160,29319808793396580555415574),(161,12765583798204147130397),(162,287),(165,1040440376714461232),(166,69823878815972524104794286),(174,481917599077490714),(180,1288047087694594070),(181,1288047087694594062),(182,1288047087694561294),(183,1288046537603203086),(184,113808983597131),(186,1425454),(187,34758794277445106609111062),(190,702645114484563992),(193,8670987631525717426336),(194,119309226369078),(196,126034722989373092901904415),(201,702645114417979425),(204,114861309292490270379434082),(205,10671595665),(207,87421443252366),(214,129204428857489),(220,14905419600110310195234),(223,125907973791841),(230,111612242813070),(235,119861331779699),(236,10847144907794660253702),(237,120408335835250),(238,129207784661167),(241,544994385294229583),(243,1277980),(247,50583642456090),(249,3948040130970779901969),(253,8006706671093661196342),(254,86446239720617418101612566),(259,12416573609),(262,111229809129357253850964016),(271,8634058098081557733406),(272,1342130966160048171),(273,1819512527466627115),(276,71032878224385271357874344),(277,113257550340174),(290,34760639186070445586989094),(291,124523344187269095199424524),(294,1058470170803470504),(295,932347938948333688),(296,56825306493165181198278796),(297,5973368855),(299,116006262300722),(311,55616786528941771532173456),(323,544998783004925981),(325,62871558931738411075223692),(334,11585073224685896048666),(338,1058425086799519825),(339,34456821090472030252523526),(340,14093590551),(341,100617462112370),(342,102816485367922),(345,100067639189619),(346,111227005039597267378749457),(347,102266796662899),(350,747786512751789650465547075598),(351,981870486713802783),(353,1612398076126617698),(355,63140763971218915807341201539184787522),(356,127243722429311588778786836),(360,124259512262770),(361,102816753819802),(364,544757394026217246045731201164),(366,66194592298162647231897633),(368,702640713217220636),(377,203417369329699),(378,8671005667914660831374),(379,411077715929216198275269310286772478140439),(380,20106926443378203726623747036353585186),(381,8486204891529866879067),(382,13208337187767570735142),(383,4464630029826598035485),(384,57179906629649),(391,7505368049962024103468111245991975),(392,981868287825231904),(393,120960977576123),(394,17044175241230),(395,127008761389254),(396,842269898684211353),(397,94908277736063161128828978),(398,1666447868724928562),(399,13577348630436500594705),(410,114860719424477891580616733),(414,851283145722814619),(415,113643491678321765337759832),(440,8707854096425366560916),(442,11585073224686030266394),(443,13909362977973501091862),(449,7181402172),(450,4462667441651053929332178511077516),(451,7785504860),(458,36574249208843640758485018),(460,123615100291544634567647238),(462,1468216364308684806),(463,66527433523256),(467,126457931743382),(469,202317387866183),(472,1585320401054597152),(473,544750443698991235197847158899),(474,102816485163122),(476,14027440272),(477,409868250168680467),(478,1035946675645587662),(479,684626861913022488),(480,12550774941),(482,1360112928807968785),(484,534853270134576201759936684176),(485,1058459723429658766),(486,564567458592767445992035500180),(487,15637545097),(490,767553956373754371656273543182),(493,1486237360491970635),(494,1486246156383649867),(495,1486246157188956235),(497,1058459725644046478),(499,8670987648569556943002),(506,1053963823470985419),(508,15052993570294656000066),(510,129207784415402),(511,1585320401323098144),(514,481928594797748241),(515,1855536377958367264),(519,14765744242),(522,106393626514793042782461984),(525,1819518574713471015),(529,120960977641586),(531,1504246261309063238),(532,12322785372643846045710),(533,1504246261309063182),(534,1504246261309030414),(535,1504245711217672206),(536,129207382007967),(537,542281209391555010140188172302),(538,113812742340767),(541,6369444191570174390306302847287351),(546,113812742430862),(548,53331682918429),(553,20106703336868634291022364547228123153),(557,69823878784449526273507442),(558,1032471312572710473855421112346),(559,1585320401323024416),(560,1657391190574424112),(564,1058448728514699406),(565,1522266157712302098),(566,61146942259951145649687419750562758690),(568,14295916658),(569,777497073694674804761036185626),(570,14698569842),(571,119860996235379),(578,53331615809565),(579,66528171876412),(580,960671695881713977011655163933),(581,2542581714749334379365713948998683276067676304),(583,1035941726299537583),(586,927820696128839695),(587,3579064710502268796942),(590,1058470167984726170),(591,1026940026213752974),(596,711617125005131806),(602,1630361895557357613),(603,2454419176951112886146214660423705),(605,264949393987797704905180069919),(607,7261850416460390495037289012781098),(610,121510330515570),(612,4464630029826665177143),(614,103916399476766),(616,1558296054712647754),(617,1558296054712647706),(618,1558296054712582170),(619,1558295504352788506),(620,14020579458185006104636),(621,14630715485),(622,63229100089386),(623,481935193277063238),(624,127558852821031),(627,986403780672307293),(630,117269494288334069109948482),(635,7785373773),(638,123314123386407213708361757),(640,927828391167139870),(642,1585320401323032608),(647,1585320401323098192),(648,1585320401054203921),(649,1067450430144184464),(650,63778184716348),(651,12987052816778924777545),(652,125906565120114),(653,481935193209544730),(654,12765561280206010277919),(655,355801964828901393),(656,12550791327),(658,299616249703341565779235848225),(661,17594266599438),(662,53332488683552),(663,66528171720760),(664,10551803340134145040406),(665,981886979858473018),(668,194620672491619),(669,194621209362531),(670,194621209395299),(671,129208120270962),(672,15705358563),(673,15436898419),(674,15705333875),(682,8634062612682207576178),(685,86871620321313),(686,7261360160768999016160686343028808),(690,103366643826845),(694,1878067572785168434),(696,15638003893),(702,36573806509514314957979673),(705,69823436013043914066174088),(706,15638249672),(707,70730204155715732374290479),(708,32438948700186),(710,1040456872140914830),(711,1058472368484507807),(715,58830449360938),(716,534846318737317434148089176200),(719,3772810454139510841060427502469138),(722,1058470169796755610),(727,1711431637256331309),(728,747786513489713456615900176422),(731,708167596529302768272017711126),(732,15906717868),(733,15906472108),(734,8154406740417702183026),(741,1040445324517294195),(743,981870488392040508),(747,102816283861146),(748,124808731189362),(749,134155586912370),(750,134155586650226),(751,134154512908402),(752,30790016974870),(755,14832845001),(758,1666395090622799925),(761,413),(762,8412701701392563765405),(763,16443408499),(764,111834198644026181065531442),(765,16443408564),(772,1058470171944501402),(773,60152252585690010455801581391065767966),(776,1058472919313989746),(781,432),(782,1751936541212688390),(783,2170465435548038798584885272657951),(784,1769950939722170374),(785,1787965338231652358),(786,14315123789751604543522),(788,1823994135250616326),(789,1842008533760098310),(790,15089887040847405711394),(791,950373334385942679),(792,837748699420827695),(793,129204361674894),(794,3514655),(795,3547451),(796,1053962173397336106),(797,91277847448039477437923375),(798,113810192195741),(799,10671595673),(800,264946977058585738679398121486),(801,86871083253793),(804,8670996655769617293516),(805,102816485294194),(806,463901001343385614),(807,8486322008206566809616),(808,3514649),(809,111229661591446105174171672),(810,116562326651030),(811,34758794277445106273533967),(812,1040455772629549103),(814,62678270173213),(815,52174227238944534428444760434744295430),(816,3547423),(818,66528238829624),(819,303),(820,15052993577441951236128),(821,2914833287466285522969),(822,86441553765684210439544854),(823,2454453842597533747582325095989266),(824,12550660253),(825,7600761203479599087704),(828,3350823),(829,14499591248083033849922),(830,3186987),(833,420),(834,3187043),(835,3187015),(836,3219787),(837,416),(838,428),(839,15638249622),(840,424),(841,124256894992498),(842,3837283081693209870350),(843,120408268603551),(844,100957333674368742474727496),(845,129207784399023),(846,32438948806682),(847,14352080331592878678034),(848,14315123807345938333762),(849,119854821285981),(850,127007485706315),(851,1040455772025569454),(852,66527366414392),(853,837753099749113888),(854,10067058759),(855,3547447),(857,8634058077190903947278),(858,37887237359087562859652910133361606792),(860,17594266632214),(861,355810211233259546),(862,8412544056711290527897),(863,436899197002973213),(864,119859250954336),(865,247606446115881701997610811420),(867,8523350638987691802726),(868,14942313105852063088706),(869,1932097572630626384),(870,53332220182560),(871,97318524092432),(872,7181500496),(873,1414180314733232157),(874,15052993570294320398402),(875,517972787932479526),(877,1837511533753065478),(878,63779392733266),(879,66526963736655),(880,7181303856),(883,3383631),(884,1035946675645563080),(885,3481935),(886,3514703),(888,4464575989929402900497),(891,3383643),(892,1292583126337929242),(893,53332488618016),(894,3514715),(896,66528238952536),(899,102816485294234),(900,120407194779762),(901,1058466873409683661),(902,124259646742642),(904,711647914014982158),(907,127008090243279),(908,247723820377620494),(909,32989308600346),(910,1612380482799722594),(911,13893181590),(912,1585355589788901406),(913,1062978720179241074),(914,129207784661199),(916,58829174079505),(917,7181451306),(918,481918149437308975),(920,126037084249175721389563930),(921,711652310518538270),(922,120410080493682),(923,26391433527334),(924,463901001410535438),(925,247607957310063223078939590662),(926,13208413748962376736809),(927,3416435),(928,3449203),(929,436899196801646618),(930,1035927976296177703),(931,1026942225639629000),(932,106393072869272050417238048),(934,1414162722278776874),(935,12987435652984156684320),(936,990879889623326868),(937,517946946456313882),(938,70124671235663605653512337),(939,30226244894692669781499910),(941,1040456873416392902),(943,544992186270941263),(945,708167595791243854139286085654),(946,1612355193965133894),(947,124259042738290),(948,106393515834328600525152288),(949,53332219789341),(951,53332220174368),(952,66527366348848),(957,409860003831472150),(961,65894057939203570828705870),(965,12322906976431257542670),(968,981903480251269235),(973,1062978720179503218),(976,1040451375187173491),(981,120411020378226),(984,1017933924792713330),(987,69823436008539760924442726),(988,11745353885),(991,1053900593431257113),(995,819743653538562105),(999,842273197286178931),(1002,810742502202245148),(1010,1035930179346415677),(1013,6936818046562150334579),(1015,103916332564659),(1024,124257230536818),(1027,129206576603281),(1029,8744783628215493673102),(1030,371),(1031,10551893412126692392977),(1032,792727004046802990),(1033,11437499272096353927190),(1034,12323397862743259406350),(1035,8117288054694580748433),(1036,648584874647511056),(1037,12322785372643577421855),(1047,134155586986098),(1057,15368888435),(1065,810742502201925747),(1073,1017928976990388338),(1080,14698242162),(1086,6567554351181762887706),(1092,120411019985010),(1093,1026941121899708530),(1094,12986944727088460570656),(1097,1058472919582457970),(1099,1058472919582482546),(1101,127008761307251),(1102,1040445325389774962),(1103,95667176079409),(1104,1504255607157899334),(1105,914333540908695667),(1106,196819561537571),(1107,125359158403281),(1108,113813011112078),(1109,14497235015),(1110,10551749296938616569873),(1111,10551803340134145040398),(1112,1040455772629549230),(1113,53328461668369),(1114,15435898976),(1115,126454038577241),(1116,8670956114024571551858),(1117,1026942225236975816),(1118,120960977551474),(1119,3449209),(1120,837722313356206107),(1121,29319698112917294823981070),(1122,29319698108421941600968726),(1123,125358889861273),(1124,747786514375157185341655736334),(1125,1693419988130259032),(1126,8486484160886587252763),(1127,63779392733234),(1128,125357010518173),(1129,6936818044912748806259),(1130,369),(1131,63779392602162),(1132,1058473471284396146),(1134,1585320401255989280),(1135,10738720918),(1136,102815746990234),(1137,12550791341),(1138,86444136643141245315014673),(1139,30239925518358),(1140,7785513020),(1141,16443449459),(1142,1035907085978312785),(1143,711647912471961630),(1144,7785504828),(1145,8486322025807343861928),(1146,3481959),(1147,1585320401255915552),(1148,1630431714076123171),(1149,1058466873409683663),(1150,1585320401322639377),(1151,1585320401054588960),(1152,8634112117639264075814),(1153,12765583798203610259485),(1154,8412692695292820635790),(1155,779210707002671252),(1156,335),(1157,1026937277300465809),(1158,321265106610177820609422879338280969666696),(1159,1058448728514674830),(1160,11142297321521979711530),(1161,3947963552182848315406),(1162,53332421509152),(1163,91282533294879697443012622),(1164,8670739917045080899614),(1165,66528171884636),(1166,517946396431958042),(1167,10551947470165694996494),(1168,684626312023171088),(1169,981886983818068064),(1170,981863890114289745),(1171,11142315338119512449038),(1172,129207382007922),(1173,995409330659524750),(1174,129207784562863),(1175,995408780903792754),(1176,129207314391154),(1177,1711434386102509621),(1178,1657391190573965353),(1179,14027399318),(1180,8043618185727237677083),(1181,1058471271926030543),(1182,8671010171516301705330),(1183,129758144102575),(1184,842274297200484505),(1185,10551974489564368805902),(1186,102266998014131),(1187,65289410557456870878118033),(1188,7674638252319962136712),(1189,125356742115481),(1190,10551974491763392094230),(1192,87971601784974),(1193,767589019502636247593152610359),(1194,932341340871843994),(1195,981871590386171934),(1196,58830382293040),(1197,3514721),(1198,1035914785915191329),(1199,10671571097),(1200,1053968764360220768),(1201,129207784521915),(1202,3449143),(1203,111229809408600771780157470),(1204,29319845736440270149648410),(1205,12987052816778052313120),(1206,3416379),(1207,119857371389982),(1208,129758144340138),(1209,517946396499173398),(1210,3984965147614729855008),(1211,127007553347786),(1212,13825605713),(1213,981871585554333726),(1214,3481903),(1215,517973337956999210),(1216,87971601793169),(1217,1585320401255530513),(1218,3652689537967054798854),(1219,10671562894),(1220,409860003831472142),(1221,70730646877534465519370282),(1222,3547439),(1223,30225285546890752019488808),(1224,3416445),(1225,113812004143263),(1226,125356406612143),(1227,932341891634380959),(1228,8523422702080093708430),(1229,96218006151322),(1230,70730646787462470421659686),(1231,129206576603295),(1232,120409073991837),(1233,12617998514),(1234,199025228603490),(1235,7637861873707786657934),(1236,8412701700842472407194),(1237,113811198828689),(1238,1062978718233223343),(1239,13577515286163439878174),(1240,8634004020802041372698),(1242,113810125013137),(1243,3416411),(1244,114363102470286),(1245,711621520836927503),(1246,103365435662481),(1247,14832607381),(1248,13960339654),(1249,8412701699742960402574),(1250,32040223802814887383883816),(1251,1612355193964904486),(1252,986399382424469655),(1253,8633787858466026315806),(1254,85772108242972),(1255,68915302635643861933957269),(1256,13208413755560050876454),(1258,1035927981598662798),(1259,66196252509633430609363084),(1260,981870487116439579),(1261,91280319496413281815748646),(1262,113812741693455),(1263,111229661888683680580976687),(1264,977394931881607310),(1265,3481969),(1266,1026941125591105679),(1267,14631010397),(1268,129206173802669),(1269,15906513068),(1270,14295900304),(1271,711654513232322591),(1272,129207784538284),(1273,8043600154838469697559),(1274,101717040799896),(1275,1058466322915647630),(1276,792727553399988360),(1277,7261682063565781206096727329161263),(1278,8486484158686758821927),(1279,711652310451150898),(1280,927843783725760544),(1281,1616823056242884630),(1282,1612398074918617126),(1283,981886983817895994),(1284,8633787881006215995425),(1285,8117414157133615947924),(1286,4243233054552609906714),(1287,247607957310063223079140941863),(1288,544999332492271641),(1289,127558852665510),(1290,2170465435547780508135207559380998),(1291,6862832853051513225232),(1292,13872496542762679066649),(1293,86869271273502),(1294,11142315338119445266446),(1296,355810211233259542),(1297,1040455770481967273),(1298,13651113095330943262770),(1299,1666398390298755122),(1300,1058448728716075162),(1301,129207784546474),(1302,8043708259925788049435),(1303,927828394320977935),(1304,7890565457472423925014783756255249),(1305,1035927981665935533),(1306,11437445227251558113302),(1307,87421510336535),(1308,13208332681418425950255),(1309,819742003801358386),(1310,6715299442752342974490),(1311,1711431637323751453),(1312,6287829247410390991799128628051974),(1313,13872987458213014601758),(1314,842274297200484497),(1315,15772434587),(1316,725166957623975991),(1317,1058466322848465038),(1318,15772434575),(1319,16443449524),(1320,120407194837134),(1322,6826015962937036996744),(1323,96218408771726),(1324,113810125045905),(1325,12323352861931358208014),(1326,15704367200),(1327,13651108582383788974135),(1328,927828391099752463),(1329,122105529653225754527596578),(1330,981897974974750798),(1331,13577857593819712462896),(1332,10671595662),(1334,3481963),(1335,32644945066126123295170586),(1336,842269349196808334),(1337,96218677321870),(1338,53332219764761),(1339,1010265461218782103974638534688),(1340,3416427),(1341,12550791313),(1342,62871706577752443885592712),(1343,15638012054),(1345,544998783340470301),(1346,711654513232322590),(1347,10671571089),(1348,119305132638264),(1349,7416487435123968778406),(1350,1396207697464320022),(1351,208914390679612),(1353,202317320814640),(1354,3449191),(1355,127007486197902),(1356,13960339611),(1357,96768768606367),(1359,103366643761295),(1360,128658095792295),(1362,14094508182),(1363,120410617782426),(1364,10551947470165694996502),(1365,7600896314770914394139),(1366,118761350357193),(1367,8043618172539943247899),(1368,102815948423322),(1369,1504255607157899278),(1370,702645112874147868),(1371,113812742299790),(1374,1558361475721683018),(1376,1058466322915647686),(1377,6715398548333900587023),(1378,1612345298024603689),(1379,247607957346974727824092749850),(1380,129207784677578),(1383,129206509420719),(1384,129208120107183),(1386,481935743771099215),(1387,53332421525578),(1388,436897547668365329),(1389,127007620407462),(1390,6979977264),(1391,14765744338),(1392,199018786078794),(1394,1558298803491651610),(1395,1058470171944542412),(1396,120409074057373),(1398,78617229123606),(1400,127007687565462),(1402,53332421574688),(1404,1657384043413250121),(1406,1058472916629209118),(1408,129206509420689),(1409,1657384043480358991),(1410,3948017595378309505050),(1416,113810125045910),(1423,19949416053143706691321862),(1424,114363102314671),(1425,1058470171944542317),(1432,114363102445713),(1434,53332488683599),(1435,1558295504352436253),(1439,120410617757883),(1443,87971601694743),(1444,32946327961798488759795746),(1446,14496194583),(1447,32040223946947669793529928),(1448,1765467133854670854),(1450,118761349963929),(1451,851274898848587872),(1454,1711434386572664924),(1455,13873608934620693921833),(1456,129207382007995),(1457,127008090169494),(1461,1612413468148555814),(1463,127558852616358),(1465,120960977158287),(1467,120960977182795),(1470,127007485853855),(1471,222108463186019),(1472,120960977551517),(1473,1026924630433398941),(1476,129207382007965),(1477,1630361895557636173),(1481,127008090218646),(1483,127008760987814),(1484,1711434386572542012),(1485,16443408573),(1486,14094483479),(1490,103366643761309),(1491,129205234262173),(1493,129205167038618),(1494,202317119627341),(1501,1026942225773822109),(1503,8560329705972183711912),(1504,11437499272096421175334),(1506,15369625702),(1512,113813011087535),(1513,65288783422205408773849233),(1518,53199119357155448965939336),(1520,86871888756769),(1521,127558852821199),(1522,932333094467485841),(1523,1711471770370728028),(1526,36574027906474746008993826),(1528,837768498281513018),(1529,127007553347782),(1530,15503851727),(1533,8412701696994047139994),(1534,1414162721943052317),(1538,1035927981598785678),(1541,124807925784691),(1543,96218408689806),(1544,1711427238203187229),(1545,193138595101796551330933891078),(1547,12214255646),(1549,96768768688283),(1555,1040428282691272873),(1558,1035907085977919535),(1560,711654512695975969),(1561,114363102478481),(1564,465521978694990563564387024926),(1565,810742502202261534),(1568,36574286205935472542711858),(1573,87421577068602),(1574,702645111263797276),(1575,981868288160776281),(1576,837753100084912186),(1581,15975362285431414972430),(1582,986391685037899935),(1584,119857237205085),(1592,128653464543262),(1594,972892980448051352),(1595,102816149790865),(1603,13355929156955920621615),(1604,981871586695684126),(1609,11812593830),(1611,86871619870750),(1614,851272699154243614),(1615,1040455770481934478),(1617,115459191160925),(1618,65288783417701809146478736),(1620,927841585306673206),(1623,65288783476248604570755208),(1624,7600878300365559554063),(1626,13208386729564038815782),(1627,8670996655768945770638),(1631,96768767614991),(1634,11812593819),(1635,13960339627),(1636,87971601817742),(1637,96218006151325),(1641,129207784276138),(1643,128658296356969),(1644,98967590600824),(1646,1040418382992457758),(1648,1058449279075877039),(1656,725166411156275228),(1660,124806650757288),(1663,100063410806838),(1665,111613048217770),(1667,1693419988130259000),(1669,123615100178952994213257234),(1672,129207314825403),(1677,129207784317098),(1678,711647909250457630),(1682,1612355193965133862),(1683,66528171753532),(1685,127005338452137),(1689,11437499272096421175318),(1691,120410617364623),(1692,810742502202212376),(1697,8486430115490425069607),(1699,29319808793396580488232977),(1700,981897975645864011),(1702,96768768655403),(1704,8633913996085943459883),(1707,711654509138894875),(1714,98967590600800),(1725,539805937133561809179447034001),(1735,14942313113000029519938),(1736,15052993577442286829634),(1738,747805852612901954708832616486),(1745,123617129618052973334986786),(1747,114861530212022954393804848),(1749,129204428857486),(1751,101166882226237),(1754,113811266068650),(1756,30830265051111517839310854),(1763,2028481148842970340620963707944994),(1764,14351864157160289329175),(1765,1103483075923673248),(1766,11437526291494759424041),(1767,6288294709540321106910483858055195),(1768,117570471193471488694116358),(1774,262474119626695491017844785186),(1776,549957784193497929607120731413282958934050),(1779,129206173704365),(1784,86441553765684210439553055),(1793,1711431636585504828),(1794,1058458625931321514),(1795,113259362132049),(1801,981863890114289680),(1804,206716307021912),(1808,66497856833787026402918545),(1809,53198971783200660266270860),(1818,574473698252265859756737241224),(1819,128656685768782),(1820,539769061058762446553242501160),(1821,1053962166686457949),(1822,63173938086708093874684044),(1826,6862891410292029530143),(1827,108203104088588605979025455),(1829,101166680875153),(1830,13872987473606244515896),(1833,1040455770951762088),(1835,6862837367096501084191),(1838,7600896314764337471503),(1840,927820693310414895),(1850,711654513232846881),(1854,981886981401468955),(1855,981883686357368922),(1858,85769960824925),(1859,927827291655610446),(1865,91281943089141334170525734),(1867,53332421574735),(1869,8043465042452072341537),(1872,14020579451587936239676),(1880,981888633891168346),(1890,8154384211972057055372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24cc2bf85af1b8d 0x151c447884303c6 0x7e43ac884d0ff6 0x6fc42e8b0312b2) (w 0x146441e85f30e5e 0x6fe2d58027021a 0x1d64303830b01ad 0x15d4380891b0e96)) (q (w 0x21343fd8bc50be6 0x1464421888f1052 0x21ac2788027021a 0xe3c0df888715ce) (w 0xbe429741bf8aa2 0x20a442687fb0a8e 0x43428c8843111e 0x70e0df885d004e))) (q (q (w 0xc1c3018b491605 0x1b7c414884d0ff6 0x17cc397874b16be 0x9c08685191086) (w 0x12e40df885d0896 0x220a0dfc88f0386 0x6fc6838bc109c2 0x17cc30d874b0d5e)) (q (w 0x20f428c888f1086 0x20a42a98551021a 0x242086c877004e 0x242c59840918506) (w 0x1bc4858438837f 0x71608d86f88387 0x1eda121c05d0a55 0xabe2ac85cb15b6)))) (q (q (q (w 0x55a0e2c1c51551 0x20e217cc035007e 0x70a0e2c867038a 0x69440b41c3821a) (w 0x1e34723878e86b7 0x115c3f0438f8efa 0xf5e3f487770da2 0x43423884a5037d)) (q (w 0x3474022863089c3 0x14ac0c68784808b 0x18d42e38d1d008a 0xd1c2f9868d0e5e) (w 0x27ac2d185a913d2 0x168c2ec81750882 0x1e401b8039086e 0xd1e02b83f1149a))) (q (q (w 0x1466568853f0d4d 0x22d43a2889f0d29 0x5d44e08441068e 0x146427080c500f2) (w 0xd1e02b8027094a 0x12941a383f1087d 0x20dc51886a0868f 0x13fc42487f710d2)) (q (w 0x1204709863509e2 0x138637d868d0d9a 0x55a28cc02701b5 0x2abc2694547834e) (w 0x2bb421e455193ce 0x155e3c889ed0aa7 0xfc421b84411229 0x155e2ab87e10fbe))))) (q (q (q (q (w 0x10fc01b802f0a8d 0x14642ab8be107e2 0x1e442468491018a 0x2c0425084a5068e) (w 0x6ec4f54347894a 0x150c2d18adb03ca 0x24ec567803913ca 0x4345608a4b07da)) (q (w 0x1294013834708ea 0xad615a87e6868f 0x1e4a28cc7770fc2 0x2a54048878f13a2) (w 0x90a2abc1d30d06 0x90e3c68879031a 0x155c0108ac30a55 0x17cc39785190486))) (q (q (w 0x70c5e881751162 0x11bc2528027018a 0x14661a384750a8a 0x14622abc7bf0f5d) (w 0x32241c3451987de 0x9ea2b5c7e90ad3 0x74c0ba85cb888a 0x180e14b82f10392)) (q (w 0xd1c28c856b0fc1 0x31430185dc8ad7 0x12942b585e30fae 0x1f9c30d86af0a82) (w 0x1ce22b5c347004e 0x1e403781751a3a 0x27443f6460380ae 0x1f64247817503a6)))) (q (q (q (w 0x15ac4e585d50542 0x2a543f484650c06 0x1f5c3f386830e82 0x1a7a2b5c347004e) (w 0x2cc27682bb065e 0x135c26882ef05e2 0x186c2cb86fd0d5e 0xf1c5f185350d1a)) (q (w 0x1b1c0e483d30752 0x1f8c23282af152e 0x15643ef87e10fb6 0x199c13342af88e2) (w 0x34740a581750392 0xabc02b807902ea 0x146406284711216 0xd1c3f480270fae))) (q (q (w 0x12942508bf30882 0x226a0a5c10d0ad6 0x15ac0a582af8a8a 0x1114602414b868e) (w 0x180e45881ea8ad7 0x104301828f1b69 0x27044f6806f087e 0x1e441a38545004e)) (q (w 0x180e28c84a1094a 0x7f22e5c0790b95 0x10fa1adc76306b6 0x183e0ab82f9005e) (w 0x5bc2698657140d 0x843078aaf057e 0x2ada0b7c35b0302 0x1bf40b7835b806e)))))) (q (q (q (q (q (w 0x172c0ba868d0c6a 0x52c23280c501b6 0x12943c8848d0922 0x9c30185190942) (w 0x134e093860e82df 0x134c15f8b3703cd 0x134e34686fd0302 0x1ae408580410f9d)) (q (w 0x134c2958057087e 0x1e44248848d02de 0x12840138465018a 0x5be0a58519094a) (w 0x18c3c0864f1481 0x123c0ba8ac300ba 0x1ae429586af064e 0x4340df44918c36))) (q (q (w 0x134e2ec8348837f 0x1edc02083c717c6 0x10fe5f98559087e 0x1e401c84d31161) (w 0x6fc248835b087e 0x11c40a584a1018a 0x6fe01384a502de 0x22ea1adc0390889)) (q (w 0x70c02381a50516 0x696086890b00de 0x5d221fc0c50aa5 0x18d402b87630ad6) (w 0x712248c68d0a56 0x1b1c1e983a909c2 0x1564232807917a2 0x11c4220890b0922)))) (q (q (q (w 0x5143b141c5821a 0x10fc48581c502ea 0x52c28c80c5037e 0x9c252816f08e2) (w 0x12ec3c74145821a 0x1dfc3c087890ef2 0x21ec4898838837f 0x6fc0c6805d0506)) (q (w 0x36d405e8994838b 0x1e45e8844505f2 0x7140ba42f9821a 0x11044858be105f2) (w 0x5bc238814b068e 0x840c080db094a 0x7160868027028a 0xf9401a828b0721))) (q (q (w 0x2702145c06f0386 0x14320e2c4a5038a 0x6960e181a507ca 0x1e1217cc3e50a15) (w 0x20e21d4c77f0a3a 0x174141887b124e 0x1bf44c683a9031a 0x2f440ba868d0c36)) (q (w 0x71427581a505f2 0x52c1a3851908ca 0x36c252816f08e2 0x23820a5c145004e) (w 0x6965f0812706b6 0x716086890b0515 0x6040e281a50295 0x129401380db028a))))) (q (q (q (q (w 0x10d20a2c16f08e2 0x3640a2414b894a 0x24e049884481b3 0x135a0b7ca190ca5) (w 0x219c3e28839022a 0x4540b78092822b 0x15042ee83490bc6 0x1a0c45f868d0dfa)) (q (w 0x1342049c5f30e5e 0x27f43a281d305f6 0x1bf4049829705e2 0x24e34189650d1a) (w 0x208c3dd84f311f9 0x24c0b7c8250efa 0x3014346817512b6 0x1bec37e81148127))) (q (q (w 0xdbc4f383450d1a 0x6740498bf50882 0xfc020817b0346 0x36423280c500ee) (w 0x1284252879107a6 0x2702049c14507de 0xfc0bd81a313da 0x12940a2809300ee)) (q (w 0x24e0a280d507e2 0x21e441c82830c75 0x2634412887b0f0e 0x18ba06cc61b0df6) (w 0x52a049c1450126 0x24e0a280930302 0x267413188131aa1 0x34743f387d703a6)))) (q (q (q (w 0x24436b878e822b 0x90c3b1802103a6 0x25943468635022a 0x45630d898d0d06) (w 0x1fac15983c9198d 0x36c0d389a3068a 0x4520a2c361024e 0x1c5c06281451156)) (q (w 0x1dc53441158126 0x208a08ac1150297 0xa843eb80210ef6 0x324c0e4899d0662) (w 0x56c245834b051a 0x1114495894b0726 0x8540198041044e 0x36c60289d5034e))) (q (q (w 0x5d43dc8079028a 0x31430d8637022a 0x45608680930e2e 0x324c04d82030d79) (w 0x252c01981a7051e 0x218a0d2c10d044e 0x8d42a081a5022a 0x9c38b848f180a)) (q (w 0x241208ac0790126 0x69608684a30982 0x10445485f50229 0x1e40d28717180a) (w 0x4560868093004e 0x17d41d084c3094d 0x24c5564263821a 0xbe604984a68517))))))) (q (q (q (q (q (q (w 0x9c2a385bd02a9 0x351c3c642fb834e 0x1f9c43c886d107e 0xd6e72b8838868f) (w 0x840e982f10542 0x1a3431a82430ec6 0x204a121c68312ca 0x1f9c3eb87d903a6)) (q (w 0x90e34189650486 0x21b441f811b02ed 0x21121b7c7e71056 0x74c17882a1138e) (w 0x20743bd87d68793 0xdbc1e480211046 0x9c3418a9512ca 0xd144e7825086df))) (q (q (w 0x26f43f58379008e 0xdbc1b08145024e 0xe4c0ba81a7018a 0x24c1318717022a) (w 0x516086802701b6 0x176c3b3849902b5 0x2e9c1a285410066 0x177a128c361024e)) (q (w 0x3a405e85fb0b32 0xdbe0ad81550936 0x12c019802f0795 0x118c0778bdc8793) (w 0x6ec6f38e050d7a 0xdc54c803d0796 0x71a21fc10d034e 0xdac1b680e90426)))) (q (q (q (w 0xdbc17d836513d2 0x218c2a083c9087e 0x7ac0d3858504a2 0x9c14581150e2e) (w 0xbea128c10d0126 0x177c1b285fb017e 0x2072145c0270fde 0x8441288230282)) (q (w 0x51412841418fae 0x94601380db05f2 0x23844318145094d 0xfc42a08041007e) (w 0x9c049871704a2 0x25dc12185bc828b 0x5542a386b506c2 0x98c0ba81a7004e))) (q (q (w 0x946086804d07ca 0x70c12880370349 0x3c446384c107ca 0x51425180ed01e6) (w 0x36c0628093022a 0x177a08ac10d004e 0x6409a87ef1736 0x2e0c09a4145804e)) (q (w 0x27404d84110526 0x4a401b804d1c96 0x16e20e1c10d024e 0x94609a841d06ce) (w 0x143c52e891b10fd 0x256c2d3825109d6 0x25e41dc85430d1a 0x25c42a2831684c7))))) (q (q (q (q (w 0x1f6217cc03d082e 0xf265178753062a 0xf240ba81df0c65 0xd941b383fd19f2) (w 0xbe409a82510696 0x9c0a281fb04c6 0xdc085804d0962 0x49c01e8129007e)) (q (w 0x13040d381c30772 0x219a0a2c10d118e 0x2634132850f008a 0x186c10a863512b6) (w 0x1f451780430d1a 0x18e20e1c97902ea 0x98c4ad82150a1e 0x24fc2a283170d1a))) (q (q (w 0x12c44bc81c3051a 0x130c3a3801909d6 0xd844eb8547082e 0x5541b28367038e) (w 0x434463804d034e 0x70c14989488387 0x1ad41b28367038e 0x231c026814502aa)) (q (w 0x128407680f301e2 0x36c0d380c50946 0x3b60868115004e 0x1a3451686ed0859) (w 0x5d2078ca2f0792 0x129c1c980f11926 0x8244bc814101e7 0x11dc084801f0406)))) (q (q (q (w 0xd9c00c894b038e 0x151c1a5836506c2 0xe3402689d702aa 0x51608681a7004e) (w 0xcc01782431021 0x1294246856f0a8e 0x31407980c5004e 0x2974216878281e7)) (q (w 0x28bc34688e90dda 0x178c1c9827502ea 0x129c29f8033005e 0x218c17d85df0dd2) (w 0xe440a080f308e2 0x3b408a80c5028a 0x3ce086802701b6 0x3cc2378bbb15bd))) (q (q (w 0xde4158834b12f2 0x80c10483911282 0x6f4012801f0422 0x4540768145034e) (w 0x9c06d80ef018a 0x43446840f3821a 0xadc2fb82de828b 0x11dc00c41c38f56)) (q (w 0x9c3e781c283f7 0xf0c01a892f0bce 0x5640aa802b0716 0xcc0e38047034e) (w 0x3cc0a281550096 0x9c06d81a701de 0xce08680ed022a 0xcc08489071295)))))) (q (q (q (q (q (w 0x3b401380db034e 0x1e841214033821a 0x641fa8bab01e7 0x199c46441c3804e) (w 0x4340ba8545029a 0x1ec422d8540829b 0x70c1f988e1029a 0x28bc021840b0722)) (q (w 0x392c0ba807d02b6 0x9c144804b0492 0x4340d3837904fa 0x238401a836e8387) (w 0x9c23a873510e2 0xfcc0a64211834e 0x13920a6c02707d2 0x27241e8424982a2))) (q (q (w 0x9240ad8bbb0772 0x8441598ae9029a 0x26f413e80bf01d2 0x2f40e3828d0416) (w 0x9c0d380eb06f2 0x3b140ad414d821a 0x3cc1c84211809a 0x99410a83450422)) (q (w 0x314013861b131a 0x99a079c10d034e 0x1bb44c6842d1a86 0xe4c1d1868d0c36) (w 0xee44bc839107a2 0x3cc00c815b009a 0x5d403e8a2f029a 0x71c4de820b051a)))) (q (q (q (w 0x3141bc827d0386 0x3ac0768115034e 0xcc05f80bd01d2 0x3ce086802701b6) (w 0xe3c0a6c25d0789 0x1eac2d888c907ae 0x1a0c54a8a2f1712 0x3a4a0e1c61b131a)) (q (w 0xd1c39c81d3008a 0x18d44c681c30282 0x84c2b9868d0c36 0x9c0f5836d1516) (w 0x5d45178145018a 0x160a022c97906c2 0xee40a280450746 0xfa411c8042808b))) (q (q (w 0x1e0c42c41c39712 0xf4c34686ed0856 0x28bc03e82390086 0x3c2108c97902ea) (w 0x166c349875b0726 0x8441f58043083a 0x5041dc807d02ea 0x10e086802712f2)) (q (w 0x18d44c6866d1d25 0x186c68e86311cc2 0xd1c39c81d30d1a 0xe440e181410086) (w 0x1f45178979008a 0xd2c062802702ea 0x10e086836106ce 0x243415083931339))))) (q (q (q (q (w 0x1042a085b90d26 0x1d7a022c10d046a 0x20dc42285150c02 0x1c4203ec8351072) (w 0x157c2d488e90bfe 0x1a4c2528535121a 0xec03e82a10516 0xbc4022827700ae)) (q (w 0x3140a0834705de 0x25e41dc83670696 0x2a544b282050392 0xa3464981df0d06) (w 0x2f405f814f0086 0x51408a80ed01d2 0xcc0a980db01d6 0x3cc1b080270fde))) (q (q (w 0xec0e64045821a 0x10c146804509ca 0x3a407580ed022a 0x1fbc06d80bf017a) (w 0x54c0a2802706c2 0x10e01980f3029e 0xef42a084770d25 0x8f4197859e808b)) (q (w 0x9a413383070166 0x1f638c82ef05e2 0x9fc2a6865f1081 0x17242e186d104ba) (w 0x7240e882130ae6 0x1acc215837d00fa 0x29e43058315145a 0x2594397898d0c6e)))) (q (q (q (w 0x17cc30d868b0dda 0x14d40f6868d0d06 0x5043f7834b0d26 0x3a8203ec02706c2) (w 0x1d64216885914ca 0x1a342f983930dda 0x168c022807d0f22 0xd8401387ef0696)) (q (w 0x11040d3809b00ae 0xd9c149894913d6 0xec03684e502ea 0x10c14989f90136) (w 0x3cc0a28153029e 0x3ac07480bd017e 0x36c0d380c50066 0xce0768115004e))) (q (q (w 0x28bc18a8d1d0579 0x10e30d898d02ea 0xc543ef896f10f9 0x9c40ba8a2f0792) (w 0x80c10489790282 0x51c4a58109003e 0xd2c1b387ef028a 0xdc08581a7004e)) (q (w 0x434093803d0252 0x1f5c010852a808b 0xc5439c87e680fb 0x1bb421687dc8167) (w 0x15bc1c9868d062a 0x25e4013807d0166 0xde413e8175145e 0x82c14681ff01e3)))))))) (q (q (q (q (q (q (q (w 0x69c19189bd06f2 0xa843ec40f38216 0x54e00c83150bc2 0x31418180eb06e2) (w 0x3c409381290216 0x42c0d382950a26 0x9c06280f303ca 0x3ac0a9813481e3)) (q (w 0x4d2075c0c50606 0x32bc05e802b0bce 0x3c41448153838e 0x42c0d380eb06f2) (w 0x4a4093804501e6 0x36c08a80ed0066 0x1f408680c5004e 0x54a078c027018a))) (q (q (w 0x69c13b82891296 0x225c0214153821a 0xee420e83910f42 0x52405f81c70166) (w 0x3c41e78109195e 0xde4289827d0062 0x5d4517807d01d6 0x3cc0a981a70216)) (q (w 0x31408a8045007e 0xdc0948127007a 0x9c06d80ed0066 0x12642fb4043821a) (w 0x4d400c82b705be 0xa441b980e9038e 0xdc0d380a1013a 0x49c02280f30062)))) (q (q (q (w 0x45407680330252 0x434062802701b6 0x25c65781c680fb 0x4340d383791c96) (w 0x25c0778a54812f 0xc401b81a700fa 0x3b4019804501e6 0x31401380db022a)) (q (w 0x4341c840318086 0x11608688c68087 0x229a03ec10d038d 0x4345dd4097821a) (w 0x286086858c813b 0x270a059c10d1351 0x4344ca40e9821a 0x3b6086849e81d7))) (q (q (w 0x222a078c10d0e8d 0x4344cc40f3821a 0x4560868bfa8213 0xf320a4c10d08b5) (w 0x4344854153821a 0x71e086880a8387 0x32da082c10d0209 0x43449e41cd821a)) (q (w 0x84608682f4840b 0x1a11cc10d0c91 0x4344a54007821a 0x18741a68488821b) (w 0x283415081130e5a 0x2a32089c1cb03a2 0x33146498039146e 0xf4c39a8d488493))))) (q (q (q (q (w 0x15c0b98bc114b6 0x265c13b81c910b2 0x1bb44b2824904e6 0x20e40d1868d0d06) (w 0x5ce43d8027104a 0x295c0e48b4705dd 0x9c412868312ca 0x219a124c99b00ea)) (q (w 0x148441c833512a6 0x1d6403d8027104a 0x17cc37e89650c6e 0x1f1434686830c36) (w 0x1ee43d8249033a 0x21ec0b9827d0e51 0x216412481a30f0e 0x1f1a03dc52100f6))) (q (q (w 0x2a6a0b9c07b004e 0x2552124c17306da 0x1b844bc84411532 0x9241bc827d051e) (w 0x1ec0b9830310f6 0x341c5cb88b680f7 0x5ce2a285e50a5e 0xa3c02b855b0a55)) (q (w 0x21e2124c27304f6 0x9f41368461193e 0x14d42ee425190fe 0x5cc12482150b26) (w 0x29e417781c914ba 0x1a0c34588bf12ca 0xb5c16587a70196 0x1ec3f088250642)))) (q (q (q (w 0xc0c43f802710f6 0x14d4158880082e7 0x9cc10a82250b26 0x1a4a112c289004e) (w 0x97610a85930a6a 0x2b841e98bd11a91 0x23cc34985350ace 0xa5c062855504ba)) (q (w 0x8940e482eb05de 0x259452e82890606 0x35943458a790d06 0x21ec013882502e6) (w 0x7245e08838844b 0x341c43c8b9711c6 0x259411285450bca 0x5cc6b28683117e))) (q (q (w 0xc0c43f8027104a 0x27bc08585d682e7 0x5ca112c52b062a 0x372c3494173840e) (w 0x1cac29a82510bba 0xbbc0e48249042a 0x28ec18680cb052e 0x259443f87e10f4e)) (q (w 0x20942f9872f0d06 0x11b43954207804e 0x23c41bc832904fa 0x1a4c2f182db0b5e) (w 0x1d64499872f0bba 0x160454442498be6 0x33c172873b095a 0x159c02b8315018a)))))) (q (q (q (q (q (w 0x1e1a128c27304ee 0xa3c2e28a9308a6 0x23c42f7825104fa 0x854194821b065e) (w 0x92429a85410b26 0x1f8443a884b0ff2 0x24cc3458a790e5e 0x20942f9875910fe)) (q (w 0x9c0b9883914ba 0x284a124c87b00f6 0x31417882518392 0x15cc4bc80bd04de) (w 0x17145498d6510f2 0xa34147828908c2 0x1a0c4b2887f04fa 0x9c41285f30e5e))) (q (q (w 0x854613854084bb 0xd9c19886931aca 0x9741bc834b06ca 0x1f841248bfd0f8a) (w 0x2974103861b0c6e 0x21ec03d81731072 0x9bc54c80328493 0x35942208979017a)) (q (w 0xa3414782891526 0x1f143f7837904fa 0x81c124829717fa 0x18dc52e87e11072) (w 0x5cc2f9872f0c36 0xce013807b10f6 0x9dc2758b7313cd 0xd2c19d83390706)))) (q (q (q (w 0x27fc075894106f2 0x9c4128297055a 0x164c29a8b96840f 0x21e4325821504d6) (w 0xa3414484611aca 0x662124c87f04fa 0x1a4c4f38535067a 0xd2c1ae83610706)) (q (w 0xcc103824906f2 0x17cc3ac872f14ba 0x1ec0b9868b14f2 0x226c4bc403390f6) (w 0xa3c2308a9310f2 0x121c1a5837904fa 0x17cc39780330a8a 0x21ec43f817314ba))) (q (q (w 0x296a069c0d30067 0x5ce42c878700be 0xf4c29a8a5d0b21 0x21ec01387350f62) (w 0x189429b84b48333 0xbc4184830503b2 0x19d40cc82a11a66 0x1e1c51880590c42)) (q (w 0x1f140d381a90f4e 0x14c4085811710ce 0x1fe435c877b0a56 0x9c41288751096) (w 0x1a3431a88390302 0x1a2c53c868312ca 0xa842c4405990f6 0xcd443341999072))))) (q (q (q (q (w 0x2842a081990f62 0x1f1408788af00ae 0x31406587a7034e 0x1bf431b875900b2) (w 0x1a3430d85f30c6a 0x21ec0c08027104a 0x34c3f0825b1072 0x1e1a0ccc07b0066)) (q (w 0x32c3d381ab11ca 0x209434680590c6a 0x66442c8839004e 0x1ec3f0825b01a6) (w 0x43c51e40338066 0x9c0d481ab0f8a 0x2a407340598302 0x233a03dc40101ca))) (q (q (w 0xd0429a8a1b052e 0x1fa448c869b0c96 0x1f641ae825b0dc2 0xa3c14488ef1876) (w 0x2a63f0827d051a 0x34e38b80931725 0xe0452f40e58962 0x179436e419986fe)) (q (w 0x28e2103c37f0702 0x3ca124c38106f6 0x81c29f425d818a 0x34c1d2831710aa) (w 0x924570884f10a2 0x1a0c3488a9514da 0x81e404838106fa 0xdec42589091141)))) (q (q (q (w 0x81e103884706fa 0x662124c8a11095 0x14fc4584199901a 0x2a543b2885484c7) (w 0x213c1c0837b0d06 0x9b61f780e884d7 0x42c26b81331091 0x9c61bf837d1452)) (q (w 0x21443488a6d15c1 0xe041be827104eb 0x9c6103868d0dfa 0x9c414b880d0ba9) (w 0x20ca138c37f0702 0x211a0ccc2710332 0x24b410342498492 0x92413581990a7e))) (q (q (w 0x1a34376837d06f6 0x6661c0837d04ea 0x6660cc8027103d 0x81e069809712ed) (w 0xe8c021424991f6 0x6f41558bbe84d7 0x78415842718a7e 0x14fc46c8271049a)) (q (w 0x6640638d0a83c3 0x441d78db8818f 0x231424b88c3015a 0x460cc844b00ce) (w 0x936487846903d1 0x11a4538870700f9 0xfb439a42718466 0xa2e2f28a1084eb))))))) (q (q (q (q (q (q (w 0x9c0104295897a 0x35c19f4295852a 0xd3c01085250616 0x1794693891b004e) (w 0xa543cf87a50f32 0x6642f9874b0eb2 0xa560cd879281af 0x35e06b87b3032a)) (q (w 0xaae25584930ca9 0x14b2114c1bb0451 0x17cc38183b1124a 0xbd629f8692857b) (w 0xbe6021820516c5 0x786158857103c1 0x78434981bd1ca5 0xe24515840d046a))) (q (q (w 0x14fc431847105f2 0xbe423884aa83c3 0x258c0f04205840a 0x9c102853f081a) (w 0x81451580410f36 0x31405041e18a7e 0x33c56282ec840b 0x16441208b1f131e)) (q (w 0x14dc2e684cf0b2e 0x2a544b2868b14f2 0xbb60cc81190d06 0x77217cc0a71045) (w 0x15043d841dd8a7e 0xc261c989c685f7 0x14b42238dc909d9 0x137a194c1990d9a)))) (q (q (q (w 0x66429184ed075a 0x18842238b508673 0x1bb4067842b085e 0xcee0cc868d0a56) (w 0xc5a19eca7f16dd 0x8b44694317874a 0x105c4b8433f86c6 0x16921a3c23716c2)) (q (w 0x8dc449853f007e 0xd360cc8a14807f 0xa1b1c1990c45 0x66431440038332) (w 0xdc60cc862a86df 0x1a821bdc1990d91 0x66436a437d8332 0xe060cc867a86ff))) (q (q (w 0x18821c7c1990c39 0x66416343918332 0xee60cc8b48858f 0xe621dec19917d9) (w 0x66458f43998332 0xf260cc8d8e878b 0x37221e6c1991b21 0x66439d43cf8332)) (q (w 0xfc60cc8dd087a3 0x13f21fac199141d 0x66408f440b8332 0xa9e0cc82a6823f) (w 0x304a1fcc19907f1 0x66425b440d8332 0x10760cc8a768823 0x72217c199158d))))) (q (q (q (q (w 0x664334401d8332 0x114e0cc84ba887f 0x149222dc19909d9 0x66430f44618332) (w 0xbde0cc82f688c7 0x1ea089c1990225 0x1abc177407b8332 0x1ac2f041998c36)) (q (w 0x5844f7406b8cca 0x9c3e7446d950a 0xcfe0e0833e8913 0x245a245c4410dc1) (w 0x269a248c05700de 0x3a4013807907de 0x1df203cc07907de 0x1dda074c82511fa))) (q (q (w 0xad43bb41bf837e 0x34744778a92856b 0x1bea249c18d0fd2 0x304441c44978882) (w 0x151224cca5d0f8a 0xfbc10388b11712 0x1d1224dc079004e 0x1cbc0df84910926)) (q (w 0x1c9430d85f3131a 0x2f84244849b0a86 0xe4037807902ea 0xfbc39a826d00ee) (w 0x36224dc0270042 0x1bc21b84410f9e 0x81c2a187250072 0xfbc39a84e509d6)))) (q (q (q (w 0x1e40ba826d0936 0x115c0df4437804e 0x3a424480d90932 0x9b403b803900de) (w 0x1d64346895b0936 0x5d42a187250be6 0x9c1f7873500f2 0x81c21b83a1020a)) (q (w 0x3661f784e509d6 0x124468e814d0c9d 0x27aa082c07700de 0x22f426282b10382) (w 0x168c4fb8543038e 0xf401383ef0e4a 0xf606c8133006e 0x5363f084490f69))) (q (q (w 0x364099803d05f5 0x42c23941c7804e 0x4cc30d86370252 0x5d401e802701b2) (w 0x1b6c36b426d80f2 0x27ec0e983710aee 0xbee506883f0fe6 0x21043e682a117f9)) (q (w 0x2413680cd05f6 0x18d431b8a9502d6 0x1a3430d86830d72 0x4a4085841f038e) (w 0x4cc01e807902ea 0x1ec2136c02701b2 0x1f5c3f487d9141a 0xa8c17844378a82)))))) (q (q (q (q (q (w 0x210403181d305f6 0x1abc0bb8315107e 0x11ce3418a950c36 0x1f3413f829d05ed) (w 0x23243ff88851082 0x334067816505f6 0x263431b8a9508e6 0x840e3861b0d06)) (q (w 0x107c01e843704da 0x42c03c8175004e 0x36409781330252 0xfbc06c8037152e) (w 0x1e6062816c807b 0xdf206cc47509c5 0x15ec17e41c7871e 0x1aa435689c684db))) (q (q (w 0x31450189c685f7 0xbf63d588890726 0x1ea120c2410789 0x250c1ff83b1000a) (w 0x18d44ad80e702d2 0x16065818b0ca2 0x1ee432830d0f45 0x156a073ce970f49)) (q (w 0x1d66d58075035a 0x218a1d8c53f1001 0x112c21943ef8a7e 0x10de357861a8867) (w 0x2ee06980bb0471 0xdc211cc10b03dd 0x14ac35c80650232 0x1fc4413801d018e)))) (q (q (q (w 0x10ac1fd86fa803b 0x31e34686ed0886 0x341d6838f08b5 0x46426584270856) (w 0x109e278891a87f7 0xdf4239c4b30a59 0xca4259837c8923 0x39143ec4329879e)) (q (w 0x1ecc0c587ec8933 0x9c14580208937 0x19541558422893f 0x8423a806b018a) (w 0x1ccc3ee8b351912 0x62c010849b061a 0x62c24d8733093e 0x12f41cf406b804e))) (q (q (w 0x19ca155c7931242 0x381a211cc4d13ce 0x384a24fc50f0336 0x12f414a44a18336) (w 0x65421184a1093e 0x17cc381806b0322 0x49469b8a50852b 0xa540c082dd08ea)) (q (w 0x12f4508412580d6 0x840cd87931032 0x4940358195004e 0x313414587d080d7) (w 0x840c8812500d6 0x1abc51a406b804e 0x5d454b861b0f96 0xc3406289ab0052))))) (q (q (q (q (w 0x64c3e88071136a 0x840c8818108da 0x1f9a014c06b004e 0x156c03780a10d52) (w 0x126c186818b0e66 0x8403580290296 0x9441774125804e 0x1aa4357857312ba)) (q (w 0x494062861b073e 0x126c186818b0e66 0x8403580290296 0x6046644029804e) (w 0x26341a782f680d7 0x840bb861b0ea6 0xd4c3a94125804e 0x46c0138021024a))) (q (q (w 0x9c4fa8e4a824b 0xd2c0c4868a82ef 0xa4c52283790f3e 0x11fc0f7418b8f4a) (w 0x343ab81631196 0x14a4293844b08a2 0x1dc42b0873904da 0x17cc3a581d30aea)) (q (w 0x2fd20c8c683152a 0x9c13187af0916 0x16a43cd87ae832b 0x2acc2e3878b07a6) (w 0x6543d180670896 0x1cbc37681910f5a 0x1e943d485f30d1a 0xde4147817504fa)))) (q (q (q (w 0x1ecc0c58d3906ca 0x4ec3cb80270042 0x39d42ad81770302 0x11940f7418b8052) (w 0xb5c16585de832b 0x9b61df879e84a3 0x262145c0290ab6 0x74c0c88d0704fe)) (q (w 0x83c1008a130f5a 0x1e943cc87a903da 0x8e20c8c3030276 0x944169823988ca) (w 0xa2c1938191064a 0x17cc30d874b0d5e 0x843d9879702ea 0x1e94278818b004e))) (q (q (w 0x11120c8c0290276 0xb2c03a85dd1542 0x9e4100832505ae 0x644147807304ee) (w 0x1d60c5855b004e 0xb54128823902b1 0x7bc0858d7a8323 0x31d423284710182)) (q (w 0x6407384b10322 0x9c0c080750f46 0x13c40c5855b1cea 0x1d6014813b0f4a) (w 0xa403a836104d9 0xe5203ac55b1cea 0x1e7c08d82a109e2 0x3782060c34b06c2))))))))) (q (q (q (q (q (q (q (q (w 0x12e42598d0706f6 0x1d2c3a085b30536 0x109c23084f70a5e 0x17941c385f30d06) (w 0x1e643d4830309e2 0x4ec3d287b300ea 0x34e40f680270042 0x156c0148e7502ee)) (q (w 0x60469c829306f2 0x1d4060855b02ee 0x1e9473a87970f66 0x9c01080290276) (w 0xc2c2d986c28317 0x13c42308d27084e 0x39d409b87990f52 0x5d409280270042))) (q (q (w 0x1ea40c08379051e 0x1e5c060855b0f32 0x30601380211cea 0x304181879908c1) (w 0x1e943d980750572 0x1d6014818b0276 0x35a060c17d0325 0x66c09d8e9b0ce2)) (q (w 0x35e03a80290182 0xdc3a882d9094d 0x1bb42168393005e 0x1134073868d0962) (w 0x35c0a587a30032 0x66c3b9806b00ae 0xa409d80750182 0x101443d40298302)))) (q (q (q (w 0x227c39c402f9072 0x5d4013802110f2 0x1d6186887e80d7 0xbc035889312e6) (w 0x1e9c01380211072 0x15c062819b0f0e 0x5d40bd803b0072 0x216409081791996)) (q (w 0x238401481810296 0x604090817b0072 0xc9c625898080d7 0x13e43a9887c8183) (w 0x25443387c506aa 0xa401380211072 0x35c14b858881af 0xa43e28839012a))) (q (q (w 0xa3c0d6803281af 0x30400d80d681cf 0x1f140c787870302 0x1ae01487a700d6) (w 0x17441c7854f0c49 0x26140d882a1042e 0x1c6c10b83d081af 0x48630d86370666)) (q (w 0x25ca092c2ff03cd 0x156a06fc52f01be 0x4ee035802901ce 0x1abc0bec74505dd) (w 0x20e406f861b0762 0x1594010887f061a 0x5d403587e10196 0x9c01087a70276))))) (q (q (q (q (w 0x5dc6b282cb06ca 0x114c41c40df8052 0xb2c06f887b1346 0x5dc6b2836506f2) (w 0x5d401380210302 0x1f8443a87f90276 0x5f206fc06b0052 0x392c5ab41778a7e)) (q (w 0x268c41c417d86f2 0x9c51d8453052e 0x1f8443a87f902ea 0x114a0c5c36b10f6) (w 0x21ec3f088750ff2 0x840c58a451072 0x5d40358029004e 0x5dc349418b8276))) (q (q (w 0xc3414b82a10d5e 0x9c43f8a3b0c36 0x239a0bbc7e10196 0x5dc0ba418f8e8a) (w 0xa43d3806b0276 0x20e40de80270042 0x62c06f8029148a 0x6463a2819882ef)) (q (w 0x64e013897311b2 0x8943a28a1314c1 0x28ec357829705de 0x8040c988390c36) (w 0x62c0bb8303041e 0x843f080cb01be 0x1ac01487a7004e 0x268a06fc13b02ea)))) (q (q (q (w 0xd940238155059e 0xa4c6b28177824e 0x9c0c8418b8522 0x114c43d419182ea) (w 0x9c03a80208327 0x64a03ac0290f4e 0x64e41c88750ff2 0x1c0f084a50c21)) (q (w 0x1d44b981910326 0x32c0c5883903ca 0xa4c14887e11aca 0x9c010818101be) (w 0x5d403580290f4e 0x14fc5df40298276 0x1ac014846c80eb 0x37e1c886d88053))) (q (q (w 0xa603580290ab5 0x1bb430a881b1c6d 0x1a342f2896f0eb2 0x5d44b88d270be6) (w 0x12bc1c9806d13f2 0x104c20480b303ae 0x26c052844108b2 0x7c261804500a2)) (q (w 0x1a8c59a886480d7 0x1ae258806b10fe 0x211428781890e09 0x21fc3f686a310e6) (w 0x20e428e88668277 0xc520c4c50f0fc2 0x198c08d818b879e 0x1fe40cb883910ce)))))) (q (q (q (q (q (w 0x33c09081748323 0x15c08d831500da 0x24cc1d58e3880db 0x25642d5872b047a) (w 0x1d7c436879b1c76 0x1d64397806d09f6 0x14cc2f9874b1c32 0x25bc0c88a65085a)) (q (w 0x1c0c37686fd0312 0x119409d85f30d1a 0x293c2ee85df0a6a 0x2cc1fb805700d6) (w 0x110422c84130812 0x12c426180450136 0x41c4df814f070a 0xac401880ff028e))) (q (q (w 0x7c19183190696 0x6f40f68293137a 0xa409b807f01ba 0x1ae0c080270042) (w 0x4d407b8bdd0219 0x56c01b806d86f2 0xc8473f80b3809e 0x2ca06eceb106f2)) (q (w 0x5f41908d6506ce 0x60401480dd09e2 0x4a4059c4eb00d6 0x4de023815a81bb) (w 0x376275818101ba 0x1194150885311ad 0x4ec04784e28277 0xd9c67c8bf10f62)))) (q (q (q (w 0x2cc06e834b06ca 0x1ac013802109d6 0x1ec46938cd8811f 0xd2c1b2836719f2) (w 0x2ce047806b004e 0x19942f0825311ad 0x1ec45f882a10bca 0x9c0108cf919b2)) (q (w 0xde4190830300d6 0x37601481810166 0x27407b89370149 0xc4094815b02aa) (w 0xde401480dd009e 0x27a027c1810166 0x70c0288d7b006e 0x251c24681fb0086))) (q (q (w 0x14609a84ab095a 0x11407e809714f9 0x292028c13500a2 0x27e0a881fb0386) (w 0x1a4c01b8e2119f1 0x12ac23b809f00da 0x14405f80fb01ee 0x9c1bc8321128a)) (q (w 0x1ac0c080290062 0xe5466c4051809e 0x33e4349811b0542 0x327475887ef17e2) (w 0x1441a5836506ce 0x9c010808f009e 0xf0403e404f80d6 0xa402789410642))))) (q (q (q (q (w 0xa4403e404f80d6 0x13c035818102ee 0x25c54c801880a3 0xadc47582de80db) (w 0x5540af812900da 0x2f401880470206 0x14403e80270642 0xa4403581810052)) (q (w 0x11e0358145009e 0x1f5461d81871ac9 0x27e471e80a4809f 0x146024804501fa) (w 0xec55887350d81 0xa444fc809b006e 0x279c0ca40498092 0x222425582bf13b2))) (q (q (w 0xa40c0804901de 0x20e409c83748093 0x186c4d187590c6e 0x14402482b30be6) (w 0xde443f80270042 0x61c0c082910052 0xa402389bd009e 0x14bc1548d328093)) (q (w 0x11d42a882be80a3 0x12402381e680d7 0x1fa466e82288093 0x12641aa8a830706) (w 0x1b63da85031872 0x1aa43ef84b105f9 0x10dc175408f8cba 0x1f641168341052e)))) (q (q (q (w 0x2bf43f381d3011e 0xd5c693409b8fda 0x2962818461013f 0x14ec3f389a5152d) (w 0x26438a81d300de 0x1abc53689350c5a 0x17c439787dd06aa 0x78c1c1861b0d22)) (q (w 0x282463883870be6 0x1b40ba80a50136 0x1f84181823b0a06 0x843da87d30fc6) (w 0xa441bc87ed004e 0x26f402781810092 0x23a024c0470052 0xe0c66e87e703a6))) (q (q (w 0x1f4c28180a506aa 0xbec06282ee80db 0x286c620406f83a6 0x16843f4408f8fda) (w 0xa8404783830a6a 0x2663f78692811f 0x11d42f187ef0bbd 0x19743ac87df0c2e)) (q (w 0x23c04dc34b0be6 0x92c12a84990a06 0xd2c013802106be 0x11c3da87e10092) (w 0x2963478e34811f 0x12402384cd06d1 0x228c2d1408f811e 0x30c1c685bb046e))))))) (q (q (q (q (q (q (w 0x1141a385ce8167 0x21fc243887b0166 0x9c1b481e7030e 0xc8c0c0801f0696) (w 0x124047804f0052 0x282443d40b3808e 0x3760c381e68187 0x1d4a077c08f008e)) (q (w 0x3bc3e28839021e 0x9c01080b306be 0x23c024834b008e 0x22d45b588788167) (w 0x2a54391809901df 0x114c217868310f6 0x9c010824b04aa 0x43c43a87f90696))) (q (q (w 0x5d404787c51072 0x11c02480b301ce 0x3de024804706d2 0x22f207ec5851c69) (w 0x29bc27589e707a6 0x1f140618a5d160a 0x11c06e80f6826b 0x103c4f340f7811e)) (q (w 0x4e61a5838309d6 0xe241c583c70045 0xfc0f580fd0426 0x7c149802701ce) (w 0xa419181e7030e 0x4e4061401f8302 0x3dc1af804f003e 0x2cc0478049008e)))) (q (q (q (w 0x140c541809a803f 0x1f843da87d90fda 0x177c23a88668047 0x43c34587530e62) (w 0x8c06e87c51072 0x8e1a580270042 0xee2024c46500d5 0x1b43b8830b08aa)) (q (w 0x186430b87e70bde 0xe0c541875919ba 0xd543e987ed0be6 0x2a0c3f6404f8a06) (w 0xa3c027817480d7 0x1ac04d837904fa 0x6043f087d90a06 0xc8415c80270042))) (q (q (w 0x11c0f38029003e 0x334c00380ee809f 0x1bf454a82150092 0x1a34341842f0e36) (w 0x20e443a81c1026a 0xb6c1668022800f 0x1c0ba828f06f2 0xc8401380210302)) (q (w 0xd540878029003e 0x79c02781871072 0x43c1aa8753008e 0x79c02781871072) (w 0x1e02380270042 0xd74011c2ad1345 0x3654171830e8093 0x368c31287150cfa))))) (q (q (q (q (w 0x11845ae83590616 0x1d0402485e51a4e 0x186c3418759131a 0x1f4c3f685030be6) (w 0x9c01087e10fc6 0x79c13e83270572 0xd741bc828f02ea 0x7c19080070302)) (q (w 0x1742024c0470052 0x394a027cdcd1bba 0x268c14b85d10a6a 0x1ae3418741037a) (w 0x244448082151a35 0x150c43c88b50e8a 0x179430d898d00d6 0x8c43f817504fa))) (q (q (w 0xa3c0f38049030e 0xc84003835d06f2 0x840c08047003e 0x62a003c029004e) (w 0x72c0e8862507e2 0x26341328267042e 0x694069401f8c36 0xc413740238142)) (q (w 0x60405e8321037a 0x11e0038be10052 0x2f840c0812902b1 0xa341018c928093) (w 0x1ae0c0826f01fe 0x1b6003803117c1 0x124036836b00d5 0x1c6a024c0070052)))) (q (q (q (w 0x1dfc3c2806b8236 0x1ac433408f831a 0x1a32035c08f1072 0x1f84477896f0d96) (w 0x9cc1a5821500d6 0x80c258831906f2 0x9bc07f8103051a 0x1c5f080290302)) (q (w 0x282c0ac408f80da 0x604047836b0137 0x126024800717c2 0xc8c07f820906f1) (w 0x2f840c0809a8167 0xd6c4b7409b800e 0xc5205ecd270ea6 0x1e1c090805d019e))) (q (q (w 0x21f2061c7e11072 0xd2c3ef896f017a 0x9c0108be106c2 0x1dfc22e8784817b) (w 0x386406180bd031a 0x42c2f9868b0e96 0x114321804d02ae 0x4340f681030962)) (q (w 0x9c01087ef028a 0xd841a5804902ea 0x2f8404d836700da 0x1260c08029000e) (w 0x452026c12917c1 0x940268547006a 0x1b41b5826f01fe 0x1c5f080290302)))))) (q (q (q (q (q (w 0x1340ac40258092 0x2f840c08049004a 0xf0c2564025800e 0x130c03681010093) (w 0x2f840148181013a 0x122026c025000e 0x2e6400c40498986 0x414464409b89d6)) (q (w 0x81c02b80390b46 0x1d644c6809b1256 0x105c32185f30c36 0x54c1a580f102ea) (w 0x824081808f1282 0x12401583230166 0x2f8401480270302 0x1b40268025000e))) (q (q (w 0x55404b8a988093 0x9408080450832 0x12407f836b17c2 0x604014800700da) (w 0x23c2978018811f 0x190c2588303009a 0x12407f80250202 0xa4003818100da)) (q (w 0x12670983a8804b 0x122026c3e90229 0xe0c66e4049831a 0x1d94024896f0fce) (w 0x1a3434186fd152a 0x1c6c6a68174811f 0x46c41c88750186 0x23c3f0883910ce)))) (q (q (q (w 0x13423b80990a6a 0x80c1bc834b028e 0xac0f682090632 0x11941c983c30086) (w 0x2fc02384ab095a 0x41c01380210c86 0xa4012818100da 0xb22015c00717c2)) (q (w 0xa64047c5f1069e 0x20e400f8683060e 0x25e3fc88750fc2 0x25a04cc3eb1bcd) (w 0x124c3f0809780ba 0x17cc3978099037e 0x9c0108be10782 0xde4144817504fa))) (q (q (w 0x11c0c0807d06ce 0x190c5f08025016e 0x1c014802b008a 0x26e24981be8133) (w 0x25e3f080970f0d 0x58c2ef86570efd 0xad4076818d02ca 0x2ce02b8a2f1426)) (q (w 0x7c1fa8307011d 0x99c34187770efe 0x186c4c682650362 0x2bf430685f8803f) (w 0x1f9c4d7850f07ea 0x7c0c684570fb2 0x2cc39c826504ce 0x1d0470c80970136))))) (q (q (q (q (w 0x1c0c397874b131a 0x7fc2f9861b0d06 0x12c4321827d0416 0x84c2b98adc811f) (w 0x99c00f81c908ae 0x186c3a5898d1c32 0x9c01080970be6 0x18142f282f4803f)) (q (w 0x30b2059c5730d1e 0x18142af85e503c2 0x18641e481b8817b 0x2f42bf85bf1266) (w 0x9a410a8cd30a6a 0x2a5405982130392 0x6fc3a58759131a 0x1a0c13f87890ef2))) (q (q (w 0x2ce0c685f30c36 0x15c51781090149 0x2cc44f40a584b6 0x29400f8d1d0c62) (w 0xac404783790696 0x8432180b70302 0x2fc2fd806d004e 0x1c258804717c2)) (q (w 0x94014802b01f2 0x96c04c81ed0376 0x1e340c682b4803f 0x99410a8ba4811f) (w 0x2f841b0861b131a 0x24ac07a40a5800e 0x2f8402b8a2f07ca 0x2cc13e80a48167)))) (q (q (q (w 0x11400f894106c2 0x1c5f080290056 0x278c3ac8da6803f 0x1a442f986a90b52) (w 0x2960ef8879127e 0xe7c03583071389 0x29445a82851712 0xcc2c58c9303be)) (q (w 0x190c43a87e10f0e 0xac25880270042 0xde44df834b03da 0xa344a080250302) (w 0xa404c801f02ea 0x25ba052c00717c2 0xe9c28784650092 0x1ac4b7404992f2))) (q (q (w 0x36d422082150a1e 0x77c02680491642 0x1c0c146806d17c2 0x1c34686fd0be6) (w 0x51c0528c93004e 0xa341bc89410696 0x11404c801f02ea 0x60401584b10986)) (q (w 0x1c5f08029004a 0x10c19e808e803f 0x1bc11782590b6a 0x1cbc3578a950136) (w 0xf042f9861b0d06 0x2fc64981750096 0x1b401380210c86 0xc8c03e836b0606)))))))) (q (q (q (q (w 0x11c5f08029004a 0xae00f8373000e 0x89c1d180530085 0xac0f28a33198a) (w 0x9c0c08373095a 0x3ec1b5806d017e 0x9400f832300fa 0x1c0238be10052)) (q (w 0x21e42b980748057 0x25c0488add067e 0x1e1c141825b0fc2 0x7245e081e08093) (w 0x238c64982291072 0x186c02486af02ea 0x9c0108643016e 0x1f4015830300da))) (q (q (w 0x2f8402380250646 0x7c1b98029000e 0x21ec44f86e08093 0xac00380490066) (w 0x5d41448c928093 0x34c43c81e90e72 0x844bc8083010a 0x1f40158787004e)) (q (w 0x3ec00380470646 0x1240148025003e 0x20e462d861a800f 0xdc4a8401f90f6) (w 0x1c0c0802192be 0x1cc0ba40078052 0x12b407684ae804b 0xae01b895e8053)))) (q (q (q (w 0x181a010c1a10041 0x2341e685b31b46 0x226466b84b90b86 0x11e00388850ffe) (w 0x12635c8b4d03dd 0xc74025c0310955 0x2104150868b0e7e 0x882026c027105a)) (q (w 0xdbc31286811b9a 0x1d4c14e8351079e 0x43c06780cd123a 0x1f32029c2a1129a) (w 0x1ffc4208053009a 0x1fa4013882d110a 0x18dc35786610042 0x1a2a026c8990c36))) (q (w 0x2d3a029c4650ada 0x12e4259840308be 0x2bd448a861315ae 0x2ba44378e3b0bca) (w 0x12c2328053052e 0x22640108007110a 0x1342f987590e06 0x97))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,220454363217926),(2,8701401337294121692771898978721817),(3,33),(8,2129905577471137720512482541568031),(10,827030392408090240864179445777),(11,12215115830),(12,121510666289266),(13,120407261962385),(14,450639494108667310295430193177),(15,8633913948806540812302),(16,1302681),(17,127007485796494),(18,113809185431598),(19,183),(20,113812742258830),(21,10671562895),(22,932356183070220359),(23,8633913948808621187089),(24,10604486807),(25,15704907872),(30,1794255),(31,129208119943282),(33,14228750536),(34,14564294809),(35,62481180308050645372527398175529107511),(36,7969407821038171185178),(37,70730130148044911101689953),(39,276895188119542529707702894009510433681369394770706466),(40,93699499197643499841716279),(42,10551893420373096783894),(44,725159261042597919),(55,108210298381827194577412143),(60,1288112508703596558),(61,927825091356991543),(62,12081004712),(67,100953386305333496042348558),(68,117108257243250),(69,990912327095394418),(72,463901001343295505),(73,14161666199),(74,981870487116668955),(78,121510733349021),(79,544998783004876829),(80,127007485771918),(81,767611684168065468537604784168),(83,120408737988662),(84,797233351915683870),(85,13892837529),(90,819705165866516512),(92,15772278959),(93,1058472920723611800),(96,842261101920002144),(99,436892599731879950),(100,8633567165039774171176),(104,14462490561363849658374),(105,15503917263),(107,503637011892226689829007205183768970280966),(108,120960977158258),(111,179772432990214),(112,8634112156672665083962),(113,708167594758010030823435526176),(114,15503843417),(116,12987327562194717425696),(117,12081045679),(121,120406859235442),(134,12416549017),(137,2332742053813671624023010051375133),(143,27202970916779489044348934),(145,1058466322848465041),(146,5755929149780317921335),(155,8117414157133615939729),(158,8634112154473641828406),(160,65893320177534708943863830),(161,12765583798204147130397),(164,8523382169133691535474),(165,13892837533),(166,711654508400476190),(174,481917599077490714),(180,1288047087694594070),(181,1288047087694594062),(182,1288047087694561294),(183,106393515726244408491163680),(184,113808983597131),(185,12323352861932499058719),(186,1425454),(190,55617081712879596664397920),(193,8670987631525717426336),(194,119309226369078),(199,69519949675059811975553046),(205,10671595665),(207,87421443252366),(220,14905419600110310195234),(225,116562259992721),(226,7822351841238105399441),(227,30226244885683268952932358),(230,1058466322848104590),(236,10847144907794660253702),(237,120408335835250),(238,1058472920723349618),(240,129208119640178),(243,1277980),(249,3948040130970779901969),(254,86446239720617418101612566),(258,127007485706263),(259,127008425763018),(262,111229809129357253850964016),(264,1058472368820052110),(271,8634058098081557733406),(272,1342130966160048171),(273,1819512527466627115),(276,8671005642625155195053),(277,113257550340174),(288,4021651442138723008518),(289,4665494006918778561878724394213398),(290,34760639186070445586989094),(291,124523344187269095199424524),(292,8671010166568029642954),(294,8671005645374336917646),(295,932347938948333688),(299,116006262300722),(302,120406858940439),(305,8671010159969080557682),(309,127007821758663),(312,1058448728514576526),(314,1058466322848104562),(323,544998783004925981),(338,1058425086799519825),(339,4206118886174890352646),(341,45944494276076828241371152),(342,102816485367922),(343,128658364293235),(345,100067639189619),(350,981863890114248736),(353,1612398076126617698),(355,7707612789455434058513330266013768),(360,124259512262770),(368,702640713217220636),(374,10688513161489111981268767336894274006150851846171),(377,203417369329699),(380,100063209275446),(384,57179906629649),(388,1612398076126617638),(392,981868287825231904),(393,120960977576123),(395,127008761389263),(397,94908277736063161128828978),(398,1666447868724928562),(399,13577348630436500594705),(404,1349331213576606419231832020547063060069867543),(410,114860719424477891580616733),(412,960673812940915499691307376719),(413,16949624535606124955602605065390669838),(422,264949393471234821048244518918),(433,218255339962374),(439,222653386473478),(440,224852409729030),(443,13909362977973501091862),(445,1824012830304206920),(446,1747451636638908488),(447,1837523629186318408),(448,1769969634775760968),(451,7785504860),(455,213857293451270),(456,216056316706822),(460,15089702383366206349318),(462,1468216364308684806),(463,66527433523256),(467,126457931743382),(473,544750443698991235197847158899),(474,102816485163122),(476,4021768550023289962530),(477,409868250168680467),(478,4464603015927092903970),(480,12550774941),(482,2140029502325308669958),(484,1824012831176761416),(485,1058459723429658766),(486,1837523630058872904),(487,1751930493898842135),(488,30225322453892447099748358),(490,767553956373754371656273543182),(491,1053929183887818782),(493,1486237360491970635),(494,1486246156383649867),(495,1486246157188956235),(497,1058459725644046478),(499,8670987648569556943002),(503,8671010161618616500338),(504,14351832620417824284678),(508,1837523629186359375),(509,454633859523945114543345161980447652306971),(510,129207784415402),(511,1585320401323098144),(515,1855536377958367264),(517,15052993577442286829597),(518,23575750736072334194630662),(519,14765744242),(520,299611715936415142285970522137),(522,106393626514793042782461984),(525,1819518574713471015),(526,123323420558933362301591584),(531,544998784078979163),(532,12322785372643846045710),(533,1504246261309063182),(534,1504246261309030414),(536,129207382007967),(537,66196436693304502038814734),(538,113812742340767),(541,6369444191570174390306302847287351),(543,1837523630058831904),(548,53331682918429),(553,32342455289248690072731679),(557,14315123814493904920648),(559,1585320401323024416),(561,264949393729525270725957795871),(564,1058448728514699406),(565,1522266157712302098),(569,544988887400488992),(570,14698569842),(571,119860996235379),(578,53331615809565),(579,66528171876412),(580,102815746965619),(581,14026629168),(583,1035941726299537583),(584,960678044181284150342656262176),(586,927820696128839695),(587,114905475416096),(590,1058470167984726170),(592,8043496574796289515536),(596,711617125005131806),(607,7261850416460390495037289012781098),(612,4464630029826665177143),(618,1558296054712582170),(620,14020579458185006104636),(621,14630715485),(622,63229100089386),(623,481935193277063238),(627,986403780672307293),(640,927828391167139870),(642,1585320401323032608),(648,1585320401054203921),(651,12987052816778924777545),(653,481935193209544730),(655,355801964828901393),(656,12550791327),(661,17594266599438),(662,53332488683552),(663,66528171720760),(668,194620672491619),(670,194621209395299),(671,129208120270962),(672,15705358563),(673,15436898419),(674,15705333875),(683,1053925882802741337),(686,7261360160768999016160686343028808),(692,8043492048657344897054),(702,36573806509514314957979673),(706,15638249672),(707,70730204155715732374290479),(708,32438948700186),(711,1058472368484507807),(715,58830449360938),(727,1711431637256331309),(731,708167596529302768272017711126),(733,15906472108),(743,981870488392040508),(747,102816283861146),(749,134155586912370),(751,134154512908402),(752,30790016974870),(758,1666395090622799925),(761,413),(765,16443408564),(772,1058470171944501402),(781,432),(786,14315123789751604543522),(790,15089887040847405711394),(794,3514655),(795,3547451),(796,1053962173397336106),(798,113810192195741),(799,10671595673),(800,264946977058585738679398121486),(805,102816485294194),(806,463901001343385614),(807,8486322008206566809616),(812,1040455772629549103),(814,62678270173213),(816,3547423),(821,2914833287466285522969),(823,2454453842597533747582325095989266),(824,12550660253),(828,3350823),(833,420),(834,3187043),(835,3187015),(836,3219787),(837,416),(838,428),(840,424),(843,120408268603551),(844,100957333674368742474727496),(845,129207784399023),(846,32438948806682),(850,127007485706315),(851,1040455772025569454),(852,66527366414392),(853,837753099749113888),(855,3547447),(860,17594266632214),(861,355810211233259546),(863,436899197002973213),(870,53332220182560),(871,97318524092432),(872,7181500496),(873,1414180314733232157),(875,517972787932479526),(878,63779392733266),(880,7181303856),(883,3383631),(885,3481935),(886,3514703),(888,4464575989929402900497),(891,3383643),(893,53332488618016),(894,3514715),(896,66528238952536),(899,102816485294234),(900,120407194779762),(901,1058466873409683661),(902,124259646742642),(909,32989308600346),(910,1612380482799722594),(911,13893181590),(912,1585355589788901406),(914,129207784661199),(917,7181451306),(918,481918149437308975),(921,711652310518538270),(923,26391433527334),(924,463901001410535438),(926,13208413748962376736809),(928,3449203),(929,436899196801646618),(930,1035927976296177703),(932,106393072869272050417238048),(934,1414162722278776874),(935,12987435652984156684320),(937,517946946456313882),(938,70124671235663605653512337),(946,1612355193965133894),(948,106393515834328600525152288),(949,53332219789341),(951,53332220174368),(957,409860003831472150),(965,12322906976431257542670),(984,1017933924792713330),(999,842273197286178931),(1010,1035930179346415677),(1027,129206576603281),(1031,10551893412126692392977),(1032,792727004046802990),(1034,12323397862743259406350),(1047,134155586986098),(1073,1017928976990388338),(1080,14698242162),(1092,120411019985010),(1094,12986944727088460570656),(1101,127008761307251),(1102,1040445325389774962),(1103,95667176079409),(1106,196819561537571),(1110,10551749296938616569873),(1111,10551803340134145040398),(1113,53328461668369),(1114,15435898976),(1115,126454038577241),(1116,8670956114024571551858),(1120,837722313356206107),(1126,8486484160886587252763),(1129,6936818044912748806259),(1130,369),(1134,1585320401255989280),(1135,10738720918),(1136,102815746990234),(1137,12550791341),(1142,1035907085978312785),(1143,711647912471961630),(1146,3481959),(1147,1585320401255915552),(1148,1630431714076123171),(1149,1058466873409683663),(1150,1585320401322639377),(1151,1585320401054588960),(1153,12765583798203610259485),(1159,1058448728514674830),(1160,11142297321521979711530),(1162,53332421509152),(1165,66528171884636),(1166,517946396431958042),(1167,10551947470165694996494),(1169,981886983818068064),(1170,981863890114289745),(1172,129207382007922),(1174,129207784562863),(1176,129207314391154),(1177,1711434386102509621),(1180,8043618185727237677083),(1192,87971601784974),(1194,932341340871843994),(1195,981871590386171934),(1197,3514721),(1199,10671571097),(1200,1053968764360220768),(1202,3449143),(1203,111229809408600771780157470),(1204,29319845736440270149648410),(1205,12987052816778052313120),(1206,3416379),(1207,119857371389982),(1210,3984965147614729855008),(1211,127007553347786),(1212,13825605713),(1213,981871585554333726),(1214,3481903),(1215,517973337956999210),(1217,1585320401255530513),(1218,3652689537967054798854),(1219,10671562894),(1220,409860003831472142),(1221,70730646877534465519370282),(1222,3547439),(1224,3416445),(1225,113812004143263),(1230,70730646787462470421659686),(1231,129206576603295),(1232,120409073991837),(1238,1062978718233223343),(1239,13577515286163439878174),(1240,8634004020802041372698),(1242,113810125013137),(1243,3416411),(1244,114363102470286),(1245,711621520836927503),(1246,103365435662481),(1251,1612355193964904486),(1253,8633787858466026315806),(1254,85772108242972),(1256,13208413755560050876454),(1260,981870487116439579),(1261,91280319496413281815748646),(1262,113812741693455),(1263,111229661888683680580976687),(1264,977394931881607310),(1265,3481969),(1267,14631010397),(1272,129207784538284),(1273,8043600154838469697559),(1278,8486484158686758821927),(1280,927843783725760544),(1282,1612398074918617126),(1286,4243233054552609906714),(1288,544999332492271641),(1291,6862832853051513225232),(1292,13872496542762679066649),(1293,86869271273502),(1294,11142315338119445266446),(1296,355810211233259542),(1297,1040455770481967273),(1298,13651113095330943262770),(1299,1666398390298755122),(1300,1058448728716075162),(1302,8043708259925788049435),(1303,927828394320977935),(1308,13208332681418425950255),(1309,819742003801358386),(1310,6715299442752342974490),(1311,1711431637323751453),(1313,13872987458213014601758),(1315,15772434587),(1316,725166957623975991),(1324,113810125045905),(1326,15704367200),(1328,927828391099752463),(1329,122105529653225754527596578),(1331,13577857593819712462896),(1334,3481963),(1337,96218677321870),(1338,53332219764761),(1340,3416427),(1341,12550791313),(1345,544998783340470301),(1347,10671571089),(1351,208914390679612),(1353,202317320814640),(1354,3449191),(1355,127007486197902),(1356,13960339611),(1359,103366643761295),(1362,14094508182),(1363,120410617782426),(1365,7600896314770914394139),(1368,102815948423322),(1369,1504255607157899278),(1370,702645112874147868),(1374,1558361475721683018),(1380,129207784677578),(1386,481935743771099215),(1388,436897547668365329),(1390,6979977264),(1391,14765744338),(1392,199018786078794),(1394,1558298803491651610),(1396,120409074057373),(1400,127007687565462),(1402,53332421574688),(1404,1657384043413250121),(1406,1058472916629209118),(1409,1657384043480358991),(1416,113810125045910),(1425,1058470171944542317),(1432,114363102445713),(1439,120410617757883),(1447,32040223946947669793529928),(1450,118761349963929),(1454,1711434386572664924),(1467,120960977182795),(1470,127007485853855),(1471,222108463186019),(1472,120960977551517),(1477,1630361895557636173),(1486,14094483479),(1491,129205234262173),(1494,202317119627341),(1504,11437499272096421175334),(1513,65288783422205408773849233),(1522,932333094467485841),(1523,1711471770370728028),(1534,1414162721943052317),(1538,1035927981598785678),(1541,124807925784691),(1543,96218408689806),(1544,1711427238203187229),(1547,12214255646),(1549,96768768688283),(1558,1035907085977919535),(1560,711654512695975969),(1561,114363102478481),(1574,702645111263797276),(1575,981868288160776281),(1576,837753100084912186),(1582,986391685037899935),(1584,119857237205085),(1592,128653464543262),(1595,102816149790865),(1603,13355929156955920621615),(1611,86871619870750),(1617,115459191160925),(1618,65288783417701809146478736),(1620,927841585306673206),(1624,7600878300365559554063),(1626,13208386729564038815782),(1631,96768767614991),(1634,11812593819),(1635,13960339627),(1641,129207784276138),(1643,128658296356969),(1648,1058449279075877039),(1656,725166411156275228),(1660,124806650757288),(1663,100063410806838),(1665,111613048217770),(1667,1693419988130259000),(1672,129207314825403),(1678,711647909250457630),(1682,1612355193965133862),(1685,127005338452137),(1689,11437499272096421175318),(1691,120410617364623),(1697,8486430115490425069607),(1700,981897975645864011),(1704,8633913996085943459883),(1707,711654509138894875),(1745,123617129618052973334986786),(1751,101166882226237),(1766,11437526291494759424041),(1767,6288294709540321106910483858055195),(1784,86441553765684210439553055),(1793,1711431636585504828),(1809,53198971783200660266270860),(1819,128656685768782),(1821,1053962166686457949),(1827,108203104088588605979025455),(1829,101166680875153),(1830,13872987473606244515896),(1838,7600896314764337471503),(1854,981886981401468955),(1858,85769960824925),(1859,927827291655610446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef4026c30b0c0d 0x28fc25c84b30192 0x1c3ff85e50ed6 0x27c2f987590e96) (w 0x20b402587cd0a06 0x2182025c899004e 0x1c44d80538ede 0x1ae02584b10a8a)) (q (w 0x1ac44885e50e01 0x12e02584b11132 0x38ec3e6808b0f61 0x1c296876b09d6) (w 0x112c023845e80d7 0xdf4342853d0aba 0x1ac5d684b90966 0x22644168007110a))) (q (q (w 0x1cbc3818cd70a82 0x1a0c54a85f30e96 0x11e02580271122 0x1c0c3bd888d0651) (w 0x103c437406b8be6 0x218422f84eb00d6 0x1ffc25884b901a6 0x9c4168007110a)) (q (w 0x12c44c80210fd2 0x17cc3818841008e 0xf8448f886e80d7 0x8c4bb804500ae) (w 0x1dbc220886101a6 0x1fa4003806b0d9a 0x18d442080470042 0x1214430406b8d1a)))) (q (q (q (w 0x1c018803d0f9a 0x12c4029406d8042 0x11d4036888915e2 0x14e023804b000e) (w 0x13bc1fd83290d71 0x1a3425c86fb0dda 0x1ffc430876f0896 0x1f32036c007110a)) (q (w 0x25a408581110bae 0x1c578889d08ca 0x198403c80d30962 0x15c71d83ff0e1e) (w 0x1b406980230962 0x11c035805310de 0x20b400388990096 0x8601087e9004e))) (q (q (w 0x155a023c0650731 0x1c3b740218042 0x12e01e88610042 0x12c437800715e9) (w 0x46435c40218042 0x2c00686d68097 0x1ae471817480a7 0x5d2039c46902e9)) (q (w 0x1094570407584e2 0x9c144822880f3 0x7641b786768107 0x22e4608866810b) (w 0x34cc178830b0109 0x23630d86af0542 0xe3c206845b11f9 0x25e22a86cc811f))))) (q (q (q (q (w 0x2660d881af04d1 0x14f404dc3710e29 0x2961b883f8813f 0x1352059c27702e9) (w 0x78205bc6fb0842 0x25ac19440bd818a 0x20ec422881d017f 0x30e346895b111a)) (q (w 0x18d40b584f1016d 0x12c400a40b78d1a 0x326259837e802b 0x2b5206ec0c31071) (w 0x211442085170cde 0x223427888dd1076 0x39e045811b0232 0x2872072c0e50a59))) (q (q (w 0x1aec0ba40ed80ae 0x3c61e7862481df 0x141207ac31701a5 0x1a0207bc44309fe) (w 0x5207cc22106de 0x1a3436686610dda 0x10a200ac44d0c36 0xf240328447072e)) (q (w 0x175429c871306de 0x138c272846507a6 0x2c0a07dc58b09d6 0x107207ec54b0a9a) (w 0x3dc4b5837f0966 0x2f040fa80a281ff 0x3fc33c8da30c0e 0xa842f285af08c6)))) (q (q (q (w 0x40623181748147 0x40e275810b01b1 0x314082c52d0d72 0x34c23a84b115e2) (w 0x426067816c820f 0x11e29580470d71 0x11c06780cd06e1 0x4664d88866822b)) (q (w 0xeec322868907b9 0x1892090c40d00d2 0x4d608d83f110d2 0x1a3437e811b016d) (w 0xcac18e84e2816f 0x179448d861509d6 0xfec22f41398216 0x26e4021413b8896))) (q (q (w 0x1eb404481458386 0x20ac3c680cb07c6 0x10cc43f4147818a 0x117c2758928829f) (w 0x2bd4258804882a3 0x235407e415389e2 0x55e48a883682ab 0x4220acc44b1069)) (q (w 0xeec1c7410980ca 0x1bec1ec83390736 0x56442086cd09be 0x20ec3f9883f106a) (w 0x198440a816c82b7 0x57e38186e70e1e 0x6c40da872b0ffd 0x7c40d7808482c7)))))) (q (q (q (q (q (w 0x218419a87c0810b 0x11c38180fe82cb 0x1dec43487f70be6 0x1dec439886710ae) (w 0x1ae438180e682ef 0x108455e40e78be6 0x245427888630dfa 0x14fc41b868d0a56)) (q (w 0x20e441b883501ce 0x5d2073c02702ee 0x38e07181778066 0x1fdc434811501fd) (w 0x17cc38180b710e6 0x2f40b080e30303 0x54a071c68d0c6a 0x38c42b8859145a))) (q (q (w 0x20d2071c0e702c2 0x38c3f9883701ba 0x502071c02701ce 0x58401388251952) (w 0xdc4057833681cf 0x1c0c13b80ff042a 0x15c004828f0c6e 0x19043be86ff0dee)) (q (w 0x5d427881f315ca 0x784416800107b2 0x156407380c51062 0x24e44108823104a) (w 0x38c3f8881d104e 0x2c0464001804e 0xbc473e81170fee 0x14ac35c877b0b6e)))) (q (q (q (w 0x1a0c4b2868d0c6a 0x162c01940e38542 0x37c40ba82210302 0x1d4c11f868d0c6a) (w 0x33406783630cfe 0x39e08d891d0362 0x46c073815310b1 0x219c0c0885681cf)) (q (w 0x42ac80e301ce 0xe3c22d84908003 0x223408480dd0096 0x20e441b883512d6) (w 0x441d87f3108a 0x17cc34687030c6a 0x2dc4124001804e 0x9c40e88211046))) (q (q (w 0x21ea000c001016f 0x11438580330202 0x1f142558aa5013a 0x1fe45138bfd08ca) (w 0x20e406282a110ea 0x15408b808c813b 0x18dc084809d0d72 0x186c51d86350e82)) (q (w 0x1fe4150868d0d06 0x584013887f1072 0x28a04ec0010ab2 0xa3c11084950f12) (w 0x15c1b182770cfe 0x5ac0d88215047e 0x33c066891d0ea6 0x17cc3ac874b0e06))))) (q (q (q (q (w 0x1a0c4b2868d0c6a 0x17ac1be40a382ea 0x10b41f8854f088e 0x11941c982f30ba6) (w 0x1a3437684ab095a 0x1dba06ec6830e82 0x59c06380dd0962 0x33c06285590146)) (q (w 0x114a051c0150542 0x1b9419d83df02aa 0x26435d80c70732 0x186c4c680a300ce) (w 0x33c06684c70ab2 0x3761b880fe8147 0x17cc38187f31076 0x28c42280cf019a))) (q (q (w 0x9aa051c001013a 0x38e25584ad08de 0x6bc13c808d0d9d 0x45c0ba82f10392) (w 0x259402b805f00ca 0x1a0c29586b91442 0x372046c5590542 0x9e40e482f10546)) (q (w 0x1940ba877f051e 0x1c0c4b2805700be 0x17cc341852b1442 0x23442287f31076) (w 0x2a9a02fc09d0146 0x119425580450252 0xa84432831b144e 0x18dc3418741106a)))) (q (q (q (w 0x26c29c40658c36 0x216c11584630ba2 0x1a0c3a082a10fea 0x32c03287a2811b) (w 0x17c0008161018a 0x19d404681d880cb 0x45c185800b0722 0x14ac35c85e105e2)) (q (w 0xa84341896500ca 0x17c43288350fea 0x13ac56f405f8ab2 0x222425880330a5a) (w 0x2f407780c508ea 0x17c00080f30216 0x3a1c2964065818a 0x19442c8129011b))) (q (q (w 0x31407988890962 0xca032c00100be 0xc4079409b83ba 0x42c087803183ce) (w 0x27600081610d72 0x56435c81030df5 0x26e000809b013a 0x17c04d8a2102e9)) (q (w 0x141c0a4409b80ca 0x41406c8aa70962 0x1ae40858aab08ea 0x19404d885902c2) (w 0xbc202fc00100be 0xa846998117010a 0x1eec28484e480cb 0xa3c6628a83010b))))))) (q (q (q (q (q (q (w 0x21204dc3e9004e 0x32c435d88af0216 0x1df41f4809b02ea 0x20840b0801501c6) (w 0x1a3431a8831030a 0x207400080c5004e 0x5602f8027104a 0x1c0c00a804701fd)) (q (w 0x208441288310be6 0x17c3f8881d104e 0x402f80a7004e 0x11043664001804e) (w 0xe94258843d0116 0x14ac35c805701a6 0x14ac4ee86cc802b 0xf40004047874a))) (q (q (w 0x28401d897680bf 0x11c36680c50882 0x21600080d30962 0x28402b898910cd) (w 0x17c0428015018a 0x12c457a40018002 0x21441c401581a6 0x11407140018002)) (q (w 0x17c1fb81c680bf 0x216c06280cd019e 0xddc50c40858fea 0x21cc3d285e5061a) (w 0x26dc4b681648137 0xc0c6d7409d9322 0x600380008143 0x4f44168d510e55)))) (q (q (q (w 0x86010887a8147 0x6bc0e9888108c5 0x28c1508a0d1b9e 0x26343418965043a) (w 0x8401380010c36 0x2f644084528147 0x376140827f07a1 0x42a080270f61)) (q (w 0x28e0ba80a301cf 0x3be41181531049 0x3ce01380a31272 0x46c3fb886908a5) (w 0x152c2a4855e8203 0x1a0c54a80bd01ba 0xba410e87370366 0x40435c815d019e))) (q (q (w 0x5d4010800101e6 0x139a051c0070146 0xf4c2ea8a8f08ca 0x1374570832f065a) (w 0x1ec4085882b027a 0x1d042f987590042 0x15043458a790d06 0x301205ec0270002)) (q (w 0x28c01084dd042a 0x15c00080271056 0x18d405e816b0f62 0x401385410d1a) (w 0x28c0a98032817b 0x9c05e88231272 0x16ac09c8894817b 0x1d042f987590002))))) (q (q (q (q (w 0x11fc23540f38d06 0x14dc080c5d50ba2 0x33c1cc86f501e6 0x45c08d86830e82) (w 0x25fa079c1630542 0x174420d85ad0436 0x2c1b780650a6e 0x3cc2958d3305e2)) (q (w 0x1d044b2825b02c6 0x1ec415081170d06 0x28c0108541004e 0x1652005c001017a) (w 0x1bec22f832d07b6 0x1c0c37283cd09b2 0x1a2c53c85f30eb2 0x39f2032c5ab10d2))) (q (q (w 0x754295800d138e 0x2be40328399019e 0x2c46687f70b56 0x28c01980210236) (w 0x1a0c54a85f30e5e 0x132005c001017a 0x189444a85e50b02 0x40429b8881069e)) (q (w 0x6c41c780030de6 0x1d4c150891d047e 0x1d2c01384c70f62 0x13634187410be6) (w 0x1a2032c15310d9 0x191c1e6845f11fa 0x2be4434836306e2 0x1cbc38185ab02a6)))) (q (q (q (w 0x1a3431a816b0be6 0x96c010816300d3 0x1ae406780cd0066 0x334067804d00ca) (w 0x842a0800b0d72 0x405e80a30066 0x3ec22f400b800e 0xa8430483ed10be)) (q (w 0x220408b810b0a86 0x1bb42f987030ffa 0x13634187410d1a 0x1c0c13a815110bd) (w 0x42c02680010be6 0x446680271056 0x136005800110f2 0x2c041823519a5))) (q (q (w 0xc2051c0010a86 0x12cc2ae403182c2 0x1c5421f853d0972 0x1a0c54a81810732) (w 0x2eb408d88690fee 0x2f62f9872f0aea 0x754295800d138d 0x363418a95019e)) (q (w 0x162c0188e7d017a 0x28c026810f0216 0x29c49c40318016 0x9c0518031017b) (w 0xc0c0e78bc08063 0xd4c1bc83f10c4a 0xa3c0d481090696 0x5cc42c874d0662)))))) (q (q (q (q (q (w 0x334c1e983ed042a 0x1fe443a810b0c12 0x2094150810f0f8a 0x18d40418543004e) (w 0x1a0c4b2868d0dda 0x1f14498861b0c6e 0x2c00080310116 0x3e2018c04d021e)) (q (w 0x247406681b1047e 0x342026c0090ea6 0x12cc20884b90702 0x15d43028d07175a) (w 0x1fc4413883119fe 0x1c6c0578353004e 0x20c66982150d3a 0x17cc3a5872f0a86))) (q (q (w 0x5ac026882b0012 0x435c868d0c6a 0x2c2c5825b0062 0x23ec1d34083804e) (w 0x2224258852d09d6 0x20c35c80c508ea 0x20e00580310002 0x11d429a82c3095d)) (q (w 0x5ac026887f0f62 0x1ae431a8a95018a 0x209443c868d0d06 0x162c00080270106) (w 0x20e018800b04b6 0x2dc20f89830241 0x1fc400485f30e06 0x13441288230e86)))) (q (q (q (w 0x1ae4346863502d6 0x2c013858b04b6 0x215a026c0830062 0x20c0c081530172) (w 0x208a045c0310016 0xc4013808b02a6 0x14f438e40838106 0x4543c38715181e)) (q (w 0x15c3418a950a3e 0x2094346863502d6 0x1a72045c7f9004e 0xe4c10a89c705d2) (w 0x22c42c8029180a 0x209443c887f116a 0x3140b580570106 0x1a0c35c8635152a))) (q (q (w 0x4013804d0d1a 0xc6018800b0b16 0x1365108d4305e1 0xb144328257029d) (w 0x85c0fb8985060e 0x74c32687391782 0x1c5437a81010a72 0x45c0b380990732)) (q (w 0x186c4c687410b16 0x1c9402680cf098e 0x2594150800b0a86 0x401881750d06) (w 0x37344324083804e 0xf3c5e082c10c4a 0x1fd442d8d43042e 0x20c35d8753123a))))) (q (q (q (q (w 0x2c0138725009a 0xc4341896502ea 0x20e15080010a86 0x1ce413e83fd06f1) (w 0x27cc10a83030356 0x373c5e0878502ce 0x23344fe809105e2 0x25940ba80270236)) (q (w 0x150c30d898d0d06 0x2b92045c2a10002 0x28e439840707ba 0xb040518dcd01ad) (w 0x97c1b18bc10dc6 0x33c0d8821704c2 0x5ac3a9891d019a 0x20c04586bb0d72))) (q (q (w 0x5d4005858b0542 0x1a3437e86350be6 0xc4341874112ca 0xcbc06e89108107) (w 0x13442f885b0147 0x288402b8063039a 0x2594085825d0a56 0x13630d898d0d06)) (q (w 0x23ec38580450f45 0x11d4258852d09d6 0x1ae406280cb1112 0x39f205bc04d0d76) (w 0xa041758135060e 0x193439c832f042e 0x1a0c4b28167019e 0x9c00089fd119a)))) (q (q (q (w 0x28a05cc11b0fee 0x2e429582f100c6 0x46c46689fd10d2 0x26343418965004e) (w 0x27a051c0010c36 0x15d4432409f836a 0x2a5442f8d430abe 0x281205cc6bb0d06)) (q (w 0x2e40a3802903a6 0x3340678057013e 0x22b435c816b018a 0x9c04180b70146) (w 0x18d40ba800b0b16 0xc43418a950d1a 0x2f4c0be40838002 0x1ce41f3827d008a))) (q (q (w 0x373c0b387c5042a 0x2c085810f0116 0x1e1c02c861b131a 0xc0c2a188790122) (w 0x32c3d380c51782 0x5d43a282a1031e 0x43418965004e 0x18946e6887e80b3)) (q (w 0x24741608217079e 0x2f040c780590ea6 0x21d434189650542 0x5d404187450ff2) (w 0x16601380010062 0x4013804d0145 0x2241f18144809b 0x28f442c80c500ae)))))))) (q (q (q (q (q (q (q (w 0x13435d86b902d6 0x21e4048878700b2 0x9c34686350106 0x401881750016) (w 0x32c4043845e809b 0x42c49c87251042 0x25a02cc17502c2 0xeec1b840838972)) (q (w 0x20c4041837f169e 0x208c3a1814508f2 0x15c03183e30e4a 0x22b40b588210efa) (w 0x18d437680590d76 0x150c2f9868d0e06 0x209c00081750b16 0x29a02cc0270fe2))) (q (q (w 0x9c0774087804e 0x209402c80bd010e 0x9c026800b0062 0x1c6c05082ee8017) (w 0x9dc13c82150392 0x2a018c68312ca 0xe4c014400b800e 0x14ac65f82f08053)) (q (w 0x102a026c68312ca 0x117c08f842d075a 0x20d40ad81591402 0x17cc38188391076) (w 0xdc40b3868d0dda 0x1fcc40e80cd019e 0x32d41d7839c80b3 0x21e420883f133a)))) (q (q (q (w 0x133c0db83c50b2d 0x17442ea810105da 0x16420f808705d2 0xc1c886f30db2) (w 0x1fcc41d80cf019a 0x1d0454a881d107e 0xe42080e10d06 0x165c2c882a30481)) (q (w 0x139423283d30baa 0x117c41b84eb09c6 0x20e440e883502b6 0x1a0c3a085f30e06) (w 0x14c070868b14f2 0x20fc42080270a56 0x103202cc0010016 0xf441b804b1306))) (q (q (w 0x14ac0298059083e 0x20e441f87f30006 0x9c2f987031082 0x42c12d800b0002) (w 0x1fcc06188348007 0x2be40644053906e 0x20ec2d58af5108a 0x20dc41c8001107e)) (q (w 0x1c7c02183f70016 0x1e7c044837100a6 0x33c065825d019a 0x20e440e87f3018a) (w 0x9c2f9872f1082 0x10e001810b0016 0x4ec27580d9106d 0x20ec41a876f08be))))) (q (q (q (q (w 0x1bb42f987030fe6 0xb1a02cc10b0d1a 0x2be42068451001a 0x260c48a8af509e2) (w 0x1d6439787030b56 0x39c41b804b0be6 0x10c2958059083e 0x20fc3f9883b0006)) (q (w 0x441c8027103a 0xe12d800b1082 0xf3c1be896b1089 0x280422f84811716) (w 0x20e43f9883b106a 0x29e42f987031082 0x207400186b90d16 0x2c00080e1004e))) (q (q (w 0xa6014899c8087 0xae44bf836f14c5 0x9e413d80eb042a 0x10c01481c9039e) (w 0x210441f87f31076 0x1ae406680cf018a 0xc0b58057103a 0x9c005868d0c6a)) (q (w 0x1ec403440298002 0x1ae406780cd0052 0x20fc3f9825b0006 0x21042a08839103a) (w 0xe0058001004e 0x33c06680df0739 0x21044e888448053 0x20740e98683152a)))) (q (q (q (w 0x10e000883f004e 0x2be42e080290ac1 0x59c39c85ab122a 0x1cbc42088390fe6) (w 0x74c3418a950be6 0x20743d88837107e 0x10c0008541004e 0x14c20f81530016)) (q (w 0x150441c87b1106e 0x5d402180270002 0xa9a029c00b0006 0xbc417780630576) (w 0x14c35c852b010f 0xc0ba81d30086 0x1a0c4b2881d107e 0x1c0058001004e))) (q (q (w 0x2a5404f855e8007 0x120c0e340438d06 0x10c1738d07073e 0x21140418575175a) (w 0x1fcc41d80cf019a 0x162c41c881d107e 0x17cc3a5872f0006 0x10e00080270016)) (q (w 0x23a029c1d3010d 0x14c422800d0106 0x107c0e688370096 0x14ac085805900ae) (w 0x1c0c4b280430d72 0x1fcc41d85f30d06 0x9c40e8001107e 0x1c001800b1072)))))) (q (q (q (q (q (w 0x8f41b782228087 0x33c0b3864d0e72 0xa44e34059819a 0x1a0c54a80830053) (w 0x20fc3f9841f108a 0x9c40e80011072 0x3fc42240878016 0x21c41a808986e2)) (q (w 0x1c0c41c87f31076 0x207406680cf0be6 0x3932043c00b004e 0x1d2c02188450bca) (w 0x21c17380010be6 0x21e013800b103a 0x260c206800d1089 0x1c0c41c883f0fe6))) (q (q (w 0x73441b804b04b6 0x107c00180570216 0x42f9852b0d72 0x21c013800b103a) (w 0xc0c72589f0801b 0x74c12182ef07c6 0x7340fe800d02ea 0xc40e883f02c2)) (q (w 0x1a3431a80430a86 0x15c085868312ca 0x2c04386b90a56 0x222000c001004e) (w 0x1dfc147804d0546 0x3974407810902ea 0x21c2958001106a 0x20743f9883b02c2)))) (q (q (q (w 0x17cc38180431072 0x9c005868d0c6a 0x14c0b64001800e 0xe33086af02d2) (w 0x5ea005c09d10ad 0x3600087d9142e 0x2454021c441100d 0x12e3f0803d0fbe)) (q (w 0xbac2f0800f06e1 0x1804228832b06fe 0x237448a8a8f0bde 0x1f7c4b78569023a) (w 0x20c02587e9007a 0x1f8c3e987e10fda 0x4085800d17ca 0x1abc346895b083e))) (q (q (w 0x1fc2f987590c36 0x3e27586fa801b 0x24541e984411865 0x12e3f087df15ca) (w 0x3434686fd0002 0x261c355404d807a 0x14e41c883709e2 0xd2c10a83030305)) (q (w 0x150c3a9891d1a66 0xc6147803080ff 0x27f457281711229 0x349443940878e8a) (w 0x1f94701408990da 0xe4c51c88790296 0x177c2f18089086a 0x5d404382f1052e))))) (q (q (q (q (w 0x1fc43185350062 0x1a3437e802700a6 0x17cc3ac861b0d5e 0xf40068683152a) (w 0x26d404980c500e2 0x5441b407f809a 0xa441e540159072 0xd2c10a830306f2)) (q (w 0x543a9891d1a66 0x314049807f07de 0xf402689b500e2 0x3430d86af004e) (w 0x1a3437e804a802b 0x150435285968097 0x283410e88630a6a 0x24c029803102ea))) (q (q (w 0x12c4da8071018a 0x3400a8021007a 0x922006c001004e 0x14d42a185d508ca) (w 0xa8448e82150b4e 0xfb43ec86830e82 0xc64c1864e802b 0x1f12025c63d18c1)) (q (w 0x318424b404d8296 0x14e4aa814b1532 0x1c641b89830efd 0xf5c2e185351645) (w 0x34c3f385750aba 0x20c25884b309fe 0x1fb447784a90df6 0x17cc397841f0fc6)))) (q (q (q (w 0x1dda03fc683152a 0x79a043c7df1306 0x52c03b82a50d7e 0x1e1402588fc8113) (w 0x1a344ad80870112 0xc4076404b8002 0x3d408589df02f6 0x237a044c545141a)) (q (w 0x2df42a088630126 0x8402981750112 0x9c03880870096 0x2634346895b0002) (w 0x342f9872f0c36 0x52c092400d807a 0x21fc41c80010fc2 0x12c32e804c8097))) (q (q (w 0x343f0883910ce 0x305a006c001007a 0x305a025c0270002 0x360008027001a) (w 0xc1c18583b91605 0x1fb4521896b0aea 0x1cbc3a586fb0902 0x17cc280876f0e06)) (q (w 0x1f4c3f087dd0fce 0x25e4007404d8002 0x134007c01b0862 0x2d543d34053801a) (w 0x181c23284b1061a 0x22d42f28a270e02 0x20e443c82a110fe 0x1a0c3a5874100a6))))))) (q (q (q (q (q (q (w 0x136006804d0be6 0x25ea029c12f0939 0x22e3f080898a02 0x291c24e408f8002) (w 0x2766288a00812f 0x25a04fc15902ad 0x34026808f0a86 0x23e013858e809b)) (q (w 0x286c1e48b7f0ba1 0x1a0c04186fb0e82 0x1f643f685010542 0x2862ac80010fc6) (w 0x282051c12f02f1 0x34026858b001e 0x174429a80528143 0xa8434187410bca))) (q (q (w 0x2843f0883910fe 0x13c43a740538002 0x237c06280d50136 0x27c346895b0137) (w 0x14c000800d0112 0x1c546d180508143 0x17441a984650a72 0x15642f284c9144e)) (q (w 0x1d0430d86af0542 0x1fe4433887f0d06 0x162c05088751072 0x14b2026c053009a) (w 0x1c4c1e4837b08f6 0x286c51385d10a72 0x1d043f187ed12d6 0x1a344ad80f70d06)))) (q (q (q (w 0x17a42d6862c80a3 0x17442408b0306fe 0x15d4041873d1716 0xa844e5876f08be) (w 0x1f643ee87e70fda 0x1a344ad87e30fa6 0x1d0454a85f30e5e 0x14e3458a790d06)) (q (w 0x28604e80d50145 0x2743c5805712a1 0x28e41b883502b2 0x217c43285e51449) (w 0x22dc1ea8a0c816f 0x257c062817500ae 0x4bc46f869702f6 0x28415080b70ede))) (q (q (w 0x1a0c3a0861b0d5e 0x286000802100a6 0x14c050809b013d 0x1a344ad80210002) (w 0x321a029c04d001a 0x5d43a2821d048a 0x20e4019887912c2 0x1a2c53c8021004e)) (q (w 0x257a029c04d00a6 0x274051809f825e 0x1a6204ec0010fb2 0x1f7c10f83390d0e) (w 0x2863f1868d0dda 0x13ac050831d15bd 0x1fb43b7845f0106 0x1a344ad87dd0a02))))) (q (q (q (q (w 0xa842ac86830e82 0x5ec2528d368143 0x237c34b812f0d4e 0x4050809b004e) (w 0x14c04e895b0a8a 0x134010868d0dda 0x297409c4053801a 0x21fc10e8a0d0c72)) (q (w 0x14c41c803302ea 0x17cc34187590e82 0x1360268021001a 0x256c27881510fbd) (w 0x14043ee868d0df6 0x13400687e10002 0x26e04780538002 0x2eb41e4847306f5))) (q (q (w 0x74c2af853d0e26 0x20c2ba809b02ea 0x3442f885b10ca 0x17cc397858b009a) (w 0x279a04dc683152a 0x27622f831f0942 0x112c04e891510d9 0x340478175001e)) (q (w 0x1cbc346895b00a6 0x136a04ec09b0be6 0x26c04e845f001e 0x1a344ad8053001a) (w 0x9f40ed889e801f 0x26e00d897915ba 0x1e1c047830102e9 0x22d404d89230336)))) (q (q (q (w 0x134006800f10b2 0x14fc04b400f80a6 0x3e029804d001e 0xf2449985af0371) (w 0x117c2d585810bfa 0x1fb44b3876f12d6 0x1f8c3e987d90fba 0x1d64397868d12b6)) (q (w 0x35420a40538be6 0x11d43848adf0036 0x4029868d12b6 0x134007800d0042) (w 0x24540cd8978809b 0x1a2c41a88570016 0x66c31f87688017 0x1a344ad845f13ce))) (q (q (w 0x8400080530016 0x2e007800d009a 0x1e1c00d819b0b0d 0xcc42c8175005e) (w 0x34000800b0fc2 0x40138c17001e 0x139408580148017 0x150a006c3ed0002)) (q (w 0xfb40068ac9040e 0x11542338b4e801b 0x1afc48181430e86 0x1bf43f187b51aae) (w 0x1ccc288400f8d1a 0x3c0d381a90eee 0x107c005868d12b6 0x1f7c3f087d90b16)))))) (q (q (q (q (q (w 0x150a006c00d0002 0x3e0d087250176 0x1e1200ac00b001a 0x1c415084570da6) (w 0x1bec4ad863705c2 0x6e630868d0c36 0xbe25880d3116d 0x6740d180150035)) (q (w 0x162200ac00b001a 0x1f14150800f012a 0x340ce80151072 0x140c608400d8016) (w 0xd3c182843a801f 0xa141e681750c5a 0xedc13e8d1d03f2 0xf5c4d788fd0a22))) (q (q (w 0x3c3da81a90eee 0x1d6463887210f2e 0x256c35786370e5e 0x1f84346861b0be6) (w 0x43f187d30fb2 0x3a00ac00d0016 0x22cc3de400f8b56 0xf400d404d8efe)) (q (w 0x2c00a819d0346 0x87408987368037 0x1f140198175113e 0x6c43a88390ff2) (w 0x8400a81a3033a 0x325a006c00b001a 0x1a344ad800b0e42 0x43ee87e10ede)))) (q (q (q (w 0x12140f34015801a 0x25e40ce86fb1d0e 0x3400580150346 0x289c2328ca2801b) (w 0x1624085887f050e 0x1f1415086830e82 0x540ce800d1072 0xc34354400d8016)) (q (w 0x1fb439987970fce 0x2ad4378401595fa 0x1dd43ca87cb0fa2 0x256c39080148037) (w 0x4006800b0d1a 0x1dcc2ba82aa802b 0x112447684570f26 0x6840d1819d0036))) (q (q (w 0x5600580150037 0x79c22480f512f1 0x2bf429f81a3033a 0x4006800b002a) (w 0x1bc2c78174802b 0x186c34186af152a 0x292443f802710f2 0x219a038c0010fc2)) (q (w 0x1c429f865d0f62 0x6743e28839004e 0x2c00a80010fc2 0x3c678400d801a) (w 0x17cc2ba875907ae 0x2c3ec87ed0fce 0x6c00680010042 0x6a403f40158016))))) (q (q (q (q (w 0x394007896f0f6a 0x8400087d900a6 0x3a00dc5f30eb2 0x1b32007c5f30eb2) (w 0x13400789cd05c2 0x6c0d081a3033a 0x5400680210016 0xa7c1238984801f)) (q (w 0x20402d81cb0532 0x1b8439b872b0e5a 0x20e410e85f3003e 0x1e1c3e28a5d06aa) (w 0x68c0ce8175113e 0x3c3f088390066 0x2c000800d0042 0xffc01e89e68003))) (q (q (w 0x1f02005c68d12b6 0x1e543ba89cd15b2 0x342818748801b 0x3e1478174801b) (w 0x5d200ac25b03d5 0x9cc0ba401b8466 0xce13d8174803f 0x5d2026c23102e9)) (q (w 0x96c44f4053851a 0x1c6539817480b7 0x1a9a03fc9ad02e9 0x3ac0ba408184b6) (w 0x2564878174811f 0x5d204bcc1b02e9 0x28a40ba409b98ee 0x2864968174813b)))) (q (q (q (w 0x276a051cce102e9 0x29ec0ba40b784b6 0x2ee51181748173 0x5d205ec48f02e9) (w 0x8440ba40c38d36 0x34612781748193 0x5d206ac52102e9 0x96c13140a98152)) (q (w 0x376126817481af 0x206fcd2b02e9 0x1e2a000c04b000e 0x1742025c44f00c2) (w 0x282030c54f0a92 0x173a050c0d70a7e 0x10ca06bc9e70df6 0x444ba40e188ea))) (q (q (w 0x39e25886cc8023 0x2046c08d10b1 0x150c06140eb864e 0xfcc45c40ed8002) (w 0x33e40298097013a 0x30c00d806b0c96 0x2029c0ed0002 0x137444a404d809a)) (q (w 0x276242885e812f 0x2e461840c389ba 0x21e452e897e8173 0x9413e820c81df) (w 0x27440e48033003e 0xce4d08000803f 0x5ac29580ad0789 0x9f411e881100ae))))))))) (q (q (q (q (q (q (q (w 0x259c53381c90026 0x14dc2ba89d10eca 0x186c33085f30e5e 0x274075869111ea) (w 0x2e400040138186 0x2194742845e815b 0xcc0f380ad0026 0x1c0c0108177007a)) (q (w 0x4e029804d0be6 0x2019c0ef10f5 0xd7400040ad855a 0x30e11b80008173) (w 0x200dc01b0001 0x4ac00040f38266 0x3de098800081eb 0x207cc12d0001))) (q (q (w 0xd8400040fb824e 0x4061a2800081ff 0x2081c3430001 0x2e9c00041058692) (w 0x1fe03f80008213 0x2087cb3f0001 0x317400041138912 0x45e5588000822b)) (q (w 0x204ac0950001 0x340c000411b9a22 0x26e04d8000823b 0xa9a08fc0eb023d) (w 0xc4c000412181d6 0x49e3388000824b 0x2094c8d30001 0x175c000412b91c2)))) (q (q (q (w 0x28e0518000825b 0x2039c0730001 0x1f3c000406b80d6 0x4c654f8000825f) (w 0x2099c3b50001 0x2f400041358c96 0x3260648000817b 0x209ccae90001)) (q (w 0x344000413b8e0e 0x5061d9800081a3 0x206ac0d50001 0x3ac05441439326) (w 0x37606e80008153 0x203ac0750001 0xf04000403f807e 0x60608000828b))) (q (q (w 0xa02cc0eb00b1 0x1c403e400381d6 0x2c409e85d480e3 0x2b7a057c0cd015e) (w 0x20bc23a85fb0e1a 0x14c2a080b185a2 0x16ac21340138026 0x1374415405390da)) (q (w 0x69c0d487688183 0x7e00f805281d7 0x208a029c0fd10b5 0x25e207ecca9122a) (w 0x23c63086fb0136 0x4ec05e80130256 0x18e204dc007009a 0x5aa00dc2150036))))) (q (q (q (q (w 0x1d402b812b13b2 0x198400d800702ee 0x2f404d87e10c36 0x7c010401b8026) (w 0x23d42f9872f01a2 0x4c02680ed0d22 0x940b58086803f 0x4d4035807100ae)) (q (w 0x186c2f986610e06 0x6c0858013003e 0x32200fc007009a 0x1984044816b00ae) (w 0x6c08580130c36 0x22940344025803e 0x33434888f50aea 0x1a2038c6b9019e))) (q (q (w 0x33c06680711006 0x1b443740698d72 0x3f403280691132 0x42c00980250112) (w 0x4e003801f0036 0x5ac02b80dd02ed 0x1f84085861b0cc2 0x4e00380130036)) (q (w 0x1dbc22f88f907f5 0x1bb42f987030896 0x14c3488a6d0d1a 0x262a00dc5f30e5e) (w 0x9c009401f9c6e 0x13743f4401381aa 0x137443740258fce 0x304416405390da)))) (q (q (q (w 0x1b608b807c80d3 0x1ae2038c34b0205 0x1a3431a816b0012 0x1d604b88988013) (w 0x2262a2889b0025 0x279a04dc04d0209 0x5dc4bc850501d6 0x306026812e817b)) (q (w 0x1f2064c04d022d 0x26c05680c901be 0x26e009804d0182 0xdc03940ad81e6) (w 0x1ac05c8cf8806f 0xde04d8a47006e 0x11dc0548b9d0d71 0x1fc60585bb071a))) (q (q (w 0x4c408e81c1012a 0x42c01b80a30252 0x26c0568a47009a 0x3292039c089006f) (w 0x1da436683210962 0x23c0bb80bd12f2 0x314346895b001e 0x5ac02b80b30176)) (q (w 0x26c08580130d72 0x18d40568545009a 0x3e01b80730d1a 0x1f7428d80fb0f69) (w 0x1cc00787e90fbe 0x26c0858037015a 0x1ac03e400f800e 0x3c00980df026a)))))) (q (q (q (q (q (w 0x122007c027009a 0x462009c4b10222 0x10ac42c403793b2 0x13634686fb0dda) (w 0x313a007c0d5001d 0x1bec3668c4d09e6 0x1c22080d680d7 0xd2c07f8cc7007a)) (q (w 0x1d12039c2b30206 0x121a018c9fd0062 0x1d4326889100e2 0x1a4012801f00ce) (w 0x85400782b30186 0x2443c9401f80e6 0x4ba038c7ed112a 0x1640b5401f803e))) (q (q (w 0x1a3431a80990a56 0xdea039c69112fa 0x1c4c2bf847d0802 0x14e42e385c51236) (w 0x13c2e8827f0b66 0x17cc39785e5144e 0x1a0c3a0806112ca 0x7c061813a809f)) (q (w 0x1d610a813a80c3 0x1fe03a84dd0041 0x139402984270065 0x1a44536859507a6) (w 0x22445ae84eb0b56 0x225403a85f30eb2 0x7e00f806100fe 0x14e348897d04c9)))) (q (q (q (w 0x14ac10c81cb01e1 0x1a444be805304ce 0x7c2a18a4680c3 0x3cc032887880eb) (w 0x15e41a640658216 0x274404b85ed0a96 0x23d401085371c8e 0x1d0405780090d22)) (q (w 0x74c08586b90d06 0x3c00f807500ca 0x1f841e485048013 0x1a344ad87390b82) (w 0x6e40e986d7075e 0x17b43f180250432 0x1f4c34187411396 0x23d43f48e470af2))) (q (q (w 0x243f380750d22 0x122c21c4065801e 0xf4c032805704be 0x1a44536802515c2) (w 0x1fa436b83931396 0x243f381d300ea 0x1e40324025801e 0x1a4453680250fba)) (q (w 0x1d43f486d71396 0x3c00487e703a6 0xf4c01685628013 0x2b84130825f0b8e) (w 0x17cc39780690b56 0x1a2c53c8683152a 0x15c416882b027a 0x1f5c35d816b1042))))) (q (q (q (q (w 0x42c30d86610012 0x26007801f00ea 0x44a00fc2050d71 0xb9402740258186) (w 0x92016c52f060e 0x186c330816b0216 0x53414b813880cb 0x22c3f0850100a2)) (q (w 0x156403280518fba 0x2f9a032c0090b16 0x1a609681031d0e 0xa5c2f08307009d) (w 0x162c0b4810b00d2 0x1d6434686350fea 0x21442b404f8be6 0x59c01681530966))) (q (q (w 0x20c50c87a3009e 0x1fd42c5855914c2 0x2403385f30e96 0x3c03388650456) (w 0x1564028402d80ca 0xb601680090b16 0x6e242801b023d 0x9a41748a2710fd)) (q (w 0x44c553821508ca 0x1d0430d898d00be 0x1e9c062800f0d06 0x13d4052404f8196) (w 0x21d44338b5d0856 0x13c010887f1a92 0x17cc3ac86ed0036 0x33430d898d0132)))) (q (q (q (w 0x5ac085852b019e 0x6e007868d0c6a 0xd2c3e081a70281 0x246c30a84eb027e) (w 0x38dc11588650f46 0x5ac065810b0036 0x1d6434686350a56 0x6a40a0401b8be6)) (q (w 0x28bc085813f0f82 0x13e1a584eb001e 0xdc453080830799 0x18c02786b9019a) (w 0x8ac30a87f510b6 0x38dc48d85f30eb2 0x2400d806710ca 0x1f8200dc00f005a))) (q (q (w 0x532027c21f1566 0x1f842808ab316ee 0x1f7434686ed009e 0x1fa450d838709d6) (w 0x502016c01b005a 0x13ac07f81a901ea 0x140422f808b029a 0x1a344ad87e10fba)) (q (w 0x3c00d802d145e 0x4b4005887e8037 0x175436e82970bca 0x2bc429a84b108ca) (w 0x5ac085889b01a6 0x14ac31a8741018a 0x2762005c68d0d06 0x12c42ce80470256))))))) (q (q (q (q (q (q (w 0x73444d80d3152e 0x7c0b3801f0216 0x2400d800b00ae 0x2e004801b055e) (w 0x23ba00fc5450cb1 0x2bd436687df0246 0xe9406987e10962 0x7c00580090036)) (q (w 0x2e004800f0036 0xf4c2758b810f75 0x1bbc559845f0a06 0x3f4412401b8e1e) (w 0x14142758124803f 0x15406280e302be 0x614654801b0cc2 0x6e412800f1042))) (q (q (w 0x32a4016c15f11ed 0x61400d8823104a 0x240078cb11042 0x614069800b0fae) (w 0x1c01380090016 0x2e25280808013 0x5fa00dc05b1525 0x10401c84e90016)) (q (w 0x151401380090226 0x6a005c00f004a 0x17cc4ad872f0ed2 0x2c54389790d1a) (w 0x257c0128021001e 0x2a1c004400b8012 0x85400680328037 0x244af8113024e)))) (q (q (q (w 0x2162006c68d12b6 0x279c37d8031016e 0x186c4c6868d12b6 0x6c006403392f2) (w 0x2407c800b004a 0x1bec25f8c2c8017 0x85401880ef0e6e 0x4bc4f3816f0082)) (q (w 0x2634346895b024e 0x843418a950c36 0x2452c8027001e 0x151432c803d0016) (w 0x2c0128027001e 0x2c07c80088017 0x36c0f04009800e 0x3d406c400b8012))) (q (q (w 0x6e001861a801b 0x46a006c4eb0019 0x21c408a402588ea 0x1eb402c81528073) (w 0x27cc06587a70f32 0x2e013800a8083 0x186c510800310bd 0x1ca027c00f0012)) (q (w 0x13a028c7ad00ce 0x1443d140558196 0x2c007858b00aa 0x1fb42be87e080a3) (w 0x1443cb87dd0fce 0x29c00f400b8016 0x2e01380090016 0x57c47b80e10f49))))) (q (q (q (q (w 0x1e6400480110962 0x146225800f00ce 0x29c258802d1045 0x24007844b0022) (w 0x16ac02840118fe2 0x842ac866b0f4e 0x12016c00b001e 0x1ec42c868d097a)) (q (w 0x216c3fa87a310ca 0x444124005805a 0x32c4410882d0b56 0x3c0058027000a) (w 0x1ccc47f40058ab2 0x1f742f987030fc2 0x31c05f4005800a 0x1ea43d987a713e6))) (q (q (w 0x25f406580990162 0x17cc348804f0e06 0x19c01385410012 0x744124011801e) (w 0x443ce80a71046 0x9c002800b0012 0x1e8c02a88208023 0x4601380050022)) (q (w 0x150400880b112ad 0x16004800b000a 0x2e00480270141 0x18c09085f11421) (w 0x14ac35c8a3b10fe 0x3c01380cb008e 0x240028559005e 0x237408387a48023)))) (q (q (q (w 0x17cc38180110f4e 0x240028559005e 0x14b400687b48023 0x1e5c3f0895714ea) (w 0x142ac802f0022 0x2d417c400d8012 0x242ac802f001a 0x21b2006c005004e)) (q (w 0x46017887915ea 0x186c00880410005 0x14004800f007a 0x762c58027001a) (w 0x742a080090161 0x12e4014401d801a 0x1e643d987a715ea 0x74c00180cb13e6))) (q (q (w 0x186c54a801d0022 0x107c004800f0d06 0xe013800d000a 0x16004801b001d) (w 0xc344b28a9500dd 0x1e5c3f387ed0d06 0xe006800f0006 0x209425e8af505f1)) (q (w 0x24001879d1062 0x2401f4003804e 0x60d18000801b 0x279c013874f0066) (w 0x267a00dc5f30e06 0x94093806b0882 0x1ba00ec0090006 0x743d3887f061a)))))) (q (q (q (q (q (w 0x2a54006801b0022 0x3c012868312ca 0x460018009024e 0x24c2ed85e3070d) (w 0x279c2a080211622 0x6e07c8009024e 0x11d41a58ca3151d 0x7601080f70072)) (q (w 0x2164000804b0f0d 0x744f383110e9e 0x1d643818003024e 0x8434886eb0be6) (w 0x2782000c009001e 0xe940a180770346 0x76001800101a6 0x6a000c0110001))) (q (q (w 0x742a080010162 0x600880030012 0x463c282830dc1 0x401380170005) (w 0x54c42b4001800e 0x1dd4009852c8007 0x1c3bb87870f0a 0x1f41b68e22802f)) (q (w 0x40408b803b006a 0x3cc438810f0266 0x40d5800908ea 0x13ac1e9804c8037) (w 0x1c23a8adf021e 0x6c4bc800f145e 0x1cc04e401b8012 0x740398878803b)))) (q (q (q (w 0x2340098856803b 0x74007401393ce 0x3c0f3801300ce 0x3fc084401d8036) (w 0x7c045858b003a 0x1c013801b001a 0x3c0138032803b 0xdc2428012803f)) (q (w 0x79c00d89e7003a 0x4da009c01b0116 0x9607f80010356 0x9408586bb0005) (w 0x22c004800f0032 0x1b2001c0130036 0x1aec10a810b026a 0x26f400188590c72))) (q (q (w 0x24007801301fe 0x6c00e808b0002 0x245402d4003800e 0x6c4bc80110dc2) (w 0xc007801d0042 0x27c0004003800e 0xac0cf40118006 0x462009c0030002)) (q (w 0x444f3800d0df6 0x257c0858979024e 0x7c00180010026 0x4c0088003024e) (w 0x3601e8003800e 0x34c1d284c10389 0x4600180010356 0x279c00180430df5))))) (q (q (q (q (w 0xf8c0224013801a 0x2764039804900ae 0x1f84412887910ce 0x44007858b0026) (w 0xc00689e7004e 0x4343aa40138002 0x45c080806d0b0a 0x2cc454c81350742)) (q (w 0x400a8009198e 0x1b4200ac027001e 0x542208505116a 0x4c010868d12b6) (w 0x34008800313ce 0x514099807c8023 0x3fc4de800901f6 0x2600380010022))) (q (q (w 0x21fc03085f1070d 0x21d43fc882500b6 0x15c258852d0fc2 0x9c000802301a6) (w 0x8400789e70012 0x2e001800d0016 0xc447e89bb04cd 0x5c4ad898d0506)) (q (w 0x279c004868d0c36 0x9c005800f001a 0x34c49280e68017 0x39400140118006) (w 0x42c09540118022 0x14c31a821502d6 0x1e1c02d868d00ba 0x2400780110fc2)))) (q (q (w 0x1c2005c00d0016 0x1406284ad0612 0x245407488ed0062 0x277c15e84b109e2) (w 0x1a344ad800d010e 0x1a444f18683152a 0x24005800f004e 0x1e1c0488878800b)) (q (w 0x2c00287e1104a 0x1c0048027001e 0x80030156 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h56 h59 h61 h62 h69 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4011,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z998 82),(R u34 Z1916 34),Z3087⟩,⟨⟨Z357,Z4141,Z357,Z357⟩,(R u56 Z1189 56),(R u34 Z2128 34),Z3524⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),Z2344,Z3756⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R u56 Z2665 56),Z3904⟩⟩,⟨⟨⟨Z185,Z4038,Z185,Z185⟩,(R Z1046 u5 5),Z1962,Z3319⟩,⟨Z403,Z1248,(R u107 Z2200 107),Z3559⟩,⟨(R u69 Z646 69),(R u96 Z1432 96),Z2436,Z3801⟩,⟨(R u96 Z809 96),(R u107 Z1777 107),(R (R Z2748 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4060,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u18 Z1083 18),Z2011,Z3378⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1299 18),(R u107 Z2253 107),Z3596⟩,⟨Z694,(R (R Z1495 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3837⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R u56 Z2878 56),Z3949⟩⟩,⟨⟨⟨Z310,Z4109,Z310,Z310⟩,Z1141,(R (R Z2062 u112 112) u120 120),Z3467⟩,⟨Z574,Z1341,(R Z2324 u111 111),Z3663⟩,⟨Z724,(R u96 Z1529 96),(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨Z952,Z1880,(R (R Z2964 u123 123) u125 125),(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4020,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z378,Z4147,Z378,Z378⟩,(R u96 Z1210 96),(R u34 Z2137 34),Z3531⟩,⟨Z617,Z1402,Z2364,Z3761⟩,⟨Z782,(R u98 Z1735 98),(R (R Z2699 u120 120) u124 124),Z3910⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4043,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1053,Z1980,Z3325⟩,⟨(R u1 Z411 1),Z1262,(R (R u107 Z2218 107) u111 111),Z3574⟩,⟨(R u69 Z653 69),Z1452,Z2453,Z3808⟩,⟨(R u96 Z817 96),Z1799,Z2753,Z3932⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4083,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1103 82),(R u56 Z2017 56),Z3397⟩,⟨Z517,Z1311,Z2283,Z3620⟩,⟨Z704,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z917,(R u98 Z1838 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3954⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4125,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1155 u31 31) u55 55),Z2083,Z3489⟩,⟨Z593,Z1355,(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨(R Z747 u31 31),(R Z1551 u126 126),(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1887 69),Z2969,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),(R u98 Z1942 98),(R u62 Z3197 62)⟩,⟨⟨Z389,Z4153,Z389,Z389⟩,(R u96 Z1222 96),(R u98 Z2152 98),Z3540⟩,⟨Z622,Z1414,(R (R Z2379 u112 112) u126 126),Z3765⟩,⟨Z790,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z4048 u124 124),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u69 Z1063 69),Z1985,Z3333⟩,⟨(R u1 Z421 1),(R (R Z1282 u73 73) u81 81),Z2223,Z3582⟩,⟨Z660,(R (R Z1469 u31 31) u61 61),(R Z2460 u64 64),Z3827⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R u62 (R u56 Z2767 56) 62),Z3937⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,(R u82 Z1114 82),(R u56 Z2025 56),Z3437⟩,⟨(R Z536 u43 43),(R u82 Z1323 82),(R Z2297 u61 61),Z3637⟩,⟨Z715,Z1508,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z934,Z1850,(R (R Z2934 u59 59) u61 61),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z335,Z4130,Z335,Z335⟩,(R Z1176 u95 95),(R u107 Z2093 107),Z3496⟩,⟨Z600,(R (R Z1367 u31 31) u59 59),(R u62 Z2332 62),Z3697⟩,⟨Z751,(R u96 Z1649 96),(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨(R u18 Z972 18),(R u69 Z1894 69),(R u62 Z2978 62),Z3983⟩⟩⟩,⟨⟨⟨⟨Z159,Z4031,Z159,Z159⟩,Z1027,(R u98 Z1949 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z399,(R Z4160 u124 124),Z399,Z399⟩,Z1236,(R u98 Z2160 98),Z3546⟩,⟨Z631,Z1423,(R u63 Z2392 63),Z3787⟩,⟨Z804,Z1756,Z2732,Z3920⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4056 u112 112),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R Z1071 u81 81),(R Z2006 u111 111),Z3341⟩,⟨Z460,Z1288,Z2240,Z3589⟩,⟨Z674,Z1478,Z2511,Z3831⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1814 34),(R (R Z2801 u120 120) u126 126),Z3943⟩⟩,⟨⟨⟨Z305,(R Z4105 u112 112),Z305,Z305⟩,Z1126,Z2041,Z3460⟩,⟨(R u107 Z557 107),(R u82 Z1331 82),Z2307,Z3644⟩,⟨Z720,(R u62 Z1520 62),Z2594,Z3873⟩,⟨Z940,Z1866,Z2958,Z3965⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4135 u112 112),(R u69 Z342 69),(R u69 Z342 69)⟩,(R (R Z1180 u95 95) u119 119),Z2117,Z3506⟩,⟨Z606,Z1381,(R u62 Z2339 62),Z3735⟩,⟨(R (R Z773 u95 95) u111 111),(R u96 (R Z1653 u95 95) 96),(R u56 Z2654 56),Z3898⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),(R (R Z3013 u124 124) u126 126),(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4013 u124 124),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z999 82),(R u34 Z1917 34),Z3091⟩,⟨⟨Z362,Z4142,Z362,Z362⟩,(R u56 Z1192 56),(R u34 Z2131 34),Z3525⟩,⟨Z614,Z1394,(R u62 Z2345 62),Z3758⟩,⟨Z778,(R u34 Z1720 34),Z2683,Z3906⟩⟩,⟨⟨⟨Z186,Z4040,Z186,Z186⟩,(R Z1048 u5 5),Z1965,Z3321⟩,⟨Z404,Z1251,(R u107 Z2205 107),Z3560⟩,⟨Z647,(R u96 Z1437 96),Z2446,Z3803⟩,⟨(R u96 Z811 96),(R u107 Z1780 107),(R (R Z2750 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4062,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u18 Z1087 18),Z2013,Z3380⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1302 18),(R u107 Z2258 107),Z3601⟩,⟨Z695,(R (R Z1496 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3839⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3951⟩⟩,⟨⟨⟨Z317,Z4111,Z317,Z317⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2063 u112 112) u120 120),Z3469⟩,⟨Z587,Z1343,(R (R Z2325 u111 111) u125 125),Z3665⟩,⟨Z726,Z1534,(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨Z961,Z1881,Z2965,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4022,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z380,Z4148,Z380,Z380⟩,Z1211,(R u98 Z2145 98),Z3536⟩,⟨Z618,Z1403,(R (R Z2376 u112 112) u126 126),Z3762⟩,⟨Z784,(R u98 Z1736 98),Z2700,Z3911⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4044,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u69 Z1057 69),(R Z1982 u55 55),Z3327⟩,⟨(R u1 Z414 1),Z1265,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3575⟩,⟨Z654,Z1453,(R Z2456 u64 64),Z3809⟩,⟨(R u96 Z820 96),(R u34 Z1800 34),(R u62 (R u56 Z2755 56) 62),Z3933⟩⟩,⟨⟨⟨(R u69 Z281 69),(R Z4085 u112 112),(R u69 Z281 69),(R u69 Z281 69)⟩,(R u82 Z1107 82),(R u56 Z2019 56),Z3399⟩,⟨Z518,(R u82 Z1316 82),Z2285,Z3632⟩,⟨Z705,Z1500,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z922,(R u98 Z1839 98),Z2912,Z3955⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4126,(R u69 Z328 69),(R u69 Z328 69)⟩,Z1156,(R Z2086 u43 43),Z3491⟩,⟨Z594,(R (R Z1363 u31 31) u59 59),Z2329,Z3684⟩,⟨(R Z748 u31 31),(R u128 (R u96 Z1645 96) 128),(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨(R (R Z969 u67 67) u81 81),(R u69 Z1888 69),(R u62 Z2971 62),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,(R u98 Z1943 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z391,Z4155,Z391,Z391⟩,(R u96 Z1225 96),(R u98 Z2154 98),Z3542⟩,⟨Z624,(R Z1415 u32 32),(R (R Z2381 u112 112) u126 126),Z3773⟩,⟨Z792,Z1746,(R (R Z2722 u55 55) u61 61),(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4051,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1064,Z1991,Z3335⟩,⟨(R u1 Z423 1),(R (R Z1285 u73 73) u81 81),Z2235,Z3585⟩,⟨(R u69 Z664 69),(R (R Z1470 u31 31) u61 61),(R Z2461 u64 64),Z3828⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R u62 (R u56 Z2768 56) 62),(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z293,Z4097,Z293,Z293⟩,(R u82 Z1115 82),(R u56 Z2027 56),Z3439⟩,⟨Z544,(R u82 Z1325 82),(R Z2299 u61 61),Z3639⟩,⟨Z716,(R u62 Z1509 62),(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨Z935,Z1852,(R (R Z2935 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z336,(R Z4131 u124 124),Z336,Z336⟩,(R (R Z1177 u95 95) u119 119),Z2096,Z3498⟩,⟨Z601,Z1369,Z2333,Z3703⟩,⟨Z752,(R u128 (R u96 Z1650 96) 128),Z2647,Z3895⟩,⟨(R u18 Z973 18),(R u69 Z1898 69),Z2989,Z3985⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z4032 u124 124),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1032,(R u98 Z1950 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z400,(R Z4165 u124 124),Z400,Z400⟩,Z1239,(R u98 Z2161 98),Z3547⟩,⟨Z634,(R u96 Z1425 96),(R u63 Z2396 63),Z3789⟩,⟨Z805,Z1765,Z2733,Z3922⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4057,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1076,(R (R Z2008 u111 111) u119 119),Z3351⟩,⟨(R Z484 u2 2),(R u18 Z1290 18),Z2241,Z3591⟩,⟨Z675,Z1479,Z2512,Z3832⟩,⟨(R u82 Z906 82),Z1824,(R (R Z2805 u120 120) u126 126),Z3944⟩⟩,⟨⟨⟨Z306,Z4106,Z306,Z306⟩,Z1129,Z2044,Z3462⟩,⟨(R (R Z559 u67 67) u73 73),(R u82 Z1332 82),Z2309,Z3651⟩,⟨Z721,(R Z1521 u32 32),Z2598,Z3874⟩,⟨Z941,(R Z1874 u5 5),(R (R Z2959 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨Z346,(R Z4136 u112 112),Z346,Z346⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),Z3510⟩,⟨Z607,(R (R Z1389 u95 95) u123 123),(R u62 Z2341 62),Z3738⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2655,Z3900⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),(R (R Z3017 u124 124) u126 126),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z373,Z4143,Z373,Z373⟩,(R u56 Z1198 56),(R u34 Z2134 34),Z3527⟩,⟨Z615,Z1397,(R u62 Z2349 62),Z3759⟩,⟨Z779,(R u34 Z1723 34),(R (R Z2694 u120 120) u124 124),Z3908⟩⟩,⟨⟨⟨Z187,(R Z4041 u112 112),Z187,Z187⟩,Z1051,Z1971,Z3323⟩,⟨Z405,Z1259,(R u107 Z2211 107),Z3566⟩,⟨Z648,(R Z1444 u124 124),Z2448,Z3805⟩,⟨Z814,(R u107 Z1789 107),(R Z2751 u125 125),Z3930⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z4063 u124 124),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u18 Z1089 18),(R u56 Z2014 56),Z3384⟩,⟨Z512,(R u18 Z1303 18),(R (R Z2275 u112 112) u124 124),Z3603⟩,⟨Z702,(R (R Z1497 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3841⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z318,(R Z4112 u124 124),Z318,Z318⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3472⟩,⟨Z588,Z1344,(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨Z729,(R u96 Z1538 96),Z2623,Z3880⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1882 69),(R u62 Z2966 62),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R u62 Z3194 62)⟩,⟨⟨Z382,(R Z4149 u124 124),Z382,Z382⟩,(R u96 Z1213 96),(R u98 Z2148 98),Z3538⟩,⟨Z619,Z1404,(R Z2377 u112 112),Z3763⟩,⟨Z786,(R u98 Z1739 98),Z2707,Z3912⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4045,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1058,(R Z1983 u55 55),Z3328⟩,⟨(R u1 Z417 1),Z1268,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3577⟩,⟨(R u69 Z658 69),Z1455,(R Z2458 u64 64),Z3823⟩,⟨(R Z825 u112 112),(R u34 Z1801 34),(R u56 Z2757 56),Z3934⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4088,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1109 82),Z2020,Z3417⟩,⟨Z524,(R u82 Z1319 82),Z2287,Z3633⟩,⟨Z712,Z1506,(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨Z924,(R u98 Z1840 98),Z2922,Z3956⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4127,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1158,(R Z2088 u43 43),Z3493⟩,⟨Z595,(R (R Z1364 u31 31) u59 59),Z2330,Z3686⟩,⟨(R Z749 u31 31),(R u128 (R u96 Z1647 96) 128),(R Z2644 u123 123),Z3884⟩,⟨Z970,Z1892,(R u62 Z2972 62),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4028,Z141,Z141⟩,Z1023,(R u98 Z1944 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z395,(R Z4156 u124 124),Z395,Z395⟩,(R Z1231 u120 120),(R u98 Z2157 98),Z3543⟩,⟨Z628,(R Z1420 u32 32),(R u63 Z2385 63),Z3774⟩,⟨Z795,Z1752,(R (R Z2724 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4053,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u69 Z1065 69),Z1997,Z3337⟩,⟨(R u1 Z426 1),(R (R Z1286 u73 73) u81 81),Z2236,Z3586⟩,⟨(R Z667 u73 73),(R (R Z1471 u31 31) u61 61),Z2488,Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1812 34),Z2789,Z3940⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4099 u124 124),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1120 82),(R u56 Z2028 56),Z3445⟩,⟨(R u107 Z545 107),(R u82 Z1328 82),(R Z2300 u61 61),Z3641⟩,⟨Z718,(R u62 Z1510 62),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z937,Z1854,(R (R Z2938 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4133 u112 112),(R u69 Z340 69),(R u69 Z340 69)⟩,(R Z1178 u119 119),(R u107 Z2102 107),Z3500⟩,⟨Z604,Z1370,(R u62 Z2335 62),Z3706⟩,⟨(R Z771 u95 95),(R u128 (R u96 Z1651 96) 128),(R u56 Z2652 56),Z3896⟩,⟨(R u18 Z974 18),(R Z1899 u97 97),Z3001,Z3993⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4034,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1038,Z1955,Z3317⟩,⟨Z401,Z1242,(R u98 Z2163 98),Z3551⟩,⟨Z637,(R u96 Z1426 96),(R u63 Z2398 63),Z3791⟩,⟨(R u96 Z806 96),(R Z1768 u43 43),Z2745,Z3923⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4058,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),Z3352⟩,⟨Z497,(R u18 Z1293 18),Z2242,Z3594⟩,⟨Z680,Z1481,Z2513,Z3833⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R u56 Z2871 56),Z3945⟩⟩,⟨⟨⟨Z308,Z4107,Z308,Z308⟩,Z1130,(R (R Z2058 u112 112) u120 120),Z3464⟩,⟨Z565,(R u82 Z1334 82),Z2311,Z3654⟩,⟨Z722,(R u96 Z1527 96),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z948,(R Z1875 u5 5),(R (R Z2960 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z4138 u112 112),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1182,(R u34 Z2122 34),Z3517⟩,⟨Z611,(R (R Z1390 u95 95) u123 123),Z2342,Z3739⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2656,Z3901⟩,⟨Z995,(R u34 Z1911 34),Z3085,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4018,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1007 82),(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z377,Z4144,Z377,Z377⟩,(R Z1203 u32 32),(R u34 Z2135 34),Z3528⟩,⟨Z616,Z1398,Z2362,Z3760⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),(R (R Z2695 u120 120) u124 124),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4042,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u69 Z1052 69),(R Z1979 u55 55),Z3324⟩,⟨(R u1 Z408 1),Z1260,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3572⟩,⟨(R u69 Z652 69),Z1447,Z2450,Z3806⟩,⟨(R u96 Z815 96),(R (R Z1795 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4079,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1100,Z2016,Z3385⟩,⟨Z513,(R u18 Z1306 18),Z2276,Z3613⟩,⟨Z703,(R Z1498 u125 125),Z2541,Z3848⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1837 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3953⟩⟩,⟨⟨⟨Z320,(R Z4124 u112 112),Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),Z2070,Z3488⟩,⟨Z590,Z1349,(R Z2327 u125 125),Z3680⟩,⟨Z735,(R u96 Z1540 96),Z2636,Z3881⟩,⟨(R (R Z966 u67 67) u81 81),Z1886,Z2968,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4025 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R u98 Z1938 98),(R u62 Z3196 62)⟩,⟨⟨Z385,(R Z4150 u124 124),Z385,Z385⟩,(R u96 Z1216 96),(R u98 Z2151 98),Z3539⟩,⟨Z621,Z1410,(R (R Z2378 u112 112) u126 126),Z3764⟩,⟨Z788,(R u98 Z1740 98),Z2710,Z3913⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4047,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u69 Z1059 69),(R Z1984 u55 55),Z3331⟩,⟨(R u1 Z420 1),Z1274,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3579⟩,⟨(R u69 Z659 69),Z1464,(R Z2459 u64 64),Z3826⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R u62 Z2762 62),Z3935⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,(R u82 Z1113 82),(R u56 Z2021 56),Z3424⟩,⟨Z529,(R u82 Z1322 82),Z2294,Z3635⟩,⟨Z714,(R u62 Z1507 62),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z926,(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4128,(R u69 Z330 69),(R u69 Z330 69)⟩,Z1161,(R u107 Z2091 107),Z3495⟩,⟨Z599,(R (R Z1366 u31 31) u59 59),Z2331,Z3688⟩,⟨(R Z750 u31 31),(R u128 (R u96 Z1648 96) 128),(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨(R u18 Z971 18),(R u69 Z1893 69),(R u62 Z2977 62),Z3981⟩⟩⟩,⟨⟨⟨⟨Z158,Z4029,Z158,Z158⟩,Z1025,(R u98 Z1948 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z398,Z4159,Z398,Z398⟩,Z1235,(R u98 Z2158 98),Z3545⟩,⟨Z630,(R u96 Z1421 96),(R u63 Z2390 63),Z3784⟩,⟨(R Z803 u32 32),Z1753,(R (R Z2726 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4055,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u69 Z1069 69),(R (R Z2005 u111 111) u119 119),Z3339⟩,⟨Z459,(R (R Z1287 u73 73) u81 81),Z2239,Z3587⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),Z2499,Z3830⟩,⟨(R u18 Z894 18),(R u34 Z1813 34),(R (R Z2800 u120 120) u126 126),Z3941⟩⟩,⟨⟨⟨Z300,Z4104,Z300,Z300⟩,(R u82 Z1121 82),(R u56 Z2031 56),Z3456⟩,⟨(R u107 Z548 107),(R u82 Z1329 82),(R Z2302 u61 61),Z3642⟩,⟨Z719,(R u62 Z1519 62),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z938,Z1860,Z2947,Z3964⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z4134 u112 112),(R u69 Z341 69),(R u69 Z341 69)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),Z3505⟩,⟨Z605,Z1375,(R u62 Z2337 62),Z3733⟩,⟨(R Z772 u111 111),(R u128 (R u96 Z1652 96) 128),(R u56 Z2653 56),Z3897⟩,⟨(R u18 Z981 18),Z1905,(R (R Z3012 u124 124) u126 126),Z3997⟩⟩⟩,⟨⟨⟨⟨Z184,Z4036,Z184,Z184⟩,(R Z1044 u5 5),Z1958,Z3318⟩,⟨Z402,Z1247,(R u107 Z2198 107),Z3553⟩,⟨(R Z643 u5 5),Z1428,(R u63 Z2402 63),Z3792⟩,⟨Z808,(R Z1770 u43 43),(R (R Z2747 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4059,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3376⟩,⟨Z498,(R u18 Z1297 18),Z2243,Z3595⟩,⟨Z681,Z1490,Z2525,Z3835⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),(R u56 Z2872 56),Z3947⟩⟩,⟨⟨⟨Z309,Z4108,Z309,Z309⟩,Z1132,(R (R Z2061 u112 112) u120 120),Z3465⟩,⟨Z572,Z1337,(R (R Z2323 u111 111) u125 125),Z3661⟩,⟨Z723,(R u96 Z1528 96),(R (R Z2616 u55 55) u59 59),Z3877⟩,⟨Z950,(R Z1877 u5 5),(R (R Z2961 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z353,(R (R Z4139 u112 112) u124 124),Z353,Z353⟩,(R u56 Z1186 56),(R u34 Z2125 34),Z3521⟩,⟨Z612,(R (R Z1392 u95 95) u123 123),(R u62 Z2343 62),Z3741⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R u56 Z2664 56),Z3902⟩,⟨(R u82 Z997 82),(R u34 Z1912 34),Z3086,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
