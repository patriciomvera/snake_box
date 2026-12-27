import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 103916399648923) (lf 1990771) (lf 9518817198302440800262)) (node (lf 10403094675) (lf 1646729) (lf 3473723) (lf 10403094675)) (node (lf 6510092313) (lf 1843415) (lf 138548129792016) (lf 6510092313)) (node (lf 97318524510375) (lf 827491) (lf 138550679928886) (lf 97318524510375))) (node (node (lf 11208351879) (lf 139101174472891) (lf 139104664576213) (lf 11208351879)) (node (lf 118209782145159) (lf 14027432077) (lf 3473755) (lf 118209782145159)) (node (lf 1368103) (lf 122610379350219) (lf 10940022812) (lf 1368103)) (node (lf 106114751783081) (lf 1908841) (lf 131954281152576) (lf 106114751783081))) (node (node (lf 13624500363) (lf 1441187618913452080) (lf 139104597410012) (lf 13624500363)) (node (lf 120407060603027) (lf 132506252353737) (lf 3506539) (lf 120407060603027)) (node (lf 15637749927) (lf 139103322218715) (lf 12215148598) (lf 15637749927)) (node (lf 133602945179827) (lf 1062978719843958954) (lf 133055269191766) (lf 133602945179827))) (node (node (lf 385039) (lf 1745091) (lf 3408159) (lf 385039)) (node (lf 1812127759) (lf 1810645) (lf 3539325) (lf 1812127759)) (node (lf 8633913990596238000266) (lf 9298167940976811344028) (lf 119858445107246) (lf 8633913990596238000266)) (node (lf 3825655847) (lf 16175194347) (lf 3825655847) (lf 3825655847)))) (node (node (node (lf 1597575) (lf 102816283967642) (lf 134706483585203) (lf 1597575)) (node (lf 12013756563) (lf 129207314784459) (lf 3350935) (lf 12013756563)) (node (lf 1466531) (lf 15101239449) (lf 100065759117336) (lf 1466531)) (node (lf 1071953480082866318) (lf 1908965) (lf 119859250413626) (lf 1071953480082866318))) (node (node (lf 13356032135) (lf 139100906021037) (lf 9298262528114529304756) (lf 13356032135)) (node (lf 1253401) (lf 183623811153990) (lf 3375457) (lf 1253401)) (node (lf 96218610196615) (lf 999920078253867210) (lf 105563585773596) (lf 96218610196615)) (node (lf 106114751766673) (lf 1908937) (lf 14362894422) (lf 106114751766673))) (node (node (lf 112710479093899) (lf 12953551024) (lf 1139544861982818492) (lf 112710479093899)) (node (lf 120409073868939) (lf 50033618231379) (lf 3408241) (lf 120409073868939)) (node (lf 58827831894059) (lf 139103053766861) (lf 14362001443) (lf 58827831894059)) (node (lf 133603213631667) (lf 139104396091627) (lf 131956025983066) (lf 133603213631667))) (node (node (lf 95667176464522) (lf 1745101) (lf 3178789) (lf 95667176464522)) (node (lf 532509) (lf 5839151175) (lf 10939924496) (lf 532509)) (node (lf 12684992683) (lf 14967070935) (lf 128654538260526) (lf 12684992683)) (node (lf 11437233557518980268054) (lf 16040943791) (lf 11437233557518980268054) (lf 11437233557518980268054)))) (node (node (node (lf 1335443) (lf 33539064504349) (lf 134156727763122) (lf 1335443)) (node (lf 99516339658901) (lf 981896882577490058) (lf 3293509) (lf 99516339658901)) (node (lf 1482915) (lf 1843353) (lf 117657945423896) (lf 1482915)) (node (lf 62125695688749) (lf 16040927399) (lf 131953878499386) (lf 62125695688749))) (node (node (lf 900812294652502150) (lf 106115557073053) (lf 2007273) (lf 900812294652502150)) (node (lf 3959660571) (lf 7583965257) (lf 3514795) (lf 3959660571)) (node (lf 100617059360903) (lf 999919527894007962) (lf 123155772080156) (lf 100617059360903)) (node (lf 132504104607913) (lf 15638012073) (lf 16107724912) (lf 132504104607913))) (node (node (lf 1171471) (lf 811075) (lf 3187075) (lf 1171471)) (node (lf 981886983751221386) (lf 133605361361107) (lf 3539313) (lf 981886983751221386)) (node (lf 129205167038635) (lf 123709890928797) (lf 16241680498) (lf 129205167038635)) (node (lf 8929061900174174208146) (lf 130307900154029) (lf 131956428636256) (lf 8929061900174174208146))) (node (node (lf 114910844559503) (lf 5839069255) (lf 3359023) (lf 114910844559503)) (node (lf 794649) (lf 14967038151) (lf 105562780467216) (lf 794649)) (node (lf 15906250925) (lf 193520556802128) (lf 105565330604086) (lf 15906250925)) (node (lf 12282282134) (lf 1657386792527724592) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 9597689991) (lf 95509714830349899516968988) (lf 13724904574675183108148) (lf 9597689991)) (node (lf 5838675991) (lf 14832738507) (lf 3539279) (lf 5838675991)) (node (lf 1482925) (lf 1558296054712647754) (lf 128653061865496) (lf 1482925)) (node (lf 62125695688721) (lf 130857454813350) (lf 119859653066816) (lf 62125695688721))) (node (node (lf 11476787339) (lf 139100905906333) (lf 1711436585663037500) (lf 11476787339)) (node (lf 50031738724379) (lf 62128917192721) (lf 3309929) (lf 50031738724379)) (node (lf 6715398561535624495238) (lf 68725718605853) (lf 133051376877596) (lf 6715398561535624495238)) (node (lf 8855301943827363070096) (lf 1630361895557480490) (lf 14362124374) (lf 8855301943827363070096))) (node (node (lf 3154239499) (lf 1859779) (lf 3326211) (lf 3154239499)) (node (lf 990878240020267148) (lf 8929206032956583854226) (lf 3375485) (lf 990878240020267148)) (node (lf 129205167022219) (lf 139103053717661) (lf 105564793733166) (lf 129205167022219)) (node (lf 12148170901) (lf 9298240007368016167084) (lf 16108003440) (lf 12148170901))) (node (node (lf 936845489248256140) (lf 15638012103) (lf 3522863) (lf 936845489248256140)) (node (lf 6509797401) (lf 999917328870719638) (lf 15369109520) (lf 6509797401)) (node (lf 1360113478899417126) (lf 1859683) (lf 15369420854) (lf 1360113478899417126)) (node (lf 1414163272303001626) (lf 1085498367919587504) (lf 1414163272303001626) (lf 1414163272303001626))))) (node (node (node (node (lf 1138823) (lf 103366643826858) (lf 7852679267) (lf 1138823)) (node (lf 10403111059) (lf 1663051) (lf 3506491) (lf 10403111059)) (node (lf 811043) (lf 1761481) (lf 85772107743256) (lf 811043)) (node (lf 97318524510351) (lf 860261) (lf 105565599039546) (lf 97318524510351))) (node (node (lf 13355835527) (lf 103916399665309) (lf 139104664576181) (lf 13355835527)) (node (lf 819738705199775878) (lf 15906611405) (lf 3490139) (lf 819738705199775878)) (node (lf 30239724216359) (lf 121510733439131) (lf 95667980976156) (lf 30239724216359)) (node (lf 97318524493969) (lf 1621353596925313064) (lf 133053792796736) (lf 97318524493969))) (node (node (lf 7453250302387237781643) (lf 12953551024) (lf 139104597409980) (lf 7453250302387237781643)) (node (lf 102814874558603) (lf 132505178546321) (lf 3539307) (lf 102814874558603)) (node (lf 15637815465) (lf 123709890977949) (lf 12483584058) (lf 15637815465)) (node (lf 133603213615283) (lf 1071985919098699946) (lf 138552827412566) (lf 133603213615283))) (node (node (lf 96216999387275) (lf 1679561) (lf 3473695) (lf 96216999387275)) (node (lf 157231907782670) (lf 2007253) (lf 3383707) (lf 157231907782670)) (node (lf 1417261) (lf 9298167940976811278492) (lf 123156980039726) (lf 1417261)) (node (lf 3691405351) (lf 1974511) (lf 3691405351) (lf 3691405351)))) (node (node (node (lf 1204363) (lf 1548349) (lf 133605898215603) (lf 1204363)) (node (lf 14161240211) (lf 120410282221707) (lf 3375425) (lf 14161240211)) (node (lf 1859747) (lf 1745049) (lf 102264782405656) (lf 1859747)) (node (lf 1071953480082833550) (lf 1941733) (lf 123157785346106) (lf 1071953480082833550))) (node (node (lf 84122371432583) (lf 139100906021021) (lf 942167) (lf 84122371432583)) (node (lf 10268893333) (lf 183623811153934) (lf 3408225) (lf 10268893333)) (node (lf 11745435815) (lf 999920078253867162) (lf 13087506460) (lf 11745435815)) (node (lf 132504104607917) (lf 1908905) (lf 15033983072) (lf 132504104607917))) (node (node (lf 95118293082253) (lf 1581232) (lf 1958111) (lf 95118293082253)) (node (lf 981870491076804746) (lf 50033618214931) (lf 3457393) (lf 981870491076804746)) (node (lf 102816082665643) (lf 121510733389981) (lf 14362632278) (lf 102816082665643)) (node (lf 133602945163411) (lf 132507057873101) (lf 138553095848026) (lf 133602945163411))) (node (node (lf 95667176464518) (lf 1876173) (lf 3195173) (lf 95667176464518)) (node (lf 794653) (lf 14967038163) (lf 95667175669776) (lf 794653)) (node (lf 15906218155) (lf 123160269373654) (lf 131953073193006) (lf 15906218155)) (node (lf 100617327796375) (lf 1958063) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 1597587) (lf 68723570860085) (lf 1099011914909499570) (lf 1597587)) (node (lf 117108525703317) (lf 1053954476615417994) (lf 3211591) (lf 117108525703317)) (node (lf 1417385) (lf 1646745) (lf 119856968712216) (lf 1417385)) (node (lf 62125695688745) (lf 15637995687) (lf 138550948364346) (lf 62125695688745))) (node (node (lf 1812062219) (lf 139101174472877) (lf 1999080) (lf 1812062219)) (node (lf 6107144219) (lf 7584096337) (lf 3539297) (lf 6107144219)) (node (lf 12282355879) (lf 1810525) (lf 15369207836) (lf 12282355879)) (node (lf 132503030800529) (lf 1630362445917470794) (lf 16241942642) (lf 132503030800529))) (node (node (lf 3154255887) (lf 1630403) (lf 3195139) (lf 3154255887)) (node (lf 103914386137229) (lf 133605361377491) (lf 3277173) (lf 103914386137229)) (node (lf 129204227498123) (lf 139103322218701) (lf 16912769148) (lf 129204227498123)) (node (lf 4094107701) (lf 139104396091597) (lf 133055940280416) (lf 4094107701))) (node (node (lf 114910844559501) (lf 12027664485213765386246) (lf 3408175) (lf 114910844559501)) (node (lf 532497) (lf 14967038103) (lf 13087408144) (lf 532497)) (node (lf 15906349229) (lf 15101321437) (lf 13087719478) (lf 15906349229)) (node (lf 100617260679318) (lf 1657386792259289136) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11208302727) (lf 106115557187765) (lf 16980549875) (lf 11208302727)) (node (lf 100615582834835) (lf 15906480331) (lf 3277139) (lf 100615582834835)) (node (lf 1876141) (lf 1558296054712647706) (lf 131951596797976) (lf 1876141)) (node (lf 106114751783085) (lf 127558517047462) (lf 123158187999296) (lf 106114751783085))) (node (node (lf 13624270987) (lf 9298023808194401697964) (lf 1711436585662906428) (lf 13624270987)) (node (lf 3959644179) (lf 132506252353741) (lf 3359083) (lf 3959644179)) (node (lf 7046832169) (lf 68725987057749) (lf 138548935098396) (lf 7046832169)) (node (lf 1466419) (lf 1071986469458690250) (lf 15369683030) (lf 1466419))) (node (node (lf 122891) (lf 696393) (lf 3482023) (lf 122891)) (node (lf 990895282651873428) (lf 1745107) (lf 3391869) (lf 990895282651873428)) (node (lf 6862972516324592599178) (lf 139103053652125) (lf 11677491246) (lf 6862972516324592599178)) (node (lf 16443154611) (lf 8855504637150434525356) (lf 16242221170) (lf 16443154611))) (node (node (lf 936845489248239752) (lf 1712329) (lf 3522871) (lf 936845489248239752)) (node (lf 6509797393) (lf 15101255893) (lf 128652524994576) (lf 6509797393)) (node (lf 1360113478899417102) (lf 13060808269526108487714) (lf 128655075131446) (lf 1360113478899417102)) (node (lf 1414163272302936090) (lf 1085498367919390896) (lf 1414163272302936090) (lf 1414163272302936090))))) (node (node (node (node (lf 1204359) (lf 103366643826842) (lf 134706483716307) (lf 1204359)) (node (lf 12013723795) (lf 7181279307) (lf 3522875) (lf 12013723795)) (node (lf 1368227) (lf 1761433) (lf 10939990040) (lf 1368227)) (node (lf 131403519221927) (lf 958565) (lf 13087752250) (lf 131403519221927))) (node (node (lf 11208417415) (lf 139100906021045) (lf 16980549845) (lf 11208417415)) (node (lf 963853893275631750) (lf 15906480269) (lf 3539291) (lf 963853893275631750)) (node (lf 30239724199943) (lf 122610245066955) (lf 100066027552796) (lf 30239724199943)) (node (lf 132503030849705) (lf 1974505) (lf 138551351017536) (lf 132503030849705))) (node (node (lf 86321394720907) (lf 12953551024) (lf 139104597278908) (lf 86321394720907)) (node (lf 120407060603019) (lf 1008921229187940496) (lf 3285391) (lf 120407060603019)) (node (lf 1044931881915957384) (lf 139103053766869) (lf 12886237248) (lf 1044931881915957384)) (node (lf 133602810945683) (lf 1941613) (lf 123159932829786) (lf 133602810945683))) (node (node (lf 96216999387271) (lf 1745097) (lf 3490079) (lf 96216999387271)) (node (lf 237593) (lf 16443482325) (lf 83572547584016) (lf 237593)) (node (lf 4094042157) (lf 15101321435) (lf 11677769774) (lf 4094042157)) (node (lf 3691405335) (lf 16175194287) (lf 3691405335) (lf 3691405335)))) (node (node (node (lf 1335435) (lf 35738222026781) (lf 134156727894226) (lf 1335435)) (node (lf 14161436819) (lf 129206375243915) (lf 3547567) (lf 14161436819)) (node (lf 10773348927599370633250) (lf 1843401) (lf 105563317338136) (lf 10773348927599370633250)) (node (lf 1071952929991475342) (lf 2007269) (lf 15369453626) (lf 1071952929991475342))) (node (node (lf 92919001391241) (lf 106115557138589) (lf 942135) (lf 92919001391241)) (node (lf 84122707067016) (lf 183623811121166) (lf 3473761) (lf 84122707067016)) (node (lf 100616656707719) (lf 999920078253801626) (lf 117658213859356) (lf 100616656707719)) (node (lf 132503030833297) (lf 16175145161) (lf 1876163) (lf 132503030833297))) (node (node (lf 112710479126669) (lf 581699) (lf 1949918) (lf 112710479126669)) (node (lf 981886983818403986) (lf 102158438002440724053245970) (lf 3482023) (lf 981886983818403986)) (node (lf 129204361732267) (lf 139103053766813) (lf 15033720928) (lf 129204361732267)) (node (lf 133603213598867) (lf 132507057873069) (lf 15369764960) (lf 133603213598867))) (node (node (lf 5435957263) (lf 1026937276964864194) (lf 3260709) (lf 5435957263)) (node (lf 204817) (lf 14430134471) (lf 100065222246416) (lf 204817)) (node (lf 12685025453) (lf 1843297) (lf 133052584837166) (lf 12685025453)) (node (lf 12282380454) (lf 1657386792527921232) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 873787397950750854) (lf 68723570860077) (lf 133605831098546) (lf 873787397950750854)) (node (lf 954862087250813074) (lf 1679437) (lf 3359055) (lf 954862087250813074)) (node (lf 1482921) (lf 1008923978503880856) (lf 123155503644696) (lf 1482921)) (node (lf 35737416622097) (lf 16040648871) (lf 13087801408) (lf 35737416622097))) (node (node (lf 10403029131) (lf 139101174472861) (lf 2072701) (lf 10403029131)) (node (lf 32437539397651) (lf 6510223377) (lf 3342691) (lf 32437539397651)) (node (lf 11745419399) (lf 68725987057755) (lf 128653330300956) (lf 11745419399)) (node (lf 132504104607889) (lf 1630362445917470762) (lf 119861129461846) (lf 132504104607889))) (node (node (lf 139279) (lf 1663171) (lf 3260675) (lf 139279)) (node (lf 121508719730829) (lf 133605361344659) (lf 3187075) (lf 121508719730829)) (node (lf 102816082649227) (lf 123709890863261) (lf 100067235512366) (lf 102816082649227)) (node (lf 7852236853) (lf 132507057627309) (lf 138553498501216) (lf 7852236853))) (node (node (lf 792713258540826760) (lf 963880284776317062) (lf 3457327) (lf 792713258540826760)) (node (lf 794641) (lf 14430036119) (lf 117657408552976) (lf 794641)) (node (lf 15906218125) (lf 15101321425) (lf 117659958689846) (lf 15906218125)) (node (lf 33539064487963) (lf 132507057856689) (lf 33539064487963) (lf 33539064487963)))) (node (node (node (lf 13355786375) (lf 106115557187757) (lf 16443662549) (lf 13355786375)) (node (lf 100615582834823) (lf 14832771277) (lf 3359067) (lf 100615582834823)) (node (lf 1876149) (lf 1558296054712582170) (lf 133051108442136) (lf 1876149)) (node (lf 97318524526737) (lf 130857454583974) (lf 15369502784) (lf 97318524526737))) (node (node (lf 11476885643) (lf 9298010295745849426076) (lf 1711436585126035516) (lf 11476885643)) (node (lf 3959644171) (lf 123709085556881) (lf 3391851) (lf 3959644171)) (node (lf 11879653543) (lf 68725987057693) (lf 11677319203) (lf 11879653543)) (node (lf 102816619602099) (lf 1071986469458690218) (lf 128657222615126) (lf 102816619602099))) (node (node (lf 3154239495) (lf 11953940565911115726914) (lf 3514795) (lf 3154239495)) (node (lf 990895282651873420) (lf 14832804051) (lf 3416479) (lf 990895282651873420)) (node (lf 8633913991695816810658) (lf 9298167940976811344076) (lf 13087653934) (lf 8633913991695816810658)) (node (lf 16443220149) (lf 9298226494919463764140) (lf 16913309820) (lf 16443220149))) (node (node (lf 1204243) (lf 15638077641) (lf 3359035) (lf 1204243)) (node (lf 6510092317) (lf 1761493) (lf 131951059927056) (lf 6510092317)) (node (lf 1360113478899384334) (lf 16309379299) (lf 131953610063926) (lf 1360113478899384334)) (node (lf 1414162721943142426) (lf 1085498367650955440) (lf 1414162721943142426) (lf 1414162721943142426))))) (node (node (node (node (lf 1335431) (lf 103366643761306) (lf 134706483716275) (lf 1335431)) (node (lf 14161207443) (lf 7181393995) (lf 3277117) (lf 14161207443)) (node (lf 1400995) (lf 1843413) (lf 95667712540696) (lf 1400995)) (node (lf 1071953480082866342) (lf 1876195) (lf 117660227125306) (lf 1071953480082866342))) (node (node (lf 13355901063) (lf 103916399599773) (lf 16980549813) (lf 13355901063)) (node (lf 963870385950048390) (lf 8707854109071898132620) (lf 3318163) (lf 963870385950048390)) (node (lf 100617059377319) (lf 122610245066907) (lf 102265050841116) (lf 100617059377319)) (node (lf 106114751783057) (lf 16175145129) (lf 14362001475) (lf 106114751783057))) (node (node (lf 95117487743115) (lf 1581244) (lf 139104060407996) (lf 95117487743115)) (node (lf 120409073885339) (lf 1728595) (lf 3375473) (lf 120409073885339)) (node (lf 1400875) (lf 121510733455517) (lf 1597603) (lf 1400875)) (node (lf 102816619585683) (lf 68727060930667) (lf 128657491050586) (lf 102816619585683))) (node (node (lf 79174434898054) (lf 1876169) (lf 3522847) (lf 79174434898054)) (node (lf 237585) (lf 1761367) (lf 85771570872336) (lf 237585)) (node (lf 11879686315) (lf 15101321431) (lf 15369355310) (lf 11879686315)) (node (lf 3691307031) (lf 1958123) (lf 3691307031) (lf 3691307031)))) (node (node (node (lf 1597579) (lf 68723839311931) (lf 134156727894194) (lf 1597579)) (node (lf 86321931657363) (lf 129207314768011) (lf 3178821) (lf 86321931657363)) (node (lf 1384611) (lf 15101141145) (lf 13087473688) (lf 1384611)) (node (lf 1450033) (lf 15638225063) (lf 128655343566906) (lf 1450033))) (node (node (lf 110511187435657) (lf 139101174472885) (lf 712759) (lf 110511187435657)) (node (lf 1269787) (lf 1712209) (lf 3490145) (lf 1269787)) (node (lf 12282306727) (lf 990912328639266970) (lf 119857237147676) (lf 12282306727)) (node (lf 106114751733905) (lf 16175145129) (lf 15705071722) (lf 106114751733905))) (node (node (lf 112711552966797) (lf 680003) (lf 3162371) (lf 112711552966797)) (node (lf 981886983818403978) (lf 133605092925651) (lf 3506545) (lf 981886983818403978)) (node (lf 102815948431499) (lf 139103322218709) (lf 15704809578) (lf 102815948431499)) (node (lf 6863008549520194945170) (lf 139104127639757) (lf 128657893703776) (lf 6863008549520194945170))) (node (node (lf 97316511015053) (lf 1630279) (lf 3309861) (lf 97316511015053)) (node (lf 532505) (lf 14430134423) (lf 102264245534736) (lf 532505)) (node (lf 11879686285) (lf 6510321745) (lf 138550143057966) (lf 11879686285)) (node (lf 12282380438) (lf 1657386792527921200) (lf 12282380438) (lf 12282380438)))) (node (node (node (lf 4764852231) (lf 68723570860061) (lf 2007157) (lf 4764852231)) (node (lf 1237015) (lf 14027432139) (lf 3490127) (lf 1237015)) (node (lf 1876137) (lf 1794139) (lf 15369175064) (lf 1876137)) (node (lf 62126769446959) (lf 130857454813382) (lf 117660629778496) (lf 62126769446959))) (node (node (lf 10403045515) (lf 139100905971869) (lf 1711436585663037532) (lf 10403045515)) (node (lf 32437539397643) (lf 7583965201) (lf 3211625) (lf 32437539397643)) (node (lf 12282290311) (lf 53332555816989) (lf 131951865233436) (lf 12282290311)) (node (lf 8855234388183685070992) (lf 1630362445917274154) (lf 123159664394326) (lf 8855234388183685070992))) (node (node (lf 3154255887) (lf 1728707) (lf 3293443) (lf 3154255887)) (node (lf 846763051944411276) (lf 8043744303020015894674) (lf 3219847) (lf 846763051944411276)) (node (lf 129204361715851) (lf 139103322218653) (lf 102266258800686) (lf 129204361715851)) (node (lf 12685058227) (lf 139104127393965) (lf 15705350250) (lf 12685058227))) (node (node (lf 936828446616682632) (lf 1646791) (lf 3506479) (lf 936828446616682632)) (node (lf 794689) (lf 122609976631495) (lf 123154966773776) (lf 794689)) (node (lf 1433647) (lf 123709958095056) (lf 123157516910646) (lf 1433647)) (node (lf 1414163272303001642) (lf 1085498367919587536) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 10134610055) (lf 106115557187741) (lf 16443662517) (lf 10134610055)) (node (lf 118209782161559) (lf 15906513101) (lf 3391835) (lf 118209782161559)) (node (lf 1026919682631073954) (lf 1558295504352788506) (lf 138548666662936) (lf 1026919682631073954)) (node (lf 132503030849709) (lf 130857051930790) (lf 128655746220096) (lf 132503030849709))) (node (node (lf 13624369291) (lf 1581121) (lf 139104664527037) (lf 13624369291)) (node (lf 6107389979) (lf 132505178579089) (lf 3457387) (lf 6107389979)) (node (lf 11342766217) (lf 123709890977997) (lf 11678277678) (lf 11342766217)) (node (lf 100617462112403) (lf 1071986469458493610) (lf 131955757547606) (lf 100617462112403))) (node (node (lf 122887) (lf 1679555) (lf 3547567) (lf 122887)) (node (lf 990895282651824268) (lf 16443416787) (lf 3473789) (lf 990895282651824268)) (node (lf 8633859947400709554314) (lf 8265136760400524181660) (lf 117659421818926) (lf 8633859947400709554314)) (node (lf 3825655859) (lf 9298240007367613317292) (lf 3825655859) (lf 3825655859))) (node (node (lf 5570256915) (lf 1908937) (lf 3391803) (lf 5570256915)) (node (lf 4362280977) (lf 15101255881) (lf 133050571571216) (lf 4362280977)) (node (lf 1360112928808026126) (lf 8929278099347788546210) (lf 133053121708086) (lf 1360112928808026126)) (node (lf 103916399648939) (lf 1085497268139327664) (lf 103916399648939) (lf 103916399648939))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177e27b81990ac5 0x9b22f0c2b30551 0xdf41cb45e384f6 0x11c627184708bcb) (w 0x178a23ec4e308f9 0x138c26345e7852e 0xa9e153826c8bd3 0x131a233c45f08cd)) (q (w 0x133423145eb88e2 0x5240bd446388ea 0x3dc07984f68bdb 0x4240e680148bdf) (w 0x17c61e483f6839b 0xcac1bb82db0bcd 0x10422f3c365065a 0x152c00a45f38836))) (q (q (w 0x12c425745f58b52 0x17e60d8824a8bef 0x11dc24bc4b1092d 0x17f6271849c8bf7) (w 0x117424145ff8952 0x180626e847e8907 0x120c251446188c2 0x180e2fe84d88907)) (q (w 0x15162ca85450029 0x15362a685ab0029 0x150e2c285430029 0x91c125816d0479) (w 0xd4c1a7826c8b0b 0x111c0b88248869f 0x4cc0c346058466 0x11d622d84748c0f)))) (q (q (q (w 0x336067800b0199 0x1102067c1bb03f1 0x1342304c38b071a 0x15c21f9c3f308be) (w 0x52305c597085e 0x11e22a0c5730a82 0x66c124460d88be 0x160621785808c1f)) (q (w 0x136a308c34904d9 0x1174232461389ba 0x11960cd811e88bb 0x152e2dd854b023d) (w 0x18561c5838d0885 0x154e2ee8553023d 0x80a232c1a108c9 0x177610e824502ce))) (q (q (w 0x185e102803d0405 0x1866129825705f1 0x186e2cb842b0b45 0x16dc30ec42f0aed) (w 0x188620d840e8c3f 0x1252311c37d0779 0x189e254862589c6 0x16fa24fc4dd093d)) (q (w 0x4240f64629874a 0x75c0f6462b820a 0x18ac09984650c5b 0x4cc1f5839c88cb) (w 0x18be099818c8c57 0x18c61298259073d 0x18ce29f855d0029 0x103231ac34b01b1))))) (q (q (q (q (w 0x62a31bc387071a 0x80a31cc1270342 0x10ca31dc21b037a 0x7ba31ec389071a) (w 0xff231fc09b038e 0x132a320c27b04fe 0xce42e2445b88b6 0xefa265c5310baa)) (q (w 0x12ea321c16902e6 0x5240fd44bb89c6 0xe2c1ee4645842e 0x135626a844e8c8f) (w 0x113e228844f0001 0x582228c6130991 0x1374239464982ce 0x117c242447f88fe))) (q (q (w 0x121623e84d888bf 0x192e01e803f0785 0x184224ac5e90929 0x133425f4345868a) (w 0x13360a483b6897f 0x5ea25ec4dd0979 0x95c19845e98bd6 0xf1c21e45eb84aa)) (q (w 0xcc616983308c23 0x9b2326c3c707e1 0x9b217dc2fb05fe 0xfcc23c464f861a) (w 0x143c282801487e7 0x426a848e88f3 0x43c00a448f84ba 0xb06160826c821f)))) (q (q (q (w 0x81a26ac1c90411 0x5b41234505843a 0xb8c22046518496 0x19440a181b68ca7) (w 0x9d232ac24b0866 0x9a41b1465784ee 0x12c4267436186c2 0x133e0e481ee86c7)) (q (w 0x188a172c2e50819 0x72420a462387ce 0x196e15e83768cb3 0xa4a32ec1730881) (w 0xfe1958329007e 0xfe21eec2a307b9 0x189c1b8465f8362 0xeca313c2b30556))) (q (q (w 0xe941fe4661878e 0xb2424746638896 0xc2413642c98596 0xc1c32742cb861e) (w 0xb0615d82c08613 0x2ce14380b30639 0xff41fb817107b9 0xfe41ea826c861f)) (q (w 0x77410143dd8c82 0x39c281448f83b6 0x64018464f89ca 0x12ba00cc07b00f2) (w 0xacc2b5403186c6 0x12be20e840c86c7 0x91a332c12d03e1 0x8d41234667843e)))))) (q (q (q (q (q (w 0x12be1be84ae8cd3 0x56a0e6c1590399 0x11ea335c1cf0016 0xc41b8447b891a) (w 0x1236159803187da 0x82c10b82030aad 0x19be0d882448cdb 0xa409781cd0cd5)) (q (w 0x47c1d583970732 0x103420a83c303b6 0xa6c1e8837d07ce 0x159c29f84af04da) (w 0xf8422641cd8aba 0x19c604381ee8cd7 0xf0a339c3e70899 0xf44005867582b6))) (q (q (w 0x19de13682d70536 0xbdc1cb83a10919 0x19dc04384ce85ef 0xb6c1f3837d05ae) (w 0x12362af842f0aaa 0x14fc18b833505ee 0x7341e2855d0ace 0xe6217bc3e706fa)) (q (w 0x103a33bc3ab025e 0x47c33cc41f0382 0x10bc1e885550cee 0xb4c168855f04da) (w 0x7342ae85670a7e 0x9b233dc3e706fa 0x123233ec3cf05b6 0x15740e6867b06ce)))) (q (q (q (w 0x158a246c53f0ace 0x19f42b7848d05ee 0x159c339867b0ac2 0xbde2b581cd0aba) (w 0x12a4246c2b306e1 0x123224ec49d09c6 0x123626d84dd0956 0xe5c1cc802904e9)) (q (w 0x1376148867489b7 0xc13a8139073d 0x47c0e081c309ba 0xf9c1be84db074e) (w 0xb4416782df081e 0xbdc1e683cb04da 0x7342ae85670a7e 0x106c22041cd86fa))) (q (q (w 0x107c0e0841085a3 0x137605f831c85ef 0x13aa12ec49104b9 0x3dc07a8559036a) (w 0x128e25884a28923 0xef41dd80410521 0xcd4220856e8963 0x5a40ad44e38666)) (q (w 0x10c426d467583fe 0xf9c206855d0602 0x121421d467b86fa 0x155c2ac820f03ee) (w 0x47c0b38151048a 0x51c2b3853f0756 0x19f60ed81bb082e 0x19f41cb82f109b5))))) (q (q (q (q (w 0x1034223856f066a 0x188c20a80410cea 0xa6433d85630a7e 0x12bc13682890ac2) (w 0xdf41dd85670aba 0xf9c22683e7039a 0x14fe1d283f6895f 0x19d60f7802503d9)) (q (w 0x4e20e8c10903a1 0x95c16b4139820a 0x10a61c6842885af 0x9d21bfc10b06fd) (w 0x95c16c427584a6 0x56e083815a85b3 0x5820aec10702b9 0x41c0af4161820e))) (q (q (w 0xa4612a829082bf 0xf6a0e7c109039d 0x95414943db8716 0xf7e1c583de8527) (w 0xcc21ecc38b07b1 0x41c324433186d2 0x195e12986568c93 0xe8a139c24d04e5)) (q (w 0xe1420c43a38706 0xb3612782cc870b 0x1992081c10306f5 0x93c164437b813a) (w 0xb2622b8000849f 0x220cc4590001 0x1154000445388a6 0x1156234810c8003)))) (q (q (q (w 0x43222bc46b0219 0x11bc086445988da 0x114e26b8452821b 0x222bc4d708ad) (w 0x131422c4001898a 0xb2625382c888b3 0x106212ec4a704b9 0x41400a44198912)) (q (w 0x4460888014820b 0x52085c10b0029 0x42400a4107820e 0x11a62a880148213) (w 0x52235c5210029 0x13a400a446d8a9e 0x1e003811e802b 0x47a006c00d023d))) (q (q (w 0x151c08f40118022 0xe041288102823f 0x9461c3837e8207 0x47a085c2590215) (w 0x16cc234411f8b5a 0xe06295846a86ff 0x52234c5af08d9 0x7bc09c401589e6)) (q (w 0x23413a839f0282 0x9a416b8005010e 0xd9c1b284db0522 0xf9c1dd80410ce6) (w 0x734257837d0c46 0x1c084446b8aba 0xf40af446d801a 0xb9616e82e482bf))))))) (q (q (q (q (q (q (w 0xb7e20782df0829 0x15ac237c3e30899 0xff40b886468913 0x5cc1ed44a787ee) (w 0x180c18e44c5888a 0x85c19c80b9087a 0x159c2ae830889af 0x15540e4866c89d3)) (q (w 0xedc217843d028e 0x135c25f84d90aae 0xce405984a10bfa 0x21c16b40b3850e) (w 0xc3e1d2830e810f 0x105219cc08d05ad 0x4dc0f844d786f2 0x40c20c84b489e7))) (q (q (w 0x14ae1aa865a8a43 0x14ac2a3c0ed09d5 0xc4428380e50a46 0xac4127454f89d2) (w 0xc7c1f8805b00be 0x119c25184c901c6 0x16e26184c1097a 0x10c400882d70819)) (q (w 0x19841bc84db0cee 0x2fc217855500b6 0x5b410f822d0aae 0x15741258247031e) (w 0xa5429e85650ace 0x2cc2918287062e 0x2642b4856b078e 0x9a422583110a0e)))) (q (q (q (w 0xd9c2af846b09d2 0x3bc2ac405b8a9e 0xc44283805b00bf 0x18ca04cc46f00b7) (w 0x2ce0068011000e 0x6ec10fc2c70821 0x6d42a38506849f 0x13a415d86630622)) (q (w 0x141a02dc05b0132 0x16c2ac831101de 0x6ec16384d680b7 0x8d407285228133) (w 0x1114188850700be 0x15bc27483530836 0xe3c0f6405b80b6 0x884223405f8866))) (q (q (w 0x102409e81ec852b 0x92c3288655036e 0xaec194842f0aaa 0xd9419f865b052e) (w 0xac619f836506ee 0x13ac07f83110a0d 0xcfc1bb40ff857a 0xac42ac80ff06ca)) (q (w 0x16c2b083010abe 0x10ac2af405b89d2 0xf0c0b583de81ff 0xaee01081048563) (w 0x6da12ec25d0971 0xaf6125824702da 0x6ac18fc21d0491 0xd4e1e383ec867f))))) (q (q (q (q (w 0xdde21284c50881 0x37c06e80810129 0x2562b380b28103 0x9b2059c01704e5) (w 0xc62139c35906b6 0xf9c16383bb0506 0xaa2163c4af06fa 0x7c2059c2ab0166)) (q (w 0xfb604f8359825e 0xfe2212c2e10ca5 0x179213ec3fb04fa 0x1fc290446b87ce) (w 0xc641d98033002e 0x12ec15482ab063a 0xdc425486250bfa 0x96c05944a3850e))) (q (q (w 0x114c24d8493059a 0xcc00b807f0002 0xaa4155831d0632 0xdc425486250bfa) (w 0x5e1be83ba8003 0xb3c206403387ce 0x8b404a407f8842 0x8bc0d780948167)) (q (w 0x13ac30282470496 0x3ee07e80fb0ab2 0x3f61e582890775 0x17c2166c1b50495) (w 0xa0c15542cf87c2 0x114e20b840e8843 0x9e61cf82790731 0x12c2249c221040d)))) (q (q (q (w 0x126e1be80170532 0x9ee13d827f059d 0xb3e0ac80c3040d 0xf0c1dd815107bd) (w 0x12e60e481ec8963 0x9b2229c37908a5 0xe8a1a5c34b068e 0x12541f8425d84ba)) (q (w 0xa409c44958556 0xc3a014c399072e 0xa24136430f87c6 0xeb61d6826c898b) (w 0xbf618182fd04d9 0x136a19dc33b06e1 0x9b2264c39704ee 0x141a26bc3130616))) (q (q (w 0xa742f144e981e2 0xf2c1fb452185c2 0x141c18280fe87ef 0x141e2b1856d01e2) (w 0xe5a274c30509d1 0xc0407f45478742 0x81207fc56d0a0e 0x19ca283c223037a)) (q (w 0x8e404a454f86ce 0xf5c2234551846e 0x148c2a884448aaf 0xc722b6c333066e) (w 0x9c32b45ad8bfe 0xb0616083f68b5f 0xe94163849d0ad5 0x9fc19a82c7839a)))))) (q (q (q (q (q (w 0x1584144803287ef 0x73416d826d07ee 0x159c2ae827f095e 0x132417684ae87ef) (w 0x11ac1be83e704ee 0x3fc1fb82ed8aba 0x127616a841487ef 0xfde2b183f70add)) (q (w 0x9fc0e684e3058d 0xb1e2b1841b05da 0x15740e6834505a1 0x9fc23541cd8ace) (w 0x15840e6827784ee 0x73607f83f7058e 0x156c00083a506c5 0xf1c01842c78a7a))) (q (q (w 0xe942b542ed8566 0x15a41b1c3a105da 0x107c21943f7866a 0x6b40d98095095f) (w 0x15ac27583e307fa 0x415782b3056a 0x3fc200853d0ab6 0xf540d683fe8003)) (q (w 0xa1c1738000835b 0x61fb83350ad2 0xcd415983c70945 0xc5c1b5846e8367) (w 0x10042b481b30ad6 0x407f855b0a7a 0x62b181cd0ade 0x10cc16383ab0ad9)))) (q (q (q (w 0x15a4143840105ce 0xc620d9c0ff0836 0x18942fe85e105d2 0x15b415983710952) (w 0x10cc1d283ab0ad6 0x420d81b30abe 0x15a4143856301fe 0x96c1d14001839a)) (q (w 0x115c26984b7070a 0x4ec0ea816508b2 0x184c1f88437087a 0xdc425684ab08b6) (w 0x100415983c705da 0xa8c14d83288277 0x159409d848882cb 0x3fc1b485690a7a))) (q (q (w 0x15bc1a482d08367 0xda417e81650366 0x3fc2b3855d05a6 0x25424883dc82cb) (w 0x107c20381ed025e 0xf8c2648433083a 0x159c2ae813b0ad6 0x155407f853d0aca)) (q (w 0x157c2b78363085e 0x15a4000856102ca 0xc209dc563039a 0x15ac16882b3078a) (w 0xe8413f83a5068a 0x106c21985670aba 0x42b085630276 0x274279403181fe))))) (q (q (q (q (w 0x2ca0b2c6330277 0x3dc2ac82470462 0xc419e85230756 0x59418a40b38ac6) (w 0xcac13180c50182 0xfe20e855d007e 0x2c0608293065d 0x59618a80a504c6)) (q (w 0x18cc02780c501b1 0xc4c04d80ab04da 0x4bc09b809502ca 0x132420381ef03da) (w 0x10cc20e803f0896 0x15542b3855d05ee 0x148c274855f085e 0x15840188333067a))) (q (q (w 0x158c07f81cd0002 0xc4c052403f8166 0x314196828b04da 0x7bc0f681370c66) (w 0x101420484c90896 0xfc16d82d50866 0x10bc2aa85670aba 0xcf429184e90abe)) (q (w 0x42b080310666 0x15bc059856301fe 0x154407d85228003 0x106c22284330756) (w 0x158c01883330002 0x724102400181fe 0xfe15983528063 0x13e2068339081d)))) (q (q (q (w 0x3fc000830d00b5 0x16e1e5826c8003 0x56a04ac3d309ad 0xddc13640b382d6) (w 0x3fe1a5832c81f7 0xf2413d842504d9 0x6ce1d3865e82cb 0x7ea0e6c3ab0865)) (q (w 0x6ec0f641d58906 0x9ee211844484b7 0x912149c1710885 0xb8c21442c7831e) (w 0xc6a169c43305a3 0xdf41e142d58172 0xba6143831c85cf 0xbb605d80bd0831))) (q (q (w 0xbde1aa835104d9 0x15e4008800d0a81 0xde42a34329800e 0xb8c16d840c8657) (w 0x196032818a8673 0xd4605f85ad06e1 0x6321a9c37d0671 0xc221b1c18b0c92)) (q (w 0x21a160c3070582 0x15e4194408785b6 0xdde0d7824a8653 0xca21c2c22d048d) (w 0x14921d1c231045a 0xdf415843a7867a 0x9fc1364017802e 0x70c20f840e8563)))))))) (q (q (q (q (q (q (q (w 0xfde09581868797 0x22610380890405 0x18421ffc20b03f5 0x101610b8645090a) (w 0x17a21f9c3f302f9 0xb12204c64d0292 0x2140844297852e 0x109609981f08833)) (q (w 0x10a608381050319 0xe5c1cf81410271 0x10de23f81f68273 0x2ce1e180b30775) (w 0x111422182a306bd 0x115e02b817c887b 0x5fa059c3e10165 0x8c1cf4437886e))) (q (q (w 0x48412d40238042 0x183422f817903ee 0x120e1d2839884b7 0x10ca02dc64100b5) (w 0x73c08e82b18562 0xf040ff81ce890b 0x1104221829903ae 0x95c15843c1879e)) (q (w 0x103c206808d0782 0xac631e83390836 0xa6e1de829b0785 0x13c21e0c2b709ed) (w 0x4e21e7c59b01ea 0x4e60ad80030cae 0x11062c880b10a6d 0x2b2244c42f0b6d)))) (q (q (q (w 0x4d41cf8027003a 0x76409c81570212 0xeac18a846d0386 0x13241c583d104c6) (w 0xd9401980170786 0xf9c175804f064a 0x23412b82b10ce6 0x5e19c840f081a)) (q (w 0x11b413683b10865 0xf0c1e581510716 0x3f419284850776 0x19ac1f082eb009e) (w 0x23412b8339002e 0xaaa00bc40f081a 0x1c1bf401d8566 0x150a07ec5db001a))) (q (q (w 0x4d62c6800d000e 0x6240c380370575 0x4d600881348273 0x22610380890271) (w 0xb7416c41398296 0x442a241518646 0x6262ce8007001a 0x7ce098809d03e5)) (q (w 0xfe41fe829f0c8d 0xaee13c8274853f 0xd8a16cc37d0731 0x14ea0a6c18d029a) (w 0xaa216ec335066e 0xcf42e542a9850e 0x110a16ec2dd0a5e 0xa8c1ed43238836))))) (q (q (q (q (w 0x87e20b821e864b 0x111216ec2dd0995 0x192192c443064a 0x940c540658252) (w 0x10642258129803e 0x81219bc1f103da 0x76c0ee848f007a 0x62c01c81608673)) (q (w 0xd8e110824482c3 0xec61d283e307f1 0xb0c13643cb82da 0xf4611b84448587) (w 0x1122242c1490769 0x7b2224c2730472 0xfac317448f83b6 0x66c11982448923))) (q (q (w 0xe601c81868947 0x7c40f6808503a1 0x12de0b48606895b 0x16a01cc0390315) (w 0x16e14f843305c6 0x113214fc3af053d 0x9c412e44cb87d6 0xca2126c383049a)) (q (w 0xca212ec1b10356 0x179a138c1a9035e 0x96412843838686 0x21e177808684a3) (w 0x14fa045c08b02a1 0x17bc1e7415187c6 0x6ce1f181b285df 0x11b20d6c2bf0359)))) (q (q (q (w 0xfac1fb43cf8022 0xb061f082c087ef 0xa7a1f0c11b0891 0x47426b429f8226) (w 0xf7608d83dc8893 0x1a6034800300d5 0xeec1de80410521 0xa4608f83ce80d7)) (q (w 0xf6a1e7c3e70935 0x3ac29d446d82d6 0x163409a449b8baa 0x134e1178244826b) (w 0x1aa271c1d703dd 0xfe2274c26b0716 0x7c2279c3890716 0x47c0824523803e))) (q (q (w 0x1040ad453b801a 0x56a29ec3bd0776 0x188c019804102ce 0x56e12883968083) (w 0x7ba29fc1dd0865 0x9422a1c43303b6 0x4cc0f645478382 0xf7a2aac1c10aa3)) (q (w 0xe7a2adc3bd0536 0x10ac2db42bb8576 0xd94196455d8ba6 0x15860418204865b) (w 0x18ec0afc15f0409 0x7ba102c21b0232 0xda42264565813e 0x34008810a8acf)))))) (q (q (q (q (q (w 0xa421c3c387000e 0x440824569837a 0x15b608f800d0ad7 0x9122b7c19b063d) (w 0x97c25845ad8342 0x812258c25904aa 0x114432645cb8ad2 0x89c2b444518c22)) (q (w 0xefa2f0c209040e 0x6bc2b445e387ce 0x72410145e58352 0x8601085228bcf) (w 0x148e18083110149 0x7bc0f8812f0ad1 0x17c609782ba8bd3 0x87e18d821f0875))) (q (q (w 0x9d22ffc3ab05a5 0x4423c460586d2 0x145c0038517001a 0x18be32e84448c0f) (w 0x44006800708d1 0x1c08344698bae 0xfd421945d78022 0x972322c2450886)) (q (w 0xe94014425d83da 0x414216825c8c8f 0x1c07e81ab023e 0x109c1488011001a) (w 0x19bc322838d0836 0x3f212ec2450356 0xe1c1488621085a 0x8bc119863d0022)))) (q (q (q (w 0x7b4194438d84ba 0x440038105071a 0x47c31e800d0522 0xe3612e822f0466) (w 0xebc219843f0365 0x10ca0d9c38d04ba 0xa1c2e2425d8836 0xa61f18028871b)) (q (w 0x110a21fc2210405 0xf9400044438442 0x44003854c87cb 0x3c427b4645801a) (w 0x3400a464981da 0x19162e68644802b 0x3f2328c22f048d 0x17ec15540fd8022))) (q (q (w 0xa941ef42ab82f6 0x194e20f85d28bf7 0x7bc17985b70856 0x10b4329465583b6) (w 0x1112329c6550aee 0x170c2da852d069a 0x10b421785c0869b 0x19561e384848b83)) (q (w 0x92232dc1a70491 0x75418e42498352 0x1b403c84f483ab 0xacc326406d855e) (w 0x1b6028806c863b 0x113a32ec37d0b81 0xe9421940bd817a 0xd0e1a1832c889f))))) (q (q (q (q (w 0xb2a13bc27704d9 0x3dc2db465f8a56 0x199618885108cc3 0x19862cb866101de) (w 0xb5e20a82df05ad 0x87e309849f043d 0x14b216fc2310a95 0x16ec05780b10706)) (q (w 0x8b416f43838b52 0x118623080e285bf 0xe14296449f83f6 0x66c27a854b01ce) (w 0x16d2336c1a1034e 0x92a1c1c0bf0706 0x135a336c6610cda 0x972331c663057e))) (q (q (w 0x106c222466f8286 0x19f605881f88cf7 0x152a33fc3ab04b9 0x78c0fb46818466) (w 0xf72342c1790d07 0x113c1f1805b05c6 0x16ec2df86290762 0x11f434243dd8b52)) (q (w 0xdbc210468588e2 0x10e421d83c50066 0x11cc23b8613092e 0x12c1a580dc86df) (w 0x16d429684f50462 0x2fc05881990a96 0x127c31483ab015e 0x4840f382790732)))) (q (q (q (w 0x16ec1b7817b02fe 0x1841f3865d0b52 0x197400b8417083e 0x170c336855f0b0e) (w 0x10e213cc5750cc2 0xf721b7c48508a6 0xdbc1e385bf036a 0x7dc0dd80f509ea)) (q (w 0x11cc30084bd0c26 0x19541ee44178b86 0x120425a84bf0206 0x78c24f81f705da) (w 0x5fc0c7812503ce 0x15242d3841702f6 0x16f403084010b86 0x161c336855f04f2))) (q (q (w 0x2f2081c5750cc2 0x11840fe40bb8176 0x78c09184550176 0x38a05dc12503ce) (w 0x91a05ec1f503ca 0x198408181e58416 0x107414d82768207 0x16f432e801707ce)) (q (w 0x16ec08181470292 0x157c2ba85870b52 0x15d42e085b70cda 0x79c23a817e8207) (w 0x79e0fd849f0902 0x180422e80bd03f9 0x2ec0bf847308ee 0x1840f382150426))))))) (q (q (q (q (q (q (w 0x15d42a485b90b4e 0xa6c18440bb8706 0x16a42dd865d07ce 0x51c0a485bd0aea) (w 0x40c2e1855f0176 0x16fa05dc5870cda 0xf140c781970762 0x16f40a483b502f2)) (q (w 0x90205ec37906fa 0x9b2081c6850916 0xec432082db07a6 0x63c0cb85bf07c6) (w 0x19742de81490206 0x6ec0ef86210822 0x77e20d85a90b76 0x79e2ba865d0561))) (q (q (w 0x16fc31483e30991 0x12fc0bc80bd032e 0x5240fb848108ea 0x16a40ef81e70b7a) (w 0x25428840bd8aea 0x65c2df81010762 0x16f40a48103031e 0x16ec05e81e703c2)) (q (w 0x157c2ba85870b52 0x17042db80bb0cda 0xdf415840958aea 0x25604a8596817b) (w 0xd6c26b81010a21 0x16dc2d485bb0cf6 0x834296820b0b82 0x15d42c38597012a)))) (q (q (q (w 0x8bc34040958176 0x1b41b84103839a 0x130430685f702fe 0x12140b881750986) (w 0xccc15183c507b6 0xde408184450646 0x52420d81b30c42 0xf14191406d8b7a)) (q (w 0x106c1bc8103090a 0x9a417280fa8207 0xd1422240fb84ca 0x73c12e822f0752) (w 0x103407d808d009e 0x7dc24084bf0206 0x6cc2d485bb0376 0x2f42de81490836))) (q (q (w 0x19b42af85870176 0x130c22f8682809f 0x13c310806d0206 0x15d405e85bd0292) (w 0x157c05d85b7012a 0x15d42e085870cda 0x17402c82c8809f 0x5e40c88193021a)) (q (w 0x15242dc85a702fe 0x73a02cc1b30b7e 0x103408c805d811a 0xa8c08183db0c42) (w 0x106c191867b0b7a 0x19b42af8587017a 0x2ec0d9804f0416 0xb1c0bd40bd812a))))) (q (q (q (q (w 0x78c03640e181c2 0x16207dc5c10376 0x7a40e781d300fa 0xf6c08c847b00da) (w 0x384191867b0546 0x117c2db80fb03fa 0x18340f385bd0292 0x15d42e080bd0986)) (q (w 0x13c10580bb0366 0x161c336855f012a 0x2dc05a82c880b3 0x43422c84870432) (w 0x84405f834c80db 0x164092812300da 0x117c0b180fb03fa 0xa8c261814907b6))) (q (q (w 0xc8c33d80bd0b7a 0x6cc2e081e70836 0x161c2a485b90b4e 0x10d4336855f0aea) (w 0x25411f85b70176 0x87a027c04f0416 0xaea02cc335017e 0x33c02c406d86fa)) (q (w 0xf541d64059817e 0xb0a03ec3fb07fa 0x7da03ec07d057e 0x4a420c40958292) (w 0x4cc21281ed0072 0x2de01c8336816b 0x9ca05dc09b0be9 0x2f612e867b04fe)))) (q (q (q (w 0x12b2067c2870999 0x11fc0fd40e1824e 0x8ea07dc1490bda 0x16c1fc41038122) (w 0x92c0d782de80b7 0x2da086c661048e 0xe7205bc0090262 0x2091c2ad04de)) (q (w 0x10ac2bf4125884a 0xebc02d4129885e 0x5d60b983ca82c7 0x58a0bcc42b0a71) (w 0xacc27e41638362 0xce40064191856a 0x74e1d5839c839f 0x77e08f800d0bad))) (q (q (w 0x32e008800d0195 0x78611482250c89 0x3f20afc15f0405 0x18f426b40fd8bb6) (w 0x112c14783be83c7 0x7a608281ec83cf 0x17a20fac007001a 0xc141b5420d8b9a)) (q (w 0x77c06582088423 0x84e09784ac8197 0x85612c8253072d 0x37210cc14f040d) (w 0xa44065421f8096 0x12c0b380748197 0xdec01080070bc2 0x862015c5070056)))))) (q (q (q (q (q (w 0x4400a4219844e 0xa5c1fd4015800e 0x50c169423b84fa 0x112c1c38646847f) (w 0x11241ad84448483 0x362129c427046e 0xec1534265809a 0xbe03d8079005e)) (q (w 0x1e606e810301b1 0x24e1a3809301b1 0x155a081c0910159 0x7d213cc23906b6) (w 0x50412e41f58522 0x2ac0f781f103a2 0xdec087804901b2 0x9f61ad863d03ea))) (q (q (w 0x440f8813f0159 0x4fe13e808f0136 0x40a13cc27903c5 0xdec0f880070036) (w 0x4240f4401b813a 0x30606280c10207 0x304129863d027d 0x18f413c81e30036)) (q (w 0x112c185807c8037 0x3dc30f407d8c7a 0x18d4055820c827f 0x153410c804509ae) (w 0x18fc1b580c70056 0x3a42f78531027e 0xae07b85ab0b9a 0x6542e8866309ed)))) (q (q (q (w 0x16ac2e6818f032e 0x190c04984c4818f 0x78a09fc44b0096 0xabc0174195809a) (w 0x17442e7854d0812 0x5cc03e813f011e 0x1e404980d902da 0xd2c060819501ba)) (q (w 0x1754189813b018e 0x3a42f785310036 0x41b580610c3a 0x162c2db85ab0b9a) (w 0x17c200dc0f70056 0x6a015c44b06fa 0x16042e1401b860a 0xacc228857a805f))) (q (q (w 0x4a4217857d0c46 0x1c008838080f3 0x5e4296407d801a 0xef40b4853c811f) (w 0x17420740938896 0x954059405d881a 0x113a059c259001e 0xa6422340c7883e)) (q (w 0x112c26441698776 0x112c049816882f3 0x842035c44b00d6 0xda43054169862e) (w 0x5a600d81690b32 0xeec0498321088d 0x3ac29441958896 0x3ac129852883d3))))) (q (q (q (q (w 0x97431783ab0312 0x166c2ce83450836 0x6b4177420d8b2a 0x107c26b812f0312) (w 0x112c1d2844f073a 0x6c0b485950b3a 0x3042f08582835b 0x5fc29481470292)) (q (w 0xfc268860d01d6 0x5e415d83a10242 0x16542ce844b0cee 0x156403083690276) (w 0xfc142824c828f 0x131c00e82ad0676 0x130425d84970bee 0xacc20486550326))) (q (q (w 0x8240a781ce803b 0x4bc1c780c90866 0x72431f84b90a8a 0x51c1bc801d0b06) (w 0x8342d281ad0b42 0x18142cb80610c36 0x166c2ce821106d2 0x5a409d83130ab2)) (q (w 0x87a00ec01b0b3e 0x14a41a580c1027e 0x19e40c480eb05de 0x84430d837d0056) (w 0x1654182801d0b36 0x4ec189801b0b3a 0x654035401b82d2 0x1ae0b381de803b)))) (q (q (q (w 0x4d209fc3690b6d 0x91c125816d035e 0x8841234147870a 0x10b41828574829f) (w 0xc142e041698252 0x5a60b4857f02f3 0x64e119822f070d 0x6b6123824b0362)) (q (w 0x6c117841b00b9 0x17600d824702d2 0x97412383ab0325 0x1760b4801b00ba) (w 0x92c0a1813d0731 0x3d427341cf8896 0x8bc192420d81d6 0xa440af421f8232))) (q (q (w 0x172126c1b10356 0xb5a129c01b029e 0x75c20742798522 0x6c4120827d883e) (w 0x31c1c342418356 0x91c0d881ab0482 0x9060b4801b0496 0x9fe125842f04e1)) (q (w 0xa1621780f509d9 0x6c1c2804f04fe 0xe9c03c427f860a 0xc14027802f085e) (w 0x574105818f04fe 0x91c125816d07b2 0xbe12982410036 0x13ec280840909f9))))))))) (q (q (q (q (q (q (q (q (w 0xb14253407989de 0x576133826b0712 0x822129c21b048d 0x77c1488415064e) (w 0x6bc106427f870e 0x92c129836b04fe 0x91c10e86670c7a 0xbc0b4801b060a)) (q (w 0x9fe268864c805f 0x14c410580b101f5 0x13dc1c28057048e 0x6c40d581b50c8a) (w 0x162c07dc24b031e 0xa66337824a852f 0x191411981710645 0xa6612586510532))) (q (q (w 0x75c20882eb0911 0xa6e00d8653048e 0x13dc1e080570811 0xddc0d48644854f) (w 0x92c0c7829b054e 0xa5c2e882990baa 0x5a4000801b0b16 0x5a601785770b9e)) (q (w 0x94c19f85f90c89 0x10bc09f82dc852f 0xf042ef820b08a2 0x17541bb8667048e) (w 0x91a09fc01b029e 0x174409f8645043a 0x173c00d8253052e 0xbe0b4802f0aee)))) (q (q (q (w 0x26c0fa80b10a65 0x7ec0fb81bb03de 0x1840bd413f823e 0x4fc240847502d3) (w 0x19a423481350292 0x91c119820b0ca2 0x12b209ac24b031e 0x50c09e813f84ba)) (q (w 0x5ee1258651026a 0x7de08f801103e9 0x7ee08a8119036d 0x4017817b0035) (w 0x976125801a82f7 0x113a0aec44b02b9 0x5740fb829783ba 0x6c40d5817b059a))) (q (q (w 0xa6600d802f04ba 0x91a0edc1db089d 0x9fa14cc01b0532 0x5242ec825b0566) (w 0x51c0fb84690aa6 0x5b41058377070a 0x51e125818f048e 0x110213fc0eb0a69)) (q (w 0x131c24d80e3063a 0x5f423b847108ba 0x138c04b827f00c2 0x51c11e862d0242) (w 0x91c125816d031e 0x5ec00d802f0002 0x3d403c41478532 0x4125818f00c2))))) (q (q (q (q (w 0x52421b40798322 0xa640a380788323 0x57a03cc01b02f6 0x18540d5824d037a) (w 0x7da0a3c22106c6 0x6ac0d88569040a 0xb340a3815d0496 0x51e03c801b005e)) (q (w 0x57603c814f0035 0x176419e82b308a1 0x7dc2a984690a66 0x92c105821d031e) (w 0x199c1bb8253048e 0x199c0a3815d041a 0x1e600d802f00f2 0x6ac0d885cb0c89))) (q (q (w 0x407d858b0496 0x3ee2e785cd0036 0xdbc21c84030ba5 0xf1c26184e1090a) (w 0x82c0eb85d504b6 0x6a41238645026a 0x92c0c7814906ee 0xffa09ac5cf0b16)) (q (w 0x14c412386010162 0x17542f6866908e6 0x4d427b82a700ae 0x162c0a4824b031e) (w 0x3ec2e885cf0036 0xbe03c8001005e 0x6a407dc2530c89 0x39c27b413586ee)))) (q (q (q (w 0x199c298825d026a 0xbe00d8079005e 0x7203cc38b0125 0xa200ec3c9035a) (w 0xe141c3809307ea 0x8f2014c1b102da 0x91c125816d052e 0xbc00e824b0052)) (q (w 0x9f200ec01b048e 0xa6027812906fa 0x24c2ad838b03bd 0xa12094c44b070e) (w 0x13c014812906ee 0x92c123816d005e 0xc1402e801d0036 0x9f40e781288053))) (q (q (w 0x15dc21685d306fa 0x5b400e805d0052 0x6c01782470496 0xf3411d8642803b) (w 0x13a406540298896 0x13e2027c3870896 0x3ac299405d81ea 0xe1c322855b03be)) (q (w 0x112c110821b043a 0x6c0178667048e 0x832065c241003a 0xda430f83770cce) (w 0x6c065801d0422 0x13cc01481f6803b 0x1e414840298896 0xa40b68079870e)))))) (q (q (q (q (q (w 0x1740fa402983ae 0x190c166820d070a 0x39c298405d8896 0x191427b83850197) (w 0x414147864300ba 0x7b433a836b0136 0xb34014856503de 0xbc00e844b0166)) (q (w 0xe2c0fb40298036 0x1761178193032a 0xfc404783c50081 0xacc0be8471098e) (w 0x4075853700c2 0x38a020c02f031e 0x184058817d08c6 0x1042c585310167))) (q (q (w 0x75c09081ef012e 0x17409483850c5a 0x6c017801d06d6 0x5b40c780010052) (w 0x15940eb80788053 0x74017816d0052 0x6c123801b0496 0xe242b384da8053)) (q (w 0xe1c08f804f04ce 0x112c10d821d03ee 0xbc0148667048e 0xdaa014c01b003a) (w 0x10600e802907da 0x43a015c02b0959 0x7b2027c255051e 0x454015405d825e)))) (q (q (q (w 0x1041b4812f06f6 0xae014802f003a 0x5640f385fb0085 0x17e4258810f0192) (w 0x13c089844b0442 0xdec31f83ed06d6 0xddc034802b048e 0x6c017801d0052)) (q (w 0x7610e82488037 0xa628d81010b41 0xae07b80f10a19 0x46008838704f1) (w 0xbe09783ab027d 0x10607880eb0a05 0xce173816b0065 0x4f40a184b905a5))) (q (q (w 0x13e31e81f68087 0x8b411880f10c0d 0xdb40bb801b0082 0x4540214069848e) (w 0x3d407884e48087 0x6c034837700f3 0x14da034c36d02ee 0x12b2073c51b01f2)) (q (w 0x1a401541058c5a 0x1a61b681770036 0xa0c14380330b3d 0x43e31e82908067) (w 0x1882094c06908dd 0x45410941358522 0x51e0348672827f 0x14c15c81990811))))) (q (q (q (q (w 0x21e04381ee82bb 0x14ea0afc2310491 0x5de0af8247045a 0x5ee19e80b10809) (w 0x11320bec54305a5 0x6f410241938722 0x6b60308190832b 0x3408f80070ad5)) (q (w 0x47e1498324801b 0x7da0e7c0bf03f1 0x10ca0f3c3850462 0x64e20f862d0326) (w 0x9e01382f50cad 0x10cc20381f58736 0x4bc1d581f103da 0x79c0c9823c840b))) (q (q (w 0x18f4123824b02da 0x520c9c069040a 0x3d410684f9070a 0x8460b881b6802b) (w 0x84e0af83850c0d 0x5740bd84e50a06 0x142c28f851b0a32 0x18f40f3824682bb)) (q (w 0x3ac182808e82f7 0x51c094815d02f6 0x4a60788193027e 0x4fe0fd81dd0489) (w 0x1f20a3c6690251 0x14cc119822f035e 0x3ac10682470496 0x1f2094c1470252)))) (q (q (q (w 0x92c10d821d0086 0x3ac333863d048e 0x50c1cc41478252 0x14cc03e415d825e) (w 0x51c0a7812880fb 0x51e30885c88253 0x2da0a7c0c30431 0x2142b040b78896)) (q (w 0x2d61f580b482f7 0x58a07fc5eb01fd 0x13cc02d41638366 0xbe08a802e80b7) (w 0x77a08bc11702c5 0xf1c2e7416382d6 0x64e15385ce82d7 0x193c07280ed09cd))) (q (q (w 0x77e094855c83bb 0x18f410d804303ed 0x45411f404382da 0x7ee15b840883cf) (w 0x20b9c1730ab5 0x18c405a421987d6 0x411dc13307d6 0x83406584f6847b)) (q (w 0x836118860e8197 0xb52118c0e50a61 0x11f42fe81f9049e 0x38608a80e0847f) (w 0x162a08ac19903f5 0x85c33e41938326 0x1474072853883f7 0x5860b08186842f))))))) (q (q (q (q (q (q (w 0x9220c3c1a10495 0x60410142418466 0x5fa0c0c56903da 0x27c05d417f80c2) (w 0x7a607b81e88177 0x1272101c0f70a89 0x23433842498396 0x936172835c811b)) (q (w 0xfba0aac1550411 0x15c08a4197832e 0x51e0a385c6822b 0x82614381490555) (w 0x145212ac0610001 0x167a03cc0790c92 0x166212dc5cf01ee 0x180c308425d81ee))) (q (q (w 0x173c1c6820f09ba 0x99e2cd85d10b8a 0x9e629480e50a19 0x51a13ec0ef0a05) (w 0x17242468599041e 0x16841598350828f 0x51c12d828701ee 0x3bc2ca414786da)) (q (w 0x9fe1b3846e841f 0xc62142c3e50899 0x52404a83b90132 0x12ec2fe847d050e) (w 0x97612e85c48133 0xf3c1be82a30499 0xcaa147c54f049b 0xaa41d9803f04de)))) (q (q (q (w 0x137c31284bb08b6 0x18441e382b309b2 0x180c1744293850e 0x3a413e42978c22) (w 0x51e0a3826684fb 0x33c0b5c16b0ba1 0x173c265830f0002 0xccc26e84a1097e)) (q (w 0x9ac2e285cf050e 0x99e170835d053a 0xa7414cc26b061d 0x33e1e380ce8537) (w 0x1462153c0f10a35 0x12a425d80cf01e2 0x415382b306e2 0xd74199829b0996))) (q (q (w 0xa6e182826705c2 0xc1414d80f10a25 0x99e147830104ce 0xa5a14dc637061d) (w 0x173c2e880bf03ca 0x117c0f28058852f 0xacc1b884b30956 0x171202cc297054e)) (q (w 0x51c02c851301e2 0xbac31b85210536 0x99c1b983050666 0x1661338373049a) (w 0x175418280f10a3d 0x14c202cc0590602 0x51e0f4859b01d2 0xdf4151807f06bd))))) (q (q (q (q (w 0xbfc1a7407f879e 0x104417584ca83cb 0x117c00081f90376 0xba40ea84a50292) (w 0x173c298838d0172 0x12a20eac41b0602 0xacc01440998132 0x93c18d402986e2)) (q (w 0x12cc22f80bf039e 0xa20e7c4a90bfa 0xa7418281cf02a2 0x82c0ea835f0546) (w 0xc0420d82e1087a 0x8fa014c33300b2 0x12a404c85350172 0xdc415980e68133))) (q (q (w 0x73414840998132 0x426582eb0be6 0x6cc10f82330132 0xc1419981d50052) (w 0x10f4105835f04d6 0xc0402c841b05c2 0x26605a80008053 0xc1428980f90a5d)) (q (w 0xa618080290b8a 0x164014863d04e5 0xc0403f40298606 0x1672014c02900b2) (w 0x145c30a82350202 0xc0c01482730b9a 0xa602c8301060a 0x97c130830106b9)))) (q (q (q (w 0x96412b840d0836 0x9e2014c02900b3 0xc041b0407f84fa 0xb8414c835c8173) (w 0x5461f1829e81cf 0xb841ae829d01cd 0x160c07b858a81cf 0x39e13f80e6839f)) (q (w 0x74a0eac19d05dd 0x17520e9c3eb0256 0x3bc28a416b82d6 0x6c0f4c02b0b36) (w 0xc1418081e883f3 0x8d618281e8843f 0x82c32d80f509dd 0x189a11fc3eb0526))) (q (q (w 0xa1c11f800100c2 0x163c2c985910b16 0x8fe18083330cce 0x87c11f86670b11) (w 0xa3c07380b90052 0x2e42c681e48173 0xd6c17e40e78052 0xa4075852683cb)) (q (w 0x162c2c680b903ca 0x15da014c02901ce 0x40430340e781ee 0x8a4112818903c2) (w 0xa4170843d0cfe 0x78605c83010836 0x78209ac3870269 0xa8c17e41e1860a)))))) (q (q (q (q (q (w 0x78411084430c2a 0x78605c841b0052 0xd6c115861505f9 0xa605c802903c2) (w 0xc6018803d0bcd 0x43a014c0590051 0x21c209403d8382 0xc0407885d280b3)) (q (w 0x21e0bc851d0b82 0x2660c781990131 0x2e607783110a39 0x168c1888385042d) (w 0x5b407e41798172 0x3f61bb82470496 0x5e407e80ed09fd 0x2e42d183110a3a))) (q (q (w 0x3f623282468173 0x42d985db016a 0x168c05c85d30252 0x113a043c0870afe) (w 0x3dc04340b5891e 0x37a043c0b90ba6 0x2842a2407380e6 0x666099839e82f3)) (q (w 0x852034c0690b35 0x15120f0c3a507c6 0x60412241e58106 0x19a0c0c56f0b5a) (w 0x85631c81270072 0x60608e821b0301 0x7c210bc1330001 0x19942db42258b5e)))) (q (q (q (w 0x43429680eb01ca 0x8a61aa8264821b 0x43427a80f50b6d 0x13d407685110622) (w 0x66c044423f821a 0xc52044c14b043a 0x144091414b8036 0xfac1fb818d0286)) (q (w 0xb4422740518256 0x63403181b88247 0xac2cd40398072 0x91c021824a80c7) (w 0x7ec05884608087 0x6360cf82908163 0x11e418080f10a99 0xdfc21585f50176))) (q (q (w 0xaf205dc1c70392 0x10ac11f419f8366 0x2ec05080b903f7 0xeac14840a18392) (w 0x9362f2824a8173 0x7a2031c0ef00c5 0x284126c079049a 0x28605d809d0c7a)) (q (w 0xc2205dc42b010d 0xf8c241424f8a56 0x97e0f581c904a2 0xf242f1828d02c9) (w 0x284007825f02b2 0x135c05241658c7a 0x594091425f85fa 0x65a091c1c9037a))))) (q (q (q (q (w 0x5962cd85d102d6 0x51417182810629 0xfc0b241458866 0x596188807e807f) (w 0x37410382a508d9 0xb3c1ab80c3088e 0x91c09180a102ca 0x374024825e8247)) (q (w 0x3c00180c305ee 0x30e05d823e8093 0xea4024807f013e 0x71c0e4812305a6) (w 0x91c31e80a1037a 0x27c05d810c8093 0x91c024824d05de 0x148a024c63d0392))) (q (q (w 0x2860508003038e 0xb4c0a385050171 0x12410081ff0c7a 0x51a05cc1c9037a) (w 0x2e602480b90442 0x2e411585ff0bc1 0x7fc100863d037a 0x12605081c90092)) (q (w 0x18f42f440a183e2 0x5940a340b98092 0x2e40a78043021b 0x4dc094854c8247) (w 0x12409181f10002 0x67a091c56f038e 0x46c089831f0bca 0x2e605c81230ade)))) (q (q (q (w 0x46e0c0812703ed 0x5ec08881e10961 0x18ec10d819502b2 0x18f408d844b03ee) (w 0x17740f78675025e 0x18ca088c0b903da 0x185c0bd854d0252 0x19d408d81110442)) (q (w 0x7b431e85dd03de 0x159c01440b98172 0x12dc12241118896 0x92a08dc19b0896) (w 0x85207ec11d01fa 0x7dc0d080b706ee 0x3f408d844b0c7a 0x98c134814a816f))) (q (q (w 0x294009811707be 0x3f605b801b0896 0xc54131864107bd 0x50421982d3083a) (w 0x6c22580fd03e2 0x3f631e81f7016e 0x162c27b80530321 0x101c04981290b9e)) (q (w 0x4840a0843305a6 0x40f781f10376 0x14e10580b9016e 0x14c052808500b9) (w 0x7dc1bb801b01fa 0x14e12280b70c7a 0x14c09683ab0289 0x18f40fb80b70036)))))))) (q (q (q (q (q (q (q (w 0x10cc203815c80a7 0x4f40a181e703da 0x18f40fb844b00a6 0x18f40fb835905e6) (w 0x18f405c81f7005e 0x1760d4824a80a7 0x14c05b801b00f2 0x2dc094800080a7)) (q (w 0x214329844e810b 0x107c02c408580a6 0x8c0a640598382 0x4cc1f582bb0006) (w 0x91c11080428047 0x92c0b6856c8087 0x5b401e409386ee 0xddc123824b020a))) (q (q (w 0x106c08f40a583da 0x904328810e81fb 0x24c123410586ee 0x91a087c63d0ca2) (w 0x5d42b641178c5a 0x652012c1ef004a 0x7b208dc0b90ce6 0x95c32c40a18142)) (q (w 0x5ec083c1070216 0xe2c0b1411d8bce 0xd942a8801a823f 0x49e1f382d88247) (w 0x472031c0a900c5 0x10c05240318062 0x4bc0fa81f0814b 0x43c05240a98756)))) (q (q (q (w 0x16e1d2805a821f 0x9ea064c0c902a9 0xbc027411d845e 0x9520a0c651025b) (w 0x84419141458946 0x128c12084ad048a 0x28408c81130466 0x2ec07285108297)) (q (w 0xe3c33c808f0622 0xe1408b853f0602 0x92c123816d009e 0x10cc20380a8811f) (w 0x4f40f3814303da 0xaf2047c24b011e 0x10c0178137021e 0x4140db410f811e))) (q (q (w 0xbc08781ed0296 0x502082c08f0086 0x10c082810f8946 0x8cc0964105811e) (w 0x45e12284d306c6 0x115a047c08f020a 0xbf2082c4f70bbe 0x2ec2db84470692)) (q (w 0xf040a282090b8a 0x9040b880fd0b9e 0x14c02786730466 0x17442d5858b0ca2) (w 0xbc08780010252 0x45c0c7808f0c7a 0x8842f381de805f 0x11340c2811b00d6))))) (q (q (q (q (w 0x4f431e808f0172 0x3f601781170142 0x3f42b180f509d5 0x22c1ca82f90482) (w 0x124c0278171052a 0x10fc02482210bce 0x11340c2811b00d6 0x4f431e808f0172)) (q (w 0xbe01781170142 0x173c08a80a509ed 0x14c41c280530ce6 0x162c04b80610162) (w 0x7b405081f10376 0x409485d50ba2 0x1572024c02f011e 0x5f4029839305f2))) (q (q (w 0x4a40f581cb037e 0x234017808f0002 0x14c4116809280a7 0x1e431e80e5048e) (w 0x14c0f7809b0a2a 0x4a402481370a9a 0x132a029c08f0002 0x14e0298061816e)) (q (w 0xb42024c0610091 0x10cc137813f08d6 0xfcc24b83a1055a 0x64c082805708ee) (w 0x4842ef84f70782 0x409485d50ba2 0x23c01780490266 0x138c04b80b280af)))) (q (q (q (w 0x4bc0bb8531048e 0x18f4029800b0006 0x4094858b00ae 0x23c02481210266) (w 0x4bc02b81770b0a 0x18f4029800b0006 0x92a001c02f0092 0xe0218003031e)) (q (w 0xa017c17500b5 0x54401240498cd6 0x6cc31e83a50a7e 0x162a012c2450006) (w 0x940dd85cf035a 0x48409482450416 0xc04280490086 0xc042866a804b))) (q (q (w 0x31c013815a8093 0x13c0f783a507c6 0x14e00181ab0362 0x6c4027804903b6) (w 0x9601280030356 0xc0d581b10079 0xf601281ed0496 0x10c01e80b50959)) (q (w 0x21414280250006 0x78416040258006 0x9431e83a500a6 0x6c402781db0006) (w 0xba012c0030356 0x9412281e107c6 0x1452001c0030366 0xd9c012c0410462)))))) (q (q (q (q (q (w 0x33401a80de805f 0x10c4206403581a2 0xbc4225839705d6 0x1e40af8062807b) (w 0x10e28a80e50a62 0x7c2024c64b01a1 0x2c0334053827a 0x6c03c4005800a)) (q (w 0x16e06e814680af 0x4e404481d5070d 0xe1c12c83670896 0x740154061807a) (w 0xd9c021836700f2 0xe1c1b380610036 0xd9c0a3401d807a 0xe1c00e821d044e))) (q (q (w 0x83402b401d807a 0x742c2402b82be 0xf41c383670056 0x74119867a803b) (w 0x8d401e83870222 0x109400d401d86ce 0x192015c09f06ce 0x74a01ec1a30896)) (q (w 0x15e00d804385e2 0xd9c0fc80430039 0x741b380568087 0x15c1bb807880af) (w 0x761b3801d0086 0xba021c2eb0821 0x108c1e8402f860a 0x71401a80da80af)))) (q (q (q (w 0x740e181d903ae 0x10c1b48111005e 0x63200ec01d083e 0x47c1e1402f834a) (w 0x19e400b40358776 0x55c01c4017883e 0x10e29582fa8073 0x772030c3670185)) (q (w 0x44188824b035e 0xd9c1b2841b0c5e 0xdcc0b2811d0c12 0x18e1b3823f0176) (w 0x19ec11c867f0021 0x1824030806300ae 0x15e1b3836506e6 0xa2030c0e90a6d))) (q (q (w 0x3cc27e40298662 0xd4c13b40638b42 0x19e0b983bc80cb 0x6a042c3eb0331) (w 0x4cc050408986ca 0x23601b81e48117 0x188a047c0030c35 0x50c035818902e2)) (q (w 0x167409381c10476 0x24e2a881330006 0x8420c80b50071 0x16742ca829103e2) (w 0xc2a883eb0266 0x67400281d0813f 0x1544248809f0232 0x27e045809301c2))))) (q (q (q (q (w 0x1ac0df817903e1 0x1674070809f02ae 0x154404581330006 0x24c047823b0126) (w 0x212045c0030ab2 0x15640458251004e 0x156409981f10006 0x70401740858006)) (q (w 0x15642ce85510476 0xcb2017c003010a 0xbbc2d285990682 0x131c071864d017e) (w 0x14424c862508ce 0x26415b808b0b3e 0x23404b802f0b42 0x160c11d8183084a))) (q (q (w 0x84081803b0972 0x13c40998085000a 0x14600185590b2a 0x166202bc0570995) (w 0x125429480330686 0x15c2d283c70162 0x160c2d0859f07d6 0xec028818905de)) (q (w 0x6ec0e08097011a 0x12e401081030132 0x168415b8551084a 0x4cc2ca8005005e) (w 0x13c4042808b0ab2 0x9c31540058006 0x59c0dc80530286 0x4cc002818b0922)))) (q (q (q (w 0x86001855907d6 0x840d280c70311 0x14248818b02ce 0x2142ac83eb0266) (w 0x15427840058006 0x622002c003000a 0x15640ce81a30aaa 0x8ec00280850006)) (q (w 0x1b2002c0030ab2 0x3dc28a402187ce 0xbe1bb8212804f 0x12019c42f047d) (w 0x1432002c60b00d2 0x4040024027804e 0x3c40174027804e 0xbe1b6804100f2))) (q (q (w 0x6c013836d0036 0x52013c36d003a 0x92c0c3819b034e 0x5407b8004802b) (w 0x16013836d003a 0x560b7816d0101 0x9e07980ef09c9 0x21a00bc37d002d)) (q (w 0x107c04340418382 0x14e1be808680a3 0x21a02ac40104a1 0x106c04340578816) (w 0x1b60e4808680d3 0x21a040c1cb010d 0x2f404340858cb2 0x23633c80868117))))))) (q (q (q (q (q (q (w 0x21a047c249010d 0x44043409389aa 0x25e25780868023 0x21a04cc107010d) (w 0xc4043409f899e 0x16602c80868063 0x21a052c135010d 0x7404340298052)) (q (w 0x1960328086803b 0x21a010c021010d 0x1404340b1840a 0x5e00b8086800b) (w 0x1560ab80550575 0x15da043c3d707c1 0xc14180850901f2 0x7ea059c1fb0a4a))) (q (q (w 0x91c2b840b58602 0xb403d40b781ee 0x35411683a304e2 0x2dc284857109da) (w 0x2cc07880f701ea 0x15cc29080b50aee 0x3ac2bb40b38af2 0xc4428440b98a4a)) (q (w 0x2e605c852501ca 0x2ee2b9857909ad 0x9c405ec0e70ae1 0x13405d40bf8122) (w 0x2f203bc0b900ee 0x30e05c80d30486 0x9c205dc2a10175 0x1cc05e80c7845a)))) (q (q (q (w 0x2e42b985790a42 0x2ec03a865f017e 0x2e42b9857900ee 0x1d6125857080e7) (w 0x197c039807101ce 0x1c62bc85730172 0x35a03bc2290595 0x2ee05c807b018e)) (q (w 0x15c405d806f0495 0x1504041807701ce 0x1c405c85730af2 0x1be03980ad003e) (w 0x29c06c80b30051 0x2c022803b006e 0x2e4056801f00de 0xb2c061400b80e6))) (q (q (w 0x15cc2bc807b009a 0x7e00580710172 0x9c42b8831101cd 0x2c00f80b90122) (w 0x7e1d180bc8017 0x15e405c85730cbd 0xb400f80b88053 0x15da005c0290016)) (q (w 0x2e0058029016e 0x13b407a83110aed 0x61c194400b8016 0x2f405c8385041a) (w 0x2e188800b0036 0x2c28480ef00e9 0x9c40778570803f 0x7e0058509003e))))) (q (q (q (q (w 0x142400f80ed09d9 0xe142b8401f8016 0x2c284801f01de 0x80c2d5400b8172) (w 0x10a2007c009001e 0x153200fc63100aa 0x18f402140298406 0xde31e826c805b)) (q (w 0x1a021c63d0611 0x18f41a540078c7a 0x15631e808a809b 0x3fa037c63d0cbd) (w 0x18f400840718c7a 0x1ae31e806a8023 0x292006c63d0019 0x18f412740738c7a))) (q (q (w 0x19631e806480eb 0xdaa016c3670059 0x10bc0054077803a 0x143407684f080f7) (w 0x83c2874027804e 0x22e009800e8107 0x112c09782250739 0x1ec11f40918756)) (q (w 0x7600e8091014b 0x7ba053c5510001 0x52056c09b0102 0xfa401c40158232) (w 0x1ac00f80408073 0x109411d81230136 0x124409980910276 0x7e04483690896)))) (q (q (q (w 0x146a035c0c500e1 0x3dc07785d100de 0x16842d8806100c6 0x18e07b85a480c3) (w 0x1be134826103c5 0x7a4001842d0015 0x10b401585768113 0xd9c1b480770112)) (q (w 0x6740cd82ee8057 0xd9c01781e880ef 0x132c015c3050056 0x4c05186188113) (w 0xc015802d0012 0x6a40d780fb0013 0x13443068168805b 0x173c0b583ef0292))) (q (q (w 0x25c00b80550742 0x8b400085d10b56 0x1914016842d0b16 0x6d40d781a90012) (w 0xc005824b031e 0x92004c089005e 0x1e2004c0090602 0x1912004c0090602)) (q (w 0x2200bc07d01d6 0xa2c0384009860a 0xb603185d4804b 0xdaa004c009043d) (w 0xac0fd402f8056 0x234020805e80c7 0x192027c04f00a2 0x13c03d40518512)))))) (q (q (q (q (w 0x13e00e802b047e 0xc3418380150031 0xdd402783730096 0x740f4807f004e) (w 0xc052401580c6 0x5601580150033 0x76003800d0575 0x72003c0070575)) (q (w 0x7b200ec02b0896 0x10603181330082 0x58200ec3870039 0x4ac0d1803d0042) (w 0x18c015844b0226 0x1201ec0150036 0x104002c61d00c6 0xac11f80150036))) (q (q (w 0x30401d832e8083 0x134040810900ae 0x8c00f81230c62 0x112c09d81330626) (w 0x5400d80630056 0x10400e8005005e 0x16086802b047e 0x16002803d05dd)) (q (w 0x26404283270125 0x27a00ec0630216 0x3240f9801d0136 0x5400d806300da) (w 0x1401580a5005e 0x52002c02b0032 0x11bc002c0050622 0x6611b8072802b)))) (q (q (q (w 0x2a404680510069 0x9200dc3e700a6 0xca00ec005018a 0x8e005801f8012) (w 0x1429540258006 0xbe00280748057 0x18201dc00500d5 0x4c40004005800a)) (q (w 0x1060d18000807b 0x201cc0390001 0x2411f400180ee 0x1e1c380068097) (w 0x10c013802b00fd 0x10e18880828057 0x62019c3010065 0x78c18981cd010e))) (w 0xcc06900aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123157181997102),(1,1581239),(2,16107700336),(3,8781614048373594456230),(4,215),(5,1490998),(6,98967590600871),(7,123158390112402),(8,8043744285425212391538),(10,241),(11,1008905284121591964),(12,1139517368889974898),(13,1058466321975926898),(14,986401031759044747),(15,55),(16,1058463571317407858),(17,182),(18,193),(19,12886147216),(20,1008911879446282374),(21,123708078817432),(22,138553499058300),(23,123708078530705),(24,6936818045460558168178),(25,1843255),(26,8781708649256550039720),(27,116561924391106),(28,594282250333209327226087104558),(29,986399382491603083),(30,100616522227758),(31,500937519657846371589800362933575998046255),(32,97318121644078),(33,15101092032),(36,71939757254718454420955282),(37,86),(41,15772442738),(44,1017933374835564658),(45,8265132242505634627724),(46,12953428113),(51,76171182144862937689858218),(54,102816619585650),(55,1745049),(66,1017928977057505394),(69,15033983168),(71,1017933924591100018),(74,11585037196439035723823),(80,12550856870),(83,12282380334),(86,100615582802034),(88,12282306674),(90,1843315),(101,15033663632),(103,109412398870107955571154991),(132,873796743799586950),(134,1573020),(146,12282150958),(157,12282175623),(163,15033958556),(178,15101067420),(191,166029410254886),(231,123158188736570),(244,15033958552),(267,12282290222),(268,1957934),(286,12282363950),(297,12953542837),(301,128657894408298),(302,123159933616218),(314,117661167575174),(349,1071980970490773638),(375,15033958544),(443,12953395345),(559,3547451),(578,13355929156955920621615),(605,3383659),(606,3416427),(675,1053967119656853683),(810,109412398870107956040917039),(819,12953542813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x7c2025c42b0095 0x59201ec09d007a 0xc44013402f805e 0x151a013c02505de) (w 0x26c08480070072 0xf415d80010082 0x85c11e8125014e 0x7a401380090432)) (q (w 0x600f800b004a 0xc2c033835d00b5 0x1240238153051a 0x2b400880350052) (w 0x6c029812f00b2 0x6400483e70042 0x7a409d81470096 0x7c0058027004a))) (q (q (w 0x82c05580d6800f 0x117c0fe8095015e 0x51c1bc84850986 0x73c12d814903d2) (w 0xfa008c1bb004a 0x97406784bb098e 0xdc1cd801d0742 0x44189806f04ea)) (q (w 0x7b404d8109008a 0x40e7800903e2 0x1c12d83c70276 0x51c0258019005a) (w 0x2c0f48027000a 0xea004c025003e 0xa0c04780290626 0x33c1db837904ba)))) (q (q (q (w 0x5fc23984bd0caa 0x5241e380090242 0x73c09d800704b6 0x12c00c802d0002) (w 0x2c0f48005028e 0x9c0178025003e 0x10c0454001804a 0x600a8001004a)) (q (w 0x1b400040058446 0x261138000800f 0x2005c0850001 0x28400040118cce) (w 0x660188000802b 0x32000c2530001 0x5a002c009000a 0x400880cb00ba))) (q (q (w 0x44065400186ee 0xac0f440018002 0x12c0584009804a 0x1400c400d8046) (w 0x240f780150276 0x12c0118007021a 0x241888001001a 0x2002c2590003)) (q (w 0x4c000400784ae 0x15cc001800e8013 0xe0048001003e 0xcc2b980b50015) (w 0x1c00280010006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h15 h16 h39 h59 h79 h92 h95 h108 h115 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1479,Z2912,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z437 65),(R u108 (R u98 Z1840 98) 108),Z3594,(R u65 Z437 65)⟩,⟨(R u16 Z796 16),(R u124 (R u108 Z2255 108) 124),Z3917,(R u16 Z796 16)⟩,⟨Z1156,(R u34 (R u18 Z2551 18) 34),Z4049,Z1156⟩⟩,⟨⟨(R u65 Z126 65),Z1530,Z2997,(R u65 Z126 65)⟩,⟨Z558,(R u98 Z1944 98),Z3738,Z558⟩,⟨Z917,Z2304,Z3942,Z917⟩,⟨Z1213,Z2647,Z4075,Z1213⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1628 u31 31) u64 64),(R (R Z3224 u125 125) u128 128),(R u65 Z239 65)⟩,⟨Z651,Z2054,Z3808,Z651⟩,⟨(R u82 Z1000 82),Z2358,Z3984,(R u82 Z1000 82)⟩,⟨Z1265,(R Z2751 u125 125),Z4121,Z1265⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 Z1732 98),Z3462,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z735 15),(R u108 (R u98 Z2154 98) 108),Z3879,(R u15 Z735 15)⟩,⟨Z1074,Z2378,Z4024,Z1074⟩,⟨(R u59 Z1350 59),(R u127 Z2834 127),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1499 u95 95) u125 125),Z2948,(R u65 Z27 65)⟩,⟨(R u65 Z449 65),Z1886,Z3613,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 Z2262 108),Z3923,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1179 u95 95),(R u98 (R u82 Z2583 82) 98),Z4055,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1535,Z3016,(R u65 Z130 65)⟩,⟨Z565,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3758,Z565⟩,⟨Z949,(R Z2323 u125 125),Z3946,Z949⟩,⟨Z1222,(R u124 (R u115 Z2681 115) 124),Z4082,Z1222⟩⟩,⟨⟨Z282,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3229 u128 128),Z282⟩,⟨Z664,Z2065,Z3827,Z664⟩,⟨Z1038,Z2363,Z3995,Z1038⟩,⟨Z1274,Z2781,Z4129,Z1274⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1739 98),Z3488,(R (R Z350 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z780 15) 16),(R u59 Z2184 59),Z3899,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u82 Z1107 82),(R u127 Z2420 127),Z4029,(R u82 Z1107 82)⟩,⟨(R Z1362 u31 31),(R u127 Z2847 127),(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1506,(R (R Z2961 u123 123) u125 125),(R u65 Z31 65)⟩,⟨Z497,(R Z1900 u103 103),Z3639,Z497⟩,⟨(R u82 Z903 82),(R u124 (R u108 Z2268 108) 124),Z3929,(R u82 Z903 82)⟩,⟨Z1186,(R u115 Z2627 115),Z4061,Z1186⟩⟩,⟨⟨(R Z191 u66 66),Z1540,(R u124 (R u108 Z3111 108) 124),(R Z191 u66 66)⟩,⟨(R u15 Z621 15),(R u39 Z2017 39),Z3763,(R u15 Z621 15)⟩,⟨Z960,(R Z2328 u125 125),Z3952,Z960⟩,⟨Z1226,(R u124 Z2693 124),Z4096,Z1226⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),Z3318,Z300⟩,⟨(R Z670 u79 79),Z2096,Z3832,(R Z670 u79 79)⟩,⟨Z1058,Z2368,Z4012,Z1058⟩,⟨Z1286,Z2789,Z4137,Z1286⟩⟩,⟨⟨Z389,(R u39 Z1751 39),Z3536,Z389⟩,⟨(R u16 (R u15 Z784 15) 16),(R u108 Z2201 108),Z3903,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u82 Z1115 82),(R (R (R Z2456 u44 44) u47 47) u64 64),Z4035,(R u82 Z1115 82)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2883 u55 55) u64 64),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1526,(R Z2989 u60 60),(R u65 Z115 65)⟩,⟨(R u15 Z519 15),(R u98 Z1936 98),Z3688,(R u15 Z519 15)⟩,⟨(R u82 Z910 82),(R (R Z2297 u47 47) u61 61),Z3935,(R u82 Z910 82)⟩,⟨Z1192,(R (R u115 Z2642 115) u123 123),Z4069,Z1192⟩⟩,⟨⟨(R u65 Z232 65),Z1546,(R (R Z3199 u61 61) u64 64),(R u65 Z232 65)⟩,⟨Z628,Z2031,Z3799,Z628⟩,⟨Z964,Z2339,Z3958,Z964⟩,⟨Z1234,(R (R Z2726 u55 55) u61 61),Z4116,Z1234⟩⟩,⟨⟨(R u15 Z314 15),(R u98 (R u65 Z1695 65) 98),Z3327,(R u15 Z314 15)⟩,⟨(R Z719 u80 80),Z2115,Z3873,(R Z719 u80 80)⟩,⟨Z1069,Z2374,Z4019,Z1069⟩,⟨(R u82 Z1322 82),Z2801,Z4146,(R u82 Z1322 82)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1828 98),Z3543,(R Z403 u80 80)⟩,⟨(R u16 Z790 16),(R Z2222 u123 123),Z3911,(R u16 Z790 16)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2488,Z4043,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2907 u128 128),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1495 u95 95) u125 125),(R u59 Z2914 59),(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z1852,Z3595,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u124 (R u108 Z2257 108) 124),Z3918,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1158,(R u34 (R u18 Z2557 18) 34),Z4050,Z1158⟩⟩,⟨⟨(R u65 Z127 65),Z1532,Z2998,(R u65 Z127 65)⟩,⟨(R Z559 u79 79),(R u98 Z1948 98),Z3739,(R Z559 u79 79)⟩,⟨Z922,Z2309,Z3943,Z922⟩,⟨Z1214,(R (R Z2671 u51 51) u60 60),Z4076,Z1214⟩⟩,⟨⟨Z244,(R (R (R Z1653 u80 80) u92 92) u95 95),(R (R Z3225 u125 125) u128 128),Z244⟩,⟨Z652,Z2056,Z3809,Z652⟩,⟨(R u82 Z1009 82),Z2359,Z3986,(R u82 Z1009 82)⟩,⟨Z1268,(R Z2752 u125 125),Z4123,Z1268⟩⟩,⟨⟨Z329,(R u98 Z1735 98),Z3464,Z329⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u108 (R u98 Z2157 98) 108),Z3881,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1076,Z2379,Z4025,Z1076⟩,⟨(R u59 Z1356 59),(R u127 (R u115 Z2837 115) 127),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1500,Z2958,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z1887,Z3614,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u124 (R u108 Z2265 108) 124),Z3924,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1180 u95 95),(R u98 (R u82 Z2586 82) 98),Z4056,(R Z1180 u95 95)⟩⟩,⟨⟨Z172,Z1536,(R u63 (R u59 Z3030 59) 63),Z172⟩,⟨(R u108 Z595 108),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3759,(R u108 Z595 108)⟩,⟨(R u115 Z950 115),(R Z2325 u125 125),Z3948,(R u115 Z950 115)⟩,⟨Z1223,(R u124 (R u115 Z2682 115) 124),Z4086,Z1223⟩⟩,⟨⟨Z287,(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),(R u127 Z3260 127),Z287⟩,⟨(R Z666 u79 79),Z2077,Z3829,(R Z666 u79 79)⟩,⟨Z1051,Z2364,Z3996,Z1051⟩,⟨Z1277,Z2782,Z4132,Z1277⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1740 98),Z3489,(R (R Z351 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z781 15) 16),(R u108 Z2197 108),Z3900,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u82 Z1109 82),(R (R Z2430 u79 79) u103 103),Z4030,(R u82 Z1109 82)⟩,⟨Z1381,(R u127 (R u115 Z2850 115) 127),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1507,(R Z2962 u123 123),(R u65 Z32 65)⟩,⟨Z498,(R Z1901 u103 103),Z3644,Z498⟩,⟨(R u82 Z906 82),(R u124 (R u108 Z2269 108) 124),Z3930,(R u82 Z906 82)⟩,⟨Z1189,(R u115 Z2630 115),Z4064,Z1189⟩⟩,⟨⟨(R u1 Z205 1),Z1541,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R u1 Z205 1)⟩,⟨(R u15 Z622 15),(R u39 Z2019 39),Z3764,(R u15 Z622 15)⟩,⟨(R u115 Z961 115),Z2329,Z3954,(R u115 Z961 115)⟩,⟨Z1227,(R (R Z2721 u55 55) u61 61),Z4098,Z1227⟩⟩,⟨⟨(R u15 Z308 15),(R u98 (R u65 Z1689 65) 98),Z3319,(R u15 Z308 15)⟩,⟨Z714,Z2102,Z3847,Z714⟩,⟨Z1059,Z2369,Z4016,Z1059⟩,⟨(R u18 Z1299 18),Z2793,Z4138,(R u18 Z1299 18)⟩⟩,⟨⟨Z395,(R Z1770 u51 51),Z3538,Z395⟩,⟨(R u16 (R u15 Z785 15) 16),(R u108 Z2203 108),Z3905,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u82 Z1120 82),(R u108 Z2462 108),Z4037,(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2884 u55 55) u64 64),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1527,(R u124 Z2992 124),(R u65 Z117 65)⟩,⟨Z541,(R u98 Z1937 98),Z3703,Z541⟩,⟨(R u82 Z912 82),(R (R Z2299 u47 47) u61 61),Z3936,(R u82 Z912 82)⟩,⟨Z1210,(R (R u115 Z2644 115) u123 123),Z4070,Z1210⟩⟩,⟨⟨(R u65 Z233 65),Z1548,(R (R Z3200 u61 61) u64 64),(R u65 Z233 65)⟩,⟨(R u15 Z630 15),Z2051,Z3801,(R u15 Z630 15)⟩,⟨(R u18 Z983 18),Z2341,Z3960,(R u18 Z983 18)⟩,⟨Z1235,(R Z2747 u125 125),Z4117,Z1235⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u34 Z1720 34),Z3335,(R u39 (R u15 Z315 15) 39)⟩,⟨(R Z720 u80 80),(R u108 (R u98 Z2145 98) 108),Z3874,(R Z720 u80 80)⟩,⟨Z1070,Z2375,Z4020,Z1070⟩,⟨(R u82 Z1323 82),Z2802,Z4148,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z405 u80 80),(R u108 (R u98 Z1836 98) 108),Z3579,(R Z405 u80 80)⟩,⟨(R u16 Z792 16),(R u108 Z2250 108),Z3913,(R u16 Z792 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2512 u51 51),Z4045,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z2909 u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1496 u95 95) u125 125),Z2946,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R u39 Z1855 39),Z3596,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u124 (R u108 Z2259 108) 124),Z3921,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1162,(R u34 (R u18 Z2561 18) 34),Z4052,Z1162⟩⟩,⟨⟨(R u65 Z128 65),Z1533,(R u124 Z3003 124),(R u65 Z128 65)⟩,⟨(R Z560 u79 79),(R u98 Z1950 98),Z3741,(R Z560 u79 79)⟩,⟨Z934,Z2313,Z3944,Z934⟩,⟨Z1215,(R u124 (R u115 Z2678 115) 124),Z4078,Z1215⟩⟩,⟨⟨Z275,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3226 u125 125) u128 128),Z275⟩,⟨Z653,(R Z2059 u103 103),Z3823,Z653⟩,⟨(R Z1021 u92 92),Z2361,Z3988,(R Z1021 u92 92)⟩,⟨Z1271,Z2753,Z4124,Z1271⟩⟩,⟨⟨Z332,(R u98 Z1736 98),Z3465,Z332⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z2160 98),Z3895,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u18 Z1087 18),(R u127 Z2411 127),Z4026,(R u18 Z1087 18)⟩,⟨(R u59 Z1357 59),(R u127 Z2841 127),(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1503,(R (R Z2959 u123 123) u125 125),(R u65 Z29 65)⟩,⟨(R u65 Z452 65),Z1888,Z3620,(R u65 Z452 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u124 (R u108 Z2266 108) 124),Z3925,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1181 u95 95),(R u98 (R u82 Z2587 82) 98),Z4058,(R Z1181 u95 95)⟩⟩,⟨⟨Z184,Z1538,(R u63 (R u59 Z3031 59) 63),Z184⟩,⟨(R (R Z612 u80 80) u92 92),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3761,(R (R Z612 u80 80) u92 92)⟩,⟨Z951,(R Z2326 u125 125),Z3950,Z951⟩,⟨Z1224,(R u124 Z2690 124),Z4090,Z1224⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1663 1) 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z288⟩,⟨(R Z667 u79 79),Z2088,Z3830,(R Z667 u79 79)⟩,⟨Z1053,Z2365,Z4000,Z1053⟩,⟨Z1280,Z2783,Z4134,Z1280⟩⟩,⟨⟨(R u16 Z362 16),(R u98 (R Z1745 u66 66) 98),Z3493,(R u16 Z362 16)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u108 Z2198 108),Z3901,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u82 Z1113 82),Z2435,Z4031,(R u82 Z1113 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2880 u55 55) u64 64),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1509,(R (R Z2964 u123 123) u125 125),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z509 u66 66),Z1905,Z3680,(R Z509 u66 66)⟩,⟨(R u82 Z907 82),(R u108 Z2271 108),Z3931,(R u82 Z907 82)⟩,⟨Z1190,(R u115 Z2639 115),Z4066,Z1190⟩⟩,⟨⟨(R u65 Z225 65),Z1542,Z3177,(R u65 Z225 65)⟩,⟨Z624,(R u39 Z2020 39),Z3774,Z624⟩,⟨(R u115 Z962 115),Z2332,Z3956,(R u115 Z962 115)⟩,⟨Z1228,(R (R Z2722 u55 55) u61 61),Z4114,Z1228⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 (R u65 Z1692 65) 98),Z3323,(R u39 (R u15 Z309 15) 39)⟩,⟨Z717,Z2109,Z3866,Z717⟩,⟨Z1063,Z2370,Z4017,Z1063⟩,⟨(R u18 Z1306 18),Z2795,Z4140,(R u18 Z1306 18)⟩⟩,⟨⟨(R Z400 u80 80),(R Z1794 u103 103),Z3540,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z786 15) 16),(R u108 Z2205 108),Z3907,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u82 Z1121 82),(R u108 Z2466 108),Z4039,(R u82 Z1121 82)⟩,⟨Z1453,Z2898,Z1453,Z1453⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1528,(R u124 Z2994 124),(R u65 Z118 65)⟩,⟨Z546,(R u98 Z1942 98),Z3733,Z546⟩,⟨(R u82 Z914 82),(R (R Z2300 u47 47) u61 61),Z3937,(R u82 Z914 82)⟩,⟨Z1211,(R (R u115 Z2645 115) u123 123),Z4072,Z1211⟩⟩,⟨⟨(R u65 Z237 65),Z1551,(R (R Z3201 u61 61) u64 64),(R u65 Z237 65)⟩,⟨(R u15 Z632 15),Z2052,Z3803,(R u15 Z632 15)⟩,⟨(R u82 Z997 82),Z2345,Z3981,(R u82 Z997 82)⟩,⟨Z1262,(R Z2748 u125 125),Z4119,Z1262⟩⟩,⟨⟨(R u15 Z317 15),(R u34 (R Z1729 u2 2) 34),Z3337,(R u15 Z317 15)⟩,⟨(R Z721 u80 80),(R u98 Z2148 98),Z3875,(R Z721 u80 80)⟩,⟨Z1071,Z2376,Z4021,Z1071⟩,⟨(R u82 Z1332 82),Z2804,Z4152,(R u82 Z1332 82)⟩⟩,⟨⟨Z406,(R u98 Z1837 98),Z3589,Z406⟩,⟨(R u16 Z793 16),(R u124 (R u108 Z2252 108) 124),Z3914,(R u16 Z793 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u115 Z2525 115),Z4046,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z2910 u128 128),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1497 u95 95) u125 125),Z2947,(R u65 Z26 65)⟩,⟨(R u65 Z447 65),(R u39 Z1866 39),Z3602,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u124 (R u108 Z2261 108) 124),Z3922,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1177 u95 95),(R u98 (R u82 Z2577 82) 98),Z4054,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),Z1534,(R u124 Z3004 124),(R u65 Z129 65)⟩,⟨(R Z564 u79 79),Z1955,Z3756,(R Z564 u79 79)⟩,⟨Z948,Z2315,Z3945,Z948⟩,⟨Z1216,(R u115 Z2680 115),Z4081,Z1216⟩⟩,⟨⟨Z276,(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),(R (R Z3227 u125 125) u128 128),Z276⟩,⟨Z654,Z2064,Z3826,Z654⟩,⟨Z1023,Z2362,Z3992,Z1023⟩,⟨Z1273,Z2755,Z4128,Z1273⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1737 98),Z3467,(R (R Z348 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z779 15) 16),Z2170,Z3896,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u82 Z1103 82),(R u127 Z2414 127),Z4027,(R u82 Z1103 82)⟩,⟨(R u59 Z1361 59),(R u127 (R u115 Z2843 115) 127),(R u59 Z1361 59),(R u59 Z1361 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1504,(R (R Z2960 u123 123) u125 125),(R u65 Z30 65)⟩,⟨Z486,Z1898,Z3632,Z486⟩,⟨(R u82 Z901 82),(R u108 Z2267 108),Z3927,(R u82 Z901 82)⟩,⟨Z1182,(R u115 Z2624 115),Z4060,Z1182⟩⟩,⟨⟨Z185,Z1539,(R u63 (R u59 Z3037 59) 63),Z185⟩,⟨Z618,Z2011,Z3762,Z618⟩,⟨(R u115 Z952 115),(R Z2327 u125 125),Z3951,(R u115 Z952 115)⟩,⟨Z1225,(R u124 Z2691 124),Z4094,Z1225⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1668 1) 34),Z3317,Z293⟩,⟨(R Z668 u79 79),Z2093,Z3831,(R Z668 u79 79)⟩,⟨Z1057,Z2367,Z4008,Z1057⟩,⟨Z1282,Z2787,Z4136,Z1282⟩⟩,⟨⟨Z382,Z1746,Z3495,Z382⟩,⟨(R u16 (R u15 Z783 15) 16),(R u108 Z2200 108),Z3902,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u82 Z1114 82),(R u16 Z2450 16),Z4033,(R u82 Z1114 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2881 u55 55) u64 64),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1510,Z2965,(R u1 Z101 1)⟩,⟨Z512,(R u98 Z1932 98),Z3686,Z512⟩,⟨(R u82 Z909 82),Z2276,Z3933,(R u82 Z909 82)⟩,⟨Z1191,(R (R u115 Z2641 115) u123 123),Z4068,Z1191⟩⟩,⟨⟨(R u65 Z231 65),Z1545,(R (R Z3198 u61 61) u64 64),(R u65 Z231 65)⟩,⟨Z626,(R u39 Z2021 39),Z3794,Z626⟩,⟨(R u115 Z963 115),Z2333,Z3957,(R u115 Z963 115)⟩,⟨Z1231,(R (R Z2724 u55 55) u61 61),Z4115,Z1231⟩⟩,⟨⟨(R u39 Z310 39),(R u98 (R u65 Z1694 65) 98),Z3325,(R u39 Z310 39)⟩,⟨(R Z718 u80 80),Z2112,Z3868,(R Z718 u80 80)⟩,⟨Z1065,Z2371,Z4018,Z1065⟩,⟨(R u82 Z1319 82),Z2799,Z4144,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z401 u80 80),(R u108 (R u98 Z1827 98) 108),Z3542,(R Z401 u80 80)⟩,⟨(R u16 (R u15 Z787 15) 16),Z2207,Z3909,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1129,(R (R Z2485 u80 80) u128 128),Z4041,Z1129⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2906 u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1529,(R u124 Z2995 124),(R u65 Z125 65)⟩,⟨Z548,(R u98 Z1943 98),Z3735,Z548⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2302 u47 47) u61 61),Z3939,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1212,(R (R u115 Z2646 115) u123 123),Z4074,Z1212⟩⟩,⟨⟨(R u65 Z238 65),Z1606,Z3221,(R u65 Z238 65)⟩,⟨(R u15 Z634 15),Z2053,Z3806,(R u15 Z634 15)⟩,⟨(R u82 Z999 82),Z2357,Z3982,(R u82 Z999 82)⟩,⟨Z1264,(R Z2750 u125 125),Z4120,Z1264⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u98 Z1731 98),Z3339,(R u39 (R u15 Z318 15) 39)⟩,⟨(R Z723 u80 80),(R u98 Z2151 98),Z3877,(R Z723 u80 80)⟩,⟨Z1072,Z2377,Z4023,Z1072⟩,⟨(R u59 Z1345 59),Z2805,(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u108 (R u98 Z1839 98) 108),Z3591,(R u1 Z424 1)⟩,⟨(R u16 Z794 16),(R u108 Z2254 108),Z3915,(R u16 Z794 16)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2539,Z4047,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1478,(R Z2911 u128 128),Z1478,Z1478⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
