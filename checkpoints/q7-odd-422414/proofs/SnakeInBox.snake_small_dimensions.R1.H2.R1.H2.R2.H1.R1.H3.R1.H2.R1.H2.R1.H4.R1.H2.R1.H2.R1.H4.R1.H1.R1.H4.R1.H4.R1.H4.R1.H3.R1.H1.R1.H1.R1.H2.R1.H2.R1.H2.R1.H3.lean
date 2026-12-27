import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (lf 155655) (lf 1423171020843745308) (lf 132506789404873) (lf 128652524994576)) (node (lf 10035389090457605750792) (lf 7315497035) (lf 13724904574675183108148) (lf 16107044899)) (node (lf 1288081172555055126) (lf 120410953375891) (lf 3309861) (lf 133055940280416)) (node (lf 7315365933) (lf 15101288661) (lf 3440993) (lf 7315365933))) (node (node (lf 13355786375) (lf 98531217821732469624815622) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 15944596496403) (lf 113813078204559) (lf 136905574121688) (lf 16643981366)) (node (lf 417827) (lf 2007253) (lf 3473719) (lf 417827)) (node (lf 1466419) (lf 6510338127) (lf 3441003) (lf 1466419))) (node (node (lf 5033385995) (lf 7047094345) (lf 15906726061) (lf 128653330300956)) (node (lf 118207768879251) (lf 62128917192721) (lf 3260675) (lf 15435874371)) (node (lf 1368103) (lf 66526963769431) (lf 3178821) (lf 1368103)) (node (lf 4094074931) (lf 1859683) (lf 3391859) (lf 4094074931))) (node (node (lf 5301739535) (lf 50033081278475) (lf 132506990739664) (lf 16107044894)) (node (lf 50029859659795) (lf 8855378520966094717072) (lf 3522835) (lf 126458199326806)) (node (lf 7046766601) (lf 119311441666201) (lf 3162451) (lf 7046766601)) (node (lf 66524279136309) (lf 1612345848116297798) (lf 3408255) (lf 66524279136309)))) (node (node (node (lf 1335431) (lf 811075) (lf 128108608430249) (lf 85772107743256)) (node (lf 3422740499) (lf 1712333) (lf 16443662549) (lf 16644333688)) (node (lf 10537345169) (lf 1089988771796639890) (lf 3359023) (lf 16241279077)) (node (lf 3288686607) (lf 14698586269) (lf 3539297) (lf 3288686607))) (node (node (lf 11208417415) (lf 127008023060679) (lf 129758144512170) (lf 136349643374616)) (node (lf 17044108140563) (lf 114363102445710) (lf 16712007896) (lf 14630469690)) (node (lf 1466531) (lf 12617996333166656897046) (lf 3277113) (lf 1466531)) (node (lf 63225475784723) (lf 6376087583) (lf 3178861) (lf 63225475784723))) (node (node (lf 10403045515) (lf 13490512009) (lf 1974385) (lf 286750)) (node (lf 48932092846089) (lf 123709085573321) (lf 3449251) (lf 117661569302606)) (node (lf 3691307015) (lf 53332287332377) (lf 3342661) (lf 3691307015)) (node (lf 7852236853) (lf 106994141370980030466244642) (lf 3309941) (lf 7852236853))) (node (node (lf 2080497671) (lf 120410416455883) (lf 1666395641519685682) (lf 1335350)) (node (lf 50031738707987) (lf 63228026200147) (lf 3391773) (lf 136353804124246)) (node (lf 7181017131) (lf 136904298930377) (lf 3408215) (lf 7181017131)) (node (lf 11511308765289616048152) (lf 128108608643271) (lf 3539327) (lf 11511308765289616048152)))) (node (node (node (lf 89070240874630) (lf 1745101) (lf 136904835670185) (lf 10200989720)) (node (lf 82814444134824463330082835) (lf 44535523139655) (lf 136905641074869) (lf 14362001462)) (node (lf 15100780689) (lf 7852433491) (lf 3506479) (lf 133056342933606)) (node (lf 166029477330958) (lf 1843413) (lf 3342691) (lf 166029477330958))) (node (node (lf 40133852274697) (lf 118211393151111) (lf 62129722712141) (lf 10469457948)) (node (lf 47830836387863) (lf 62127843434573) (lf 25636634718) (lf 15704342586)) (node (lf 10773348927599370633250) (lf 118211661586583) (lf 3473723) (lf 10773348927599370633250)) (node (lf 63225878437907) (lf 1843297) (lf 3285391) (lf 63225878437907))) (node (node (lf 13624369291) (lf 15638143177) (lf 13577380161132188991536) (lf 548894)) (node (lf 1269787) (lf 132505178595473) (lf 3383707) (lf 126457662455886)) (node (lf 127004935774343) (lf 66526963769369) (lf 3162443) (lf 127004935774343)) (node (lf 31339772796967) (lf 133056612294818) (lf 3424633) (lf 31339772796967))) (node (node (lf 81605370651179753903570950) (lf 129207314800843) (lf 134156727894226) (lf 14362001443)) (node (lf 1286173) (lf 63227757748243) (lf 3440927) (lf 128657491050586)) (node (lf 90068884532266470469812234) (lf 1794139) (lf 3539287) (lf 90068884532266470469812234)) (node (lf 32439015923739) (lf 127008761233574) (lf 9663922192) (lf 32439015923739)))) (node (node (node (lf 2617368583) (lf 56630687948871) (lf 1925227) (lf 117657945423896)) (node (lf 14161207443) (lf 12322848423588720623630) (lf 13872528070710125199416) (lf 15435874358)) (node (lf 1843353) (lf 16443416787) (lf 3309875) (lf 136355146301546)) (node (lf 3288670225) (lf 1679517) (lf 3539303) (lf 3288670225))) (node (node (lf 1812062219) (lf 1035945575462789254) (lf 16175177963) (lf 119857237147676)) (node (lf 30238650327047) (lf 53331750412305) (lf 1729453183464243296) (lf 13825065027)) (node (lf 1417385) (lf 118211594469526) (lf 3277117) (lf 1417385)) (node (lf 133052988022946) (lf 1585337444088873040) (lf 3482023) (lf 133052988022946))) (node (node (lf 1171471) (lf 1663051) (lf 132506990739664) (lf 15033171998)) (node (lf 32437539397651) (lf 132506252353737) (lf 3457297) (lf 136353267253326)) (node (lf 3825541159) (lf 123709622509769) (lf 3440975) (lf 3825541159)) (node (lf 1396146674501828630) (lf 958565) (lf 3219847) (lf 1396146674501828630))) (node (node (lf 1187857) (lf 981897982156300426) (lf 133605831098546) (lf 15033172003)) (node (lf 52228882915343) (lf 120410953392339) (lf 3178789) (lf 15033213024)) (node (lf 4094009387) (lf 12765570287405265141786) (lf 3490139) (lf 4094009387)) (node (lf 1414162721943142426) (lf 66527500754985) (lf 117657408552976) (lf 1414162721943142426))))) (node (node (node (node (lf 9518817198302440800262) (lf 581699) (lf 132506789404841) (lf 131951059927056)) (node (lf 936828446616682632) (lf 14027432139) (lf 13724918087123332661300) (lf 16107462768)) (node (lf 1288081172555055118) (lf 133605092909203) (lf 3326245) (lf 136354475212896)) (node (lf 11611234445) (lf 15101288653) (lf 3473761) (lf 11611234445))) (node (node (lf 10134610055) (lf 118211393167559) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 29139004497941) (lf 114363102478534) (lf 16712106216) (lf 548922)) (node (lf 811043) (lf 1761367) (lf 3506487) (lf 811043)) (node (lf 32439284441139) (lf 6510338079) (lf 3457387) (lf 32439284441139))) (node (node (lf 5033517067) (lf 14027399367) (lf 16175177933) (lf 131951865233436)) (node (lf 118207768879239) (lf 123709085573325) (lf 3293443) (lf 15704342595)) (node (lf 3691323431) (lf 53332287348761) (lf 3195205) (lf 3691323431)) (node (lf 7852171315) (lf 63229100089443) (lf 3424627) (lf 7852171315))) (node (node (lf 2080497675) (lf 99739700883462732043010058) (lf 1990771) (lf 16241279006)) (node (lf 32437673615371) (lf 8855446076609772716176) (lf 3277079) (lf 128657222615126)) (node (lf 15637749927) (lf 136903762043033) (lf 3293523) (lf 15637749927)) (node (lf 31339772715033) (lf 1612345848116297766) (lf 3441023) (lf 31339772715033)))) (node (node (node (lf 1204363) (lf 11953940565911115726914) (lf 136905372803273) (lf 10200793112)) (node (lf 5570224147) (lf 15906513101) (lf 16443662517) (lf 475190)) (node (lf 1286297) (lf 1089990970819895442) (lf 3408175) (lf 16643981413)) (node (lf 2886000655) (lf 1794253) (lf 3162467) (lf 2886000655))) (node (node (lf 13355901063) (lf 118210990497927) (lf 129758144315562) (lf 10469228572)) (node (lf 30238247673875) (lf 113813011087502) (lf 2007277) (lf 15033172026)) (node (lf 1859747) (lf 12617996333166656798742) (lf 3309881) (lf 1859747)) (node (lf 32439284424723) (lf 6376054863) (lf 3244397) (lf 32439284424723))) (node (node (lf 11476787339) (lf 14564335817) (lf 62129722695729) (lf 1335326)) (node (lf 10330573028832560988180) (lf 132505178595529) (lf 3482023) (lf 119860592590926)) (node (lf 6912663591) (lf 66526426865689) (lf 3162439) (lf 6912663591)) (node (lf 12148170901) (lf 133606435250403) (lf 3342709) (lf 12148170901))) (node (node (lf 43432789794823) (lf 129206509478091) (lf 1666395090623021106) (lf 475171)) (node (lf 50031738707979) (lf 63227623530515) (lf 3490077) (lf 123159932829786)) (node (lf 3959775243) (lf 136903761928345) (lf 3424599) (lf 3959775243)) (node (lf 33539064487979) (lf 127558852821190) (lf 3244417) (lf 33539064487979)))) (node (node (node (lf 1105927) (lf 14228750536) (lf 1117024664621465768) (lf 10201022488)) (node (lf 14161191059) (lf 44535523139599) (lf 1117027414004367540) (lf 14630469686)) (node (lf 1843357) (lf 7852466261) (lf 3522863) (lf 136354877866086)) (node (lf 166029074677774) (lf 1843405) (lf 3424615) (lf 166029074677774))) (node (node (lf 110511187435657) (lf 127008023044231) (lf 62129722712109) (lf 10469531676)) (node (lf 47832447000599) (lf 53331750412361) (lf 8658034801) (lf 16107044922)) (node (lf 1384611) (lf 118761685926086) (lf 3506491) (lf 1384611)) (node (lf 92487031301390908245950482) (lf 1585337444088922200) (lf 3375473) (lf 92487031301390908245950482))) (node (node (lf 13624500363) (lf 14564270217) (lf 13577312604388730732592) (lf 13825064990)) (node (lf 17044376608787) (lf 132506252353741) (lf 3457291) (lf 128656685744206)) (node (lf 92370185240710) (lf 123709622509781) (lf 3244363) (lf 92370185240710)) (node (lf 31339772796951) (lf 827491) (lf 3449251) (lf 31339772796951))) (node (node (lf 113809185431691) (lf 120410416439435) (lf 134156727894194) (lf 14362632278)) (node (lf 1279055281468424212) (lf 63228026183699) (lf 3473695) (lf 131956025983066)) (node (lf 94569476931722) (lf 1558297154224275530) (lf 3359067) (lf 94569476931722)) (node (lf 1414163272303001642) (lf 1908841) (lf 9664118800) (lf 1414163272303001642)))) (node (node (node (lf 4764852231) (lf 56630151012359) (lf 58830516477995) (lf 119856968712216)) (node (lf 12013756563) (lf 12322848423588720590862) (lf 13872528070710125068344) (lf 15704342582)) (node (lf 1843345) (lf 14295916693) (lf 3359031) (lf 133057014022256)) (node (lf 7583703081) (lf 1008926177527169180) (lf 3342697) (lf 7583703081))) (node (node (lf 2885804043) (lf 1646665) (lf 132507057873101) (lf 123155772080156)) (node (lf 47830836371463) (lf 62127843434513) (lf 3162371) (lf 14362001475)) (node (lf 1482921) (lf 1777753) (lf 3309885) (lf 1482921)) (node (lf 133052920774802) (lf 1843417) (lf 3506545) (lf 133052920774802))) (node (node (lf 43431850270727) (lf 50033081294923) (lf 16175169768) (lf 827422)) (node (lf 32437539397643) (lf 123709085524113) (lf 3490065) (lf 119861129461846)) (node (lf 3825606697) (lf 136904298930391) (lf 3457359) (lf 3825606697)) (node (lf 1396146674501730326) (lf 1892455) (lf 3416479) (lf 1396146674501730326))) (node (node (lf 44533509398543) (lf 1053962173263995018) (lf 2007157) (lf 15033720928)) (node (lf 52228882882575) (lf 133605092925651) (lf 3195173) (lf 126458870415456)) (node (lf 7315234859) (lf 14698569931) (lf 3539291) (lf 7315234859)) (node (lf 33539064504349) (lf 66528037642281) (lf 119856431841296) (lf 33539064504349))))) (node (node (node (node (lf 1138823) (lf 614467) (lf 136904835915977) (lf 133050571571216)) (node (lf 1204243) (lf 1679563) (lf 16712114419) (lf 16241279011)) (node (lf 1288081172555022350) (lf 133605361344659) (lf 3211559) (lf 15704342629)) (node (lf 15906218155) (lf 1843419) (lf 3490145) (lf 15906218155))) (node (node (lf 11208351879) (lf 127007486189767) (lf 130307900137643) (lf 131951596797976)) (node (lf 46731190542357) (lf 936862535504150670) (lf 16712106200) (lf 13825065018)) (node (lf 1368227) (lf 48934106587159) (lf 3522871) (lf 1368227)) (node (lf 63225610018867) (lf 6376087639) (lf 3506539) (lf 63225610018867))) (node (node (lf 80396297311661228071944203) (lf 14564270279) (lf 16175177901) (lf 133051376877596)) (node (lf 83573018345606) (lf 132505178595533) (lf 3326211) (lf 16107044931)) (node (lf 6912548903) (lf 66526426882073) (lf 3227973) (lf 6912548903)) (node (lf 4094107701) (lf 106993846205060452603936802) (lf 3539315) (lf 4094107701))) (node (node (lf 43432789794827) (lf 99740291179273090748661770) (lf 1666395641519816786) (lf 16643981342)) (node (lf 50029859659787) (lf 1728595) (lf 3293463) (lf 131955757547606)) (node (lf 1400875) (lf 136904298930389) (lf 3342675) (lf 1400875)) (node (lf 66524279136297) (lf 1612345848116068390) (lf 3473791) (lf 66524279136297)))) (node (node (node (lf 1335435) (lf 1679561) (lf 136905372803241) (lf 10200834072)) (node (lf 3422773267) (lf 1941709) (lf 16712114389) (lf 548918)) (node (lf 15100780697) (lf 1744981) (lf 3440943) (lf 128658296356966)) (node (lf 166029477363750) (lf 14698520733) (lf 3228003) (lf 166029477363750))) (node (node (lf 13356032135) (lf 127007083520135) (lf 129207784521898) (lf 10469269532)) (node (lf 17044108140551) (lf 1712209) (lf 1999084) (lf 827450)) (node (lf 434217) (lf 12617996332616565440534) (lf 3391803) (lf 434217)) (node (lf 63225878470707) (lf 6376054815) (lf 3309933) (lf 63225878470707))) (node (node (lf 13624270987) (lf 15638077641) (lf 70926084153425) (lf 442398)) (node (lf 10330573028832560988168) (lf 114912858284177) (lf 3514795) (lf 123159127523406)) (node (lf 6912532487) (lf 66526963769417) (lf 3211591) (lf 6912532487)) (node (lf 16443154611) (lf 128658297348258) (lf 3252619) (lf 16443154611))) (node (node (lf 5301723143) (lf 113813212455051) (lf 134706483716307) (lf 1335354)) (node (lf 120407060603019) (lf 63228026216531) (lf 3359007) (lf 14630559834)) (node (lf 7181131819) (lf 8265118743802991411352) (lf 3473751) (lf 7181131819)) (node (lf 33539064487963) (lf 127558852821158) (lf 83572547584016) (lf 33539064487963)))) (node (node (node (lf 2617319431) (lf 1630279) (lf 1080992019110232232) (lf 10201096216)) (node (lf 10403111059) (lf 44535523106831) (lf 2039929) (lf 15033172022)) (node (lf 1253521) (lf 14564368595) (lf 3178801) (lf 131957099724906)) (node (lf 3288702993) (lf 1843357) (lf 3457383) (lf 3288702993))) (node (node (lf 900812294115631238) (lf 963883583378350214) (lf 13429720636300764741676) (lf 113260167282716)) (node (lf 30238650327059) (lf 62127843434569) (lf 8658034785) (lf 16241279034)) (node (lf 1417379) (lf 118761685926038) (lf 3522875) (lf 1417379)) (node (lf 92487031319405306755432466) (lf 1585337444088922192) (lf 3441009) (lf 92487031319405306755432466))) (node (node (lf 15944059559947) (lf 15638012041) (lf 13577380161132188794928) (lf 14362001438)) (node (lf 32437673631771) (lf 123709085556881) (lf 3211535) (lf 131955220676686)) (node (lf 1384489) (lf 136903762043093) (lf 3342667) (lf 1384489)) (node (lf 30239992635415) (lf 860261) (lf 3539321) (lf 30239992635415))) (node (node (lf 113809185431687) (lf 129206509461643) (lf 134156727763122) (lf 14630469667)) (node (lf 1279055281468424204) (lf 102157552558725185994768402) (lf 3490079) (lf 133055537627226)) (node (lf 1417261) (lf 1558297154224275482) (lf 3391835) (lf 1417261)) (node (lf 1414163272303001626) (lf 66528037642343) (lf 9664151568) (lf 1414163272303001626)))) (node (node (node (lf 4764917767) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 14161240211) (lf 12322848423038629232654) (lf 13872528070709319761976) (lf 16107044918)) (node (lf 319523) (lf 1777877) (lf 3408183) (lf 136355548954736)) (node (lf 7583703057) (lf 6510338139) (lf 3359083) (lf 7583703057))) (node (node (lf 5033287691) (lf 7047028807) (lf 132507057873069) (lf 10469810204)) (node (lf 47832447049751) (lf 62128917192781) (lf 3187075) (lf 14630469699)) (node (lf 1482925) (lf 53332287348821) (lf 3350935) (lf 1482925)) (node (lf 1482805) (lf 1843409) (lf 3539313) (lf 1482805))) (node (node (lf 2080514063) (lf 58829040082955) (lf 16175169744) (lf 15435874334)) (node (lf 50031738724379) (lf 132505178546321) (lf 3522833) (lf 123159664394326)) (node (lf 7046832169) (lf 123709622509721) (lf 3490127) (lf 7046832169)) (node (lf 1396146124410372118) (lf 57731273252903) (lf 3359103) (lf 1396146124410372118))) (node (node (lf 44533509398537) (lf 1679437) (lf 66528306159701) (lf 15704342563)) (node (lf 1288046537603203086) (lf 133605361361107) (lf 3227941) (lf 128657893703776)) (node (lf 4094042157) (lf 14698569883) (lf 3318163) (lf 4094042157)) (node (lf 33539064438813) (lf 108807751456828358694338600) (lf 123154966773776) (lf 33539064438813))))) (node (node (node (node (lf 1204359) (lf 680003) (lf 136904835915945) (lf 136349106503696)) (node (lf 1812127763) (lf 15906480331) (lf 136905641320661) (lf 16643981347)) (node (lf 10551960965571011592206) (lf 981902380739747986) (lf 3309867) (lf 16107044965)) (node (lf 3288686631) (lf 1794261) (lf 3514795) (lf 3288686631))) (node (node (lf 13355835527) (lf 113812943986823) (lf 129758144512202) (lf 133051108442136)) (node (lf 1237015) (lf 114363102478478) (lf 136905574121688) (lf 14362001466)) (node (lf 1400995) (lf 12617996333166656897094) (lf 3178809) (lf 1400995)) (node (lf 63225878454323) (lf 6376087631) (lf 3539307) (lf 63225878454323))) (node (node (lf 11476770955) (lf 15638012103) (lf 1080994218401956012) (lf 136349911810076)) (node (lf 117657878806662) (lf 114912858316945) (lf 3350935) (lf 16241279043)) (node (lf 56628540153895) (lf 66526963769429) (lf 3293509) (lf 56628540153895)) (node (lf 7852204085) (lf 106994141352965631956762658) (lf 3228021) (lf 7852204085))) (node (node (lf 5301723147) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 442403)) (node (lf 50031738740763) (lf 50033618231379) (lf 3424537) (lf 133055269191766)) (node (lf 3959791659) (lf 136903762026649) (lf 3359063) (lf 3959791659)) (node (lf 66524279136281) (lf 1612345298024710182) (lf 3506559) (lf 66524279136281)))) (node (node (node (lf 1335443) (lf 1745097) (lf 132506789159081) (lf 10939990040)) (node (lf 5570256915) (lf 1695823) (lf 16712114357) (lf 13825065014)) (node (lf 1286289) (lf 5973385299) (lf 3457327) (lf 131956831289446)) (node (lf 166029477363726) (lf 1794205) (lf 3309923) (lf 166029477363726))) (node (node (lf 13745036271623) (lf 127008023109831) (lf 1941613) (lf 10469425180)) (node (lf 30238650343447) (lf 53331750412365) (lf 1056863) (lf 15435874362)) (node (lf 827433) (lf 119311441748119) (lf 3440955) (lf 827433)) (node (lf 63225610002451) (lf 6375989279) (lf 3342701) (lf 63225610002451))) (node (node (lf 11476885643) (lf 14027399305) (lf 13577380161132188991568) (lf 475166)) (node (lf 972861642219094152) (lf 132506252353743) (lf 3547567) (lf 13825253454)) (node (lf 88859811120682653817520134) (lf 53332287234073) (lf 3342663) (lf 88859811120682653817520134)) (node (lf 134152566751380) (lf 133056343859362) (lf 3375481) (lf 134152566751380))) (node (node (lf 5301854223) (lf 129207314784459) (lf 134706483716275) (lf 13825064995)) (node (lf 85772310036618) (lf 50033618214931) (lf 3408159) (lf 126458467762266)) (node (lf 7181000715) (lf 9150593986187708924056) (lf 3490135) (lf 7181000715)) (node (lf 33539064422427) (lf 127558852591782) (lf 85771570872336) (lf 33539064422427)))) (node (node (node (lf 1543626759) (lf 56630151028807) (lf 1117024664621220008) (lf 113259898847256)) (node (lf 12013723795) (lf 12322848423588720623686) (lf 13872528070710125199448) (lf 827446)) (node (lf 15100747921) (lf 1745107) (lf 3162419) (lf 133056611369066)) (node (lf 7583703085) (lf 1745053) (lf 3506535) (lf 7583703085))) (node (node (lf 1138699) (lf 1035941177416278150) (lf 13429734148748914294828) (lf 117658213859356)) (node (lf 47830836371475) (lf 62128917192783) (lf 8657969249) (lf 16643981370)) (node (lf 1482915) (lf 118761685827734) (lf 3178813) (lf 1482915)) (node (lf 98968060313746) (lf 12987084341976450662480) (lf 3457393) (lf 98968060313746))) (node (node (lf 24740957921293) (lf 8560262142083443769480) (lf 13577380161131920359472) (lf 14630469662)) (node (lf 50029859676187) (lf 132505178579089) (lf 3326223) (lf 133054732320846)) (node (lf 3288670247) (lf 119311441764505) (lf 3359055) (lf 3288670247)) (node (lf 1396146674501828646) (lf 893029) (lf 3187075) (lf 1396146674501828646))) (node (node (lf 79174434898054) (lf 129207314768011) (lf 1099011914909499570) (lf 14631067738)) (node (lf 17044242358287) (lf 102158438002440724053245970) (lf 3522847) (lf 136354072559706)) (node (lf 3288703019) (lf 1558297154224209946) (lf 3473755) (lf 3288703019)) (node (lf 1414163272302936090) (lf 62129454243881) (lf 113259361976336) (lf 1414163272302936090)))) (node (node (node (lf 11208302727) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 10201374744)) (node (lf 14161436819) (lf 114912858300559) (lf 136905641238745) (lf 16241279030)) (node (lf 352291) (lf 16443449557) (lf 3424567) (lf 136355683172466)) (node (lf 11216124826914660876304) (lf 6510338135) (lf 3391851) (lf 11216124826914660876304))) (node (node (lf 2885902347) (lf 5973352521) (lf 15906726093) (lf 126454307012636)) (node (lf 84023517438318590189256710) (lf 62128917192777) (lf 3195139) (lf 15033172035)) (node (lf 98967590600866) (lf 53332287348809) (lf 3547567) (lf 98967590600866)) (node (lf 3825639475) (lf 15101272273) (lf 3359091) (lf 3825639475))) (node (node (lf 43432789811215) (lf 58829979639883) (lf 16175136976) (lf 15704342558)) (node (lf 32437673615379) (lf 8265082710607389065360) (lf 3424531) (lf 14362124374)) (node (lf 7046897705) (lf 136903762043081) (lf 3539279) (lf 7046897705)) (node (lf 31339772813337) (lf 56631493189671) (lf 3383707) (lf 31339772813337))) (node (node (lf 10035389090457605750796) (lf 5436448843) (lf 66528306159669) (lf 15704809578)) (node (lf 10551960965571011592206) (lf 133605361377491) (lf 3260709) (lf 131956428636256)) (node (lf 7315267629) (lf 120410617757850) (lf 3375457) (lf 7315267629)) (node (lf 1423171021246464044) (lf 136905372803303) (lf 126453501706256) (lf 1423171021246464044))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f2390c2ff0665 0xf5c21a4723833a 0xadc1d082968e4b 0x1ca612582128e4f) (w 0x1cae1558243054d 0x13b2396c05d031d 0x174c28644ed8bbe 0x1c0a398c5930e5f)) (q (w 0x402399c6fb07ea 0x12c03b473581ce 0x1ce616382a68e6f 0x1aaa39dc5d30ba1) (w 0x92c1b7473d81ce 0x1d061e583ea8e7f 0x14223a1c3610425 0x174c2c045098bbe))) (q (q (w 0x125a2c0c3b70ba2 0x39c35745d187ea 0x13b42bf47458dde 0x12c23a4c1050e8f) (w 0x1d36266874b8bce 0x1d46082874f89ea 0x134626885dd0961 0x177c2e747538b9e)) (q (w 0x15fc2ef85dc8eab 0x1d5e1db85dd8962 0x1d6633082c10be1 0x4c42a3857d0a01) (w 0x1d4c24d475b8416 0x165626585948ebb 0x1d4c2e8475f87ce 0x1d563aa851a8ba3)))) (q (q (q (w 0xaa23b0c163082d 0xa0c39447638046 0x84a3b3c2a90ecb 0x84a163c2c7059a) (w 0x133c27b426d84da 0x15142e685aa89ef 0x136a21ac20b086a 0x52c0c644db8b0e)) (q (w 0x1dae28485b28ed3 0x1db628785b909e5 0xaaa3b7c0e70205 0xe8c32b47678ece) (w 0xea432c4771873a 0x63a3b8c7710dd6 0x1dd6327877382da 0x6cc27c85d70a2d))) (q (q (w 0xfec22845178262 0x92c19b43fb8336 0xb1410947778486 0x40a3bcc243046e) (w 0x10e422c477b8eda 0x18d413886408efb 0x143c0c8477f8c72 0x1e0608284f30996)) (q (w 0x11d23c1c3150ec9 0x102c2504785890a 0x1e2633980108f0f 0x156a3c5c5870b09) (w 0x161c2ae455b8b72 0x147a3c6c5110abb 0x1e3e0ed84c98992 0x195a3a3c7470769))))) (q (q (q (q (w 0x177c2b94791874a 0x133429945738afe 0x1e562ed852c8f27 0x1e4c2bc479789de) (w 0x19de33b80108f27 0x423ccc67b0021 0x131c2a4466d8cda 0x84a3cdc5030416)) (q (w 0x8bc151479d8592 0x1e761c1879c8f3f 0x84a2f1c5e30961 0x1d0a3d0c3930722) (w 0x132c287474386ae 0x1e9616182128f47 0x1e9e32983ad0d91 0x1e9c1d783ab0ca9))) (q (q (w 0x146e2ef851a8f4f 0x148a3d4c75503b5 0x13d40ed87ab899a 0x15ae2e9856a8f5b) (w 0x177c2b347af89e2 0x1ec626484f08acf 0x423d9c74f01f9 0x16e42f246698cd2)) (q (w 0x644287c4b10a1e 0x144e26785128f6b 0x1a823dbc38b0425 0x1ee634a86910682) (w 0x13d23ddc5670afd 0xd8c25244cd899a 0x19ce339813e8f7b 0x140a3dfc5410415)))) (q (q (q (w 0x1292263c131098e 0xe7c32c4503890a 0x17741da439f875a 0x1f0e3ca851c8f83) (w 0x11ca3e2c1dd03ea 0xf2c21447c7890a 0x15fc2ef85568f93 0x1f2e16c87a08aaf)) (q (w 0x15a43e6c5db0ae9 0x1f3e3d880fc8ad3 0x12823e8c2230551 0x156c27947d3890a) (w 0x19923ebc29b0fab 0x1c0a3ecc659096a 0x11723edc4b3096e 0x12d435047dd8886))) (q (q (w 0x1cbc28f47df8d2a 0x1da397c1910a3f 0x1f8615482a3009a 0x19522acc5d30ab1) (w 0xea436d47918f22 0xf923c8c791075a 0xe8c32a47e387ea 0x19721cfc39f0dba)) (q (w 0x197a3f2c6fb0746 0x1fa633187e78786 0xe8c38083c30df9 0xe8c32547e98fd2) (w 0x12d4389467b8cf6 0x1de422f47eb8df6 0x1fb60b1845e8ef3 0x1abc32e80d50c7d)))))) (q (q (q (q (q (w 0x179e2c385e68fdf 0x12d438e44f589ea 0x117a3edc7db0dfe 0xb8a3f8c24b04a2) (w 0xaa4155824b0506 0x132e26585b685c7 0x170a2cec5df0b39 0x177c2df45b78ba6)) (q (w 0x1a4c0a586ee8b7f 0x177e2ed851c8b87 0x75a3f9c2ad0551 0x64a3fac1930a3e) (w 0x5b43fa47f78a3e 0x175c25d47f5835a 0x4c400184f90ff3 0x1ff60b4816f0ff7))) (q (q (w 0x126a3ffc3f30931 0x176c2e0480186a2 0x20160b681929007 0xa403c1e70c39) (w 0x1e3a25dc4bd0976 0x1d5424e44bd83ce 0x176c285475583b6 0x1ada404c52d0f1f)) (q (w 0x52c0ed480b82da 0x203e1658212901b 0x14d2408c1ad03f1 0x79c40044cf899e) (w 0x20060a583e68a6b 0xaaa1e7c12b079d 0x134216481384e2 0x1dac0c848158096)))) (q (q (q (w 0xb040ce84568ed7 0x127240cc4af102f 0x10e4214481b87ea 0xe841d18652903b) (w 0x1b341d78658903f 0x1dc4138881f903e 0x182c1d1861c9043 0x1a541d1864c9047)) (q (w 0x209e0d6846a904b 0x42414c3870f6d 0x1f3c0ec467b8cf6 0x13e23e7c1e7015e) (w 0x20ae09885610bae 0x17023fac14b0fe9 0x88c41445c18f1e 0x1bf41d1865e905b))) (q (q (w 0x20c62dc85a2905f 0x6b40fa48338a62 0x20de0b68420906b 0x147441cc5db0b3d) (w 0x20f626781f29077 0x206241fc40108b1 0x1e3c2cf48418996 0x15042eb85608b3f)) (q (w 0x15462eb85508ac3 0xdfa3c7c3810f39 0xfcc24e479d84e2 0x206e257881a9087) (w 0xcd411183530425 0x88c19b48458672 0xc5c109484786b2 0x212e17f837e9093))))) (q (q (q (q (w 0xaaa426c5d30b25 0xe0c109484f845e 0x214e02482a690a3 0x2156014802d0671) (w 0x214242bc31d0425 0x88c15148598702 0x2176122833490b7 0x84a3c1c783066d)) (q (w 0xce242fc35306b2 0x91442b48618462 0x632431c339066a 0xda4109451f8a3e) (w 0x219e122821290cb 0x1e922efc5df0ae9 0x183c00847a58592 0xc3fc85408c1f))) (q (q (w 0xc401785418416 0x32c06680a50142 0x68c0d587fa8063 0x32e0998010814b) (w 0x128a099c2d90425 0x202440847f987e6 0x147e28f81dc9013 0xcd22ddc5870b75)) (q (w 0xc84238481185fe 0xa8a435c2fd10d3 0x217419c486d84e2 0x21be02e85f290bb) (w 0x13ba438c28506fd 0x17741d948738bb6 0x21d63e685e08bbb 0x76243bc4b106e6)))) (q (q (q (w 0xbb40d683750bbe 0x96c13085408bbf 0x93412183ee90f3 0x21f61e5847090f7) (w 0x41243fc79703ed 0x117a440c1d90f62 0x21cc2ba488387fe 0xbbc17385408aeb)) (q (w 0x17962f284b085cf 0x2192439c3f308bd 0xb4c099486586ca 0x97c06b83768267) (w 0x1d363a68578910b 0x168e2d185b90aed 0x221e12f842306e6 0x1272444c0d50201))) (q (q (w 0x16061fa83510b02 0x1f82445c22f0671 0x214a446c2a9004a 0x13d4081405180a2) (w 0x10fc21344f58962 0x16162dd858490a7 0x16ee09883130f35 0x4023cdc7ab0add)) (q (w 0x1ec40ec47ab8e9e 0x223e15b844e8f63 0x1eaa448c2b3076d 0x179c2b7489381ce) (w 0x12c22f3c32b0962 0x152410545e18bc2 0x225619d85dc8a93 0x15ba44bc0bd0209))))))) (q (q (q (q (q (q (w 0x2f42f3456f8b0e 0x7e426785e88bcf 0x176c2f048998962 0x149629f85249137) (w 0x227625881d90bd2 0x1da44fc0b303ce 0xac19a48a1822e 0x9c15148a38666)) (q (w 0x14940ee48a5854e 0x228c11b8332914f 0x22ae15b83b49153 0x84a456c33b0765) (w 0x2f408048af887e 0x22ce14682129163 0x12a245ac3f507c1 0x151410548b7880e))) (q (q (w 0x22e615b87568a8b 0xfac1f6802d0469 0xfac3b083f09177 0x14b644d852c8ec3) (w 0x964215489b83ee 0x39c0fc48bd82ca 0x23060738376917f 0x12722a3c5470415)) (q (w 0x5fc21a47538ea6 0x15862b0820a886b 0x15e2461c3670949 0x2f40ec45798b0e) (w 0x14b629681f4918b 0x10a4213805304f1 0x15662ac8592918f 0x164e258887506e9)))) (q (q (q (w 0x8bc199487581ba 0x232e02f81029193 0x1f5e02f87d70205 0x54a1e6c12b0799) (w 0x4ac1e84153824a 0x5ce093817287a3 0x6e20ddc1290375 0x4a40db41b98252)) (q (w 0x12061ec8480836f 0x99a110c2030441 0x8141324267840a 0x98e102826284cb) (w 0xff20b8c11f02e1 0xf6424143fd87aa 0x6d609081b48907 0x10da0d9c1210365))) (q (q (w 0x81c17a443787ae 0xbde10382f685eb 0x87a0a7c11d029d 0x80c10e421f8406) (w 0xf1e09183c6843b 0xf221e2c1230789 0x12d429a43c98246 0x1cd61d487348a6b)) (q (w 0x145a1fdc4b307f5 0x47c3fe45178242 0x21e610288788ffb 0x1f5a173c20705cd) (w 0x12d42c047d7875e 0x130e26180028b03 0xa262c4c50005 0x130400144bf897e))))) (q (q (q (q (w 0x11626980448007 0x242260c4df0121 0x13e4098409189c2 0x137e27d813089a7) (w 0x4c2270c4fd0261 0x140409844f989fe 0x82e2a1820a8263 0x12e2258c5e90961)) (q (w 0x176c27444b98bd6 0x139e2e984e689d3 0x1362260c5d30981 0x16e402244d98b72) (w 0x13ae2c384ea808b 0x24226ec53f09b9 0x175c2c540918a7e 0x13f62eb854a89f7))) (q (q (w 0x137a25fc5d9097d 0x176410544df8bb2 0x13fe2e6858c8417 0x1382280c5cd0b8d) (w 0x17342a244e18b9a 0xe2d880028a7f 0x139227cc5b109f1 0x15f42b144e58afa)) (q (w 0x130e2be84c28a87 0x135a2a2c57d0a8d 0x14f426244d78a7a 0x4960928010898b) (w 0x4209bc1370021 0x49c008412b8256 0x4a60948010824f 0x4209ac1350021)))) (q (q (q (w 0x1a0c008453d8c96 0x152e34480108a8f 0x4fa008c67f0021 0x3409f40098012) (w 0x3e007813e801b 0xf1209fc209078d 0x8241e443c58412 0x4fe1e9813e878f)) (q (w 0xf1a1e2c3d30789 0xeb445843c787a6 0x158e1d685e68793 0x21222bec3a50bbd) (w 0x240944587850a 0x97c43b458b801a 0xc1c04f84728b1b 0x16e626185188b63))) (q (q (w 0x21a22e3c48508e1 0xc6423c45cd862e 0x1f5408145d388e6 0x1766026827a8baf) (w 0xfba2edc2a90546 0x13142c845df911a 0x175c14c45e7827e 0xcda2ebc05f0576)) (q (w 0x9409245e9814e 0x13d602f84f48bd7 0x87e262854f043d 0xce22a7c2e50669) (w 0x1534110464b804e 0xbde2b082f68443 0x84a2b0c25f06e5 0x16ba33fc3970732)))))) (q (q (q (q (q (w 0xadc3e04683898e 0xccc04c830a8d13 0x10041f54849866e 0x90c22c48698452) (w 0x93422d48b1848e 0xf2c21348cd88ba 0x12740e38480919f 0x122417d847091a3)) (q (w 0x2346468849691a7 0xcda46ac48b08e5 0x8a419948d7842a 0x3b6076884a91b3) (w 0x236e1f8824707d9 0x231a46ec4ab08e1 0x237e1e588cf050a 0xcca470c233066d))) (q (q (w 0x1d1c08048b19162 0x92c128877c91c7 0x22c621c88b111cb 0x239e463846d0959) (w 0xc1a474c44b0931 0x2122475c2790016 0x11a2476c20f0452 0x10041e748ef85ca)) (q (w 0x23c621c877d118e 0xe361c683890425 0xfb41f5802d02a5 0x8a41af8336805b) (w 0x23d619d84a491e7 0x23de1af83550425 0x84a47cc40507d5 0x1ca21b3c36b06ce)))) (q (q (q (w 0x214a394c31d0512 0x164041485384de 0x178c2db846491f7 0x23fe1f983e491fb) (w 0x402480c1330ef9 0xa241094903815e 0x241e1c588f6920b 0x11c2484c4450959)) (q (w 0x8bc1f545b18b62 0x243613582129217 0x1292487c18502e5 0x1d8c19b44918922) (w 0x123425247638462 0x1efc2a882649223 0x154622084ac84cb 0x1772489c4051051))) (q (q (w 0x88c42449158686 0x12c1534917841e 0x246e13a842d1233 0x153248ec82d0545) (w 0x83c1cd420b8416 0xfe40a383e2923f 0xfe612c82a6828f 0x215a490c02502a5)) (q (w 0xfcc1f74923850a 0x249e13a82a6924b 0x1ce2494c48708e1 0xa1c22c473984d6) (w 0x24ae16283ff0f3e 0x203a496c26b0545 0xb2c42d480f858a 0xffe1ff84a890b7))))) (q (q (q (q (w 0xaa2497c8e510ad 0x1766117879f0bb2 0x116a498c2230bb5 0x101425049338806) (w 0x15162a285c8926b 0x232249bc3150615 0x24e611783370132 0x24ee04e80951115)) (q (w 0x24f61f582510ec1 0x84a47cc22511f1 0xbb4194493f8516 0x88c18183329283) (w 0xbfc11183329287 0x251e1b487a0928b 0x84a4a4c48f0949 0x252e14484ad0642))) (q (q (w 0x12b24a6c0af1101 0x15742d2494f8916 0x15f6059857c92a3 0xdd24a9c2c90f41) (w 0xf2c3b0495581ba 0xa404c812492af 0x256e1e5842c92b3 0x257619b83150ecd)) (q (w 0x13124afc8610462 0x130a4b0c0df01c6 0x11c24b1c0e101ca 0xf2c18ac31f062a) (w 0x84c145842a92cb 0x214618e885092cf 0x23424b4c28304f5 0x1cc33445458a8a)))) (q (q (q (w 0x94410948d180ea 0x254028866892d7 0x35c1d4810280a3 0x25be112821292db) (w 0x1ddc49f49718716 0x229249fc86d084e 0xe7c11883370e52 0x20a43b848a5903e)) (q (w 0x25d6394833292e7 0x25de40f82cd12e5 0xa924bcc0950cf5 0x218611888610046) (w 0xa94039897906fd 0x21844b982230672 0x25dc3b8881f073e 0x207c03982a690c3))) (q (q (w 0x1d4152497392ee 0xc0443049798462 0x19ea430c39f0ee2 0xe7c4bc886112e6) (w 0xaa2430c977103e 0xaa24b9c23100ea 0xe7c40f8977105a 0x1fc441449798ee2)) (q (w 0xc044bc82a10666 0x25dc1cf89730cf6 0x207c3b8886104e6 0x108c41d81da8543) (w 0x24f41f783c10282 0x1fd423c866292f3 0x5b44bc87e5079a 0x25dc15480590c9e)))))))) (q (q (q (q (q (q (q (w 0xa84410882f04b2 0xccc47b8339014e 0x207c4308269073e 0x25c33d42a18ee2) (w 0x25dc0f389730542 0x23dc332833904e6 0x2184134839f0666 0x208c4128771103e)) (q (w 0x88c199836104a2 0x1992150c39f103e 0xfcc1fa825711ee 0xc044b9867a86c3) (w 0x9cc4bb839f0542 0x20a4430881f0ee2 0x1ca415142a18ee2 0x129a430c2730feb))) (q (q (w 0x8c452497788f6 0x84c145891a914b 0xe7c11882230cf6 0x8c6410881f084e) (w 0x20b44bac97510d9 0x8c025867a92f3 0x10b4118893f0556 0xc0417f82f9079e)) (q (w 0x207c1cf882112f2 0x5842dd42318ee2 0x206421884330386 0x119423580810772) (w 0x136c3c585b3083e 0x144428488391006 0x193c3ba816d0a16 0x8ec1658661033a)))) (q (q (q (w 0xab402c838b0426 0x207c25782a30556 0x196432d86510c92 0xb9441782a10be2) (w 0xbfc3f4866305f2 0xf6c118839f0ee2 0x70c270855282c3 0x514218843304c6)) (q (w 0x107c211846508d6 0x144c2ce85bf031a 0x1152131c5bd0b66 0x20b40b04431885e) (w 0xdec3b8839f103e 0x8c3f041618ee2 0x88c165885d0552 0xa8440f839f1052))) (q (q (w 0x160a270c1610ee2 0x94c1dc83611082 0x88c199833b0e52 0x198416088290716) (w 0x207c1cf84af09c2 0xa842f886590ee2 0x9442ef416182c2 0xa8446488290e52)) (q (w 0x207c0b0865d045e 0x24f21b0c771073e 0xf4447b821310d2 0x1974117882104d2) (w 0xbe417f881f02c2 0x1e7a1dcc771073e 0xe7c1dc84e18e52 0xd840b0865d103e))))) (q (q (q (q (w 0x10ac2d984308773 0x6441e884318a12 0x504330890b033a 0x12c43d885b049a) (w 0x1641c5867b0426 0x1e7c15588a5055a 0x8bc15085f1095e 0xc0440f81610cba)) (q (w 0xe7c1b082f905fe 0x256446d42a18ee2 0x9a413983d10426 0xee419b82a11042) (w 0x1dc41b082ff05f2 0x207c0b0865d045e 0x256419b4161873e 0x10c40c842a18666))) (q (q (w 0xfcc0a0875486c3 0x210a1dcc3eb07e2 0x215428d83ef0b9e 0x68404b812903b2) (w 0x79c1dc83d108ea 0xc7c1aa88230e06 0x29c4ba84af06ae 0x232443088250676)) (q (w 0x1dc40b083a3045e 0xc7e40f839f1116 0x79c24d81410f51 0x23dc128870307de) (w 0x11d4134847b0426 0xcec05384af1096 0x208c04b893b104a 0x1d9c011867b0182)))) (q (q (q (w 0x8bc4648861063e 0x222c3b881610746 0x13821dcc81f073e 0xfac128821304d2) (w 0x25d418f83b907a2 0x207c1cf822f1192 0x1fd4199431f8ee2 0x20321dcc81f073e)) (q (w 0xfcc24e85d50a4a 0x1c0c19d87e5095e 0xcca218c1610746 0x1bfa24dc39f063a) (w 0x107440d842f08b2 0x148428d88310b9e 0x10c424d8765101a 0x20bc18f87e50fd2))) (q (q (w 0x964053833b12ea 0x209447b870303ce 0x9a43a188230672 0xccc3b8881f0772) (w 0xee60b083a3073e 0x1d9c04b80230251 0x21841dc831508f2 0x25d41998339079a)) (q (w 0xc7c3b8881f073e 0x1dc41cf881f105a 0xdec48e881e8253 0xc7e1cf87710252) (w 0x21ec1e8814106c1 0xd8612682ad07d6 0xa3c131816d0d55 0xb9433c86f906e2)))))) (q (q (q (q (q (w 0xc0433d80370e02 0x1f9411887e9105e 0x1ddc011873706c2 0xb3439185fd00ba) (w 0x207c11182cb0dfe 0xc7c17c82890426 0x1dc409482ff06f6 0x12bc0b083a3073e)) (q (w 0x115c25487328463 0x8c39b83610462 0xab41bd82ff095e 0x1ddc12682230e52) (w 0x17416586ff0e46 0xa2410982cd0bfa 0x1dc41cf812905f2 0x5841d1881f063e))) (q (q (w 0x84c111837b0556 0xe7c09482f90512 0x4a640f831f0ee2 0x24120b0c87110ad) (w 0x90c118c37f062e 0x11c40e681b684c7 0x25a4154431f88f2 0xe7e3c182a886c3)) (q (w 0x11e21dcc2ff08f1 0x107617f8471039a 0x11e2218c1790ff5 0x107617f841d036e) (w 0xfac1f8816302a5 0x154e4ae83388937 0x1676355816d0df9 0x63a2ddc3c10845)))) (q (q (q (w 0x243c21345bf9012 0x21740b045d5885a 0x8bc1f845df866a 0x1be610a83e68cf7) (w 0x98e1558263054d 0x126a3aac2290425 0x5143fd4765845e 0xa341cd4145829a)) (q (w 0x6742fa414d895a 0x1e0e217842a8ee3 0x82e101820b0439 0x6323d4c80308d1) (w 0x6b40eb47e58a26 0x213c1cf888a8fd3 0xf4c3fd439f845e 0x91c19b47f58412))) (q (q (w 0xcec46b480984a2 0x9401383f09033 0xcd41148160804f 0xfcc22841618672) (w 0x207e11483369037 0x208610687771261 0xc22411c38f0c75 0x52c37d4309862e)) (q (w 0x20b61568872904b 0x1e821ddc3bb0951 0xeee1dd882f880a 0x1732420c2250f41) (w 0x8e2421c2130796 0xefc4884239848e 0x15c3fd43bf8f4a 0x25ac251405580aa))))) (q (q (q (q (w 0x12b202bc485094a 0xc5402b4855887e 0x15e2428855094a 0x215621482870859) (w 0x17c2430c2bb0fad 0x17da439c06100de 0x2296439865300ba 0x115a46bc2190535)) (q (w 0x143c0c949058576 0x24c60378750923b 0x1a523dac14b0f69 0x2f41944825904a) (w 0x194c06a86349277 0x354321493f8d4a 0xa624aec6b30cc2 0x12dc4474969856e))) (q (q (w 0x20f641e84b0911f 0xc2a4b5c1190d29 0x14f24bac37d062e 0x25e60078009001a) (w 0xfc2249c3210925 0xc5c183497b8796 0x25fe099845e92fb 0x116a2c0c2c10b01)) (q (w 0x164409f49818872 0x261624284ac9307 0x1a624c3c2190d1d 0x96c17349898786) (w 0xa34223425b84c2 0x228c0624261895a 0xb6c10942e7866a 0x1d429e42d585aa)))) (q (q (q (w 0x90c3f6407580e6 0xb6e20783ed07d6 0x1f624c5c4050951 0x196409487c10952) (w 0xb64126824b055a 0x12a24c6c4451296 0x12ac22c498f881a 0x263c39484a308b3)) (q (w 0x25e2206c979081a 0x12b24c7c98f1292 0x127c18e82130886 0x128a4c7c98f0816) (w 0x10364c7840d091e 0x5b42f08839083d 0x264612f8376931f 0x107a4c9c2dd0425))) (q (q (w 0x9143a0499582da 0x10fc467499784a2 0x210e112884304d6 0x237a4ccc05302e5) (w 0xb4123823502c2 0x26c04b89990272 0x210c1e58007013e 0x109446f4161884a)) (q (w 0x21ac109499b9086 0x8b44cd826f133b 0x14c1e581610a7a 0x8d4003830682c3) (w 0x8cc181853c9337 0x84c137899a8467 0x231c182853c84df 0x8cc137820d045a))))))) (q (q (q (q (q (q (w 0x14c0b084790ba6 0x58642183cb084a 0x23ac18282770a79 0x83c114822d11ba) (w 0x58442a84291086 0x21544ce822d8796 0x8d2119c3cb02c2 0x8cc13c800511a6)) (q (w 0x58442a822d0426 0x234a0b0c8430796 0x58446788af0796 0xad41588544845b) (w 0x159c26585cf089e 0x182c1a283270ada 0x12cc172831b019e 0x10e4244866108e2))) (q (q (w 0xac457830d12ca 0x22ec11a83f30042 0x195c1d3822d0caa 0xf2c231865b0ca2) (w 0x19944218653042a 0x860b088cf085e 0x584467886b115d 0x2292010c0210796)) (q (w 0x1982116c1930106 0x21cc14d82bb08be 0x14442ae80830be2 0x85440a8047045a) (w 0x58421681650ca6 0x1e9c12482470486 0x236c0a082291086 0x1752010c3cb0042)))) (q (q (q (w 0x860b080210796 0x84023c3cb00ad 0x10ec20082128043 0xf2c002849a82c3) (w 0x8ce487822d8042 0x5ca11ac1190cb1 0x126a124c22d027a 0x21da137c1b7000e)) (q (w 0x233c12c86610966 0x1e4433282e50466 0x195c23984850606 0x9241378479060a) (w 0x117213cc0210796 0x8d430542b1931a 0x126422b81e70582 0x1434284873b0b66))) (q (q (w 0x19342f8819d031a 0x95429e80270106 0x105c13c84b3049a 0x121433282b10cc2) (w 0x60c137847308f6 0x8b4119824912f2 0x58c0a083f302ca 0x843a083cb07e2)) (q (w 0xd2c2e584808107 0x127424c8197098e 0x132c2e7845107f6 0x79c0eb85210a36) (w 0x126c01480cf0c16 0xfc40a0865b0c92 0x6840e5864d0966 0x9540de848b08e6))))) (q (q (q (q (w 0x198420b893d12f2 0x11c21c84410cca 0xfc40b183f308c6 0x10a421780210e82) (w 0x1792010c3cb0106 0x184a041c3c30ebe 0x105a116c6b7068a 0xd1430e4233849a)) (q (w 0xd0c38142358682 0x186211ac2350c52 0x182a124c6dd06a2 0x844170425586a2) (w 0x924374426f841e 0x91c4544235846a 0xd0c31142498666 0x68c44e42798dfa))) (q (q (w 0x8433142b183c2 0xb861ee8190856b 0xc6e34e82b70d1d 0x21421fdc06f0d1d) (w 0x2744ba442586b2 0x14261d488c0889f 0x24ea28dc00f0b15 0xe944a04567875a)) (q (w 0x15b61d38884874b 0x1dba2c5c3af1195 0xeb444b475f8752 0x1dbe09187f4875b) (w 0xbda3d3c4b71155 0x81413242f7840e 0x174625985d084cb 0x22e23fac3a7110d)))) (q (q (q (w 0xebc2eb4843896e 0x51608e81448baf 0x25a2428c35f122d 0xe843d348738742) (w 0x210e1d088428f4f 0x23c22c6c3a70b19 0x8c3254877841a 0x1400380ee8c97)) (q (w 0x22161e183e281df 0xf92443c27104c5 0x16441e348978432 0x15662ac829a9157) (w 0x105e1f688db082d 0x22be32c811b0be1 0x109a45cc2b70576 0x20245dc4291332))) (q (q (w 0x128c332405b80b6 0x152a460c3f307ea 0x152e004800d001e 0x312463c27304c5) (w 0x168c21148cb812a 0x119617684648b47 0x24006800f0255 0x181415d86d691bb)) (q (w 0x23c605883a491d7 0x3cc05080a300a9 0xbfc45140a381ea 0x2b605684c481eb) (w 0x243e246831d0949 0x17c249dc2270549 0x8643294941833a 0x198c010865e92d3)))))) (q (q (q (q (q (w 0x25d60d681d88043 0x49a4bcc3850251 0x1a3a4c6c00f0012 0x82a4ccc6d10296) (w 0x1ca422f420b8622 0x252c22e499b8952 0x12341098443133b 0x110c4878212933f)) (q (w 0x266c205899f095a 0x243e06a86388817 0x6324cdc1030ebe 0x13c22e0c4670b82) (w 0x2686233899f8b6e 0x1baa4d1c4850945 0x84a4d2c6cd04be 0x39c48749a785ae))) (q (q (w 0x265441d81d6921f 0x20ee0d683c30296 0x26a605e80af0c31 0x26ae345816d0d35) (w 0x3400780090f31 0x26be25a8756935b 0x26c606e80e70c55 0x26ce1d383a90ca5)) (q (w 0x1a9a4dac0d70c61 0x26de309864f0162 0x26a430880b10d21 0x26ee08c86129373) (w 0x1e024dec1190c45 0x193c057805d0296 0x26fe30985f50d5e 0x1d7a3f2c7e50961)))) (q (q (q (w 0xb4422f49c180ba 0x177e17f85de9387 0x2716121824b0e41 0x1d263d3806f0e91) (w 0x10c24e3c0bd03b5 0x10c60c8818d0076 0x240a4e4c1ef0205 0x1eb448149cb81aa)) (q (w 0x21c0d581dc939b 0x27460378104939f 0x1c3247ac47b11e9 0x6443b9869b0296) (w 0x39c02e810293a7 0x275e02e865493ab 0x22424ecc2710d91 0x5ec3924891869a))) (q (q (w 0x1c9622b8451057a 0x276e0f281e1098d 0x84a3c4c2770f11 0x52c1f149dd91b6) (w 0xfe602c83f893bf 0x107a4f0c0e705e9 0x42c31b49e39062 0x20ae41582f493cb)) (q (w 0x12ea4acc27312b1 0x35431b49e781c6 0x27ae135842a93d3 0x39c29649ed8876) (w 0x27be32a86db0f22 0x18da03fc05500fd 0x41a4f8c0d50226 0x12ea4f9c1f70f2e))))) (q (q (q (q (w 0x11ec3ff49f58172 0x15b62ba856c8fff 0x12624fbc1ed1139 0xc4424149f982ba) (w 0x23be23d88ee8907 0x27ee09483850f21 0x14b24fec0eb1131 0x7f426949ff835a)) (q (w 0x79c08c86189403 0x6ac4e7852c9407 0x26524e7c4b10a4a 0x1fc44594a05885e) (w 0x13dc3af47f188ba 0x7940a181d69167 0x64c07b81dc940f 0x279e06f89e69413))) (q (q (w 0x174505c11b0bf1 0x27d605a89f4941b 0x5ac0a481430149 0x5b441e4a0f82ce) (w 0x13144558146907b 0x20f20a3c1ab014a 0x15c3e386e30342 0x128c1f983e30782)) (q (w 0x178c426814b090a 0x260437248ab8d22 0x119c241846a9303 0x172c508c3c50907) (w 0x134c26384fb1427 0x11cc3ff83ec942b 0x236c33f47ff8796 0x130c0b589fc942f)))) (q (q (q (w 0x11ac23e808b05ea 0x150c2f0880308ce 0x3ac1c786da93fb 0x286607b865481d7) (w 0x42c4f4c9e90ca9 0x76c0f386191437 0x28760fb81931432 0xfd44c04a1f8296)) (q (w 0x741f2898187e6 0xf1c4c083e2803b 0x76c4ed85911303 0x5ac0b38147003a) (w 0x1b7c35d86e3143e 0x28720a3c14b0ce2 0x743fd4a1d82da 0x7740b5816703c2))) (q (q (w 0x1aec0f98a0703ae 0x760a586710dbe 0x1b8c00e81ad028d 0x144c292884d143a) (w 0x12c42f189cf0f2a 0x7da00ec14b0bc2 0xc143c441479436 0xde446d86db02a2)) (q (w 0x110412c82130ce6 0x7c43e4895b10aa 0x14d430c814702ca 0x11cc2e982e508f6) (w 0x15e40d088d508f2 0xf2c2f1873b0e96 0x1e542898a1d0dc6 0x1b8425885250bc2))))))))) (q (q (q (q (q (q (q (q (w 0x19520a3c4b5003a 0x784269815193ea 0x7740b581670ce7 0x51c0f98a0703ae) (w 0x1e5433886df0d76 0x12d425885250bc2 0x19fc43d883e828f 0x265421784330dca)) (q (w 0x130c052858f027e 0x7dc37189e901d6 0x6ac0e88a0f0ffe 0x19c436f86bb0342) (w 0x5240a086e108c6 0x114437244338286 0xfb440e842f07e6 0x61c3c4c3cb0f92))) (q (q (w 0x20f40f986e302ca 0x1b840a381410866 0x178441c8795003a 0x13442d985e30e76) (w 0x19cc0ee4147896a 0x19c436f86bb0fd2 0x119a219c1ad140e 0x163c09883c508fe)) (q (w 0x130c06f86548ce7 0x59c21981490ce6 0x20f40f98a0702d6 0x51c37381ad106a) (w 0x12c43ca88030a4a 0x1b7c35d801d0bc2 0x4a434886a70ce2 0x7636e86e9096a)))) (q (q (q (w 0x11744668387134d 0x65437285f90872 0x18c32a4147832e 0x10ce0838654832b) (w 0x76c0ca80170149 0x1f2633886df0d76 0x1b424d82250d91 0x27642ea40138026)) (q (w 0x4c052803700ce 0x1aec0c9818d028e 0x1a4435386710dbe 0x214c0d085d30426) (w 0x21cc36440138796 0x10b401bc25904e2 0x2864371816513de 0x20d441e81f303ba))) (q (q (w 0x22ac37383cf035a 0x12c42ae87950a4a 0xf6c0a5874b0bc2 0x102c37284b70d22) (w 0x12843c588ac80cf 0x84c4ca84050b4a 0x26141468317085e 0x12dc3e384750782)) (q (w 0x1214370840b0dca 0x10bc4c2406d8dc6 0x268a0a3c3c1132a 0x51c2e685b11226) (w 0x6840f985311062 0x11c371816d090a 0x1b84023806d0d4e 0x1a9c09486dd00ce))))) (q (q (q (q (w 0xc44415406d803a 0xf04233846b038e 0x27bc1b88037085a 0x77450c81910336) (w 0x19c436f87e9139e 0x200c3a5855d0a5a 0x1b8c25885250a26 0x7cc0b38165107a)) (q (w 0x6b425b85e10f2a 0x16b43fc8724806f 0x11ac23d808f0986 0x19c435d83c108ce) (w 0x23e20586e5096e 0x10a41f6842f1035 0x5040a48187011e 0x7cc0b2816b006e))) (q (q (w 0x1e5440185b30dc6 0x1784268883d0a5a 0x1b8403686e7035a 0x4a434886a700ce) (w 0x7420586e5096e 0x18c261401d8dba 0x59c0c6403780d2 0xdc32a406782fa)) (q (w 0x1b7c35d81e50262 0xd1c240406d8ce2 0x130c24c849d0b92 0x5c3e4819502ba) (w 0x64c0c6806d03b6 0x1aec0d181ab03d6 0x1ba425a84630ce2 0x52c033873b0dba)))) (q (q (q (w 0x118c20c8980811f 0x226450c8192832b 0x654371816d03cb 0x75c0ee89db0b22) (w 0x14944268067011e 0x12d425885e30a26 0x4a433886df0dd2 0x268a047c14b0dba)) (q (w 0x15c1e083e307e6 0x7ce04f81b6832b 0x111c3e38471027a 0x21340ca83cd07db) (w 0x1b9414684b70bc6 0x23c2058485130a 0x7436e81290d4e 0x23e348814b07b6))) (q (q (w 0x656258851303c9 0x134c0ca816b02a1 0x5460ee8a0703c2 0x144c29280670fd2) (w 0x1aec37484b50962 0x7960d686710dbe 0xafc2d484fd0439 0xf9422b8725056e)) (q (w 0x2ac0f44447896e 0xfdc27c84310a52 0x52c0c88017088e 0x272432a4431838a) (w 0x6540b684310312 0x16cc03387e903ba 0x13342898525109a 0x1d2c25885e309a2)))))) (q (q (q (q (q (w 0x125420586e5096e 0x23c37381ad03ca 0x19c436f86bb0296 0x1b7409486910d4e) (w 0xf41bc408f803a 0x57400980a50db6 0x11e423d82e50932 0x1b7c35d83cb08e6)) (q (w 0x1cec3a585790ce2 0x5c0c681a10bc6 0x64c348852503b6 0x4e35384b10a26) (w 0x12b4052847b13f1 0x2654211842f007a 0xdc29a80be8313 0x11cc2c7847b09ca))) (q (q (w 0x1b8c0c483c1027e 0x1b40ed80170026 0x7b40f58193031a 0x1aec0d081a30356) (w 0x178441c86710dbe 0x19c2f1873b0a4a 0x1ba425a84b10a26 0x23c37081e50dce)) (q (w 0x1a4409486dd003a 0x5440eb40138d4e 0x1b7c35d80670026 0x144c00e86910ce2) (w 0x1ba425a84b10a4a 0x4e35381290dba 0x10844ca803d0bcd 0x1b60be81810ee6)))) (q (q (q (w 0x10dc3b9847b11d1 0x10bc140803d095a 0x16bc09f89950846 0x29426984c709f6) (w 0x7443ff86e300da 0x6840d181ab03d6 0x1b8433886df0d76 0x118c0a181490282)) (q (w 0x39c41486da82a3 0x6261e588db0caa 0x16bc24c844b086d 0x10425684c508f6) (w 0x2654211842f0502 0x36c075863683cb 0x13144c181e481d7 0x2864043877300da))) (q (q (w 0x3ac33886bb03b2 0x7960fe89e480db 0x7ae29c80d90401 0x79426984f90976) (w 0x10c60f381e10c32 0x62437180eb00da 0x19c436f86bb1132 0x144c2f088390dc2)) (q (w 0x178c39d84b10a4a 0x1e24371406d88c6 0x1b40b2816d030e 0x178441c86e102a2) (w 0x178c39d84b10a26 0x5240a084d10b66 0x72429a406d8286 0x38c2c880bf098e))))) (q (q (q (q (w 0x13944fe84c3078a 0x21c0c7817d0ce6 0x19c436f86bb1432 0x12c428985e11006) (w 0x6b444c85e30e76 0x11f417a4151896a 0x119c23580dd01b2 0x164429c83c50402)) (q (w 0x19cc4ed84f90a86 0xac40f3861903ca 0x1b7c20c815113ee 0x22642f088030ce2) (w 0x2fa0a8c4b5035a 0x11a429a834713c2 0x138c26981c90eba 0xc25d817d0aca))) (q (q (w 0x28640438773098a 0x19c436f86bb12ea 0x149428985e11006 0x12d42f1873b0962) (w 0x1b8c0758431035a 0x1b7c35d889902a2 0x1b9c0d684b50ce2 0x164423f84c68007)) (q (w 0x27f404583c508d2 0x10cc2f088030ce6 0x7bc0c586730986 0xc0b6816b02ce) (w 0x50c03686e7035a 0x133440180130292 0x1ba425a874b0bc2 0x1a9c33886df0d76)))) (q (q (q (w 0x7436e81290d22 0x51c3714003811e 0x6b437380470f8e 0xfb2009c6910342) (w 0x2614371828d028e 0x102c3538047090a 0x2fe04786e10006 0x1c20a3c5911425)) (q (w 0xb042d4801713ea 0x64422b8725056e 0x135c263815b02be 0x6540b6816b028e) (w 0x19c0eb81dd038a 0x200c33886df0d76 0x12c429285130bc2 0x19e25b84d10b66))) (q (q (w 0x17e432a81151371 0x51e50c818f033a 0x19c435d89610ca9 0x114412083fc82a3) (w 0x57e0be818108aa 0x57c27c81eb0edd 0x166c2e5848301d6 0x51c4fb81c502a2)) (q (w 0x1a4433886df1132 0x200c20586e5092a 0x13442d984b10a26 0x1b842f088390026) (w 0x714045897481d7 0x11a41e28591098a 0x59c50a81c908ce 0x50c075816d02d6))))))) (q (q (q (q (q (q (w 0x2fc37380670292 0x20e440185250026 0x1b7c35d85e10962 0x4a434886a70ce2) (w 0x23c24a86e1003a 0xc20586e5096e 0x10e422e40038dba 0xf2c24489dc8027)) (q (w 0x19e4dc8654803b 0x1e540fb89f10ca9 0x28640ed408f8a16 0x12c43ca852503ee) (w 0x1f2c00940bf8bc2 0x1344429879081d7 0x236c2e985cf0426 0x52c37083cb0ffe))) (q (q (w 0x19a0a3c6e70282 0x54629281db0232 0x27ec34881470962 0x1a440d681a10dc6) (w 0x7dc3e181da828f 0x2fc32a80f901f6 0x2fe0b6808f0326 0x3e62fc805d01f9)) (q (w 0x14cc07dc4cd0236 0x75432a89f103ee 0x1a440a3816d017e 0x64c5068654817f) (w 0x1fc2047c16d011e 0x28344f94147863a 0x23c0ea865513e2 0x1b9407586e302da)))) (q (q (q (w 0x1a4405f84af0966 0x2fe0a88690811f 0x2fe05f89fb0961 0x2fc0a589fb00d9) (w 0x1a440d6808f0dce 0x18644dc89cc80db 0x2fe08c86550d22 0xb640a8c40108bd)) (q (w 0x52c370815f8f42 0x12bc25986e5017e 0x1ba404781ed00da 0x1a443538a030d22) (w 0x1f3a036c6e90006 0x46c30c85f900ba 0x19544f886550232 0x1a9c03686e90d22))) (q (q (w 0x251c281406d8006 0x2fe0368003011f 0x26e44ba80fb0a45 0x19544f886910232) (w 0x13344dc80f881f7 0x20d429981190236 0x3e632a89f10d22 0x59c0ee814b1429)) (q (w 0x16fc40184c902da 0x67407e84ef09e2 0x78c50581ad00ba 0x71408c86191372) (w 0x19c436f80fb01f2 0x1a4420586e5092a 0x2fc373865513e2 0xe00186a700da))))) (q (q (q (q (w 0x98a036c76d031d 0x13e2168815009e 0x19fa05fc2d71325 0x3e628189a304a2) (w 0x120200ec43f0039 0x3ee24c849d0626 0xfba07ec683086d 0x123c1304189848a)) (q (w 0x7260a08a16832b 0x1d7a0f2c21707c1 0x103c10941eb80de 0x85e12f883683df) (w 0x6d2120c3f90841 0x1db40c941b58b72 0x81c19642b1820a 0x2340da42d78406))) (q (q (w 0x1ec41e4408d8242 0x13dc1e441b5817a 0xc4e47a846885b3 0xdb21f6c05d0bdd) (w 0x1294251831d04a2 0xfe61fd864c86db 0xc8c4dc80b30c15 0xff6006898c87f7)) (q (w 0xdd2218c43f13d5 0x1c62192c579064a 0x1eaa219c71d0872 0xc962ee874b064a) (w 0xc92223c56d12d9 0x24fc3d5432581ce 0xf5424b44519262 0x2f4349447d87b2)))) (q (q (q (w 0x9fc1bb447f8db6 0x12062f087c10f9a 0x1a2a241c1cd0a35 0x202c38c449d81ce) (w 0x131e3fb81dc895f 0x151a26bc14b112d 0x260068009001e 0x360d682ed08d5)) (q (w 0x1a0438386c50eb5 0x138e0b688be801f 0x13960b685a30a11 0x190227ec14b1109) (w 0x42c31d45298216 0x1c5420587188a5b 0x197c4ea86008a63 0x27542fb45358d62))) (q (q (w 0x1bc4cd45438ca6 0x151e35486cb0cae 0x9822b6c74712d9 0x2504330458f827a) (w 0x13dc0c881030b37 0x5b438a45a38a26 0x1bc32745ad8d66 0x1dc435945af8d4a)) (q (w 0x16fe06a858a8b73 0x6742fa80d50bdd 0x14d437845cb92ba 0x186621c89328bcf) (w 0x19c637b80e70d6d 0x17d2341c21507dd 0x43c2fd469180ba 0x1b7605888888d93)))))) (q (q (q (q (q (w 0x1b9608185751321 0x1752392c10f1149 0x43c2ff475b84e2 0x1e2628d87c68ee3) (w 0xcda3e1c4391175 0x39c2fa47c9927a 0x414080805d0bf6 0x1a942a186ca8fe3)) (q (w 0x1f2611787c88a87 0x232447689590f3d 0x242c49e87610466 0xcda119c417045e) (w 0x39c3654761845e 0x414080806f0b5e 0x1fee1fa87528fef 0x15423ffc22f0ecd))) (q (q (w 0x95c10944938926 0x205606b86a89017 0xfd440b481b8c62 0x20ae08a85f4902f) (w 0x20de44487350c71 0x1b8a3bdc77b031d 0xd0c353427984f2 0xeac46b48538c26)) (q (w 0x225e1ce89548757 0x124a455c3a31111 0xe844484493827a 0x205e25988169123) (w 0x166a456c121141d 0xf5c07e45cb8b96 0xe8e1d188e281fb 0x2921d0c3a10e91)))) (q (q (q (w 0xebc49840a58242 0xe761ce856c8e93 0x151227ac3af09e9 0x12d4448447d88fa) (w 0xe9e1d389908a8b 0x218a0c2c18507f9 0x43c2fe43fd889e 0x25a432e444f80ba)) (q (w 0x181c1a285ec8adb 0x16b40ce86009123 0x1744b648bf82da 0x1d2c266899a91ab) (w 0x238e15d83aa91af 0x1aaa16bc2d70d75 0x1972353c6a70682 0x1abc310863f0dba))) (q (q (w 0x32424b46dd8dc2 0x137439d80810932 0xaec48285bd0b6a 0x8542f440c987ea) (w 0x25742c58602892f 0x8ca24cc11b0cc2 0x242c33d87c902c6 0x8ce46c821282c7)) (q (w 0x17d226ec33b0a9d 0x153e354863111aa 0x145c2828001029d 0x2652000c12109be) (w 0x55c00083d307ae 0x7dc0c9817d0382 0x1e8c0b6877309c6 0x13bc27987951072))))) (q (q (q (q (w 0x1dd432f400181ce 0x55e0d084e2829f 0x182c2f880c90ca5 0xf5e33086650cba) (w 0x1adc35980c90d49 0x22942cd83d68193 0x16e406485f487af 0x17fa064c8d70c26)) (q (w 0x32436887ef09ea 0x1ada064c8a507ae 0x15cc1d343d78d4e 0x195a26fc0dd0f4e) (w 0x193a282c9b1121e 0xc8423a45178a9e 0x15ce11187b68a9f 0x16d635288930d95))) (q (q (w 0xa722dec073124d 0xdd21efc19307be 0x1d2c2bc85dd09ba 0x20a226ec7ab014e) (w 0x17a619a8339048a 0x1a9e090812308d5 0x84a029c0531231 0x49c40e46e18fba)) (q (w 0xa1c22e473b8256 0xa8a3bac5db0546 0x27423c47b7901e 0x9f4018409d8136) (w 0x195c1d786ca8063 0xea433b43af9366 0x1e9415143a98a7a 0x235602682a88f93)))) (q (q (q (w 0x4a417d83310f91 0xbec3d2833111aa 0x1e8409447c98252 0x1e841ac891691b3) (w 0x1f241d448e9875e 0x91c11b43a98666 0xa84095867a846f 0x23223e4c22f1272)) (q (w 0xfec03348f585f6 0x1fb400f815280cf 0x7e20083ef04ae 0xfee3cf82850bb1) (w 0x25e409488e90f21 0x211c3b183a88bb3 0x23641ac82231286 0xebc3c885d90252))) (q (q (w 0x4a609483bd12f2 0xcca1d4c7550e41 0x17c2fd43af8486 0x176609488930ea2) (w 0x195c329858d0cbd 0x4a42ec85b48eab 0x4a407383748b6b 0x1e4639a85750bb3)) (q (w 0x1bca3f6c1290e95 0x4a42ee46898d12 0x2366172858c8bbb 0x2472474c74d0bb1) (w 0x1f7248cc1290296 0x4a426e42898512 0x5b448c44dd81ce 0x1d5248ec69300de)))))))) (q (q (q (q (q (q (q (w 0x86c43c49278bb2 0x133c0ab84728437 0xe9c272857b0782 0xe820abc0e704be) (w 0x23a432943a1815e 0x1f0243cc12909cb 0x158432f47c18252 0x1b2c15b86f28ac3)) (q (w 0x24c619d85dc91d3 0x4a42c689550c81 0x24e609485e10f9a 0x20da00fc229003d) (w 0xb9432f8335014e 0x1f344d88939074e 0x4a43a584cd0bc2 0x17ec487858a927b))) (q (q (w 0x1d2c49e84cd0cae 0x4a4268493d8252 0x190c393863a9283 0xe9c19980dd042a) (w 0x24e43e6855d05ca 0x4a412f85e10e96 0x1b2c44b86348e4f 0x1e9c37949598d9a)) (q (w 0x1a2437549698dd6 0x269428486588d13 0x7c33f496d8dfa 0xc7c04b847892f3) (w 0x8cc1e68981866a 0x1f3449382e5131b 0x15824c8c1290bc2 0x26422b0c1290bb2)))) (q (q (q (w 0x22224c8c3970732 0x18d432982f70116 0x197a17bc1290d9e 0xbdc1d382931336) (w 0xecc240823f061e 0x25b44938377076a 0x1d2c3e684cd0f16 0xa4e09489b10bc2)) (q (w 0xbde09487ad0201 0x1eb6094874d12d9 0xe6a4c9c4391199 0x237c1e5828d11a6) (w 0x247e106891e9347 0x22a414483170735 0x21d431d49a58f42 0x10d422b48758252))) (q (q (w 0x210c1fa8347111e 0x190c31f8545056e 0x2564323863d0c66 0x15fc2d9857912aa) (w 0x4a41d884d10e96 0x1b340ab8658886b 0x1982319c6fd0dd6 0x1bcc36a871502ae)) (q (w 0x151c25a874e911f 0xa4a3a7c1290dee 0xa4e319874f08c6 0x1f6436c81570a61) (w 0x1d3c14989a7896a 0x26ce22483230c66 0xe443d08133003d 0x269c37b49c99366))))) (q (q (q (q (w 0x532319c633096a 0x27241e688d30f42 0x179c0b681f8934f 0xdd42bd84f7099e) (w 0x7e24e6c1291362 0x243c4cd87978f2e 0x2734378865702da 0x269c48f811b114a)) (q (w 0x11cc23881a105ca 0x269e09489c9079a 0x1f6c37e87270d99 0x11d406081b69393) (w 0xc8c14949cd866a 0xa4e4d387a10fb6 0x1b52191c16d0fe9 0x1c523fac6d90966))) (q (q (w 0x1bca4e7c7190966 0x3124eac6f70966 0x228c23a89cd012e 0x26c42c949cd866a) (w 0x1bc3d949d98252 0x27643658657121e 0x55c33247b38252 0x12cc3fa89cf0dee)) (q (w 0x8a419b80a70f66 0xc0c0db8473079a 0x163c44789cd05ca 0x11c411983cc82af) (w 0xa4a3d9c20f041a 0x3120abc9a702ae 0x21ec01482938216 0x223e1e689790eee)))) (q (q (q (w 0x1b2c378891d0ddd 0x1d543a58579124e 0x223c43487558252 0xb941ca84490c66) (w 0x55c33f87b30606 0xe543ed8990911f 0x1bc248ec88f02ae 0x11cc1e0891d131e)) (q (w 0x223c2c787db036e 0x10bc33f87b30606 0x4a40ab8395095a 0x1b3425a86d882af) (w 0x26b425a854a8f67 0x2476255899c911f 0xf7c32e492782ae 0x40c0b6825f0646))) (q (q (w 0x13dc2ad85350a86 0xdd42bd85770a26 0xc8e09488a51362 0x5b40a580af0561) (w 0x1bbc32b86930c36 0x260417283230de2 0x46c08c83cd114a 0x249c48f8133003e)) (q (w 0x7e09481570912 0xc8e094874d12b1 0xf7e09484510ca5 0x133432f88ab0c81) (w 0xf7c094874b0e4e 0x1baa1efc7db1392 0xcd405383df0e9e 0x25a43ed893887bf)))))) (q (q (q (q (q (w 0xb9419189410afe 0x7c3d087db07be 0x186c08b893c8647 0x1a4c3a584cd1396) (w 0x276436586390cae 0x12cc33043df8252 0x12cc30345358cca 0x14d42c5811b0932)) (q (w 0x15844d8857b09ee 0xb941ef87f513aa 0xc8c48f820d131a 0x7e0ab8489003e) (w 0x5b425784b50df9 0x1bdc25a86ea8647 0x142c3e685d907bf 0x1bc0a583230326))) (q (q (w 0x1f643f587b30fbe 0x1b2a24cc8690eaa 0x1582272c12909ca 0x1a2409487db0e9a) (w 0x11b424c87db09ca 0xe54244898d05ca 0x55c00f867f0732 0x264c4d2401f8252)) (q (w 0x11d20abc43911be 0x324173847b012e 0xcd4119811b0232 0xa424d40c98252) (w 0xf2c11488db066e 0x1b2c03788d68467 0xb944ec86570252 0x12cc38740c98192)))) (q (q (q (w 0x113434e44998e26 0xa6c1f383e10296 0x13c4279884d0ab6 0x29c10a83c1020e) (w 0x4a419a83331302 0x1764459857a87c3 0x26c424c83e105ca 0x3243fa89d50a6a)) (q (w 0x1e84119811b114a 0x7c0ab83930722 0x1f6c21a88748193 0xadc3a3854687c3) (w 0xf8436586eb0de6 0xb9418b839b04fa 0x247c4d187db1152 0x7c20c81570192))) (q (q (w 0x22c410940c98252 0x19721f0c43911ce 0x10d63328661116a 0x1b6436a88b50da1) (w 0x10d4073810700de 0x1d2c2f184cd109a 0x156445a44358252 0x195c377806f056e)) (q (w 0x1b2c37b86eb0de6 0x29c10a83c1086a 0x1f6c19a83331302 0x84c119839507c2) (w 0x7c0648399072e 0x86c1f244358252 0x210c1fa814b068e 0x1974326865901d2))))) (q (q (q (q (w 0x199432d86490cc2 0x21342ec837306ea 0x21e43a585e30af2 0x186a074c1290fb6) (w 0x1a4c1d0821b8216 0x1b2c37586f30cae 0x8cc21a82e501d2 0xe5c1f082130476)) (q (w 0x7c06483950732 0x12cc15d8606803f 0x1bc05781068193 0x1a5432c861d01ce) (w 0x247c48e40e98252 0x7e281801e820f 0x16ea1acc3590f41 0x1f741cd443582da))) (q (q (w 0x7c18e872906b2 0x13960f38694889b 0x1b344b6857501d1 0x1186222846081d3) (w 0xe643a1839501d1 0x1eb2074c01f089a 0x7c07483590fb6 0x1136144892e81d3)) (q (w 0x11c423e83c103c9 0x11ec18885cf109a 0xb942e884d10bc6 0x21d437d873304fa) (w 0xcec23189a30736 0x1f6c35f8703063a 0xd64366844d0dfe 0x796094801f01d2)))) (q (q (q (w 0x187437d84e50ff5 0xe6433f8743132e 0x11343ed86ff03ca 0xcec07483590e06) (w 0x26ca074c129003e 0x41e07483b1020e 0x7961d887db0bb9 0x3a400f833b020e)) (q (w 0x24c422c8632820f 0xc741b7873f04a2 0x112407483b1003e 0x7c08383990e86) (w 0x3a400f833b03ca 0xe6c14481e4820f 0xec400f831d0676 0x24bc0f2427d81d2))) (q (q (w 0x3a4083827d0732 0x2252074c01f0676 0xd6437b86eb096a 0x3a6094801f01d2) (w 0x532083c1290765 0xd6c242814d863a 0xd7c33f801f01d2 0x17ca00fc01f01d2)) (q (w 0x153a074c5ff0296 0x143a0f2c213062e 0x4a4372427d8252 0xc5c18e88a886df) (w 0x1a743d38694863b 0x1c3c0a5869c8767 0x13dc08d8516889b 0xb9412f83730af6))))))) (q (q (q (q (q (q (w 0xe4c354898d0d62 0x4a41ac83950722 0xfd43b5890488b3 0x55c35985b90966) (w 0x1a942fa80610d6e 0x1abc0a58503003e 0xd6422c811b0466 0x1a2c35283950f42)) (q (w 0x23642384157803e 0x111a119c6b1079a 0x1aa4352864f0b5e 0x116600f86310d62) (w 0x163417288951319 0x4a435b84b50d62 0x1aac22c8399072e 0x7c35286a902ae))) (q (q (w 0x23dc49a823288fb 0x12dc22c83990cfe 0x11f4242840b0d66 0x55c35586a50d52) (w 0x16bc1ce4233803e 0xa2435982b70c9e 0x1a94354831d0736 0x247c35586b7096a)) (q (w 0x8cc00f89a30c62 0x42c309431d82ae 0xf84359864f0742 0x1aac119868b0d4a) (w 0x7c1cb839902ae 0x534252401f863a 0x55c00f80f9090a 0x3e609485e2803f)))) (q (q (q (w 0x1e220a6c1290b25 0x4a4080415791ba 0x41609481048203 0xeda119c129064d) (w 0x4a4081431d8252 0x3fe09480fe8207 0xdd2193c12906ed 0x4a41b943758252)) (q (w 0xdde09483b486e7 0xcb2195c1290655 0x4a4194432d8252 0xde609483788653) (w 0xa6a14cc1290531 0x4a414b429b8252 0xa76094829c852f 0x1e021ccc1290ea1))) (q (q (w 0x4a4440439b8252 0xe860948888873b 0x227a1dac1291139 0x4a43ae43b78252) (w 0x116609484b087c3 0x179223ec1290bc1 0x4a444c44b18252 0x139609487aa89a3)) (q (w 0x2552285c1290ead 0x4a4041450f8252 0x145e09488fc8107 0x240a2a1c1290b01) (w 0x4a44cd45478252 0x156609489be8a9f 0x26ba2b0c1291395 0x4a441e45818252))))) (q (q (q (q (w 0x163609489f28b17 0xc922c9c1290fc9 0x4a43da43258252 0x120609484808b77) (w 0x168a2e8c1291135 0x4a448a45a38252 0x178e094894c8bc3 0x179a2f2c12913fd)) (q (w 0x4a43bd45e78252 0x1a2609487fa8c67 0x20da158c1290561 0x4a43f846bf8252) (w 0x1b7609486dc8dcb 0x1142389c1290ea5 0x4a43fb44518252 0xb5e09482d68e4f))) (q (q (w 0x2742399c1291125 0x102c38d41298252 0x44c322473f896e 0x1d2e45385988e8f) (w 0x19323a6c56f0655 0x1a2a033c9b900ce 0x52c26345598ab2 0x10f621e845c8e9f)) (q (w 0x18c23a8c7af0659 0x1aa435286b1088e 0x40439a89b4888f 0x1d5612c83728ea7) (w 0x4122fcc9d70bf1 0x125c14d475780be 0xd241a78548892f 0xd3e03982a88693)))) (q (q (q (w 0xaf43aec57f06ed 0x1dae037829a857b 0xa6a3bdc2af06ed 0x202420a47818faa) (w 0x1e2606a8102882b 0x174036c06d0209 0x13b42bf831c8f57 0x6360ac818c863b)) (q (w 0xdda180c3011115 0xd0428545578aae 0x13dc22c47ad896a 0x76a3dac0ff0f5f) (w 0x22b40c847d5915a 0x1fc60b684d08fcb 0x1fde33183a10d69 0x1b9c3fb80bd0d3d))) (q (q (w 0xe3c32282a90446 0x17430282cd00b2 0x21b23fbc8290cc6 0x215c122c24b048a) (w 0x1cb60ce872c8497 0x1cfe25a873f0e3d 0x5321b0c3610555 0x3540da47fb85da)) (q (w 0xb4c37041b5835a 0x2402108c20d0422 0x8543b5480983de 0x20de17683788ed7) (w 0x1d5a206c40d0cc9 0x176a3c0c05f0f02 0x6b42e0483d9082 0x1e340c945c18296)))))) (q (q (q (q (q (w 0x6040bd81f68f1b 0x6060d681dc82f7 0xe143d083bd10ed 0x21a602e81029087) (w 0x274c35785bb0d15 0x21de176837490eb 0x1d4e35f87530d51 0x12c243cc4391295)) (q (w 0x15e42ec48818996 0x224e2b7832c9113 0x1bc3f684cd0205 0x1ea63d4847c912b) (w 0x226608f81230845 0x117244dc55b0961 0x100c22f489d85a2 0x195c26f865e913f))) (q (q (w 0x194c32786590cc2 0x20c425844df8c56 0x22ce1b385029163 0xdda395c72b1051) (w 0x1e2c45ac4b70582 0x235e0ce81910a22 0xa9c154826912dd 0x23661c38269858e)) (q (w 0xf820cac13d0329 0x1ca40a348e783ce 0x23f608c8066828f 0x19342f985bf0c5d) (w 0x17aa2dfc11b0226 0x8c41bf887b060a 0x11d419082c68bd7 0x126c095809b00ee)))) (q (q (q (w 0xa8c15585eb06fa 0x21ec1c680ee8137 0xaac2f5809b004a 0x22fc2dc40258546) (w 0x9f404dc1910326 0x21ec0a084a70fb6 0xdfc23682cb049a 0x1ca43c7895b0462)) (q (w 0x12c03980490936 0x1641518025000a 0xf42a040258556 0x143c284808b061e) (w 0x40c00b85790902 0x35427287ed099a 0x3be3e085dd047e 0xc3e19e833f0a91))) (q (q (w 0x1fb2193c0dd064d 0xdf610c833d8e9a 0x198408d805d0c05 0xd2c13f800e894f) (w 0x2940668045047e 0x1b427381fd00fa 0x13c427980550b1a 0x68c0d58143115a)) (q (w 0x1f3c17b81490742 0x1acc4ae81e7015e 0x1c1c34086c50d3a 0x129c38e86430cc2) (w 0x189408d86030226 0x262a007c6ff0232 0xa0407e404586d2 0x1f6458842280ab))))) (q (q (q (q (w 0x33637980e70d65 0x134211fc8a708b1 0xc94373427f835a 0x1d7a1a5c66309ba) (w 0xe3432244a78f5e 0x50437a80d511b6 0x1c440c981eb0206 0x116448c851309ee)) (q (w 0xf440b6866300de 0xdbc37a41eb8832 0x44c322838501aa 0x1a7c0f5873f0e02) (w 0x1b9a0f5c66300de 0x64400a884904b6 0x21840ce8081042a 0xda408d860511d6))) (q (q (w 0x210c38d84b30e3e 0x8ec37a85090bb2 0x1c243d08391070a 0x13bc3e6828f0d0a) (w 0x40c27987a309b2 0x1bc089864501aa 0x40c26687ed0cc6 0x1bc089864501aa)) (q (w 0x560f587170cc6 0x40c06a810b0c89 0x116405784f70c4e 0x54380873f0e92) (w 0x56331806f0d3e 0x189c02e81170c09 0x198c06a85610206 0x116427b869f0d6a)))) (q (q (q (w 0x281438b40818e8e 0x13ec09f80eb08ba 0x22b40fb81fd09a6 0x76c0d1814b0286) (w 0xb3c38f81e703b2 0x1a1438486c70816 0x20e43ca80d5015e 0x158427884c909de)) (q (w 0x5436b81190c4e 0x44c322869f0cc6 0x52c1dd8710822f 0x181402e819d0736) (w 0x46431380af0236 0x12cc38f869f0cc6 0x1ad404081170e36 0x40c06a86448103))) (q (q (w 0xd2c37a87f7071e 0x1ad400a86d70cc6 0x1c0439f845909ee 0x9c402740158102) (w 0x2060578732809f 0x12a208bc05d0c65 0x7ae251848d10ce 0xe6a0fbc06f0539)) (w 0x1d441d6423b80ba 0x25b817a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,1753174),(4,1080962878159519856),(6,111829881506892948957519927),(7,1117024656500195409),(8,1053922586415644778),(9,16175161552),(10,1982578),(14,9039999101135031689382),(15,133605294268622),(16,127001244287006),(18,8966158071747181101254),(19,127008760782983),(22,127558852821160),(24,3122383375952297372136621685297776514333548554),(27,14942159955973921456143),(34,136904701649097),(35,136905507037415),(39,1058470171944542347),(40,7674777865008324853814),(41,114363102224523),(42,33853944677216247882252322),(43,136905507037410),(45,82209907568657337390530567),(51,14362542103),(54,216195873938522126),(58,932325396946477086),(62,576519582752784426),(63,24846642980786600741089406530492738447876611489798),(64,4722776342875020189721),(65,4722884455657577693222),(70,282270278373146871828672757766),(71,16712098017),(72,130869245464505973024653331),(77,11142914413083662532622),(78,133605830647955),(81,386577385510921004679042050606237191643142),(82,2028404386284037923462673126735878),(86,1012654900665982928595003260938),(95,132505379938449),(100,9150233649832362909775),(101,92918531571846),(102,1080983764852793371),(116,126453501190160),(117,16175161569),(118,8966104026352293486731),(119,2596396046595079620666413895901213),(122,1094495120471548039),(124,3440768),(125,931043344366741608341088698420),(126,33853944681719847509622818),(127,1288046537603203086),(128,157232243359766),(129,157232243359758),(130,157232243326990),(131,193522637217880),(139,216195873938554897),(146,91819019944070),(147,94018043199622),(148,157235464626198),(149,124804368777350),(152,14905419600110310195234),(153,132506252378321),(154,95117554827398),(155,99515601338502),(159,194621209362531),(162,255045873673483131460744527882),(163,1974489),(166,70374851756058),(167,1360215733547810830),(168,132506654998729),(169,11275657350),(171,1121529909959033000),(175,16175128801),(176,8892398125847945208020),(177,74962330121229603585056975),(184,10994736881380184383498),(185,11544125578),(189,1414190210337841178),(192,11437499272096353927190),(194,130304208887976),(196,1044962121707233446),(198,1360118426768850985),(202,136905305702581),(217,11289920813158069854226),(218,34759827313132582266462237),(219,12081062034),(220,16241819827),(221,16241811602),(228,127008760897575),(242,133604354621618),(245,136904768585927),(247,1085495617529675945),(249,14161445043),(251,1504245711217672223),(261,2373289537630070148210128476233734),(264,16175079629),(267,13355929156955451023419),(269,119857304256536),(270,12027664488512367419398),(271,2068998919981883390543564107759622),(272,14462706768234112671750),(278,1116976276444995642),(280,986403230916870298),(281,1540279456911474758),(282,1117015867252736089),(283,1049465170840576134),(284,1049465171377447046),(285,216193674915266577),(287,576490992228941846),(288,109415461452963107158966287),(290,1058466323519627465),(292,8597218685024632193230),(293,1058466323519627468),(298,684613670324084766),(301,3210102802481504575502),(304,134156526633132),(305,986402131404865678),(306,262473514573395310948597170186),(307,12175328519691929477130),(308,8523382166934332252302),(310,954876934080757899),(311,1080981022584717456),(316,8634085150470546735193),(318,2482304),(319,4722884429266077171738),(324,1974477),(329,86321797415046),(331,1504246261309063238),(332,1504246261309063182),(333,1504246261309030414),(334,1504245711217672206),(336,972895730300936330),(344,189172077151043598),(346,129208119345182),(350,1855553422804918349),(355,116562259992721),(362,123709286916241),(363,188030850195478),(364,1950106471098474522),(365,1085494518957547689),(368,11142306355111057031182),(369,72543814295617704243101838),(371,972895731106119826),(378,12470404365078758055954),(379,2066283055127776673814),(384,8523382168583599734931),(388,133055269986450),(391,123314123386405015691821122),(393,13651712074080175407154),(394,133605831155925),(397,1080977166776803382),(398,1292603468309790800),(399,133605831098514),(401,9150639026026702135339),(402,4722803382067118170143),(403,1558295503815794717),(404,1540279456911474710),(405,1540279456911376406),(406,1540278906820018198),(414,576509136654090262),(420,123314123386405014953541657),(423,936862535235281035),(428,15101272279),(432,8634058125027579117706),(435,136903761952921),(438,1121530462667980952),(441,190221619183690),(442,190221619183642),(443,193522637217872),(444,1558295504352788506),(446,4722830402015615115286),(454,14698479773),(460,70370824732686),(461,216193674915266574),(462,2066283061724846407694),(463,1040449725315334286),(464,1288061931101593622),(465,4722803376016045850646),(466,12618090910408166268950),(467,1558304301049831450),(468,73450766923757856256327884),(469,12322888959833724805134),(470,1288077325875011598),(471,972895731106586825),(473,1585399025262780470),(474,576491542320398358),(475,4722911466257004249113),(476,1094498968963571890),(477,16711999713),(479,136904298864847),(482,194620672491619),(483,194621209395299),(484,1288077325875011610),(486,15705358563),(487,16242229475),(488,16242262243),(491,1117015867252219962),(495,1117015867520983130),(496,576527280542253112),(502,702640708787601423),(508,13824868367),(509,8634116677871190278351),(510,1089989321015124118),(511,136905372786904),(517,2040049),(518,132502694854686),(522,8855486620552029077654),(523,9150666051479267508390),(526,1094498968963571858),(530,123709756743895),(536,129206509478058),(537,1117023007769755754),(538,1630427866859126843),(539,1639371844329504812),(542,132506923434157),(547,70730204155699233122672654),(550,131956831289383),(551,1008892634636476431),(552,927827293735477270),(556,3539072),(560,132506722107565),(562,13651113095330339184727),(574,3408000),(575,981902372550991895),(576,576514084724908058),(577,134702188298408),(584,136903694917813),(585,136355684114605),(587,100953275899579284265820174),(588,1117024664419311718),(589,127008761233542),(590,50031403196443),(595,576510784042164238),(599,136355146301483),(600,3473536),(604,1783496378992689248),(605,14351864145614343323654),(606,15532703475857474396182),(607,14499438098204019736582),(608,127242468005662085500534803),(609,14942159955973048975366),(610,15089733908562725388294),(611,2029367051181713702926),(612,3449143),(613,3481969),(614,3514655),(615,3547451),(617,14315123789751604543522),(619,13208337187767973437495),(621,3514641),(623,72544183262030423676649502),(624,1040450825364299978),(625,11585037213481465954335),(626,70370824765462),(627,3449113),(628,3416349),(629,3514653),(630,3383583),(634,576504185093308433),(635,3547423),(636,14794739135668052885538),(637,3187043),(638,13208386729564038815799),(639,3252579),(640,3252597),(641,16712098008),(642,119857236893723),(644,1558295503815794719),(645,70375254458448),(647,1558295504352665629),(649,3547439),(651,576524531696156754),(653,98968060395688),(655,2029367054480517152790),(658,3547447),(660,128653128974364),(662,123155570753564),(664,128650914431082),(666,136355549028382),(670,80273610948638),(671,14647165200672710262850),(673,36574175471427282584936465),(674,1585333595798102089),(675,1288059732078313497),(676,15052993570294320398402),(677,1116991675178483832),(679,10552519480646496935950),(680,16376488109),(681,968387732626915470),(683,184176788381776),(684,1035911486843076656),(685,3481935),(686,3514703),(688,10551803352778528759833),(689,4722762847470307696671),(691,12617969311018801094687),(692,2842967),(693,3449175),(694,1035941169831927838),(695,3514711),(697,986406530122899655),(698,2842911),(700,3514715),(702,284753715308032908034016755737),(704,66526963761232),(706,3023201),(707,14161633480),(709,576519580202524722),(711,134156526633141),(713,70371965747238),(714,3481959),(717,131951059410974),(718,128657893621803),(719,2973999),(721,15975961310910428168206),(726,131957099724843),(727,13824901135),(728,9003105606939157643476),(730,65894057876144377401958422),(731,3449203),(732,131951059484721),(733,576517380843634702),(734,1058460275534078091),(735,1288153193788170294),(736,287236849531992808752303964202),(737,126458467663911),(739,136905506963666),(741,1080949682139963419),(742,16309305557),(744,576493741612023834),(745,133605831123122),(746,129207784521866),(747,4169319985712931749905),(748,1558295504352665631),(749,8634058125577939419334),(750,8590729304),(751,1094495120403939478),(752,70375254450201),(753,2066283061724846432270),(754,4722884429816101527578),(755,1288158150919323754),(756,120410953367702),(764,117657408552975),(775,684627416971264024),(780,132506923622569),(793,216195873938554894),(805,118211594018951),(820,80273610948662),(822,80273610948666),(824,1117012562408628251),(825,549957784193497929607120731413282958934050),(827,981864992377716826),(829,1040455773166624934),(831,1638557),(833,127558852329543),(836,4722911480553876947000),(840,79168729767951),(851,203417369329699),(863,10552519480646496935958),(868,119857304256528),(878,10552573555734373138534),(880,132505379930312),(882,1288149349859319830),(892,1612398074918617126),(905,576527279736946744),(912,1094495120471548102),(913,1008885488952279089),(914,13825712143),(915,1288149354020069398),(916,1777873),(917,120410416431246),(918,1360149212691685393),(919,170977279655950),(920,2941231),(921,576510784042164246),(922,1288079525166702614),(923,94017909022854),(924,1058459725644046478),(925,1085496712611577990),(926,1008859099196284955),(928,1094503917638443206),(929,119311441690777),(930,1035947767907999771),(932,70374046031894),(933,1616822506151526422),(935,3800277004654282457102),(937,1288149350664626198),(938,190229135450194),(939,1288072926217814033),(940,1080943081916342302),(941,1058470171944542346),(942,226507986051152),(943,1288079525166702606),(944,1040450275608486038),(945,972895730972352647),(946,1040455773166624902),(947,977397681265098894),(948,1360143716006101034),(949,1504311682318065695),(950,2482463),(951,29922832695026112912244742),(952,126454374121488),(953,1360145915297792014),(954,8892384605701536342214),(955,118211527385238),(956,8892375605099619737734),(957,1585337444088799309),(958,132506923630800),(959,7490080713748104462364),(960,2951834874649078054929),(961,129206173646957),(962,136905506832562),(963,1121530463808848073),(964,1288061931101593614),(965,3514721),(966,184171016536078),(968,409872650027130902),(969,2842939),(970,3416379),(971,1292565532004139034),(972,1008886590141939808),(973,2810167),(974,1058466323049865370),(975,1040449725382910154),(976,1843400),(977,3481903),(978,123709286916303),(979,193521630584911),(980,576524531696025650),(981,216195873938522129),(982,66526963753040),(983,2351232),(984,1292563883072307222),(985,1117015866715676750),(986,576477796478664718),(987,1085484072322023622),(988,1117015867252219958),(989,2892119),(990,136905573982361),(991,14315123807345938333762),(992,8590729296),(993,132506923581612),(994,18136064257745605194104854),(995,136905506963634),(996,8523368657784717525126),(997,16175079633),(998,3416411),(999,36572035410387666129330190),(1000,968388282987126926),(1001,136905507012824),(1002,6287794585089327899152525958668310),(1003,2951834874649078087697),(1004,136354475286558),(1005,136355549806721),(1006,16174940365),(1007,136354475286582),(1008,936862535235272838),(1009,13208413754460270542886),(1010,6125535308260114531255149096427534),(1011,1053905541636317214),(1012,11437499272096421175334),(1013,1117019166458519654),(1014,3506304),(1015,126454307012635),(1016,576519580135342106),(1017,113812742193233),(1018,1117024662808698958),(1020,16712106089),(1021,576523980329639962),(1022,264949393987766173110248816646),(1023,8523373161384681005198),(1024,1612345298024710199),(1025,3416435),(1026,1360145915297710094),(1027,8264825958692135837751),(1028,8892389113149722820777),(1029,70125667485965818562920584),(1030,1396172513092231190),(1031,132505379938511),(1032,1094495120471548054),(1033,1058466322848465038),(1034,981816606684586011),(1035,13577348635934461796369),(1036,118207567044679),(1037,981870484566302747),(1038,132506923581610),(1039,1040450275608436886),(1040,8634058129426230091926),(1041,123159999938588),(1042,126458870366247),(1043,13651108582383788974135),(1044,1794248),(1045,10268131344),(1046,16174096465),(1047,136904835916001),(1048,3481963),(1049,2974011),(1050,11585073225236054728730),(1051,12765664862997775466522),(1052,3416427),(1053,34760602292582298973306935),(1054,70730683856647637419286732),(1055,1085497268072218825),(1056,127008694198471),(1057,1090003616747233486),(1058,8302003222551797006486),(1059,1013428127551529110),(1060,8929206035155875692742),(1061,1094495120404332698),(1062,3449191),(1063,1040449725315760270),(1064,9187568539678377894089),(1065,963853889651286074),(1066,129207784546474),(1067,14564294856),(1068,15101288648),(1069,1085485721589465289),(1070,118211594494102),(1071,123709622509772),(1072,4169319983513908494353),(1073,118211594518678),(1074,136904298930380),(1076,157232243359761),(1077,133605831172309),(1078,1058466322915647686),(1079,79168461332495),(1080,120410617782426),(1081,12322934001327489499150),(1082,11142887389285801394190),(1083,1558308699096408090),(1084,132506923442376),(1085,127007620407462),(1086,1099011915513651410),(1087,1292566082363932698),(1088,3022976),(1089,136905372786896),(1090,13208386729564038815782),(1091,1058466322848104590),(1092,1932094273424416799),(1093,1040449725517127830),(1094,936862535235461264),(1095,9150593965844059193473),(1096,9150269686874108518416),(1097,1932092074401251350),(1098,70374046031898),(1099,12765583798204147130397),(1100,199018785882147),(1101,2744448),(1102,132506990534801),(1103,132506654998697),(1104,1013394038395584646),(1105,118761685926023),(1106,13825605647),(1108,8486475169637500305608),(1109,10551974491763392094230),(1110,30225580726326077035995175),(1111,6442696720),(1113,136905506783385),(1114,193521630584849),(1115,136904701575337),(1116,62127843434526),(1117,129758144512172),(1118,129758143275051),(1119,8855491076862186496043),(1120,1098940438532644894),(1121,136905573965977),(1122,11437373169657520209951),(1123,986402128183541899),(1124,1040450275608510671),(1125,85222352937094),(1126,16175169737),(1127,1094504467595583690),(1128,932325396946477110),(1129,133605831139541),(1130,936862535571259531),(1131,508960086757089294),(1132,1040451924338548878),(1133,127008761258150),(1134,124806650757288),(1135,8966180598543021719758),(1136,1040450275608019079),(1137,100949475365900790123339790),(1138,132506923507913),(1139,4722911482202137485337),(1140,8855419053355559501905),(1142,8929264583050610270409),(1143,1666466566462398514),(1144,103367400738063698075312153),(1145,1121523315238314134),(1146,8966158070098450620623),(1147,136903762043084),(1148,1121523315976560841),(1149,936828446482432015),(1150,15101247511),(1151,1612416766616059942),(1155,136903896277207),(1156,16376537261),(1157,1044962122311327951),(1158,1058462474557808840),(1159,981870484633411611),(1160,16711876821),(1161,136904835915995),(1163,8929206035155875651785),(1164,576517380843585550),(1165,1058470171206344843),(1168,11275657359),(1169,14564286664),(1170,127006881923177),(1172,1121529913046376658),(1173,9187564043225576104141),(1174,1058460275534569670),(1175,132506923507916),(1177,132506990731433),(1179,1089990971155439762),(1181,7674777890850203615367),(1183,113260167282715),(1184,3383424),(1185,8966090515553747280019),(1186,8966104026902922125513),(1187,16711950553),(1188,16711876789),(1191,16309387445),(1192,2974031),(1193,15101206735),(1195,74962367014719950362837190),(1197,1094503917571096746),(1198,131951865233435),(1199,968387729405624455),(1200,123615100291544634567647238),(1201,122407096840658888262115334),(1202,1094503917571219669),(1203,8670924592677014536362),(1205,10268442678),(1208,1040451924674601159),(1209,968388282986668167),(1210,11437499272096421175318),(1211,136904768684149),(1213,1094503917571063974),(1214,119861130453138),(1215,132506722246868),(1217,224308023312483),(1218,16712098028),(1219,927798153926205494),(1220,1035891143395270710),(1221,136904701575369),(1225,16175161545),(1226,1630362445917470779),(1227,1094503917571219657),(1228,126457662259239),(1230,16175169736),(1231,3039519),(1232,1292596872448065586),(1236,963853886832238615),(1237,15703916587),(1238,1008905284121591904),(1240,85768014356507),(1243,117657945194519),(1245,15099969560),(1246,128657960812568),(1248,1288079525166702609),(1249,132506722099345),(1250,1094495120404390089),(1251,11437373169657520111647),(1255,1117024664687747178),(1258,1117024663614005338),(1263,1612345848116297783),(1265,1914089222441812010),(1267,117570471193471488694116358),(1270,1085496716705767594),(1274,117570471175457090184601610),(1280,960671695881713977011655163933),(1283,1396182408629731369),(1284,767614100285683726121861111835),(1288,7545972555181855351556413193617458),(1290,503637843795665278203456558679590902759458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2e33084b70cb1 0x9ee1c2839304f5 0xc2a1b7c88108ad 0xc6649b84a50632) (w 0x4121b2c3651221 0x1c8c11d40b18162 0x12d435544d18bfa 0x1eca191c4af0646)) (q (w 0x408144d98816 0x2cc195400181ce 0xaa22a0c34309bb 0x1982141c2ab0506) (w 0x163632186b30742 0x1bfc391839b0cb1 0x18dc02e80b08bd7 0x2c631585ef0c12))) (q (q (w 0x152e00484b30a95 0x17e22f7c7890161 0x26da2fcc05d1122 0x1da2f7c1050bde) (w 0x12d43034605804e 0x35408b46278bfa 0x7be0f7897e8c6f 0xff2322c341020d)) (q (w 0xbf423a43fd8716 0x12dc15e46638912 0x1a162598688857b 0x25ca344c28d1309) (w 0x1ffc150469f858e 0x19ec013822f000a 0x167c0c946b58eca 0x35443f46c78842)))) (q (q (q (w 0x32400746d78f12 0x191c06a86b6801f 0x180a064c95d0966 0x1bba373c6070966) (w 0x1b6c2fd86f311c6 0x191c25986428db7 0x1c0648788148deb 0x1c4635984b30d6d)) (q (w 0x8c238bc01f0b61 0x193a118c049009a 0x15d40814447888e 0x2bc349437586ea) (w 0x2bc1da45758c36 0x196430e870303ce 0x45401a471b8d2a 0x2bc0944035819e))) (q (q (w 0x1b2c07386a4819f 0x206c08147238ca6 0x2bc272454f8a9e 0x1f0239fc6950c3a) (w 0x6fc04647478572 0x17c40f385428e9b 0x1934332860b0cc2 0xb7a2a1c6590cba)) (q (w 0x117c22180bf0486 0x254414c424388b6 0xc7618e810285bf 0xdfa22dc1150bf5) (w 0x61421643098612 0x1e4c0fc4185884e 0x1d4617681ad06f2 0x1e3e0ee879b0659))))) (q (q (q (q (w 0x1e4e34c80bd0cb9 0x3b23cdc3670951 0x1eec11940ed84ee 0x1eee15b86b28f67) (w 0x8cc2b389870f25 0xca6119856d0652 0x88c40788d510b5 0x19c1a2837c8adb)) (q (w 0x6ea1bec60b0caa 0xb8414d4793812e 0x15a419642e1914a 0x18c23fbc2ed0a1e) (w 0x206a06bc0d71362 0x5b42e847ff921e 0x20261c888088ba3 0x1c7224ec49d0d25))) (q (q (w 0xd143054815833a 0x106c006481b8cca 0x1f3440181f906f2 0x1d4c17684ef0f2a) (w 0x190431586390ffe 0x1f22006c631035a 0x1d8c3cf82a9009a 0xe942b4850e8837)) (q (w 0xd5c19a456985da 0xa8446d435785f6 0xa861e58229132e 0x18e635883c30d5d) (w 0x1da23e4c9890d35 0x141c0b8485b82da 0x141e02c825a82e3 0x22cc281886506d9)))) (q (q (q (w 0x22344bd4867890a 0x21fe3d282250bb6 0x22064b289970425 0x1b7a446c0e706f1) (w 0xf4c376870908ca 0x174330446587b2 0x23c433246038c06 0x1ba438f86f70c52)) (q (w 0x9ae13585d48dbf 0x10aa374c80f0ee9 0x14c2029c27500a6 0x8542834531896a) (w 0x2484014895e8a0f 0x84a384c67b0eca 0x265c491471f8506 0x8bc151841b07f6))) (q (q (w 0x1ca447a43fb803e 0xfee00f83fb101e 0xb144f6843d02e5 0xebe1d788a8887b) (w 0xdca38fc22f0e3d 0xbc02d43738af2 0x16e05787aa805f 0x2bc2a381e70f61)) (q (w 0x1eae0ce87aa8a8f 0x18da3d8c0af0475 0x1e2427987a30fca 0x1d6e027875a8fcb) (w 0x12c41cc88310481 0x1dec1a485dc8483 0xde2448c7ed0f16 0x15e407084e50116)))))) (q (q (q (q (q (w 0x2f4158408b8fda 0x9642ab829886f3 0x13b43ae455786fe 0x155e2ab80d10206) (w 0x13723aec1e703b5 0x264c43c44dd868a 0x229e466899c90f3 0x24b2009c8790025)) (q (w 0xbac23542c38586 0x16ac25d853f0352 0x112c21b80fd0b52 0xf400d817f02ba) (w 0x22140c98593047a 0x12c42ca84590a26 0x1f4140847d1006 0x15b4307417f8786))) (q (q (w 0x83c2b641a99286 0x10de117841a85d7 0x6a2225c38507f5 0xe441de801f0ec6) (w 0x6a61ac87a1070a 0x2124123822b0ef1 0xd641c281a90f42 0x23b43d0422b8722)) (q (w 0x6a41c2822b06b2 0x8ae18582e68353 0xb9e02f84970ead 0xb942ec83850c35) (w 0x13bc10a87cd0666 0x17c06a87890fae 0x18242f6860b0576 0xd6430b81130236)))) (q (q (q (w 0xc2e30981a90c4a 0xc2c3d08385122d 0xc2e1ac850306b2 0xbe430d87330c15) (w 0x1e943b088c9014e 0x1894259861306b2 0x125e18586290352 0x9be0d4811b04dd)) (q (w 0xb542f682e70c15 0x1fb427b855d04de 0x18a4259835908b2 0x125c30b82ad0616) (w 0x17b2137c1a90c4a 0x16cc22b811b033a 0x9bc31083f51282 0x6a431284b3055a))) (q (q (w 0x1f42137c30b0c52 0x13dc3c487a100b2 0xc2c31484b308b2 0x184c08986090c16) (w 0x9be0d4862504de 0x35413784f50c2d 0x46c30485ed0c16 0xc2c31484b30226)) (q (w 0x6a60d486250c26 0x5210bc42f042d 0x85c256426f92f6 0x85e1d385771062) (w 0x5216ac6890029 0xee400a430b80ae 0x18a42058624874f 0x1a3a22bc4b5096e))))) (q (q (q (q (w 0x196202fc5f300be 0x196224bc6650b02 0x134625b882509a2 0x180c34e844d098d) (w 0x12dc34a44d189a2 0x115c30e44f58d3a 0x1bcc3d585fa88af 0x12dc375453f8cae)) (q (w 0xe1441e456d8de6 0x2f402e85ea8aef 0x160634a88250bfa 0x1a6c345816d0c6d) (w 0x35434845a98be6 0xe641f684e50732 0x16b425b859c87db 0x642191c3230816))) (q (q (w 0x13240a189c702b6 0x167627987a309e2 0x8022d5c3850645 0x130c29c82ef0a1e) (w 0x7d40e2813109f2 0x23142d586f101ce 0x5ac0b3811f014a 0x1e540b686c30e0a)) (q (w 0x13c426484ef0f9a 0x271c0f189bc85df 0x13c426482ef0286 0x1802177c32302da) (w 0x151a287c05d0236 0x16ae06a81e70faa 0x5400183590a05 0x125450a832305de)))) (q (q (q (w 0x3fc27788030296 0x50c26989e70316 0x22b40a4811f02ce 0x26ac0b686c30e0a) (w 0xbbe25b853081ff 0x151a298c40b0e29 0x1a6c089865f1362 0x1a6c0d682ef0dfa)) (q (w 0x13c426485aa8b5b 0x190432f8561015e 0x1b0c382869b0226 0x12bc4de82ef0dfa) (w 0xbbc37e86b10a62 0x178c0ef80fe8a63 0x143c05787e50736 0x190430088bf0cbe))) (q (q (w 0x464089811b0c46 0x1ac436187050d36 0x1bf42988449139e 0x6943fe40ff85de) (w 0x7640a18149035e 0x12cc350450f83b6 0x7fc07945318d3a 0x1ff429c80a101a6)) (q (w 0x47c2f181df09f2 0x5240a1816902da 0x41427784e90736 0x2192069c05d015e) (w 0x54281833b0062 0x132406981d10a1e 0x4141cd84f109ce 0x16e432780af00ba))))))) (q (q (q (q (q (q (w 0x46c30986310bea 0xc8c38881190226 0x47c4d586ad0d46 0xc607f816f02da) (w 0x76c0a5815f0d5d 0x79c08284f10992 0x184c2fa84af00ba 0xc8c08c811b0816)) (q (w 0xc601880ff02da 0xc405789bb0645 0xc607f816d0d16 0xc407f816d0c9d) (w 0x34e17786fc8063 0x1fe43b4873109f9 0x1f7c05e87d881e7 0x16415488a481ff))) (q (q (w 0x74605781a882df 0x46c37a86370dcd 0x1f3c38e41ff8226 0x1b9c0ce805d0c4a) (w 0x44c08d81ff0192 0x1c4429a85310232 0x110c0f7848285df 0xbbc099845d088a)) (q (w 0x138a191c1a10912 0x14d44ea841f1066 0x10bc0af8711139e 0x11c425683c1079a) (w 0x6dc04f8323070a 0xc8e0d080310372 0x91c1e687750e2d 0x12be1c887a102be)))) (q (q (q (w 0x139e3ff87970a9d 0x139c326874f0cb9 0x91c3db816f088e 0x1e840af827b00ce) (w 0x1e4c005809f10c6 0xef422f84af0376 0xe441ca81190236 0x73413083850512)) (q (w 0x6840188323027a 0x65404781b882df 0x219a0b7c16f0816 0x1a2404b809f10c6) (w 0x1f6c0ca81b9036e 0x20a433f8752832b 0x14940ee814110f6 0x107c05e85a709ee))) (q (q (w 0xf041e68003113e 0x11c421788630a36 0x25c0d084ad1212 0x2292130c1b7013e) (w 0x117c3a7880f017e 0x2f416d840f0fd6 0x217422280030906 0x11bc2448213119a)) (q (w 0x1f7c06981a104c2 0xc40ca840b0fb2 0x6dc04f809702de 0x169c16c800284c3) (w 0xf041e6841f07f6 0x20a433f85cd0ffe 0x21ec3f5427b8426 0x1f7c263874f0282))))) (q (q (q (q (w 0x3fc3bb800285b3 0xb2c45282d9014e 0x1dd400f42d985ba 0xa8c26c42db8e42) (w 0x2f43c7837b0432 0xb9416d80030b62 0xf343f584710296 0xb6422f8401048e)) (q (w 0x51c217827b041e 0xa2413081cd095a 0x1f643ef80d30342 0x5bc01881950816) (w 0x52c3a584fc839b 0x236c22f87eb07e6 0x1b7a130c7df05b2 0x8d427885470ad6))) (q (q (w 0xd43a987ff08ae 0x2f413088290cfe 0x51c0a988630006 0x72c003809f0512) (w 0x6e40dd87930276 0x1f640e6801507a2 0x34c0ca840b0fbe 0x27e0d0803102de)) (q (w 0x1ada09dc1190bdd 0x7e20a3c6ab096a 0x144c29284cf1412 0x5be02e86d682a7) (w 0x1de20cac4790029 0x176c2bb8227048e 0xe4c3d08391070a 0xac40af89988373)))) (q (q (q (w 0x46c4528653015e 0x6e408c86170d1e 0x270a0dcc7cb0062 0x166431384fd07e6) (w 0x52c3a7815300ba 0x22220ddc7df035a 0x72e271853305da 0x20a40e6c80f02a1)) (q (w 0x1c240014227870e 0x6b411383df0396 0x82a0e5c40b0fbe 0x11ac1ea823d0502) (w 0xf9c20f842308ce 0x16642d385c509fa 0x6ec0a980bd0172 0x72c3f5814b0786))) (q (q (w 0x136420587df035a 0xc423183d1028e 0x6e420587d901a6 0x203c255845c82a7) (w 0x84a0ddc5d308e6 0x11d42218317039a 0x203c22e41cb895a 0xf340e584ab0642)) (q (w 0x27c0a980150376 0x72a0a9c1b909b2 0x6ea0e5c9330956 0x320ddc1cb079a) (w 0x51c07f83df0fee 0xc10a867f1052 0x227c48583eb0596 0x3620587df0806)))))) (q (q (q (q (q (w 0x270c313805d0fb1 0x21340c984fd07e6 0x107c2d385a10a26 0x343f5814b0786) (w 0x102c3ef80d3085e 0x54c0dd83d1002a 0xc404f81b909b2 0x1bc3ec400d914e)) (q (w 0x135c41683aa828f 0x15741ef83b90006 0x1434288825f109a 0xc40a381930d8e) (w 0x10bc069800d013e 0x102c3ef814b114e 0x10820a9c3db079a 0x3fc15841b985be))) (q (q (w 0x21ec4e281410006 0xf7c33187d90426 0xc40a381b904be 0x10bc069800d013e) (w 0x227c15688a70886 0x54e20581530fd6 0x6ee14783870485 0xf0c0c9859f083d)) (q (w 0x6ec1ef41cb8296 0xab420581b904be 0x1fac201889f07d6 0x541e881470396) (w 0xc4453842f02a6 0x102c3ef80d3001a 0xf4401687ea82a7 0xc43ef84630396)))) (q (q (q (w 0x6ee0a9840b01a6 0x21ec0a083790fb1 0x7364e280030fbe 0x1fac0a5878d0755) (w 0x544e28003039a 0xf7c41487df0376 0xc415681b904be 0x93420580d3001a)) (q (w 0x6e412f83df1052 0x34c0068031055a 0x3fc19641b98816 0x223c245847705ca) (w 0x86426b83f308c2 0x21341ef83b90006 0x54286825f0ad6 0x52c0e581930d8e))) (q (q (w 0x27c01883cd0fd6 0x54c3ef80d3001a 0x54207fc1b90816 0xfc20a8c0ff0372) (w 0x5042ae829d042a 0x97c21086c70b4a 0x54c41483de82a7 0x34018846307a2)) (q (w 0x3fc0a8840b01a6 0x5414481e481ff 0x3fe04f815101fe 0x51c07f842f114d) (w 0x73a07fc00d0816 0x7c23a83070126 0x27c24583850722 0x51e07f800d051e))))) (q (q (q (q (w 0x51c46e84ab08e5 0x51e04f88a7088a 0x85c21985ad0c45 0x3420584491362) (w 0x186c0f3883a82a3 0x1a4c37886f70dde 0x546217840b02a2 0x1a2c35785af0395)) (q (w 0x57c08c81510d62 0xc41c283950956 0x3fc217800d051e 0x3fa006c147002a) (w 0x36006845d077a 0x34144839103dd 0x97407e400d81fe 0x4fc26189950846))) (q (q (w 0x3f60d5814b0292 0x18cc2dc81ad09cd 0x3fe00680310ffe 0x51e35984b70d55) (w 0x54632184b70c75 0x2600484b71359 0x63c074819d0899 0x54e00680310326)) (q (w 0x46c373816f0a69 0x57e00687db0062 0x12dc301416f8dea 0x63e1a5805d0bfa) (w 0xf0c2e0847b01e5 0x1bec25b870e81e7 0x19742cd80f28357 0xac2079c00d0062)))) (q (q (q (w 0x43c0c784d10392 0x6e6006834b0062 0x5442b080d50f2d 0xd2c01880af0372) (w 0x51c00a81ad07a2 0x1e5c3c441b9801a 0x4540a8818f01aa 0xc40dc84570216)) (q (w 0x51c00a81ad0696 0x159c00141b9801a 0x12842b5833b06be 0x84c20f84050b42) (w 0xf3421782e5062e 0x12143c286890782 0xd2c0dc87c7130a 0x27e006809f0062))) (q (q (w 0x91c2ed88a501fd 0xe541c28393049a 0x3fe1b484a90236 0x3fc327898b01e5) (w 0x543d083690236 0x197a04fc09f011e 0x46c300819d00b6 0x188c00687150062)) (q (w 0x16e04f80d30232 0x1a742f9819d0b51 0x44c317409f801a 0x3427a811b013e) (w 0x16e02d864d00b6 0x14d4388803103fd 0x27e02d800d0fb6 0x1740a9876d10d1)))))))) (q (q (q (q (q (q (q (w 0xbbc0f6811b0dce 0x14d4388803107b6 0x34e02d800d0fb6 0x4fc2118055083d) (w 0x13bc269883909f6 0x21a40fd86810e0e 0x1b9c2e586f5033a 0x273c018811b0226)) (q (w 0x1f6c29a81550e22 0x34c0be805b001a 0x154089816e80ab 0x3438887db013e) (w 0x122c2c7405580b6 0x64c27d80fc813f 0x4c426981e70bc6 0x1c7431288390f46))) (q (q (w 0x13cc34087070d8a 0x7ec0cc819d09de 0x32402e811710d2 0x1b9c37a853502be) (w 0x5d408c811b0226 0x14c43ed80310a96 0x27c02d8711139e 0x15602a800d002a)) (q (w 0x21a4069c11b0dcd 0x3240fc8533099a 0x1c440d687db0062 0x3402d853100aa) (w 0x44c006805b0a6a 0x36006805b0fb6 0xc60a181e303b5 0x7d400a81c51429)))) (q (q (q (w 0x1f940b3804703b2 0x1e5440184c901aa 0x13bc27886130c42 0xe6c1d681430296) (w 0x19c02e819d00da 0x182430586250006 0x187c0d4860d0bda 0x3420c86110c2a)) (q (w 0x102c089811b092a 0x284178809080ab 0x17142d181490986 0x3420c8a150262) (w 0x119c4cf856080b7 0x6b41ec83d30cb6 0x50c397803080db 0x81c12d86508063))) (q (q (w 0xc6018805b0406 0x229402284310425 0x47c0b2816b0062 0x1b40d683db092a) (w 0xc60068047002a 0x50c29785b71429 0x1eac28f81f90c92 0x7f40fd806d0062)) (q (w 0x6741ed84950832 0x340238015035a 0x59c0ef8a148063 0x1741ce859d1006) (w 0x2c431584ef0f56 0x3420c862d0c7a 0x1160d680670006 0x13ac2b782d70145))))) (q (q (q (q (w 0x14cc08e81430292 0xc01888350f8a 0x11c00a806d035a 0xe1432b4031801a) (w 0x11401880dd01aa 0x102c089811b092a 0x11c00a83db00aa 0xc60338365001a)) (q (w 0xe1438088770d51 0x17409d84ef0f9a 0x46c01886310c9e 0x3402380150226) (w 0x77c50840318006 0x13fc28081ad1006 0x12e435984ef036a 0x1162c686430cc2))) (q (q (w 0xe142fd82ed0f21 0x11401885f5115e 0xec420c800300ce 0x102c089811b092a) (w 0x11c00a83db00aa 0x20bc2544031801a 0x1562018c03106b6 0x1d4429f40458b72)) (q (w 0xc033842902ca 0x84c25288510956 0x1754135825910ca 0xefc3ad891b0a0a) (w 0x541b280450226 0x102c006808f079e 0x1b7202dc0310236 0x24627b85a30296)))) (q (q (q (w 0x15c42e283130651 0x6b400182ed0122 0x8da051c8a5008a 0x212411584a9000e) (w 0x1b6c36540b186b6 0x2c404880a30abe 0xd9402281130a0a 0x102c018808f002a)) (q (w 0xe1408d805b114a 0x9643c184528063 0x175c430829105c2 0x341e7875b0d1e) (w 0x67431b816501aa 0x1a64345864d0be6 0x28417984c080b7 0x24606a80a90362))) (q (q (w 0x2860fd81a703e9 0x51402d80910d25 0x59c34b868d07b6 0x644345863702d6) (w 0x193443785f3033a 0xeec34c405b802a 0x23c00a80a100b6 0x1e5426587a30ab6)) (q (w 0x35427784f109e6 0x1934437868b0f12 0x46c018869d0c5e 0xc602a840b0226) (w 0xbdc3d881e71029 0x14c406486e7015e 0x3408d81130026 0x16e075853480ab)))))) (q (q (q (q (q (w 0x3ac047c4b30c49 0x3402d80550c52 0x4cc41f40918062 0x253c1c887a1079e) (w 0x12cc31287c30872 0x3409e80310c52 0x2c6009800c8147 0x285206ec8df0029)) (q (w 0x7e40b3806d0a8e 0xe8427787951006 0x6b408986f50192 0x14d41e580af002a) (w 0x52c24c8711082e 0x2c429880a30286 0x6f40488141023a 0x1b600680310832))) (q (q (w 0x24646f811b10fd 0x1e8c28488bd0325 0x27042d184f30af6 0x14d400686e700ba) (w 0x46c29884990296 0xe4438885050122 0x1e841ca83930926 0x152c220838513aa)) (q (w 0x4c018800d00da 0x10243d0406d801a 0x50402a409187de 0x156006803100b6) (w 0x8bc3fa800f0f01 0xec40488079042a 0xc4036805b0c32 0xbb41ba400f801a)))) (q (q (q (w 0x541c289d501ce 0xcb4172887c8123 0x25ec45d8215003a 0x3c00180910796) (w 0x414278856b00aa 0x18643888139015e 0xc4036805b00ba 0x23c314400f801a)) (q (w 0x7400780d2803b 0x3403686190a62 0x12f438e400f8062 0x2bc082819d09e2) (w 0x1b9c29a805d0f62 0x14c424c814b0236 0x2022007c00f0062 0x3c00e40558422))) (q (q (w 0x34018806d00aa 0x15a42b6400f8232 0x2f43448829002a 0x51c1a5815106ce) (w 0xd8c001840b09ea 0x42c007833b06d6 0x84c2088008803b 0xf0421488550882)) (q (w 0x200c0fc846702ca 0x5427781ad0f2a 0x140c24680d50f12 0xd2c0c781511292) (w 0x3400784f5028e 0x11ec254810b022a 0x76205801d094a 0x109c35f83c11341))))) (q (q (q (q (w 0x11ec33f8829050a 0x6b4106843f094a 0x340238015028e 0x7422b834b015e) (w 0xc6007840b09ea 0x123424885510011 0x12a401884050426 0x3c205800d116e)) (q (w 0xbb41c7856c8063 0x11a417283330006 0x8540a88057002a 0xf8c1f285610782) (w 0x14742ca84cd1006 0x340ee85210a46 0x115c1a580af028e 0xc40d5814b003a))) (q (q (w 0x102c252847b09ea 0x6b425483f3001e 0x51c2528485002a 0xc6007840b09ea) (w 0x94c3a788fb09a1 0x10a449181650306 0x2bc1ed83cf030a 0x110422b84f50696)) (q (w 0x1560078009001a 0x43c02bc38f0dc9 0x171427b856102a2 0x6ac01683c108ce) (w 0x121400a81ad00aa 0x1544394847b093e 0x51c018800d0012 0x115c27a834b015e)))) (q (q (q (w 0x215a004c00f003a 0x128c2568251087e 0x14c00f402d891e 0x109c21583cf02e6) (w 0x23dc4918829087e 0x128c1b68251080e 0x19fa02ac7290272 0x7740a881410312)) (q (w 0x171427b85250ac2 0x6b41e083cf08ce 0x121425580151176 0x51c02a847b093e) (w 0x115c27a834b015e 0xb40048139003a 0x102c0068031001e 0x2405887da8013))) (q (q (w 0x7444d44009801e 0x3e00487ae801b 0xe6200ec00908b1 0xe4c2bb402d8012) (w 0x15600488948063 0x8fa02dc00906dd 0x2413f81ad0316 0x241a885dc80db)) (q (w 0x24612a8664811f 0x52051c2ff0029 0xf2c00a40b188ea 0x34e23183d08193) (w 0x41a075c46d0029 0x121400a40f38012 0x3fe17d801481fb 0x52083c2fd0029))))))) (q (q (q (q (q (q (w 0xc0c00a4117860a 0x4ce00484548263 0x5209cc00906ed 0x212c00a413b890e) (w 0x51623183ce827b 0x520a3c0090bb9 0x241da415190d6 0x57e00483b682a7)) (q (w 0x21220b7c0090ac5 0x234c00a417388c6 0x60e3a0801482eb 0xf820c2c0091281) (w 0x2407c41898012 0x63e004847c81f3 0x12c20ccc0090fd9 0x173400a41ab8012))) (q (q (w 0x6d600484e48363 0x520dcc8cf0029 0x16c400a41bb8e42 0x7264ab8014837b) (w 0x520e5c3150029 0x107400a41cd928a 0x746004850a839f 0x145a041c0090105)) (q (w 0x1f1c00a41d98012 0x3d607a801483bf 0xe8a0f1c0090f81 0xc7c00a41e58012) (w 0x7be2ef801483db 0x520fac0090b15 0x11c00a41f98a06 0x3ee00480fa808f)))) (q (q (q (w 0x164a0ffc95b0029 0x24192420b8012 0x85e00485ba8423 0x1202113c0090e91) (w 0x242f0422b8012 0x8de00485e4846b 0x1c4a0b1c46302c5 0x24228423f8012)) (q (w 0x91e00487328487 0x5204ec09d0029 0x2448c401f803e 0x94e1d4801484a3) (w 0x16d20a6c0090299 0x243bd42558012 0x97600487fa84b7 0x52130c00910e9))) (q (q (w 0x1f4c00a426b8b8e 0xa06231884284f7 0x9fa13ec00904f9 0x24040427f8012) (w 0x1f6004807c8103 0x3ba012c0250029 0x2432240ef8012 0xa4600487b48513)) (q (w 0xc62158c0090679 0x243d442cb88c6 0xb6e23183fc85b3 0xc2216ec9290029) (w 0x2418e42df88c6 0x55e0ab801485c3 0x1fc2177c00906f9 0x2447342f18012))))) (q (q (q (q (w 0xbde004871a85e7 0x5217dc009094d 0x2439f40ed81da 0xa86150801485fb) (w 0x174217fc8670029 0x220400a43038012 0xc260048746860b 0x2242189c46308c9)) (q (w 0x204400a43158012 0xc761ab80148633 0x155a120c0090481 0x24045431f8012) (w 0x5fe004817e8117 0x226a190c44b0029 0x241f643238012 0x5604f80148013))) (q (q (w 0x27e0d583c313c5 0x20e35880830d5d 0x198432c87590265 0x197c3f389948357) (w 0x225c32343258cba 0x46400643298e06 0xcf61fa8884801b 0x1a2a1a5c0590fe5)) (q (w 0xd4635886af09fa 0xbc21abc10f0c5d 0xcec0a34365835a 0xda61ac869506cf) (w 0x6642b788fd0749 0xda4001833b0d26 0x1a541c283670d2a 0x15ac07c436986ce)))) (q (q (q (w 0x20da1b6c3a506d7 0x684058403d807a 0x29c3b080668163 0xdd61a0814686df) (w 0x229a1bbc05d042d 0xca437b4379888a 0xdf615681e28653 0x19321c9c57f0271)) (q (w 0xe66345869305f6 0xa421cdc0c30f31 0x25c0f7406d80da 0x25e0e783a7013a) (w 0x2c204ec3850d29 0x29c2f440b188f6 0x28c068864d0202 0x1a54079858909ee))) (q (q (w 0x18ba080c33b084a 0x19341d081cf871e 0x1a2c08081ef014e 0x1a54079858909ee) (w 0x1932080c33b084a 0x34402882ad03ca 0x21641e686950f3a 0x25c05181cd1192)) (q (w 0x40418c80a701ea 0xe143be83b280a3 0x18bc1d084ed0afe 0x19a4076868b0c9a) (w 0xc6405380f5012a 0x3241d782490d1e 0x28c0808051012e 0x1942628348812b)))))) (q (q (q (q (q (w 0xa7407982af00d6 0x13b42ad857f052e 0x199c34b812909e6 0x1a3c05382150d1a) (w 0x21412c80510376 0x4ac32680c10c22 0x25409e8277012e 0x27408080f50632)) (q (w 0x216114882880a3 0x4040dd8097079a 0xadc0f1405180a2 0xc14486a0812b) (w 0x3b60cc878b00a2 0x20a407e88e50f0d 0x27404a869d01da 0x27615681d0812b))) (q (q (w 0x662076c5b701f1 0x6741bb40f59126 0x4f64a982a88203 0x195c0a683950a09) (w 0xbac13687b6829b 0x1cc16382a48377 0x8a602e802c83cb 0x1802124c00f0dc9)) (q (w 0x9b62f985ff09fa 0x8c015837b0555 0x8ea015c099018e 0xac4be40c7833a) (w 0x55c209402b8132 0x84c0198257103a 0x32c0958135026e 0xd3c49680c5024e)))) (q (q (q (w 0x264163869f086e 0xac07f8331065e 0x104c14f880a8067 0x4ac39d842d10aa) (w 0x1132065c1270196 0x166a09ac1910266 0x16cc2898135005a 0x10ac2178185003a)) (q (w 0x1bcc2e180c6826b 0x4d2063c6570bf6 0x6ec02582a3055a 0x16407f80cb04ea) (w 0x4d6064849a8197 0x1cdc13a824f12cd 0x29c06580770fc2 0x4d401980ff0132))) (q (q (w 0xac19783310186 0x84c126827a8197 0x1cdc13a842b0516 0x32c07f80770fc2) (w 0x30c0198331065e 0x91c33640778056 0xaac13a853d0cee 0x26405380c300ee)) (q (w 0x31a03bc02b0662 0x9ec2a18045048e 0xa41378033014e 0xa0c109824d101e) (w 0x1d8c07f83310046 0xcbc04c8077018a 0xc5c0b940298056 0xcbc19880290067))))) (q (q (q (q (w 0x166c0d540298056 0x160c27b84cb020a 0x5042f581390b12 0x514215887b085e) (w 0x9c4027804b0462 0x21b4156881300b2 0x49c095842c808b 0x8c3db82c7008a)) (q (w 0xbe4409827110da 0x26405380290146 0x14f2014c02b0662 0x29c02c8023020a) (w 0x66426682ab0132 0x12a2022c02b0662 0x205c02d866507e6 0x19843ac859b0cba))) (q (q (w 0x181a03bc5f10cb2 0xcf41f981d912ee 0x404300826d0786 0x30e0a580f9109a) (w 0x17fa063c6030209 0x21bc01640cb8452 0x1dc06380cb0186 0x6140cc85b3099a)) (q (w 0x11400281e50eca 0xcbc17280a70f6e 0x28c06982f90662 0x1161bd80290056) (w 0x195c17287550555 0x11419881990af2 0x166c10b40778056 0x26403b805900ea)))) (q (q (q (w 0x14f203ac64d0cba 0x3fc0dd880f0ec6 0xcbc04c80750066 0x1d6022802b0662) (w 0x213c12c83730331 0x64203bc65705ca 0x16a061c14104fa 0x166c06183ef07e6)) (q (w 0xb1c330807700b2 0xab402280ff101e 0x1d4198832f0836 0xcc419780330056) (w 0x922019c0450056 0x29c0da87ff0212 0x140628033008a 0x1641b040758132))) (q (q (w 0x11419880a7005a 0xac03a80330052 0x8c45080c48053 0x161a011c0990052) (w 0x8c15482ab0592 0x8e014802b0662 0x8c00281190189 0x1ada011c0290132)) (q (w 0x52c0c040298652 0x92432e864d0c9e 0x1ada015c0f90992 0x1414940338fc6) (w 0x11340c3872c808b 0x12ec0fd8a0080eb 0x6b406d80d903ea 0x1de0a1814906ca))))))))) (q (q (q (q (q (q (q (q (w 0xbf204cc0b30eb9 0x43c08a863b01aa 0xfcc1f7865c8167 0x8fc0a0821507ba) (w 0x182c0f3809909ba 0x6642b7801d0a4a 0x30e24a86551036 0xb5a062c32303ed)) (q (w 0x1f2063c6bb017a 0x82410280cb82da 0x8c3b040d98d46 0x49e47b81099192) (w 0x4de1038209104d 0x55e10382051119 0x312076c0ed026d 0x1a8a062c2050406))) (q (q (w 0x80c40040ed81da 0x31432841378412 0x4240e586b4818b 0x9140e641738192) (w 0x15e40ab86bd1052 0x5cc36081370b2e 0x3b41b586c3018e 0x31435c865101b2)) (q (w 0xb0c42f40c58d46 0x3664658870818f 0x422062c0c50d19 0xd4c3b340ed89c2) (w 0x7b209bc22f0212 0x6c20abc0c9000e 0x58422e41738192 0xa8410981c905a6)))) (q (q (q (w 0x60c0ab8173060e 0x3241858005000e 0x7c0de4007826a 0x32442081b10956) (w 0x8944864135800e 0x4d41c881b901ba 0x3940814007800e 0x2a4056406580ca)) (q (w 0x2fc22e40a9818a 0x2fe05781b4815b 0x3762fb81150c2d 0x7744e380390e99) (w 0x13dc29283c9075a 0x5bc00140e5818a 0x207a09ac215045e 0x6e20abc213060a))) (q (q (w 0x5d40ab843f050a 0x3fc19a40c98192 0x15401f89f482af 0x6c10f4161818a) (w 0x3d419f803901c2 0xbb41b6802d036a 0xacc110401b818a 0x2e414c829d097e)) (q (w 0x3140cc802d0aba 0x5be16385bc81eb 0x6d20b9c925047d 0xa540e84183817a) (w 0x141c43641878562 0xabc0f141ab910e 0x314017807e8363 0x13b42bf80f2805f))))) (q (q (q (q (w 0x3ce06287fc80ff 0x13120dcc0c50985 0x3143df41bb818a 0x7260628548837b) (w 0x12fa0e5c0c50975 0x3144b141cd818a 0x796062896083b3 0x27d201bc0c5006d)) (q (w 0x31405241ed818a 0x80e06289e6814b 0xc3a046c0c50119 0x3140774205818a) (w 0x81e062831481df 0x1da0bfc0c502fd 0xe2c3a14077818a 0x6240588152818b))) (q (q (w 0x11600580448163 0x26e02c80730135 0x17ca0c4c2730e55 0x82634e8695116a) (w 0x8c2b987770549 0x196210fc37f062e 0x2f433242218b02 0xcb425087b90682)) (q (w 0xc10a82390466 0xa8c3bb82308453 0x15cc46382730046 0x1d4074423185f2) (w 0x1d6039809b0b36 0x26e139823106fd 0x203c3db823908bd 0x74289826100ea)))) (q (q (q (w 0x26c4638059000a 0x1d6139837f062e 0xb7c03a89710049 0xdfc18b809b0016) (w 0x52c46b402584e6 0x193433085f10cba 0x165c2b7822880eb 0x52c3db821507ce)) (q (w 0x193432c865d00ea 0x1ee43d9828880eb 0x85411c84a10d42 0xc40787b70356) (w 0x3ac146824b00ea 0x10ac0ff804f0782 0xb9418b80250096 0x26c00582df06fe))) (q (q (w 0x231c02c8073070a 0xe4a074c00504e6 0x6ac1d682ad09da 0x6742c281328453) (w 0x17cc34e82090582 0x10bc00180e90452 0x3ac146824b00ea 0x10ac0ff804f0782)) (q (w 0xb9418b80250096 0x26c00582df06fe 0x231c02c8073070a 0x6aa074c00504e6) (w 0x3a434a8221101e 0x3ac146824b00ea 0x13c21581ff0782 0xb7c1728317004a)))))) (q (q (q (q (q (w 0xe1404d800306fe 0x231c02c80730096 0x16139800b000a 0x1600280490311) (w 0x21bc30083650be9 0x664266810310d2 0x1a1440c87e28017 0x10ec029843c804b)) (q (w 0x4444524049858a 0x1b640f386168097 0x14e15b831e809f 0x18d2039c17f013d) (w 0x3840dd40758216 0x2a401681b500d6 0x1943338697040e 0x51a04dc199099a))) (q (q (w 0x7b4054c1bd068e 0x3a60cc84cd00ca 0x1982075c0c10735 0x8fc34283f31386) (w 0xfcc341829a8223 0x16e0cc805b0aba 0x134a099c1a90c39 0x5ac23381cb07b2)) (q (w 0x1dbc08f81ad02ce 0x6260e6854c82d7 0x52c01280a703b5 0x6a616382a6804b) (w 0xcca0d5c505046d 0x8e42382230046 0x6f630983650c45 0xd9432f80af00d9)))) (q (q (q (w 0x2fc327406d837a 0x7e2036c1bd00da 0x11432040bf86c6 0x29c06083a10022) (w 0xb9419a80119146 0x133435881ad05b2 0x1ef423d80bf0332 0x11632f869b06c6)) (q (w 0x7f40f68a0709a5 0x9fc11b80a10076 0x6b4455878901aa 0x1c1433e86b10a52) (w 0x149427b865f0d36 0x11438c801d099e 0x2fe17282d88143 0x133404b81150bcd))) (q (q (w 0x3061e680a10332 0x15fc123825b01d1 0x4418c41bd830a 0x1b4c0de86f10146) (w 0x51c19d834d0212 0x1c1433e8199099a 0x11438c865f0d36 0x4635880c10142)) (q (w 0x197c00881830dc5 0x35429440118d36 0x46358865f0022 0x8fa022c1bb0409) (w 0x79c0e880a1905a 0x2bc03f81048183 0xcec14180590cbe 0x1a6c084822f024e))))) (q (q (q (q (w 0x197a03fc0110c46 0x4431186b10102 0x772040c6f10d36 0x25c32f81ad015e) (w 0x20400e85250d62 0x1fc1e6870d0296 0x1fe00886230d36 0x4403f8279028d)) (q (w 0x33c32f407f8762 0x188c34d8199099a 0x1fe03f86d30022 0x188c03f808f0e31) (w 0x3840da40118022 0xfc020807c8103 0x23e0ad818c8083 0xb2067c91304f5))) (q (q (w 0x51c37540e1830e 0x51c366418386da 0x1fe03f86fc830f 0x6020c6c73d0dd5) (w 0x2ec0dd4181817a 0x6c1158205016e 0xafc0e840b7828e 0x47c08e81928177)) (q (w 0x2dc01e82fa8327 0x15e434a868b093a 0x63c40186a70332 0x6c0c6403d85da) (w 0x1a9c01e80bd0792 0x63c26688030626 0x6e00182ed0332 0x153a01ec10b0c5d)))) (q (q (q (w 0x1d640f140b780b2 0x2f404a868e837b 0xf1c0dd859083fb 0x18bc077869283ff) (w 0x88634b86670d16 0x151407442298d2a 0x96c35686b70d16 0xb9a074c1990f16)) (q (w 0x3a435542318676 0x8ce073805481d3 0x29c05e80c90005 0x6cc01b85188473) (w 0x496092867a8367 0x8ee0e080890365 0x31e084822f018d 0x74427b855d0461))) (q (q (w 0xa118c01d0332 0xb34151424586ea 0xae41184225844a 0x9261b381088463) (w 0x92e02a80d51045 0xa126c0b90209 0x924122424f83de 0x4140258242848b)) (q (w 0x94a025c199099a 0x4161c08383084a 0x39c10186ed09a5 0x9863d3868e84af) (w 0x93a136c38f0fdd 0x1a52127c0a7017a 0x1f44109426f872a 0x88c3704273858e))))))) (q (q (q (q (q (q (w 0xf340ba880f0dd2 0x9d601187a082eb 0x88c49781570425 0x1260ba85530092) (w 0x9ca0abc2890d29 0x2bc39c8621063a 0x88e05386990bfe 0x14e38e80530e05)) (q (w 0xa13bc7bb0d49 0x1ac12642118422 0x93613b81e280d7 0x86405e82050655) (w 0x1ac0dd801f0006 0x15bc045825b00ca 0x66412f857f099a 0x1a9434586b1030a))) (q (q (w 0x866356866b0d5e 0x94a067c907019d 0x836106820f06be 0x1ffa125c24b0d55) (w 0x34025425f8226 0x66426685be8097 0x12e025868f0d16 0x1e439a86c90ea5)) (q (w 0x9560cc84cd04aa 0x1ac040825b0089 0x1ab433586a901c2 0x1c8c01c857f099a) (w 0x6140cc8255031a 0xc05e802d036a 0x17a022c04b003e 0x26c17d8611022a)))) (q (q (q (w 0x1a54349868f0d16 0x11602580450137 0x23a41b1876b066d 0x157411986eb0aea) (w 0x38620580a70332 0x19bc30b80ef00e9 0x38436586cf0d9a 0x95405e80af0006)) (q (w 0x45430940758096 0x6ec2fa820701c3 0x19ac35680810eae 0x81e0cc84cd00ca) (w 0x238401a80930595 0xcec47988b7066a 0x2bc0a380030c26 0x1ac10380a7017a))) (q (q (w 0x1d435586a90d4a 0x1140cc84cd0096 0x6642668726806b 0x4b41b2867280eb) (w 0x1b3c36680ef0402 0x6e429b82330db2 0x47c0bc803b03da 0x39c17d827f046e)) (q (w 0x6b407c85b707b6 0x116a01dc0b9016a 0x1bac36585750462 0x1d405e80030076) (w 0xee01a80450096 0x3a404081cb0151 0x151412d806b00ca 0x1adc35586a90d4a))))) (q (q (q (q (w 0xd401d86ad0cd6 0x6140cc857f099a 0x220c18d40358096 0xd404d403b855a) (w 0x12c12540358096 0x1e9c0cf4045806a 0x20143b9814302fa 0x145407a826703ea)) (q (w 0x79410180e30aaa 0x1bc0c980550362 0x74118857f0a26 0xdc41ed81ad030a) (w 0x19605c80b5017a 0x29c04280c5066d 0x2f400180650c26 0x89c0578035008a))) (q (q (w 0x59c01b8672808b 0x133413f810306ca 0x132450385b70332 0x24fa032c1ad01f2) (w 0x2bc30b80650216 0x1b3c36c83db016a 0x196022866f0d4a 0x54c49f810b009d)) (q (w 0x1a940d68065036a 0x34402a404f808a 0xc027803503de 0xcec0c380a7017a) (w 0x29c05e80030632 0x19601a804f0096 0xe24129406b844e 0x28c0a388710676)))) (q (q (q (w 0x34449f83750006 0x1ac36c86cd036a 0xd4025804f00ca 0x1ef44778334809f) (w 0x2bc001861706c6 0x1a940d680a7017a 0x6d4392893e80cb 0x16dc0228065005a)) (q (w 0xa022c04f01f2 0x13c01a80bd019e 0x1ae037802d008a 0xc30b83630631) (w 0x1be05380bd015e 0x1bc01687250485 0xd4027804500d6 0xfe43c48356806b))) (q (q (w 0x133434782310be6 0x4542f940458332 0xc03387ad0572 0x12c34a868b008a) (w 0x11601a86a10d1e 0xb41d0835700bd 0x1a2c0cc84cd008a 0xec0f14045806a)) (q (w 0xd40258695008a 0x44c0a3818c806b 0x66426681030a9e 0xcec053839f00b2) (w 0xd405e80030212 0x11609581248077 0x9c069827101d9 0xec0028301008a)))))) (q (q (q (q (q (w 0x29c05e8003073e 0x2740c6403b806a 0x8bc09b833b0552 0xd040c140458212) (w 0x97c00181b5031a 0x6d402c8671008a 0x12e01d8035005a 0x17f406982d102c5)) (q (w 0x17440981370552 0x13e016822f00b2 0x17e016834b03a1 0x424117833b009e) (w 0x4d402f404f806a 0x35429682f680d7 0x17e2037c6ab035a 0x1ba03ac11b0232))) (q (q (w 0xec02581b5070a 0x71429581e880df 0x1a1c0fa808f006e 0x6b44ba80df02da) (w 0xc1eb83410686 0x221c008806b0762 0x1324289805901a2 0x3e400e802d036a)) (q (w 0xec025804f006a 0x1d7c309404b80de 0xe7c1b180590aea 0x2f405780030212) (w 0xaf4102404f814e 0x641ff81e50de6 0x1aa433a833b0302 0x44c00d8183031a)))) (q (q (q (w 0x16402280030626 0x13c01681b50ea6 0x61401a828f07b6 0x16dc2648199099a) (w 0x1c7a037c04b01f2 0x17f2040c10906aa 0x21602c805d11b2 0x44c047c11b0011)) (q (w 0x149c0f440938076 0x4740ac81c50396 0x25d406f818103ea 0x20ac429409b835a) (w 0xd0c034805d0136 0x24c03f808500d6 0x34c47c80810006 0x16401c80d1110e))) (q (q (w 0x1bc01d802d036a 0x12c24a80f90992 0x46400d403b806a 0x1e2401e401b8d26) (w 0xdbc08c8156807b 0x42400181850afe 0xec350803506d2 0xac410a805e8097)) (q (w 0xe5434a87b900bf 0x1a2c02583a10c5e 0x4240018199099a 0x12e01d803506d2) (w 0x164437848d04d1 0x1294085862f0f12 0xa3c1ed836f0036 0x4240cc84cd0d16))))) (q (q (q (q (w 0xec1b4804b006a 0x18441a1805e8037 0x18bc1ca86950216 0x664266801b0742) (w 0x1a2c1b481090006 0x25aa00dc0350076 0xc03386a106ea 0x1a6c02c80008077)) (q (w 0x144064839f0d26 0xd41ed80a70076 0x9ba000c68b0036 0x6d406a862f06ea) (w 0xee350868b0006 0x144025c2470d25 0x1a2c00d80010076 0x133401e868a8003))) (q (q (w 0x4ec461403b8332 0x164134886e807b 0x401e803b00bf 0xee03380350036) (w 0x46434a810b0441 0x17ca01dc0670076 0x1a7417088d10582 0x24ac02c81310d2a)) (q (w 0x222c19d835b093a 0x4240288127073e 0x6c01a80a70076 0xe3431740018002) (w 0x6d402f80d5041e 0x43458035005a 0x6000868b0096 0x181c1e0815104d1)))) (q (q (q (w 0x440b6824500fa 0x344131888704b2 0xeb41e4805900ba 0xc00d8001006a) (w 0xdd435b403b801e 0x32a01dc0030076 0x9642c886fd027e 0x34413181e5110e)) (q (w 0xeb41e4805900d2 0xd41ed800f0cf2 0xec001801b0002 0x1d409a813c8097) (w 0x401a83ad00b2 0x1aaa007c00f0006 0x3e01d800f0096 0x1c0c07588070161))) (q (q (w 0x41400280010492 0x222c05381090676 0x3c01a801b0146 0xd41a0806a801f) (w 0x12e000803b817a 0x79c09a814102e5 0x43430d83450132 0x3e40da84c90ffe)) (q (w 0x91c37b804b0dd6 0xc05e800f006a 0xec001404b8002 0xee02586b70002) (w 0x2640e180190119 0x184c116815f05e6 0x132401c80d7021a 0x1aac07c802d036a)))))))) (q (q (q (q (q (q (w 0x12c35b86a90076 0x400d8003017a 0x10d40134019801e 0x96402682fb0cee) (w 0x443cf80590262 0x8e4156839f1116 0x1ac0e88839014e 0x3c000801b031e)) (q (w 0xd400c81090676 0xd7417d86ea804f 0x2bc1cf813300b2 0x11201dc109014e) (w 0xec01681b500b2 0x3c00c8001004e 0x92400c4027806a 0x44c05b403b806a))) (q (q (w 0x133401d86ab026e 0x3c00c80270332 0x6ec4c1400f806a 0x20e40b6889900fa) (w 0x44c3bf4019831e 0x37c06a801900fe 0xb72013c259051e 0x9a403e81070782)) (q (w 0x3942fa86b10316 0x98c4438259004e 0xe4034805d01a2 0xb40da801d00b2) (w 0x401a83db017a 0x9e00d800f06e2 0x204445864b01b1 0x83409380a306c6)))) (q (q (q (w 0xd401380030212 0x214a00dc00f0036 0xd0c10d80e70216 0x1ffc089818d00d6) (w 0xd400180bd036a 0x13a013c01b0002 0x1640cc802d099a 0x6c11781270506)) (q (w 0xd400780270002 0x3e1b184a88003 0x1bf200cc2590031 0xb6c10f40118022) (w 0x20a4053806700b2 0x45431788ab0f12 0x1cb412c85f3071e 0x1f2434a869d0846))) (q (q (w 0x144c0cc84cd02da 0x40c78839003a 0x1cb43b8401b8022 0x354226814b0c7e) (w 0x6c0d683651412 0x3e4264801102da 0x6e000801d0a26 0x9e1fc8789039d)) (q (w 0x209422687a71331 0x9c0d683651412 0x6142bf816d0036 0x3e42648199099a) (w 0x4008801d0a26 0x8040dc853a8037 0x1a40318089034e 0x91c271830302f6))))) (q (q (q (q (w 0x12741cc809f01e2 0x1a6433382290d26 0x400e84cf02da 0x138c2e18a08804f) (w 0x6c01381ad06ca 0x742648513099e 0x440b6800101f2 0x19a4468893a8037)) (q (w 0xdfc1c68117059a 0x45c0db4027800a 0xdd4350826b03be 0x25c0018695002a) (w 0xd600083cd0036 0x29201dc34303d1 0x2574022c19b032e 0x18f442d814b03ba))) (q (q (w 0x38c034838f0c7e 0x2f41e483ad0742 0x25c0018011006a 0x13240cc84cd0036) (w 0xf3400e851301f2 0x8ec18140358002 0x199c1cc824705e2 0x6c008849d0d26)) (q (w 0x1a4022404b806a 0x52c12886ed1412 0x39c07180cd10b6 0x3e4264816d0e8a) (w 0x292026c01d0a26 0xa407d83d502ba 0xb940be820101e2 0x654105853b0b92)))) (q (q (q (w 0x74c031803703be 0x4840d081a303aa 0xc0c08180b50172 0x15e402681b505e2) (w 0x6140cc85cf099a 0x5b400083cd0096 0x6e01a801b0022 0x11ac233831105e9)) (q (w 0x18941b183368053 0x99c0fb8873042a 0x64c0d881e50aaa 0x3dc05c80af00ca) (w 0x16dc0cc855d014e 0x38c00e851301f2 0x89c4cc81dc806b 0x1b6405f8052806f))) (q (q (w 0x56c3b781e1038e 0x94410b87e902ce 0x159401483c50296 0x64c0f280350b22) (w 0x106407180df01ee 0xdc400e85130b6e 0xdc05e80030172 0x6b400d81450eb6)) (q (w 0xa600080f90992 0xa402a886901b9 0x6c3ad8037015e 0x3e42648199099a) (w 0xa60d68001028a 0x7742fd81150ae9 0x1d1406685c30202 0x407c84c901ce)))))) (q (q (q (q (w 0x7ac2a94035835a 0x1940aa8431082a 0x400d849503d2 0x802025c0af014e) (w 0x1c2c37b804d81de 0x13c503816a809f 0x149c29b81c50096 0x59c0c581cb0fd2)) (q (w 0x18c001811f02ca 0x9fc05a80b900b2 0x6d408183c9046e 0x6b4014803500aa) (w 0x16dc2648199099a 0x1143b4402981f2 0x1b3c36a803583e2 0x1a444380370da2))) (q (q (w 0x93c016822700b2 0x3e426480d101c6 0xc62022c01d0a26 0x29c001804b86ce) (w 0x133402281b50792 0xfcc00740458332 0xf1c0f083e30ce2 0x66c2c881d704ae)) (q (w 0x85c0f281f102ce 0x2e423f857504a2 0x3e442684c901ee 0x19d400085c30e8a) (w 0x1a401a404f81ce 0x1bb4027802d03ba 0x38c3a280cd0b86 0x144c07c84c901ce)))) (q (q (q (w 0x7fa01ac001003a 0x52c37c404f8246 0x13c00f82230aa6 0x2e402c80630006) (w 0x40c1e480a7016a 0x11401a8869036a 0x133400d84190052 0x407c884d0332)) (q (w 0xd605985fc8053 0x437d86ff0202 0x1d6c13040298052 0xd3405d4045893a) (w 0x99404581ba809f 0x2444350804f0392 0x9740018273061a 0x1ce43ad86930456))) (q (w 0x17cc02c806900c6 0x15443481030d1e 0x6642bf84cd008a 0x10640a2818506d2) (w 0x1a7433386970002 0x8b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1892383),(1,1753174),(2,14698537099),(3,1058472921126355058),(4,85771570896918),(5,1053921485359669274),(6,123698749366295),(7,136904768675993),(8,15705309290),(9,1974507),(10,131957100290162),(12,502638114283786039913160458246),(13,1080992568462237727),(14,432),(15,119861197521010),(16,127001244287006),(17,1013428677844263113),(18,886458767811997359968151339063),(19,542280306571353373057890533430),(20,1080987059831103519),(21,1035947770727260182),(22,2080555022),(23,24846642980788760736582557018786207138197924880398),(24,1053969321498902735),(25,108208010949533258513596454),(26,1008859097048801296),(27,93700237450179430597255190),(29,772510855867734948911365128232),(30,136903493099634),(32,58830448975883),(34,8855495564521445441567),(35,136904970133618),(36,596756620213929937545693610098),(37,986406525961388129),(38,52506534314652415081271297711192424479),(40,120410952581174),(42,5301854234),(43,1288115814754672662),(45,69821590910728050070388750),(51,14362542103),(54,1053925883406376986),(57,284758551601791832739608313890),(59,284758551490926711916334432285),(65,8634112117636982063142),(70,34456525915544701768908806),(71,123705527361558),(72,1116976276981882910),(74,1058466316606365750),(75,124259512541298),(79,517973337956999210),(80,1085434036556013624),(86,132506990575761),(96,8891875632415135686681),(97,963853891261620254),(99,1058472921126330575),(105,15705333875),(112,9731260440),(121,32342455257716895141478406),(124,420),(126,16712114290),(127,118211795902578),(128,508963386432938001),(129,157232243359758),(132,127008090284239),(136,62567261265830621227712542),(147,1121523315238363340),(148,157235464626198),(152,118211661160562),(156,23623114832),(163,794712),(166,1013429768429199390),(167,1360215733547810830),(169,30790016974870),(176,117570950790807954636660759),(183,1058462474557333643),(184,14905446625006609326090),(186,72846414743955679338946674),(191,2332747007691072466023374716715042),(194,413),(196,1472695771055865862),(198,1008926169741123611),(199,416),(204,428),(212,954876934013198478),(213,8043483040905179914295),(217,282266651374322586111426314255),(218,2080587798),(222,131951059804190),(230,1769933346462318598),(231,14697283612),(236,14942272545964605792262),(239,136904365719666),(241,794704),(246,14351814606019314769930),(249,14161445043),(252,16711876722),(254,71032472504067950037426199),(257,14351832620417824284678),(260,1585399025263312950),(261,3221569574),(264,963823652678623263),(267,56628540211214),(268,4746653365566619895149458696388639),(270,12027664488512367419398),(274,1040445326933696657),(275,5301854230),(276,1008926173767843871),(277,53332421484570),(282,6510272537),(287,66527433523256),(288,62871780058454819286016022),(290,127007485534305),(294,131955220553786),(295,8080367521303252688919),(296,56628540162062),(302,63228026216474),(306,262473514573395310948597170186),(309,136904365981810),(310,126458534871067),(313,7933054828629254611086),(314,123709555400911),(318,303),(319,517946396431958042),(320,1085496717913735283),(324,193522167455831),(346,129208119345182),(362,16711786610),(369,72543814295617704243101838),(375,7895891077218414747678),(376,58827831918618),(381,50031738740750),(383,136903560626290),(385,58827899101210),(388,6510206993),(389,136904970092658),(398,968391028141899890),(400,1085494518890553458),(402,109416420787241579843117086),(403,1558295503815794717),(414,108203325485551235583762470),(424,13208922725540399218746),(428,15101272279),(434,517972784979566618),(442,8120967255),(444,1974445),(446,1712225),(484,1288077325875011610),(486,15705358563),(517,2040049),(518,132502694854686),(551,1008892634636476431),(587,1117015858796429342),(590,119850391560219),(612,3449143),(614,3514655),(621,3514641),(623,72544183262030423676649502),(642,119857236893723),(649,3547439),(658,3547447),(672,12618009843414642122777),(673,74962256289213459215810590),(681,968387732626915470),(695,3514711),(700,3514715),(702,284753715308032908034016755737),(717,131951059410974),(727,13824901135),(731,3449203),(737,126458467663911),(770,1040455768401371274),(796,1053968764360220730),(822,80273610948666),(847,968390482009923719),(913,119860592492571),(924,1058459725644046478),(937,1288149350664626198),(941,129207784661199),(956,8892375605099619737734),(964,1288061931101593614),(965,3514721),(973,136904768585881),(974,1058466323049865370),(979,193521630584911),(982,66526963753040),(987,1085484072322023622),(1006,16174940365),(1024,1612345298024710199),(1026,1360145915297710094),(1030,1396172513092231190),(1031,132505379938511),(1040,8634058129426230091926),(1052,3416427),(1058,8302003222551797006486),(1062,3449191),(1069,11142315362309506523184),(1071,123709622509772),(1076,157232243359761),(1078,1058466322915647686),(1079,79168461332495),(1091,1058466322848104590),(1099,12765583798204147130397),(1102,132506990534801),(1106,13825605647),(1111,6442696720),(1114,193521630584849),(1116,62127843434526),(1120,1098940438532644894),(1151,1612416766616059942),(1187,16711950553),(1193,15101206735),(1199,968387729405624455),(1228,126457662259239),(1240,85768014356507),(1249,132506722099345),(1263,1612345848116297783),(1283,1396182408629731369),(1284,767614100285683726121861111835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9e13880270411 0x9c34781fd044d 0x14400181850afe 0x34406a849d0c5e) (w 0x16401e81a8804f 0x21a408186a10be6 0x9c42bf84cd0512 0x19c34781850332)) (q (w 0xf602880950006 0x21bc39c839704e5 0x8a417d868f00b2 0x9c01e869300aa) (w 0xa400d8695008a 0x9c01e86930422 0x6c0148695008a 0x1a540228027036a))) (q (q (w 0x9b200dc01b0052 0x39c50485c30296 0x13240b68365035a 0x400e851301f2) (w 0x93c12886ee804f 0x22014c0d101ee 0x5b4073802900ae 0x9c0008199099a)) (q (w 0x85447f87788013 0x17b42a9895f063a 0x29c057800300b2 0x40c0ea85ff0bee) (w 0x15443481b50792 0x664266800905e2 0x9c00080f9109a 0xdd4293803a8013)))) (q (q (q (w 0x80c0ad8003028e 0x216c04b81a303b6 0x1c8c01b89990cde 0x144c07c84c90da2) (w 0x6642668129003a 0x39c014802d00d2 0xde000816d004e 0xb4444e842f0481)) (q (w 0x5b40738029006e 0x154a014c0270002 0x1bbc36583e5042a 0x67c097815d009a) (w 0x25c28a853702fa 0x16403181ed0416 0x68c0ea80a70006 0x6d41e481030242))) (q (q (w 0xa417880550606 0x2134013800900f2 0x11240cc80f9099a 0x260b68001079a) (w 0xa606a81cf0939 0x154005889d0d1d 0x5b404f842f0052 0xde00080090d32)) (q (w 0x40a014c0090051 0x133404481c10366 0x6641788303036a 0x2433380370052) (w 0x6a004c01b0022 0x2b2004c0090026 0x1244528617063a 0x40c02c804b0872))))) (q (q (q (q (w 0x2bc0538199099a 0x402a80bd0006 0x1a5401380108053 0x6e00d80090026) (w 0x35431d844f0059 0x34400d818d049e 0xd200dc0090d2a 0x240cc84cd10d2)) (q (w 0x62410e40098036 0x6e05e80b9016a 0x1a40d781a501e5 0x3e4264802d03ba) (w 0xc0078612804f 0x1cc01380bd015e 0xcf41f983f70d6e 0x19ac35683510106))) (q (q (w 0x52c07c884d0d62 0x3e00086af0d16 0x4042fa80af01c1 0x1acc34580010d5e) (w 0x6fc04640278012 0x76c0348063006b 0xde0da802d03ba 0x1abc0a5800f004e)) (q (w 0x407c84c90d16 0x1eda007c0090d66 0xfcc14383e5042a 0x208422f845d0426) (w 0x864354403b901e 0x1a2c05e8003012e 0xc7401d403d879a 0xf40018613012e)))) (q (q (q (w 0x1aac05380bd015e 0x52c07c884d079a 0x3c00086af0d16 0x1abc0a580370012) (w 0x2407c84c90d16 0xd40ed40378002 0x6c020800a806b 0x1ac4335828f1386)) (q (w 0x20c11e83f30c72 0xd44357868b0296 0x2e00080f9109a 0x57428a8309033d) (w 0x94410b816902c2 0xd4400586a50b5e 0x1ac435586af0cd6 0x3c22480f9109a))) (q (q (w 0x243458001006e 0xfcc4e185f48017 0x41a885af00ba 0x213401b800b005a) (w 0x2e007800901f2 0xcd410a83630065 0x1a7c336400f8672 0x3c098824d02de)) (q (w 0x1abc0a581010bea 0xc7407c884d0d66 0x2bc30980bd0006 0x2c35580a70d16) (w 0x772007c0010012 0xe40a58069006a 0x3c0da802d0037 0x435780f90992)))))) (q (q (q (q (q (w 0x5c2007c0090d16 0x1aa401f817703b2 0x3dc1278251042e 0x19ac05c802901a2) (w 0x1aac34580010d5e 0x3c00584190012 0xb4264801a801f 0x435780f9036a)) (q (w 0x3e00780090d16 0x221c3a9810f0055 0x664266800f0016 0x6d4016805901a2) (w 0xb42d78001004e 0x2a000c009004e 0x34000c0010026 0x2005c68b0013))) (q (q (w 0x3fc109400d8226 0x19c42f8023108a 0x23c000400f814e 0x21bc3c4400d801a) (w 0x3400580090c5e 0x664266811b0226 0x73426a40018002 0x1d6a004c01700e2)) (q (w 0x1e74172846b0782 0xe404380088017 0x36c03b80188013 0xe1c109862b044a) (w 0x20140a4838b071e 0x144c14780870012 0x192432d8079003a 0x21b2004c3db0002)))) (q (q (q (w 0xa343cd400d86fa 0x150421586650c16 0x9fc00181650512 0x1974010822f07d2) (w 0x15bc3ad83c11002 0x3e442681990f16 0x432782710832 0x1eb42064017842a)) (q (w 0x166c03d800306f2 0xf3442d8251012e 0x193c0b685f10cba 0x4c0de40198002) (w 0x200200dc0010cb2 0xc941e1814b02fe 0x20e407c884d0cba 0x5b4324865b031e))) (q (q (w 0xc03d87ac8043 0x19740ba885b04a2 0x914332864f02da 0x144c0de840b0cca) (w 0x8e00085f1003a 0x1e2c32987a70cc1 0x432c40278332 0x196400080268053)) (q (w 0xae00980278002 0x3400580d1002d 0x193c0d680f90b6e 0x2e00086590002) (w 0xafc02182e904c9 0xc9c44b827f0456 0x196c31589b103c6 0x6a006c1990af2))))) (q (q (q (q (w 0x1064147800d021e 0x195c33086590c9e 0x17c2005c00b0002 0x6643c58115116a) (w 0x772006c0010cc2 0x43c31580770012 0x14940d686490cb6 0x43278365003a)) (q (w 0x2430282e28013 0x440108109045e 0x14000864f01a6 0x1411a8002800b) (w 0x432c800d0c16 0x141403640058016 0x43278115021e 0x432c8005037a))) (q (q (w 0x442002c0270016 0x19742a1800983ce 0xad433280910c16 0x2e0028001001a) (w 0x198432e88c113bd 0x3f407c83c1109a 0x400580470616 0x2e014802b000a)) (q (w 0x454085802309bd 0x51c0018091012e 0xf34008800506ea 0x3600086650016) (w 0x43328245004d 0x7cc135400d801a 0x49c17f401783be 0x5c1e6802705aa)))) (q (q (q (w 0x14006800b002a 0x2e00980058052 0x3600080210c9d 0x7428980190045) (w 0x2e0058011001a 0x45430580910011 0xde4205840d0016 0x26000865d000a)) (q (w 0x194c08a83090be1 0x125a004c0010012 0x182c04881e70142 0xde4205840d0012) (w 0x1032004c001000a 0x4e2005c001048a 0x302008c5f10572 0x4408a860b0122))) (q (q (w 0x6643c5800b0ca6 0xde4206840b0012 0x160148001000a 0x3e4292884d0049) (w 0xd1411f4009803a 0x19741fa80090006 0x46430581e70002 0x2600086650cc2)) (q (w 0x229410b400b800a 0xd6c13a40118b36 0x9744a381f8802b 0x5400840178006) (w 0x195c0898505002e 0x193c32e811b070a 0x1400580118002 0x3c0f3880c8017))))))) (q (q (q (q (w 0xb3c006860b0fba 0x197c332865d0232 0x4c000801d0a4a 0x4006865e801f) (w 0x3404b801e801b 0x3c329811905de 0xf34000865d0cca 0x102c002800b0026)) (q (w 0x15f4001400b8016 0x199430581e70c9e 0x281c017400d8002 0x136c29281fb0156) (w 0x54c45c859b114a 0x194c0cc801d0356 0x195c282800d018e 0x182c31581e7070a))) (q (q (w 0x464089811b115e 0x141d882b5035a 0x193c324865b0016 0x3600086650cc2) (w 0x3e2cd88a5029d 0x199406183590211 0x144c08c811b001e 0x2c002800d003a)) (q (w 0x4326400d8002 0x561c28005800a 0x31c00182ed0299 0x1c000864f0cae) (w 0xe00a800b000a 0x2c00189530061 0x4c0044003800a 0xa040064007800a)))) (q (q (w 0xc0028007056a 0x50402d40078002 0x67415d80610322 0x46c33080110be2) (w 0xc32980050816 0x4003801d0a26 0x30c1b28320800f 0x44c08c80150a0a)) (q (w 0x4327865f0cca 0x340058005000e 0x1c13e800e8013 0x1408d80030002) (w 0x432680090816 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h96 h97 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u96 (R u95 (R u80 Z1635 80) 95) 96)
  have u92 := (R u96 (R u95 (R u80 Z1638 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 Z1640 80) 95) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1526 u32 32) u62 62),Z2679,Z3913⟩,⟨(R Z378 u16 16),(R u34 Z1911 34),(R Z2990 u62 62),Z4009⟩,⟨(R (R Z747 u16 16) u31 31),Z2103,Z3495,Z4138⟩,⟨(R u18 Z1094 18),(R u110 Z2356 110),Z3760,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1770,(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨Z460,Z1997,(R (R Z3118 u123 123) u128 128),(R Z4048 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u110 (R u98 Z2160 98) 110),Z3577,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,(R u63 Z2390 63),Z3805,Z1235⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1811 34),(R u126 Z2788 126),Z3956⟩,⟨Z542,Z2031,Z3323,Z4091⟩,⟨Z917,Z2229,Z3632,Z917⟩,⟨(R u18 Z1293 18),Z2488,Z3835,(R u18 Z1293 18)⟩⟩,⟨⟨(R u23 Z310 23),Z1867,(R (R Z2911 u88 88) u128 128),(R Z3977 u79 79)⟩,⟨Z631,Z2060,Z3410,Z4118⟩,⟨(R u18 Z986 18),Z2258,Z3697,(R u18 Z986 18)⟩,⟨Z1398,(R (R Z2615 u55 55) u59 59),Z3882,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1669 1) 34),Z2683,Z3918⟩,⟨(R u1 Z420 1),(R u110 (R u98 Z1942 98) 110),(R u126 Z2997 126),Z4014⟩,⟨(R u80 Z814 80),(R Z2114 u97 97),Z3536,Z4147⟩,⟨(R u23 Z1132 23),(R u110 Z2362 110),Z3764,(R u23 Z1132 23)⟩⟩,⟨⟨(R u65 Z128 65),Z1780,(R (R Z2748 u119 119) u125 125),Z3938⟩,⟨Z513,(R (R Z2009 u111 111) u119 119),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4055 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2193 u59 59),Z3585,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1245,(R u63 Z2398 63),Z3810,Z1245⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1829 98),Z2859,(R Z3961 u79 79)⟩,⟨Z585,Z2042,Z3333,Z4103⟩,⟨(R u23 Z934 23),Z2236,Z3641,(R u23 Z934 23)⟩,⟨(R u18 Z1306 18),Z2513,Z3848,(R u18 Z1306 18)⟩⟩,⟨⟨(R u23 Z317 23),Z1880,(R (R Z2935 u59 59) u61 61),(R Z3984 u91 91)⟩,⟨Z637,Z2070,Z3452,Z4122⟩,⟨(R u23 Z1027 23),Z2266,Z3718,(R u23 Z1027 23)⟩,⟨(R Z1420 u32 32),Z2623,Z3886,(R Z1420 u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1739 98),Z2693,(R Z3923 u91 91)⟩,⟨Z429,Z1959,Z3007,(R Z4039 u91 91)⟩,⟨(R u80 Z818 80),(R u34 Z2125 34),Z3542,Z4155⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u126 (R u110 Z2367 110) 126),Z3774,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨Z159,Z1790,Z2756,(R Z3945 u93 93)⟩,⟨Z519,Z2014,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4060 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2211,Z3594,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1254,Z2435,Z3823,Z1254⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1839 98),(R Z2881 u55 55),(R Z3967 u79 79)⟩,⟨Z618,Z2047,Z3341,Z4108⟩,⟨Z953,Z2242,Z3661,Z953⟩,⟨Z1343,(R (R Z2539 u97 97) u114 114),Z3860,Z1343⟩⟩,⟨⟨Z322,Z1892,(R (R Z2959 u123 123) u125 125),Z3995⟩,⟨Z671,Z2080,Z3463,Z4128⟩,⟨Z1048,Z2276,Z3724,Z1048⟩,⟨Z1464,(R (R Z2646 u119 119) u123 123),(R Z3897 u79 79),Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1763,Z2700,Z3929⟩,⟨(R u65 Z447 65),(R Z1982 u55 55),(R Z3093 u59 59),(R Z4044 u91 91)⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z2151 98),Z3560,Z4160⟩,⟨(R u23 Z1188 23),(R u126 (R u110 Z2375 110) 126),Z3792,(R u23 Z1188 23)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1796 u97 97),(R u126 Z2781 126),Z3951⟩,⟨Z529,Z2020,(R (R Z3290 u32 32) u62 62),Z4079⟩,⟨(R u82 Z906 82),(R (R Z2222 u111 111) u123 123),Z3602,(R u82 Z906 82)⟩,⟨(R (R Z1283 u91 91) u93 93),(R (R Z2461 u16 16) u46 46),Z3830,(R (R Z1283 u91 91) u93 93)⟩⟩,⟨⟨Z300,Z1852,(R (R Z2906 u119 119) u128 128),(R Z3972 u79 79)⟩,⟨Z624,Z2054,Z3395,Z4112⟩,⟨(R u18 Z972 18),Z2254,Z3683,(R u18 Z972 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3868,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z353,(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),Z3999⟩,⟨Z739,Z2091,Z3488,Z4133⟩,⟨(R u18 Z1081 18),(R Z2302 u61 61),Z3739,(R u18 Z1081 18)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2656,Z3907,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1663 1) 34),Z2680,Z3914⟩,⟨(R Z402 u88 88),(R u98 Z1932 98),(R Z2991 u62 62),Z4010⟩,⟨(R (R Z748 u16 16) u31 31),Z2106,Z3496,Z4139⟩,⟨(R u82 Z1108 82),(R u110 Z2357 110),Z3761,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1777,(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨Z471,(R (R Z2005 u111 111) u119 119),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4051 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2170,Z3578,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1236,(R u63 Z2392 63),Z3806,Z1236⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1826 98),(R u126 Z2793 126),Z3957⟩,⟨Z547,Z2039,Z3325,Z4093⟩,⟨(R u23 Z922 23),Z2230,Z3633,(R u23 Z922 23)⟩,⟨(R u18 Z1297 18),Z2499,Z3837,(R u18 Z1297 18)⟩⟩,⟨⟨(R u23 Z314 23),Z1874,Z2912,(R Z3978 u79 79)⟩,⟨Z632,Z2063,Z3427,Z4119⟩,⟨(R u82 Z1000 82),Z2259,Z3704,(R u82 Z1000 82)⟩,⟨Z1402,(R (R Z2616 u55 55) u59 59),Z3883,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R Z1729 u2 2) 34),Z2690,(R Z3919 u79 79)⟩,⟨(R u1 Z421 1),(R u98 Z1943 98),(R u126 Z2998 126),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z2115 u97 97),Z3538,Z4149⟩,⟨(R u23 Z1141 23),(R u126 (R u110 Z2363 110) 126),Z3765,(R u23 Z1141 23)⟩⟩,⟨⟨(R u65 Z129 65),Z1781,(R (R Z2750 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨Z515,(R (R Z2010 u111 111) u119 119),(R u126 (R u110 Z3220 110) 126),(R Z4056 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2195 u59 59),Z3586,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1247,(R u63 Z2399 63),Z3813,Z1247⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1836 98),Z2872,(R Z3962 u79 79)⟩,⟨(R Z588 u16 16),Z2043,Z3335,Z4104⟩,⟨(R u23 Z935 23),Z2239,Z3642,(R u23 Z935 23)⟩,⟨(R u82 Z1322 82),Z2525,Z3849,(R u82 Z1322 82)⟩⟩,⟨⟨Z318,Z1881,(R (R Z2938 u59 59) u61 61),(R Z3985 u93 93)⟩,⟨Z638,Z2074,Z3456,Z4124⟩,⟨(R u23 Z1037 23),Z2269,Z3719,(R u23 Z1037 23)⟩,⟨Z1452,(R (R Z2641 u119 119) u123 123),Z3889,Z1452⟩⟩⟩,⟨⟨⟨Z88,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2695 u114 114),(R Z3924 u93 93)⟩,⟨(R u65 Z441 65),Z1962,(R Z3015 u114 114),(R Z4040 u91 91)⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z2131 34),Z3543,Z4156⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u126 (R u110 Z2369 110) 126),Z3787,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z185,Z1792,Z2757,Z3947⟩,⟨Z522,Z2016,(R u63 Z3269 63),(R Z4061 u93 93)⟩,⟨(R u82 Z901 82),(R (R Z2217 u111 111) u123 123),Z3595,(R u82 Z901 82)⟩,⟨Z1259,(R (R Z2458 u16 16) u46 46),Z3826,Z1259⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1840 98),(R Z2882 u55 55),(R Z3969 u79 79)⟩,⟨Z619,Z2051,Z3366,Z4109⟩,⟨(R (R Z964 u87 87) u91 91),Z2250,Z3665,(R (R Z964 u87 87) u91 91)⟩,⟨Z1344,(R u34 (R u18 Z2551 18) 34),Z3861,Z1344⟩⟩,⟨⟨Z330,Z1893,(R (R Z2960 u123 123) u125 125),Z3996⟩,⟨(R (R Z694 u16 16) u46 46),Z2083,Z3464,Z4129⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z2297 u46 46) u61 61),Z3733,(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2647,(R Z3901 u91 91),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1765,Z2719,Z3930⟩,⟨(R u65 Z449 65),(R Z1983 u55 55),(R Z3094 u59 59),(R Z4045 u91 91)⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z2152 98),Z3572,Z4162⟩,⟨(R u23 Z1189 23),(R u110 Z2377 110),Z3800,(R u23 Z1189 23)⟩⟩,⟨⟨(R u1 Z206 1),Z1799,Z2782,Z3952⟩,⟨Z530,Z2021,Z3317,Z4081⟩,⟨(R u82 Z907 82),Z2223,Z3603,(R u82 Z907 82)⟩,⟨(R (R Z1287 u91 91) u93 93),(R u110 (R u80 Z2474 80) 110),Z3831,(R (R Z1287 u91 91) u93 93)⟩⟩,⟨⟨Z307,Z1854,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3973 u79 79)⟩,⟨Z626,Z2055,Z3397,Z4114⟩,⟨(R u18 Z981 18),Z2255,Z3684,(R u18 Z981 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2594,Z3875,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z363,(R Z1903 u97 97),Z2965,Z4000⟩,⟨Z742,Z2093,Z3489,Z4135⟩,⟨(R u18 Z1083 18),(R u110 Z2307 110),Z3741,(R u18 Z1083 18)⟩,⟨Z1506,Z2665,Z3908,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1666 1) 34),Z2681,Z3915⟩,⟨Z406,(R u110 (R u98 Z1936 98) 110),(R u126 Z2992 126),Z4011⟩,⟨(R (R Z749 u16 16) u31 31),Z2109,Z3500,Z4143⟩,⟨(R u82 Z1109 82),(R u126 (R u110 Z2358 110) 126),Z3762,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1778,Z2736,Z3936⟩,⟨Z472,(R Z2006 u111 111),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4053 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2174,Z3579,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1239,(R u63 Z2394 63),Z3808,Z1239⟩⟩,⟨⟨Z218,(R u98 Z1827 98),(R u126 Z2794 126),Z3958⟩,⟨(R (R Z559 u79 79) u91 91),Z2040,Z3327,Z4095⟩,⟨(R u23 Z924 23),Z2233,Z3635,(R u23 Z924 23)⟩,⟨(R u18 Z1299 18),Z2511,Z3841,(R u18 Z1299 18)⟩⟩,⟨⟨Z315,Z1875,(R (R Z2933 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z633,Z2064,Z3428,Z4120⟩,⟨Z1023,Z2261,Z3706,Z1023⟩,⟨Z1403,(R (R Z2619 u55 55) u59 59),Z3884,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1735 98),Z2691,Z3920⟩,⟨(R u1 Z423 1),(R u110 (R u98 Z1948 98) 110),(R u126 Z3003 126),(R Z4036 u91 91)⟩,⟨(R u80 Z816 80),Z2117,Z3539,Z4153⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u110 Z2364 110),Z3769,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1782,(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨Z517,Z2011,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4057 u93 93)⟩,⟨(R u18 Z891 18),(R Z2196 u59 59),Z3591,(R u18 Z891 18)⟩,⟨Z1248,(R u63 Z2401 63),Z3816,Z1248⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1837 98),Z2876,(R (R Z3964 u79 79) u91 91)⟩,⟨(R Z590 u16 16),Z2044,Z3337,Z4105⟩,⟨(R u23 Z936 23),Z2240,Z3644,(R u23 Z936 23)⟩,⟨(R u82 Z1323 82),(R (R Z2537 u97 97) u114 114),Z3854,(R u82 Z1323 82)⟩⟩,⟨⟨(R u23 Z319 23),Z1882,Z2946,(R Z3986 u93 93)⟩,⟨Z653,Z2076,Z3460,Z4125⟩,⟨(R u23 Z1038 23),Z2271,Z3721,(R u23 Z1038 23)⟩,⟨Z1453,(R (R Z2642 u119 119) u123 123),Z3895,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1746,(R Z2696 u114 114),Z3926⟩,⟨(R u65 Z443 65),Z1965,Z3071,(R Z4041 u91 91)⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z2145 98),Z3545,Z4158⟩,⟨(R u23 Z1185 23),(R u126 (R u110 Z2371 110) 126),Z3789,(R u23 Z1185 23)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1794 u97 97),(R Z2778 u62 62),Z3949⟩,⟨Z524,Z2017,(R u63 Z3270 63),(R Z4062 u93 93)⟩,⟨(R u82 Z902 82),(R (R Z2219 u111 111) u123 123),Z3596,(R u82 Z902 82)⟩,⟨Z1260,(R (R Z2459 u16 16) u46 46),Z3828,Z1260⟩⟩,⟨⟨Z249,(R u98 Z1841 98),(R Z2883 u55 55),(R Z3970 u79 79)⟩,⟨Z621,Z2052,Z3384,Z4110⟩,⟨Z970,Z2252,Z3670,Z970⟩,⟨Z1355,(R u34 (R u18 Z2557 18) 34),Z3864,Z1355⟩⟩,⟨⟨Z333,Z1894,(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨(R (R Z695 u16 16) u46 46),Z2086,Z3465,Z4130⟩,⟨Z1076,(R (R Z2299 u46 46) u61 61),Z3735,Z1076⟩,⟨(R (R Z1470 u31 31) u61 61),Z2652,(R Z3902 u93 93),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1768,(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨(R u65 Z450 65),(R Z1984 u55 55),(R Z3096 u59 59),(R Z4046 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u110 (R u98 Z2154 98) 110),Z3574,Z4163⟩,⟨(R u23 Z1192 23),(R u63 Z2385 63),Z3801,(R u23 Z1192 23)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1802 34),Z2783,Z3953⟩,⟨Z531,Z2025,Z3318,Z4083⟩,⟨(R u82 Z910 82),Z2224,Z3613,(R u82 Z910 82)⟩,⟨Z1288,(R u110 (R u80 Z2476 80) 110),Z3832,Z1288⟩⟩,⟨⟨(R u23 Z308 23),Z1862,(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z3975 u79 79)⟩,⟨Z628,Z2056,Z3399,Z4115⟩,⟨(R u18 Z983 18),Z2256,Z3686,(R u18 Z983 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2604,Z3880,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z372,Z1905,Z2968,Z4007⟩,⟨(R (R Z745 u16 16) u31 31),Z2096,Z3491,Z4136⟩,⟨(R u18 Z1087 18),(R u110 Z2309 110),Z3756,(R u18 Z1087 18)⟩,⟨Z1508,Z2671,Z3909,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1668 1) 34),Z2682,Z3916⟩,⟨(R u1 Z417 1),(R u98 Z1937 98),Z2994,Z4013⟩,⟨(R Z750 u31 31),(R Z2112 u97 97),Z3524,Z4145⟩,⟨(R u23 Z1130 23),(R u126 (R u110 Z2361 110) 126),Z3763,(R u23 Z1130 23)⟩⟩,⟨⟨(R u65 Z127 65),Z1779,(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨Z512,(R (R Z2008 u111 111) u119 119),(R (R Z3121 u92 92) u123 123),(R Z4054 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2191 u59 59),Z3581,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1242,(R u63 Z2396 63),Z3809,Z1242⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1828 98),(R Z2802 u114 114),Z3959⟩,⟨(R (R Z564 u79 79) u91 91),Z2041,Z3328,Z4097⟩,⟨Z926,Z2235,Z3639,Z926⟩,⟨(R u18 Z1303 18),Z2512,Z3845,(R u18 Z1303 18)⟩⟩,⟨⟨(R u23 Z316 23),Z1877,(R (R Z2934 u59 59) u61 61),(R Z3983 u91 91)⟩,⟨Z634,Z2065,Z3434,Z4121⟩,⟨(R u23 Z1025 23),Z2265,Z3716,(R u23 Z1025 23)⟩,⟨Z1404,(R (R Z2620 u55 55) u59 59),Z3885,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1736 98),Z2692,Z3921⟩,⟨(R u1 Z424 1),Z1958,(R u126 Z3004 126),(R Z4038 u91 91)⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z2119 34),Z3540,Z4154⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u126 (R u110 Z2365 110) 126),Z3773,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z146,Z1789,Z2753,(R Z3944 u91 91)⟩,⟨Z518,Z2013,(R u63 Z3235 63),(R Z4059 u93 93)⟩,⟨(R u18 Z893 18),Z2200,Z3593,(R u18 Z893 18)⟩,⟨Z1251,(R u63 Z2402 63),Z3817,Z1251⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1838 98),(R Z2880 u55 55),(R (R Z3965 u79 79) u93 93)⟩,⟨(R Z615 u92 92),Z2045,Z3339,Z4106⟩,⟨Z941,Z2241,Z3651,Z941⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z2538 u97 97) u114 114),Z3858,(R (R Z1337 u92 92) u94 94)⟩⟩,⟨⟨(R u23 Z320 23),Z1886,Z2947,Z3993⟩,⟨(R (R Z665 u79 79) u93 93),Z2077,Z3462,Z4127⟩,⟨(R u23 Z1039 23),Z2275,Z3722,(R u23 Z1039 23)⟩,⟨Z1455,(R (R Z2645 u119 119) u123 123),Z3896,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1752,(R Z2699 u114 114),Z3928⟩,⟨(R u65 Z446 65),(R Z1979 u55 55),(R Z3092 u59 59),(R Z4042 u91 91)⟩,⟨(R u80 Z821 80),(R u110 (R u98 Z2148 98) 110),Z3553,Z4159⟩,⟨(R u23 Z1186 23),(R u126 (R u110 Z2374 110) 126),Z3791,(R u23 Z1186 23)⟩⟩,⟨⟨Z194,(R Z1795 u97 97),(R Z2779 u62 62),Z3950⟩,⟨Z525,Z2019,(R u63 Z3272 63),(R Z4063 u93 93)⟩,⟨(R u82 Z903 82),(R (R Z2221 u111 111) u123 123),Z3598,(R u82 Z903 82)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z2460 u16 16),Z3829,(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨Z261,Z1850,(R Z2884 u55 55),(R Z3971 u79 79)⟩,⟨Z622,Z2053,Z3390,Z4111⟩,⟨(R u18 Z971 18),Z2253,Z3680,(R u18 Z971 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3866,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1898,(R Z2963 u125 125),Z3998⟩,⟨Z735,Z2088,Z3467,Z4131⟩,⟨(R u18 Z1077 18),(R (R Z2300 u46 46) u61 61),Z3738,(R u18 Z1077 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2654,Z3906,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1769,(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨(R u65 Z452 65),Z1988,Z3111,(R Z4047 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),Z3575,Z4165⟩,⟨(R Z1208 u32 32),(R u63 Z2388 63),Z3803,(R Z1208 u32 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1810 34),(R u126 Z2787 126),Z3955⟩,⟨Z534,Z2028,Z3319,Z4085⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2228,Z3620,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u18 Z1290 18),(R u80 Z2479 80),Z3833,(R u18 Z1290 18)⟩⟩,⟨⟨Z309,Z1866,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3976 u79 79)⟩,⟨Z630,Z2059,Z3405,Z4116⟩,⟨(R u18 Z985 18),Z2257,Z3688,(R u18 Z985 18)⟩,⟨Z1397,Z2610,Z3881,Z1397⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z1906 34),Z2969,Z4008⟩,⟨(R Z746 u16 16),Z2102,Z3493,Z4137⟩,⟨(R u18 Z1089 18),(R (R Z2328 u111 111) u125 125),Z3758,(R u18 Z1089 18)⟩,⟨(R (R Z1522 u32 32) u62 62),Z2678,Z3912,(R (R Z1522 u32 32) u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
