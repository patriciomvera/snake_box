import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2209567 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63225475784723) (lf 128658297348258) (lf 3359083)) (node (lf 1812127763) (lf 1548473) (lf 16980517101) (lf 10201022488)) (node (lf 119857170497674) (lf 1695823) (lf 14020102025498824769596) (lf 548922)) (node (lf 1384489) (lf 16644833432) (lf 3359035) (lf 138553901154406))) (node (node (lf 13356032135) (lf 12685058227) (lf 127558852821190) (lf 3391859)) (node (lf 98966248267922) (lf 56630151028807) (lf 1990771) (lf 10469457948)) (node (lf 1288081172622163990) (lf 62127843385361) (lf 8658034785) (lf 15435874371)) (node (lf 32438747504683) (lf 53332555817045) (lf 3293509) (lf 32438747504683))) (node (node (lf 11476770955) (lf 8120639513) (lf 136905372803303) (lf 3391869)) (node (lf 83573018345606) (lf 5436416071) (lf 66528306159669) (lf 1335354)) (node (lf 15100813469) (lf 63227623530515) (lf 3359007) (lf 119861129461846)) (node (lf 7315365933) (lf 16980386013) (lf 3408215) (lf 7315365933))) (node (node (lf 385035) (lf 1548349) (lf 129758144315562) (lf 9664225296)) (node (lf 3959660571) (lf 15772246155) (lf 2039929) (lf 16644333688)) (node (lf 1384611) (lf 7852499029) (lf 3309867) (lf 138553095848026)) (node (lf 62125695688745) (lf 53332555735073) (lf 3473761) (lf 62125695688745)))) (node (node (node (lf 1204363) (lf 92487031319405306755432466) (lf 860261) (lf 3539307)) (node (lf 5570256915) (lf 1515681) (lf 62129722695761) (lf 119856968712216)) (node (lf 86322065875085) (lf 12322848423588720623686) (lf 139104664527037) (lf 15033172026)) (node (lf 7046832169) (lf 12765570287955625001034) (lf 3506491) (lf 138554169589866))) (node (node (lf 92919001391241) (lf 16443220149) (lf 1908841) (lf 3277173)) (node (lf 1677910023) (lf 56630687883271) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 6509830173) (lf 14027448465) (lf 3195139) (lf 16643981379)) (node (lf 58827831894059) (lf 68725718605853) (lf 3342663) (lf 58827831894059))) (node (node (lf 909820593553113227) (lf 12416524441) (lf 131957033582760) (lf 3383707)) (node (lf 1253401) (lf 58829979639883) (lf 68727597867061) (lf 14362632278)) (node (lf 15100813457) (lf 63228026183699) (lf 3490079) (lf 128657222615126)) (node (lf 15906218155) (lf 1135030266232520860) (lf 3539287) (lf 15906218155))) (node (node (lf 647215) (lf 68723570860077) (lf 68727060930667) (lf 123154966773776)) (node (lf 50031738724379) (lf 129207314768011) (lf 1693423836756607032) (lf 548910)) (node (lf 1482921) (lf 1540282755446259734) (lf 3457327) (lf 131956428636256)) (node (lf 11879686289) (lf 106390194929471084095471648) (lf 3162467) (lf 11879686289)))) (node (node (node (lf 1105927) (lf 133052920774802) (lf 57731273482311) (lf 3342701)) (node (lf 10403111059) (lf 581699) (lf 13577380161132188794928) (lf 128653061865496)) (node (lf 6936696433977169445004) (lf 13893189830) (lf 139104060407996) (lf 16107044922)) (node (lf 11342766217) (lf 121510733439179) (lf 3277117) (lf 136355683172466))) (node (node (lf 1138699) (lf 3422871575) (lf 66527500755017) (lf 3375481)) (node (lf 188435) (lf 127008023109831) (lf 134156727894226) (lf 128653330300956)) (node (lf 53328528777241) (lf 16175079633) (lf 3326211) (lf 123159127523406)) (node (lf 90068884478223274941366282) (lf 68725718556701) (lf 3359055) (lf 90068884478223274941366282))) (node (node (lf 95118293082253) (lf 33539064487979) (lf 59930564976683) (lf 3506559)) (node (lf 101715094462601) (lf 12175256455500754599946) (lf 139104933028083) (lf 15033720928)) (node (lf 811043) (lf 133605361377491) (lf 3227941) (lf 138552827412566)) (node (lf 15906349229) (lf 794719) (lf 3490139) (lf 15906349229))) (node (node (lf 114910844559497) (lf 12685058205) (lf 13429788191944845590572) (lf 131951059927056)) (node (lf 6107127819) (lf 1663117) (lf 16712114361) (lf 15033172014)) (node (lf 3154452519) (lf 118211594469526) (lf 3326257) (lf 15435874405)) (node (lf 16174686377) (lf 15101206689) (lf 3408231) (lf 16174686377)))) (node (node (node (lf 2617434119) (lf 4094107701) (lf 1612345848116068390) (lf 3457393)) (node (lf 14161436819) (lf 696393) (lf 132506990739632) (lf 138548666662936)) (node (lf 8117414157133615890572) (lf 62128917192783) (lf 8658067577) (lf 13825065027)) (node (lf 12416524425) (lf 120960977617050) (lf 3178821) (lf 12416524425))) (node (node (lf 2885902347) (lf 170427658059798) (lf 66528037642281) (lf 3506553)) (node (lf 5838659591) (lf 126458200178887) (lf 133605831098546) (lf 138548935098396)) (node (lf 10805813401) (lf 1728595) (lf 3514795) (lf 131955220676686)) (node (lf 4094009387) (lf 123709890977949) (lf 3277139) (lf 4094009387))) (node (node (lf 3154255883) (lf 1414163272303001642) (lf 1630361895557480490) (lf 9663963152)) (node (lf 12416393365) (lf 15772278987) (lf 138555110105330) (lf 15704809578)) (node (lf 1859747) (lf 119861130453138) (lf 3211559) (lf 128657491050586)) (node (lf 3154468903) (lf 6376054863) (lf 3318163) (lf 3154468903))) (node (node (lf 936845490254913676) (lf 16980091037) (lf 132507057873069) (lf 85772107743256)) (node (lf 120407060603019) (lf 1941725) (lf 68727329366109) (lf 16107044910)) (node (lf 88859811084653856798556166) (lf 16711950489) (lf 3506487) (lf 128658296356966)) (node (lf 1466419) (lf 106993846205060452603936802) (lf 3539303) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 3959840787) (lf 133056343859362) (lf 3391851)) (node (lf 3422740499) (lf 1548465) (lf 139104396091565) (lf 10201096216)) (node (lf 1286173) (lf 44535523139655) (lf 14020102025498287898684) (lf 13825065018)) (node (lf 3825541159) (lf 1794139) (lf 3391803) (lf 131957099724906))) (node (node (lf 891803995751907463) (lf 16443154611) (lf 127558852821158) (lf 3424627)) (node (lf 1237015) (lf 56630687948871) (lf 64329148555347) (lf 10469531676)) (node (lf 1318945) (lf 62128917192721) (lf 8657969249) (lf 15704342595)) (node (lf 58827026571307) (lf 68725987057755) (lf 3342661) (lf 58827026571307))) (node (node (lf 11476885643) (lf 11511308765289616048152) (lf 132506789404841) (lf 3416479)) (node (lf 117657945956498) (lf 7047028807) (lf 68727329415253) (lf 13825064995)) (node (lf 10805780625) (lf 63228026216531) (lf 3408159) (lf 123159664394326)) (node (lf 11879686315) (lf 15101304989) (lf 3424599) (lf 11879686315))) (node (node (lf 647179) (lf 33539064504349) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 6107144219) (lf 129207314800843) (lf 66528306077753) (lf 16912449571)) (node (lf 1417379) (lf 1761367) (lf 3326251) (lf 15033213024)) (node (lf 62125695688721) (lf 12987084341976450695248) (lf 3490145) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 133602810945683) (lf 893029) (lf 3178861)) (node (lf 5570453523) (lf 1450145) (lf 62129722695729) (lf 123155503644696)) (node (lf 103914386186389) (lf 114363102478534) (lf 139104597410012) (lf 827450)) (node (lf 7046897705) (lf 12765570287955625000986) (lf 3522875) (lf 133057014022256))) (node (node (lf 92368641532038) (lf 9002857885867424759956) (lf 66528037642343) (lf 3309941)) (node (lf 204823) (lf 98530627489893313900199942) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 2214797329) (lf 132506252353743) (lf 3227907) (lf 16912449603)) (node (lf 58827026554891) (lf 68725987057749) (lf 3162443) (lf 58827026554891))) (node (node (lf 86321394720907) (lf 16711622825) (lf 136355080093864) (lf 3408255)) (node (lf 84122774184073) (lf 50033081278475) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 319523) (lf 102157552558725185994768402) (lf 3522847) (lf 131955757547606)) (node (lf 12685025453) (lf 6510338139) (lf 3359067) (lf 12685025453))) (node (node (lf 1187857) (lf 68723570860061) (lf 62129722712109) (lf 9664503824)) (node (lf 3959644179) (lf 1712331) (lf 1693423836756508728) (lf 13825065006)) (node (lf 1482925) (lf 12617996332616565440534) (lf 3522863) (lf 133055940280416)) (node (lf 16174686381) (lf 12987084341976450596896) (lf 3309923) (lf 16174686381)))) (node (node (node (lf 188423) (lf 1482805) (lf 57731273482279) (lf 3285391)) (node (lf 12013723795) (lf 614467) (lf 13577380161131920359472) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 1712209) (lf 1139544861982818492) (lf 16241279034)) (node (lf 15637749927) (lf 120410684874907) (lf 3309885) (lf 138554706460786))) (node (node (lf 221195) (lf 170428060811302) (lf 66527500754985) (lf 3408249)) (node (lf 5838659603) (lf 118211393151111) (lf 134156727894194) (lf 131951865233436)) (node (lf 53328528744465) (lf 15101206673) (lf 3350935) (lf 13825253454)) (node (lf 94569476931722) (lf 12839492372788973043740) (lf 3457359) (lf 94569476931722))) (node (node (lf 10537279629) (lf 33539064487963) (lf 1630362445917470794) (lf 3539327)) (node (lf 10268893321) (lf 12175328513094792527882) (lf 136905641320629) (lf 1335397)) (node (lf 1368227) (lf 120410953375891) (lf 3260709) (lf 123159932829786)) (node (lf 15906218125) (lf 6376087639) (lf 3539291) (lf 15906218125))) (node (node (lf 792721505079361672) (lf 16980091061) (lf 13429788193594314358828) (lf 133050571571216)) (node (lf 6107389979) (lf 1810641) (lf 16712016057) (lf 827438)) (node (lf 6912548903) (lf 16711950551) (lf 3309875) (lf 15704342629)) (node (lf 132503030800529) (lf 123709823778976) (lf 3424615) (lf 132503030800529)))) (node (node (node (lf 4765048839) (lf 7852204085) (lf 1612345298024710182) (lf 3482023)) (node (lf 29139004497941) (lf 1459221260487163970) (lf 132506990543024) (lf 10469269532)) (node (lf 270363) (lf 53331750412305) (lf 8658067569) (lf 14362001475)) (node (lf 15637881001) (lf 120960977551514) (lf 3195205) (lf 15637881001))) (node (node (lf 5033385995) (lf 1515577) (lf 108807456308923179341512744) (lf 3187075)) (node (lf 712727) (lf 117661570228358) (lf 2007157) (lf 376867)) (node (lf 123705863938201) (lf 50033618231379) (lf 3547567) (lf 133054732320846)) (node (lf 7315234859) (lf 16980353243) (lf 3293523) (lf 7315234859))) (node (node (lf 385041) (lf 1414163272303001626) (lf 130307900334283) (lf 10939924496)) (node (lf 12416393353) (lf 13893197963) (lf 136355885498548) (lf 16107462768)) (node (lf 368681) (lf 133055269986450) (lf 3309863) (lf 131956025983066)) (node (lf 1360113478899417126) (lf 778327) (lf 3375457) (lf 1360113478899417126))) (node (node (lf 936845490254913672) (lf 139100905971869) (lf 16980484331) (lf 10200834072)) (node (lf 85772310036618) (lf 1810573) (lf 68727329366077) (lf 16241279022)) (node (lf 127004935774343) (lf 16644833494) (lf 3522871) (lf 131956831289446)) (node (lf 3959857203) (lf 106994141352965631956762658) (lf 3211625) (lf 3959857203))))) (node (node (node (node (lf 1204359) (lf 7718002739) (lf 133056612294818) (lf 3441003)) (node (lf 5570224147) (lf 1548449) (lf 16175177901) (lf 113259898847256)) (node (lf 85837127663781805736280084) (lf 5436465227) (lf 14020088509751603462204) (lf 14362001466)) (node (lf 7046766631) (lf 51133398278219) (lf 3440955) (lf 133056611369066))) (node (node (lf 84122371432583) (lf 12416622741) (lf 127558852591782) (lf 3506547)) (node (lf 1677910035) (lf 47834057990151) (lf 64329148424243) (lf 113260167282716)) (node (lf 2214830105) (lf 15101206735) (lf 3162371) (lf 16107044931)) (node (lf 58827831877675) (lf 53332555816989) (lf 3162439) (lf 58827831877675))) (node (node (lf 13624369291) (lf 12416622745) (lf 136904835915945) (lf 3441021)) (node (lf 117657945956486) (lf 7047094345) (lf 68727329415221) (lf 13825761358)) (node (lf 123705863905425) (lf 50033618214931) (lf 3440927) (lf 14362124374)) (node (lf 12684992683) (lf 139103322218653) (lf 3473751) (lf 12684992683))) (node (node (lf 385031) (lf 68723570860085) (lf 129207784521898) (lf 117657408552976)) (node (lf 32437539397651) (lf 120410416439435) (lf 1693423836756607080) (lf 16912769148)) (node (lf 1482915) (lf 1540282755446358086) (lf 3408175) (lf 126458870415456)) (node (lf 11215841098488869093392) (lf 12986944728738600452128) (lf 3514795) (lf 11215841098488869093392)))) (node (node (node (lf 1335443) (lf 98968060313746) (lf 958565) (lf 3244397)) (node (lf 10403094675) (lf 12685090993) (lf 13577380161132188991568) (lf 10201374744)) (node (lf 103914386186381) (lf 13960339658) (lf 139104597409980) (lf 15435874362)) (node (lf 11879653543) (lf 12765570287955624935450) (lf 3178813) (lf 136355548954736))) (node (node (lf 92369178402950) (lf 3825623079) (lf 62129454243913) (lf 3342709)) (node (lf 5838675991) (lf 98531217785703672605851654) (lf 1666395090623021106) (lf 10469810204)) (node (lf 6509830169) (lf 123709085573265) (lf 3260675) (lf 117661569302606)) (node (lf 58827831861259) (lf 53332555767837) (lf 3244363) (lf 58827831861259))) (node (node (lf 9731940491) (lf 16711622809) (lf 136355549880488) (lf 3441023)) (node (lf 101715094462613) (lf 58829174300683) (lf 112434676543674628493180980) (lf 14631067738)) (node (lf 352291) (lf 102158438002440724053245970) (lf 3277089) (lf 133055269191766)) (node (lf 11879686285) (lf 6510338135) (lf 3391835) (lf 11879686285))) (node (node (lf 3288604689) (lf 11658617006051033448476) (lf 68726792478765) (lf 126453501706256)) (node (lf 6107127827) (lf 1810635) (lf 16712114409) (lf 14362001454)) (node (lf 98967590600866) (lf 14430134471) (lf 3178801) (lf 136354475212896)) (node (lf 132503030833297) (lf 15101305041) (lf 3342691) (lf 132503030833297)))) (node (node (node (lf 319495) (lf 3825639475) (lf 1612345848116297798) (lf 3375473)) (node (lf 12013756563) (lf 680003) (lf 132507057856689) (lf 133051108442136)) (node (lf 8117414157133615939732) (lf 53331750412361) (lf 1056863) (lf 16643981370)) (node (lf 11879653513) (lf 120960977617098) (lf 3350935) (lf 138555109113976))) (node (node (lf 352267) (lf 170428060811286) (lf 57731273269289) (lf 3424633)) (node (lf 5838659603) (lf 127007486173319) (lf 134156727763122) (lf 133051376877596)) (node (lf 10625756950164750401552) (lf 16174948497) (lf 3449251) (lf 126457662455886)) (node (lf 1417261) (lf 15101305051) (lf 3490127) (lf 1417261))) (node (node (lf 11611021453) (lf 33539064422427) (lf 1630362445917470762) (lf 83572547584016)) (node (lf 12416393367) (lf 12175328519691862294538) (lf 139104664576181) (lf 15436374118)) (node (lf 1400995) (lf 133605092909203) (lf 3309861) (lf 14630559834)) (node (lf 26941189349415) (lf 6376087631) (lf 3244381) (lf 26941189349415))) (node (node (lf 936836693155217544) (lf 12684992669) (lf 139104396091627) (lf 136349106503696)) (node (lf 50031738707979) (lf 1941713) (lf 136905574121656) (lf 15435874350)) (node (lf 3154436103) (lf 15101255833) (lf 3408183) (lf 16643981413)) (node (lf 16174686353) (lf 1859683) (lf 3457383) (lf 16174686353)))) (node (node (node (lf 10134560903) (lf 7852236853) (lf 128108608643271) (lf 3506545)) (node (lf 86321931657363) (lf 1630279) (lf 132506722107568) (lf 10940022812)) (node (lf 270359) (lf 62127843434513) (lf 8658067553) (lf 14630469699)) (node (lf 15637749897) (lf 120410617757850) (lf 3227973) (lf 15637749897))) (node (node (lf 5033517067) (lf 8120639541) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 118207768879251) (lf 126457663250566) (lf 68727597867123) (lf 1335342)) (node (lf 10805813393) (lf 63227757764691) (lf 3383707) (lf 136353267253326)) (node (lf 4094042157) (lf 14832853149) (lf 3342675) (lf 4094042157))) (node (node (lf 647185) (lf 1414163272302936090) (lf 129758144512202) (lf 9664053264)) (node (lf 6789122479188201341064) (lf 15772377291) (lf 138554908754100) (lf 16241279011)) (node (lf 434217) (lf 6241820755) (lf 3162411) (lf 133055537627226)) (node (lf 1450033) (lf 778319) (lf 3408225) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 139100905906333) (lf 139104127639725) (lf 10939990040)) (node (lf 119857237680274) (lf 1941645) (lf 14020102025498824900700) (lf 16643981358)) (node (lf 92370185240710) (lf 15034138776) (lf 3277113) (lf 133056342933606)) (node (lf 7717953587) (lf 106994141370980030466244642) (lf 3309929) (lf 7717953587))))) (node (node (node (node (lf 1335431) (lf 7717937171) (lf 827491) (lf 3457387)) (node (lf 3422773267) (lf 1515697) (lf 1974385) (lf 117657945423896)) (node (lf 103914654638235) (lf 5436465223) (lf 139104664527069) (lf 14630469690)) (node (lf 3825606697) (lf 51133398212635) (lf 3473723) (lf 136355146301546))) (node (node (lf 92919001325703) (lf 16443187381) (lf 127008761233574) (lf 3539315)) (node (lf 1677910035) (lf 56630151012359) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 2214830097) (lf 16174948559) (lf 3187075) (lf 16241279043)) (node (lf 32438747488267) (lf 68725718605909) (lf 3211591) (lf 32438747488267))) (node (node (lf 13624500363) (lf 16711622837) (lf 136905372803241) (lf 3359103)) (node (lf 117657878806662) (lf 1663051) (lf 68727597867093) (lf 14362001443)) (node (lf 15100813465) (lf 63227757748243) (lf 3473695) (lf 126458199326806)) (node (lf 11611234445) (lf 16980353181) (lf 3490135) (lf 11611234445))) (node (node (lf 647175) (lf 33539064438813) (lf 1941613) (lf 119856431841296)) (node (lf 32437539397643) (lf 129206509461643) (lf 13872528070710125199416) (lf 475182)) (node (lf 1417385) (lf 1540282755446358038) (lf 3440943) (lf 128657893703776)) (node (lf 11216124826914660876304) (lf 12987084341976450695200) (lf 3539297) (lf 11216124826914660876304)))) (node (node (node (lf 89070240874630) (lf 133052988022946) (lf 1892455) (lf 3309933)) (node (lf 14161191059) (lf 103366442483872) (lf 13577380161132188991536) (lf 126454038577176)) (node (lf 103914386137229) (lf 13960339654) (lf 139104597278908) (lf 15704342586)) (node (lf 12416524455) (lf 12765570287405265141786) (lf 3244349) (lf 138554572243056))) (node (node (lf 92369178460297) (lf 3825623063) (lf 62129454243881) (lf 3252619)) (node (lf 5838675991) (lf 98531217821732469624815622) (lf 134706483716275) (lf 126454307012636)) (node (lf 6509830161) (lf 132505178595473) (lf 3293443) (lf 119860592590926)) (node (lf 90067113590792198824411146) (lf 68725987057693) (lf 3342667) (lf 90067113590792198824411146))) (node (node (lf 10537246859) (lf 1116994424494424216) (lf 1925227) (lf 3473791)) (node (lf 10268893333) (lf 58829979607051) (lf 112434676557187076642734132) (lf 15033172003)) (node (lf 417827) (lf 102158438020455122562727954) (lf 3178789) (lf 136353804124246)) (node (lf 15906250925) (lf 6510338127) (lf 3473755) (lf 15906250925))) (node (node (lf 97316510998665) (lf 11658900734476825231388) (lf 68727060930605) (lf 128652524994576)) (node (lf 3959644171) (lf 1941707) (lf 136905641238713) (lf 14630469678)) (node (lf 1368103) (lf 14430036119) (lf 3244337) (lf 138553498501216)) (node (lf 11879653521) (lf 15101304993) (lf 3359079) (lf 11879653521)))) (node (node (node (lf 581639) (lf 7852171315) (lf 1612345848116297766) (lf 3441009)) (node (lf 14161240211) (lf 811075) (lf 132506990739664) (lf 136349643374616)) (node (lf 8117414157133615939724) (lf 62127843434569) (lf 25636634718) (lf 16912449594)) (node (lf 15637815465) (lf 990912328639266970) (lf 3547567) (lf 15637815465))) (node (node (lf 614411) (lf 170428060712982) (lf 66528037642313) (lf 3449251)) (node (lf 188423) (lf 127008023044231) (lf 1099011914909499570) (lf 136349911810076)) (node (lf 88521223381137) (lf 132506252353681) (lf 3482023) (lf 128656685744206)) (node (lf 3288703019) (lf 139103322218715) (lf 3162451) (lf 3288703019))) (node (node (lf 11611119757) (lf 32439015923739) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 101715094446217) (lf 14698537163) (lf 139104933028021) (lf 15704342563)) (node (lf 1466531) (lf 133605361344659) (lf 3326245) (lf 126458467762266)) (node (lf 3288719403) (lf 778331) (lf 3342685) (lf 3288719403))) (node (node (lf 936845489248239752) (lf 16980091053) (lf 16175177963) (lf 138548129792016)) (node (lf 120407060603027) (lf 1712269) (lf 2072701) (lf 15704342574)) (node (lf 6912598055) (lf 16711868569) (lf 3424567) (lf 16912449637)) (node (lf 1080961228892078224) (lf 63229100089443) (lf 3506535) (lf 1080961228892078224)))) (node (node (node (lf 13355786375) (lf 12416622771) (lf 128108608413863) (lf 3359091)) (node (lf 99516339658901) (lf 47834058006599) (lf 1085497268139327664) (lf 10469359644)) (node (lf 221207) (lf 62128917192777) (lf 8658034801) (lf 15033172035)) (node (lf 1400875) (lf 1810525) (lf 3260741) (lf 1400875))) (node (node (lf 10403029131) (lf 8120639529) (lf 108807751488355205353373736) (lf 3375485)) (node (lf 118207768879239) (lf 126458200121478) (lf 66528306159701) (lf 475171)) (node (lf 123705863938193) (lf 63228026200147) (lf 3522845) (lf 138552290541646)) (node (lf 7315267629) (lf 139103053766813) (lf 3359063) (lf 7315267629))) (node (node (lf 5301985297) (lf 1414162721943142426) (lf 129758144512170) (lf 9664151568)) (node (lf 1269787) (lf 14698504331) (lf 138555110105268) (lf 16241680498)) (node (lf 10773348927599370633250) (lf 7852433491) (lf 3244331) (lf 136354072559706)) (node (lf 62125695688749) (lf 1843297) (lf 3440993) (lf 62125695688749))) (node (node (lf 1204243) (lf 1135011022027194524) (lf 15906726061) (lf 10200924184)) (node (lf 119857237680266) (lf 1062970472298791052) (lf 14020102025498824900668) (lf 16912449582)) (node (lf 126455112851618) (lf 16644751512) (lf 3309881) (lf 136354877866086)) (node (lf 63225878454323) (lf 133606435250403) (lf 3342697) (lf 63225878454323))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc22238c40b08e1 0x10523cbc319079e 0x105a3ccc291052e 0x17ba3cdc14b02a2) (w 0x19242a045ef8c92 0x1e7631b85668a83 0x10ac3b6479f8be6 0xca418647a18eca)) (q (w 0x18d631b86348f47 0x10823d2c0f30e11 0x10ac27247a787fe 0x1d5c079870c8f53) (w 0x15062a085da8f57 0x14f629e86470a2d 0x176c3d6c6490c8d 0x1ec61f587af8a2e))) (q (q (w 0x10543d9c5ef0c61 0x16023dac42b0f52 0x14dc2fa45818c92 0x18c23dcc41b0f6f) (w 0x1eee28b87ad8f5a 0x11323dec2e30729 0xbac18747bf8326 0x1f0e29d854a8f83)) (q (w 0x145a3e2c17703b5 0x14ec32947c78ca2 0xc3a2a5c54b0a2e 0x1f0418847c9853a) (w 0xf441eb87528f83 0x1f36196830e8f97 0x13fa3e7c22709bd 0x1f4628c84c904ca)))) (q (q (q (w 0x1f4e0f08439091d 0x8323eac3270579 0x11d424b47d7843e 0x1a9417186b08fb3) (w 0x9e408b47db8d52 0xe6c17583f28fbb 0x1f8613c87168fbf 0x16ca3f1c5e50bc5)) (q (w 0x17942da45b38c36 0x14d629a85768b6b 0x16222e5c6490b95 0x190c2c147e58a72) (w 0x17423f3c5430b07 0x1b3400747e58fca 0x1fa62e5863e8d9b 0x3a3f5c6e5001d))) (q (q (w 0x1b0400747ed8da2 0xa6c29985a28d83 0xac418547ef8aae 0x1fce32685168fe3) (w 0xf043fac32507e5 0xeec16b839a8fef 0x15a629b85688ff3 0x3f607f800901f9)) (q (w 0x3fe1ee83db0e59 0x15e23fdc1f904b5 0x1ff62a482370a72 0x15143ffc6370b85) (w 0x19242df480186d2 0x201629a85449007 0x193a403c091018d 0x14ec2b548098c36))))) (q (q (q (q (w 0x202e32186408ad7 0x5b229cc5390a91 0x166414d45498d92 0x1b96372816c8d93) (w 0x14ce0af85330aad 0x8e412d85830ae9 0x203626884b28aaf 0x117a407c043001d)) (q (w 0xf341f4481187fe 0x16c632485b09027 0x170440ac6430b99 0x147428c876c8b83) (w 0x147c291876c902f 0x206e240849a9033 0x1bb22bbc79d0aed 0xbb4185479d87b6))) (q (q (w 0xc9440fc3f3103b 0x208e1ee86ea9043 0x20961ed83d70e81 0x1062413c3d70ebd) (w 0xf7439e48298856 0x20b635e800e9057 0x1d0a362c6c5001d 0x1d92417c3db07a2)) (q (w 0xf44368483187a2 0x1d94290877e8da3 0x1f563ea849c9067 0x20d638680e10d5d) (w 0x1e32328c5e50ca1 0x206640c87690a42 0x1d4a29bc5370c31 0x20de355876f0752)))) (q (q (q (w 0x20e60e281d108c1 0x18c4300c6490c01 0x20f615a830e9077 0x20fe13581a904b9) (w 0x93e0b3816b049d 0x187a420c6370c45 0x119c24c461f8c92 0x21160bb87569087)) (q (w 0xc3a423c2b30621 0x15dc11948498626 0x213631d85249097 0x213e0af80010a9e) (w 0x139a0d5c1a30356 0x12fc27448518852 0x2156321862090a7 0x114a42bc61f0c61))) (q (q (w 0x14940004859858e 0x160c2f845258a4e 0x216e25d84fe8a4f 0x159242ec2bf0621) (w 0x54c0bf485f8c86 0x1c540d486fc82ff 0x14ee29d858a90c3 0x106a431c24109d1)) (q (w 0x564201486582ee 0x219e2c0863e8807 0xc42434c50104b6 0x10ac275486b85c6) (w 0x21be23a845e90db 0x21c61e883dd0e61 0x143a439c4bb0a15 0x142a43ac4bb04c2)))))) (q (q (q (q (q (w 0xf44345487788ea 0x21ee10284ac90f3 0x3a43ec3bb0729 0x217c31046d18da2) (w 0x129c23388728c43 0x21fe1e886f090bf 0x161c303c61b0c0d 0x1444114850a9103)) (q (w 0x2216102825a9107 0x972443c1a908ad 0x180a440c4571102 0x22262ba86038c86) (w 0x1442445c1ef00e5 0x18dc302488d88ce 0x14ec12c46238c46 0x22462338496911f))) (q (q (w 0x16da425c1771095 0x224e2cc85b78c76 0x1cfa2d5c63b0b55 0x14544364895897a) (w 0x225e234850290db 0x17ca44cc3510739 0xac4188489b8c6e 0x126c0cb844a913b)) (q (w 0x15dc0ed489f892e 0x13a442b84aa8aef 0x217c2294857897a 0x2286303845690bf) (w 0x166233ec67d001d 0x213614d8001109a 0x228e0fd8203109d 0x3a452c22909bd)))) (q (q (q (w 0x1fbc0af416182c2 0x1bac1ec86ec8fdf 0x15de2bb823887b3 0x229e37683d30ddd) (w 0x22a637583cf0de1 0x143a455c5e50c39 0xbbc28548ad876e 0x4842a083e6915f)) (q (w 0x22641ca80df073e 0xbb41cc454186a2 0x25407d48b1873a 0xf6c05681209167) (w 0x22de3218542916b 0x52445cc33307e5 0x145c3d684e89177 0xf9a45fc4bd117b))) (q (q (w 0x205432548c18f5e 0x231628b83891187 0x231e1e5851d0746 0x12c2464c2cb1099) (w 0x1f9c12e48cb87fe 0x12b2466c0e1116a 0x1392467c45904ae 0x108425884290976)) (q (w 0x234e0f8849891a3 0xb246ac46908a5 0x110424e48d7803e 0x236e079812091b3) (w 0x213245bc8b70b99 0xd9405988dd8676 0xd1446e40b386d2 0x237e17c849691bb))))) (q (q (q (q (w 0x19e2470c0e10241 0xdc2471c655024e 0xe8c1c648e58562 0x23a6022830c91cf) (w 0xb4c29885950b5d 0x11ec22e45af8002 0x178a476c2d911d7 0xc7c24648ab9156)) (q (w 0x201411a48ef885a 0x1be423a86fe900b 0x1232478c51f0a32 0x200409048f38632) (w 0x23d618a83ea9003 0x23de1f583190df1 0x19fa47cc1290d3d 0x19442e348fb825a))) (q (q (w 0x23f61b486518a2e 0x145a47fc54b11b5 0xe8c46049018c96 0x1904321864a9207) (w 0x13f4483c517120b 0x168e2d1829a9213 0x13fa485c02501b9 0x20242fa490d8c7e)) (q (w 0x10ac404c4150a2e 0x51c3fb490f8df2 0x193e32785169223 0x243c37a49138c36) (w 0x24562f285c6921f 0x140a47ec0bb11f9 0x6ca482c517120a 0x194a48bc20d0012)))) (q (q (q (w 0x145c12f89198a76 0x24763dd87a89237 0x165c2bd491f8df2 0x145c11a86530af7) (w 0x248e135869e9243 0xc2a492c26b1209 0x1ebc1f149278626 0x96a495c3131253)) (q (w 0x22ac1f1492d84d6 0x15ec11c492f891a 0x77403c865c9263 0xf8a036c06d0246) (w 0x24ce32386490bb6 0xc6437c851b1251 0x24d637c830d0dd6 0xbd417783a30796))) (q (q (w 0x24de23d86ff08ee 0x23f249cc3d70a2d 0xdcc49dc6ed0546 0xc7445d865c927b) (w 0x191c3248615091a 0xf5449e493f8a2e 0x1bfc28d893e927b 0xf5449e86fd0856)) (q (w 0xbbc233830d0dd6 0x1be428d82f505f2 0x11ec37f84770dea 0x6ca49bc9370de2) (w 0xe5437749418086 0x24de17c82ef126e 0x12e42328223122d 0x11fc49b83ff0962))))))) (q (q (q (q (q (q (w 0x24d248bc6bd05de 0x11ec17a86ff0746 0x244c30c49358796 0x1bc2489c48d0c33) (w 0x2ec1b34935926a 0x24d623b8934926f 0x24d24a1c12f0cb9 0x1b4248493585de)) (q (w 0x19242ed861507d6 0xc641e683650b7e 0x251605d812080db 0xc3437582a300d9) (w 0x11ec37f851d05de 0x1bd417a82fd0df2 0xce437883510dda 0x24d4377847708ce))) (q (q (w 0x19441b2406d922e 0x1bac1ec82a30ca3 0xbd437f851b061a 0xce437c82ef08f6) (w 0x245c03683730dda 0xc2a49ac4770dea 0xf5449f494786da 0xd4437789470dd6)) (q (w 0x24fe37a86f90856 0xa6c2f4863b0b31 0x105418b84c707fa 0x18c42fb848d0f52) (w 0x171c32485e50c2a 0xa8c21583650b7e 0x1bb418686eb07b2 0xbe417a86ff127e)))) (q (q (q (w 0x1aec37482ef08f6 0x119c22784a10de6 0x23c403689170672 0x1bd449a86fd0df2) (w 0x1764315406d88ee 0x86c14d84cd0b42 0x23bc18bc4e509d6 0x10ac29186150c62)) (q (w 0x16fe21584148b33 0x5b22e3c7ff06cd 0x1192478c4d308fe 0xbbc23f80090366) (w 0x1f432e493586b2 0xf8c1f383230246 0x13f432086430bba 0xe6a320c3cb0746))) (q (q (w 0x19043778357101e 0x11940bd8191031a 0xbe417a82fd0846 0x23c437f844505de) (w 0x119c35e84bb09a2 0x5ee03683ff122e 0x24bc214836d0841 0xbd43f886eb0632)) (q (w 0x264233835905de 0x1b41ff817b0966 0xe0c1e583a3122e 0x25041cd417b8df2) (w 0xbbc17c847f08ca 0x190637783ff0323 0x11ec37f806d02f6 0x1af449a417b8d7a))))) (q (q (q (q (w 0xe0c03683ff101f 0xd62478c91706e6 0x1bc249ac4b30132 0x1bba0bdc17b11e2) (w 0xffc35e817b0322 0x167414d417b80da 0x167618c89288323 0x23c621180210575)) (q (w 0x2506214893f8842 0x1efe21087bf084d 0x245a4a4c36d122d 0x1efc4a48383101e) (w 0x19040bd806d07fe 0x1b623b806d0d7a 0x1bfc28d84770df1 0x19fa036c06d08f6))) (q (q (w 0x97a0bdc241028e 0x1344285464181e6 0x245e1d18928901f 0xc4c179880f0dfe) (w 0x252616c83cb061a 0x252e09683770cfd 0x2f447d494d9182 0x25224a7c6bd001e)) (q (w 0xb1c230494980da 0xf2c48b4951833e 0x245e37c86eb0632 0xf1c34f81311181) (w 0x1bfc4a9c80f073e 0x25241bb867f122e 0x19fa48bc06d0796 0x4a41bb85410156)))) (q (q (q (w 0xef434f83df10fe 0x245c37782dd072a 0x15041b986f08a83 0x1bc41e0880e8a83) (w 0x245e28d85230dfe 0x24ce18c83cd1265 0xc4c19489431025 0x1bac2ed82d9061a)) (q (w 0x145c32389330c92 0x1bb41e686f90746 0x176c09488129293 0xc6428b86470c92) (w 0xbcc34f830d0dd6 0xb741ca839f077a 0x1be41e689490dde 0xb6418643cd8dda))) (q (q (w 0x1bd24a4c3251027 0x1b437c8917127a 0xf3437889490dd6 0x1b437c89170a82) (w 0xb741da8394927b 0x24f44abc6ef12ab 0x245c2a083cd0de2 0x145a1e6c06d0df2)) (q (w 0x229c37886eb1266 0xbcc1dd83c1061a 0x1bfc407839f05da 0x245c2a086ed079a) (w 0xe321e6c06d0df2 0x2e405988c901e2 0xd941b483450676 0x170c32586430b9a)))))) (q (q (q (q (q (w 0x19fa059c64d0c6e 0x2e61bc8369015a 0x1f02078c0f30719 0x18dc2f98415053a) (w 0x11741fa85170c9a 0x15061e5806d05b2 0x1bc437e842b0a3e 0x12d40b584de8b87)) (q (w 0x10c00780950366 0x11842e186ef1162 0x1b435e82d9108e 0x168414d45c389ee) (w 0x10542ec82a10b43 0x12c40af83f50aaa 0x12ec26384c9030e 0x18743d484eb0926))) (q (q (w 0x178c2f286390bee 0x147c49783e308de 0xe522e6c3190856 0xe8c37785e385ba) (w 0x1bac45485cd073e 0x1aec37486f10b86 0x1bf437c86f50de6 0x1eb427545c3879a)) (q (w 0x12c22f9c2411272 0x18e625d863787ea 0x12c425c822309bd 0x10ac28f85f28c87) (w 0x255c37a86f90dfa 0xf342e183750cfe 0xb64495830c8b87 0x1ba41d185cd0dd6)))) (q (q (q (w 0x1bf428f86f30d76 0x192e37683d30dea 0x252437582a31011 0x147c1e9864b0de2) (w 0x1bd437c86fd0856 0xf3427b864307ea 0x1732325c5c30dda 0xc3437886eb07b2)) (q (w 0xe541cf82f3076a 0x170c32586ef05ba 0x1bd437986bb0dd2 0x170e1e686fd0df2) (w 0x21ca2a0c5410de1 0x18c41f187a9073e 0xc6429e851f0bb6 0x1bc41e585410dd6))) (q (q (w 0x1bf4215851f00da 0x1bfc37a86f9079a 0x1eec27245418b86 0x12ec4a486eb07aa) (w 0x1b42a083c10a16 0xf3437e842b0a3e 0x170c37f86f50df2 0x150616e887c879b)) (q (w 0x1bfc2a083cd0ddd 0xc9c18643cd8b86 0x23022e1c2d90a83 0xf544a645cd825a) (w 0x192e1d1851d0dd6 0x1ba41f183150165 0x14741ea86f30d76 0x191c32485db0746))))) (q (q (q (q (w 0x106c0c2843e8167 0x2cc28b4185882a 0x147432586ed0546 0x170c37583d50dea) (w 0x70c0d940b3879a 0x10fe22e845f05c2 0x17d430d85c50171 0xa8c21f83f5082a)) (q (w 0x126c21483730dda 0x2cc3788331092e 0x1af42e186eb07aa 0x2ce1e686f500da) (w 0xf2c1d1892b113d 0x14641e6806d0de2 0x227a05cc0b30dfa 0x2cc05c843f8662))) (q (q (w 0x5b2059c3cd00da 0x88441c8497088e 0x12d428682ed05e6 0x97205cc4d1101e) (w 0x194c2cb858b01e6 0x148413086e70a2e 0x1bc44548511033e 0xbac19882f308c2)) (q (w 0x2e437e889f064e 0x1b435e80b30dfe 0x70c24d40b3879a 0xe5402182f30366) (w 0xb7423086bd1162 0x162e449829a8173 0xf3405980b90ddd 0x7d432e40b380da)))) (q (q (q (w 0x1b9a1e6c12f0173 0x17d60fc819f0c82 0x145a30dc5e50ba1 0x247c37a46479232) (w 0x191e323825a8c93 0x1be2325c3d70ddd 0x1bfa326c6f50b7e 0xe7c1d187ad8a16)) (q (w 0x145c461838a9013 0x224e214849890e7 0xc22454c3c10a15 0x7140d948c38546) (w 0xdcc276893e9233 0xb642888643123f 0x11c48c84b105da 0x2cc40883ff08ba))) (q (q (w 0x239a499c6bd00da 0x16242f285d101e6 0x1bfc1e585f50dce 0xb7417686ef0a22) (w 0x246416389330de2 0xffc25c845d008e 0x1af403680b31022 0x174622084968167)) (q (w 0x179648b851f0df9 0x5f2200c1590801 0x564202415382a6 0x6ce0aa81b282fb) (w 0x83a108c1570421 0x55c106420f82ae 0x10160ab87d6841b 0x1ea20d8c14d0361)))))))) (q (q (q (q (q (q (q (w 0x102421d45f58a3e 0x133620684cc8877 0xb52157c291055d 0xa4c16942d58526) (w 0xb4614982d085a7 0x133a21ec4090879 0x103426544cf881a 0x8260a782088997)) (q (w 0xd3a239c40b08e5 0xa541a5434f852a 0xd3614a834c8697 0x5e20d7c14d035d) (w 0xa4415641798296 0xaae14882aa855b 0xfe21fdc15107f5 0x5441fe43f982a2))) (q (q (w 0x1af6290886287fb 0x239a3d4c3d711b5 0x147c3e947d78796 0x1ed628f87b48fa7) (w 0x6aa2d7c2930b5d 0xa4c46441ab829a 0x23261e5890290c7 0x24ba46dc29511b9)) (q (w 0x4ac3d448dd8a46 0x14be297800091cf 0x2298c5310001 0x14ac00045298a52) (w 0x629680008a57 0x57a296c54f02bd 0x154c0af454f8aa2 0x57e2aa815e8aa3)))) (q (q (q (w 0xa6a2a9c59b0535 0x194c28b429b8b3e 0x14fe2cb853e8a2f 0x16922aac63b0bd1) (w 0x18ec2ae45978c76 0x14a631e85288abb 0x14aa2a9c63d0aa5 0x18bc2a7452b8c5e)) (q (w 0x64631781908a9f 0x1542000c6130001 0x184c14d45518c26 0x166e2ec85ba8537) (w 0x1682297c5d90a5d 0x16542b1459f8bb2 0x15c62ca85708ac7 0x3a298c5950a61))) (q (q (w 0x564007416582ca 0x5560aa800e82b3 0x3a0abc157001d 0x1b4c007416382c6) (w 0x168636a800e8b2b 0x3a2d2c6df001d 0x1a7400745bb8db6 0x17a6370800e8bb3)) (q (w 0x3a309c6d9001d 0x1c0b6400f8cb6 0x2e005816c800f 0xfea006c00d02d9) (w 0xa5c1fc416d852e 0xfee14b83fc87f3 0xfe20b6c40702d9 0x101c1fd43f9880e))))) (q (q (q (q (w 0xff61ed894487f7 0x2322317c1251199 0xf6c47e463b8a3a 0x194e19c86508c7b) (w 0x8ac006465b8166 0x1be4141828703d6 0x126c0cb84ed0bca 0x1be4198889f092e)) (q (w 0x1bac151865b0bca 0xd644a4808f0132 0x2cc03688a70dda 0x2054480408f8dea) (w 0x1b4e12084ea8d3b 0x1b4c215843f0df1 0x1bf433f87f30c6a 0x1b437a837306ea))) (q (q (w 0x1b5614e830a8da7 0x227a369c3d70da5 0x179437c833106e6 0x1bbc036808f0da6) (w 0x1b4e02e865c811f 0x71c17f86d98666 0xed41cd80430366 0x252437582dd08c2)) (q (w 0x832047c06d011e 0x71e04c81b302d6 0x1bac1bf81450da5 0x1b7e145849a8db7) (w 0x247c36d836d0f7e 0x11c1f981c70966 0x204417682d905d6 0x1b41ff845d0166)))) (q (q (q (w 0xb24461408f811e 0x11a445486fe838f 0x1bdc215848d08ce 0x71c37546db811e) (w 0x1b86074892c838f 0x230e04784010961 0x1a7a464c2850a1d 0x1c0ab48cd8282)) (q (w 0x3cc45a48fd8016 0x240e091813b0cfe 0xc4c19886db0df1 0x1a7c1e183f30db7) (w 0x240429b85830dc2 0xbd41f949178c9e 0x1bfc1e088a91233 0x1bbc32586e7122e))) (q (q (w 0x2ac490491783f2 0x19fc1eb81f902f6 0x2641ac891706ea 0x1bbc04784010966) (w 0x245e37e88c30dea 0xfcc1898325038d 0x1b8434f83c31206 0x24042d985390b06)) (q (w 0x24d20e3c64f0f8e 0x245c46185b386e6 0x126a461c08f0802 0x1204454490385f2) (w 0x146428f86ff0df2 0x245c2d986fc922f 0x23c20088c30962 0x19241ea86ea8b67)))))) (q (q (q (q (q (w 0x1922461c331064a 0x227a48bc6ef07ae 0x230c48b891f8902 0x12ec04784010c86) (w 0x245e37785b30dfa 0x24b621884330fdd 0x1bb445381c70dcd 0x100425c81f906e6)) (q (w 0x23c37b86ef0dea 0x16cc48b84d10dfe 0x245e4918500838f 0x1242491c39f0786) (w 0x192c29e492f8c32 0xf0437f89230c7e 0x18c40bd84e89247 0xfcc1eb86fd0a7a))) (q (q (w 0x1bf446186e71246 0x5ee2d984bb0dde 0x2454491c0ad06cd 0x24e633f89338f8e) (w 0xdcc1bc86ed114e 0x5ee0e3833902f6 0x1bfc37c8481087d 0x71e37e85190a3e)) (q (w 0x9741c684510a09 0x10fe2c188151016 0x1be419884ed11bd 0x150a282c6ff0a36) (w 0x22d41d4826b087e 0x50433f869f01e6 0xfcc3768123028e 0xcc4373850506e6)))) (q (q (q (w 0x134437f851b0df2 0x12ec04786f7038e 0x14bc2b9443f8a2a 0x16cc21f817a8a0b) (w 0xb6c416417b8dde 0x144408380fa887f 0x3ee25c80950c86 0x19fc3e385391169)) (q (w 0xdcc1bc86ed07b2 0xbac1f9812301f6 0x37c16f82d705de 0xed420088b1072a) (w 0xfcc0a3837e81f7 0x185437e83b50db6 0x23c07d83510a7a 0xc321ecc6f502f6))) (q (q (w 0x16ce375857385ae 0xd9432482a30662 0x1f1c48a83d90976 0x1bd41a886ed0672) (w 0x23c37e817b01f6 0x23c07d83510f3a 0x1e7449943d982f6 0x1bb41ec83790cfe)) (q (w 0x23c07d833906a2 0x71e0e380fb82f6 0xbd419885e50df1 0x7ac0f8800687b3) (w 0x55c2f286f9093e 0x134c27682df05de 0x12c425c8395012a 0xb5c37541579162))))) (q (q (q (q (w 0x22d406f805d0736 0x48c1da88bb0cba 0x1f0c1da83d907e6 0x55c19c89230b92) (w 0xdcc1bc86ed0cfe 0x3ec28a81c707b2 0x5ec1da808f0802 0x55e14283f281f7)) (q (w 0x23540bdc6070c9d 0x8320e3c6f70df2 0x1fa41c646db8442 0x9ac1d480e90a06) (w 0x18de19c8636914f 0x12e2491c3f51281 0x14c42f6493387ea 0x4fc1f9493d82da))) (q (q (w 0x1b9a09fc3c30666 0x255e1648945914e 0x255c34f813f0da5 0x23c37b86f908d2) (w 0x25660a083f292af 0x1bb44adc29d0c79 0x257619287f10616 0xbb41f989451199)) (q (w 0x1bac192895d058e 0x1be423480fb12ae 0x482047c08f0dee 0x1974093854b8a96) (w 0xf0c24d869f03ea 0xfcc05d80f305f2 0x1bb419881470dce 0xa2c1f948cd86fe)))) (q (q (q (w 0x11044a2c49d11be 0x233619880fb119a 0x239c4abc0b90939 0x1f1c2f985390852) (w 0x19fc19886e70156 0x23341b983750dfa 0x1c416408f811e 0x12d22f9c00b001a)) (q (w 0x25760fc88cd8672 0x19744afc05d0dd5 0xfca4b0c333064a 0xf041bf8961028e) (w 0x55a4b0c08f0dfe 0x1344407850f05ea 0x23c37f83c112c2 0x258e12088bc92c3))) (q (q (w 0x12ec4b2c3750cfe 0x258437e82f51152 0x14424b3c08f0dfe 0x1fc41778969850a) (w 0x25b6240896892d7 0x22ec32e896b12bd 0x24ca4b5c3c107e6 0x25aa499c1f90672)) (q (w 0x23c37f80fb12ce 0x23e4b0837312c2 0x1a7c4b0c0e31169 0x48c0a381410cfe) (w 0x1be4234890492cf 0x219c12e49058dee 0x25be22088de92d7 0x24da2e3c5c70a89))))))) (q (q (q (q (q (q (w 0x24ba4b8c7c7122a 0x25c4376492f88d2 0xbac1ca833906a2 0x25ce04786ef076a) (w 0xd441ca82d712bd 0x22ec0a3865d06fe 0xd9a4afc3b507e6 0x20b24bac3950672)) (q (w 0x1bba4bbc371056e 0x257e4b9808f12be 0x25ce22a803d05a1 0xbac1ca833912e1) (w 0x1742d94971876a 0x1104145849c8b67 0x19744b885b292f3 0xe522d9c3b51176))) (q (q (w 0x16cc376497185d6 0x23c377895f06e6 0x16ce15b8370811f 0xd441ca82d71045) (w 0x23c32583b50f3a 0x14644b786fc811f 0xf042f286ff0df2 0x23c1ec80fb05f2)) (q (w 0x1be424086de8bcb 0x1e7628c851f0dfe 0x146c37f84d11191 0x17941f9879d0dfa) (w 0x1be2464c08f07b2 0x1e7437e88c912f2 0x23c1ec80fb07e6 0x1fa41c5408f8bca)))) (q (q (q (w 0x91c12585f287b3 0x22d445b838a8bcb 0x48c0a3867f01c6 0x3a41ec85008f3b) (w 0x12941c543d984d6 0x160c40a85010dc2 0x9ac29e89010c7e 0x2b42e346e181d2)) (q (w 0x12322e3c34312ce 0x1fba3f4c50b08ce 0x1f4421b8439037a 0x18fc246849109fe) (w 0xcc1c748b58c2a 0x257e2cf85fc9193 0x248e253892309c9 0xd9422986070b89))) (q (q (w 0xd0c16482a307ee 0x25e6171839a92cf 0xfdc2fa883b11a9 0xe4c186483b897a) (w 0x258e25e896292f7 0xf624bec1490da5 0x11bc3f743d98752 0x25fe234848c8fdf)) (q (w 0x1b9a4c0c3430dd9 0xea43ce46e18dc2 0xe523cec1410d3e 0xc2419c8983858e) (w 0x1f1c3ff85b506d6 0xea41c549858fe6 0x12f43d6498781c6 0x8a428847ad8976))))) (q (q (q (q (w 0x262e11484da9313 0x46408b808d0141 0x139421484968143 0xf0c370869e931b) (w 0xd0c491498f873e 0x18d442088c30dda 0x259404786fb0fe6 0x1bec4c784bd07e6)) (q (w 0x18d449148c3811e 0x248e32487f31082 0x1442461c8c30df9 0x24624b2c50b1316) (w 0x23c48cc9650782 0xbd44b2498b8782 0x230c4c586fe931f 0x169c15748c38dde))) (q (q (w 0x1e5c21b80170aa6 0x1f1c31a85b509ca 0x9e434f498b8fe6 0xe7c1d2850f1323) (w 0xc643e387e307c6 0x6ec23949938df2 0x14424cac45908a6 0xe7c240899784f2)) (q (w 0x143a4ccc3a50d3e 0x9cc2f9499b84f2 0x126c22181cb133b 0x142c28682f3092e) (w 0x162c1a6499f8902 0x1eb63d689229343 0xe3c01c80810a61 0x14c201cc2c908ae)))) (q (q (q (w 0x12b404188631192 0x1eb4233803907f2 0xe842cf85a30bd6 0xa8c14f82a5073e) (w 0x1f8c1b2836707c6 0x1ffc42088150c06 0xc643f989010f8e 0x1aec37486f30df2)) (q (w 0xe637683430dd6 0xf8a041c2c91189 0x1f8c1b283890606 0x24043e387ff102a) (w 0x5c15747ad8fe6 0x6dc12e42af8f2e 0x143c0af86e704c2 0x1aec37984bb0982))) (q (q (w 0xe142534863873e 0xb241c383f910c6 0x167c2d385eb055e 0x10ac21c84370aa6) (w 0x1ba4379848d0922 0x145c29d83190742 0x1f1c2da87f31082 0x265a157c53d0c2a)) (q (w 0xe7c4cb486388ce 0x62c21d48c58d3e 0x248e45e88c989ca 0x1fcc31a83f70946) (w 0x6442fd860d132a 0xb24041833f0aa6 0x126a251c9010c06 0x268e23a899583ea)))))) (q (q (q (q (q (w 0xc4c18d80b90935 0x17ca4d3c3e3134b 0x1eb24d4c1cb11a6 0xf1c28849ab8686) (w 0x4a434f8279135b 0x11741638388935f 0x26c605983ff0672 0x26ce37c859d0de1)) (q (w 0xe24dac5330c21 0x1bf437882af06c6 0x259201cc6eb0df2 0xe7c250803908ce) (w 0x166425d898a8073 0x1ba4379853d1326 0x1bdc16486f90dfe 0xd8c37e846700da))) (q (q (w 0x67c40842af8df6 0xb241c386f704ba 0x1bcc28b898b0a76 0x192420783a10dd2) (w 0x144437384bb04c2 0xdec1b182af1012 0xe7c1d080390df6 0x1bf437886f91366)) (q (w 0x1bfa01cc6ff0dd6 0x1f8c4d342af8902 0x26c444f43878f8e 0x12044d788c08b33) (w 0x1bbc01c86ff0de2 0x1a7c15789969317 0xe44c5839f074a 0xe637f86ef0de2)))) (q (q (q (w 0x128a467c8cf071d 0x139a251c3e3062a 0x262e21c8493030e 0x16724c9c46909f9) (w 0xc0401c49a78746 0x269c01cc38307be 0x1bfc23a8386934f 0x13f42148890870f)) (q (w 0x18d41c384bd09ca 0xc4c480880b0fe6 0xe1e3e387e307c6 0x8640c5846d02bd) (w 0x167c27284fd0a02 0x128c19f84bd117e 0xc541c386f70106 0x1f8c31a880b07c6))) (q (q (w 0x1bcc3e387f31202 0x1be437e86bb0dd2 0xe8c01c4387934e 0x12721c3c3870073) (w 0x269e21484a383ea 0xaba4d8c06d0df5 0xabe233835f09fa 0xf8c04483151342)) (q (w 0x205440587e3071a 0xb2404189010f8e 0x1ba437989b10dee 0xc4c2cc49b186c6) (w 0x1f1c40a87e307c6 0xe1c37d89b11202 0x26322ccc59d0df2 0xc4c18a89a106be))))) (q (q (q (q (w 0x1f8c1c683e30112 0x24043e38635102a 0x1bdc16480830fe6 0x1bcc1b189b10b32) (w 0x1be41c386fd0dd2 0xffc32145998b3a 0x26860098368931b 0x2cc37d49b1854a)) (q (w 0x14924d9c7ad0672 0xc5436489b10066 0x20543f1838d07c6 0x1fcc48087c70ffe) (w 0xcec4d986f70592 0x166437687ad068a 0xe1c35d86e90de6 0x16661ff845c870f))) (q (q (w 0x26ce275821b0999 0x139201cc039070d 0x9e414743879366 0xd941c287969367) (w 0x26e605d8368936f 0xc2401b80130a61 0x62c26688bc9377 0x18ac1c3843b02ba)) (q (w 0x18d42a9859f0bf6 0x9cc287443b8fe6 0x110c27285f30976 0xe7c0fa849d0852) (w 0x18d437a84830cba 0xd3a266c3130fe6 0x26f61b28369010a 0x1b437b84530606)))) (q (q (q (w 0x119c37d89bf82da 0x12f446488be9383 0x17ec2f585b71382 0xeac2a9859f0d92) (w 0xc5418d84cd0dfe 0xe437e86e90de6 0x1ffc49d84870dda 0x240430187f30c6a)) (q (w 0xda41a389ba899b 0x175c0c8829f06ca 0x16f22ebc3b30baa 0xda4042834f1376) (w 0x260c229434f86ca 0xce446883ff0dee 0x240430187f30c6a 0x16f614e86fb0dde))) (q (q (w 0x1b437b82cd08a5 0x16f41b380b50a62 0x167c2d185eb02da 0x1bec1a7829f054a) (w 0x1bd435d86e90de6 0x240430187f30ffe 0xa9623387c70b6a 0x8ec13083cd051d)) (q (w 0xa9425e88bf09fe 0x48c24086ff0756 0xe437e84cd07d6 0x202c49d86ed073e) (w 0x119c3e387e31202 0x17ac2db89be854b 0x1bcc18a859f0d92 0x133637d84670dd2))))))))) (q (q (q (q (q (q (q (q (w 0x232618a829f069d 0x23463f986351245 0x13e42de811d06cd 0x26f44d283eb11a2) (w 0x17ec2f585b702da 0x154c2cf86c90876 0x1bd4243839f0de6 0x1f1c2da88c90fc6)) (q (w 0x1ba435d87f30ffe 0x154c2fd88d08877 0xfac08e83688b7b 0x12f42de8315053e) (w 0x10ec25089650dfe 0xe437e86e90de6 0x24ec24386ed073e 0x1f1c3f187f30ffe))) (q (q (w 0x6342f9429f854a 0x126413e827b084a 0x1394288829d0852 0xd8434f86ff06ca) (w 0xa7c1d683ab06ba 0x1fcc3ff8635054a 0x1bd4376839f0dfa 0xb742cc429f9276)) (q (w 0x3e4174839a854b 0x162e2c589bc8877 0xd942fdc3390165 0xf341f549238df6) (w 0x24ee24b84990626 0x11bc24881bd09fd 0xfe4254821502be 0x139421b859f0bd6)))) (q (q (q (w 0x210425e88bf1316 0x240440587f30c6a 0x13924c1c64f0a6e 0x1e9a4c5c48d09f2) (w 0x260c37d8923053a 0x1aec37486f3089e 0x269637a87f30ffe 0x22d410c81bd04d9)) (q (w 0x9b625e88bf09fe 0x6dc0af87d1035d 0x5b40e38455059a 0x1bdc234849104da) (w 0x1aec37486f3134a 0x240440586030a7a 0x17ac37c864f0a6e 0x167c2af858f0856))) (q (q (w 0x10a421c84370322 0x1bcc1d783ab1316 0x14dc3f986350dd2 0x157e37c83190c9e) (w 0x1f4624881dd1365 0x1ba437981290bad 0x16d43f987ff0d76 0xc643e387e307d6)) (q (w 0x6442ea83b28baf 0x1ba437983b38252 0x22d619c84b08bab 0x1ba42eb88c90ba9) (w 0x16d43f987ff0d76 0xc643e387e307d6 0x1bb414f855f0df2 0x24da14fc0390dfa))))) (q (q (q (q (w 0x1fcc3ff829f06ba 0x22c1a5429f8dda 0x2ca045c4a9094e 0xb7422e455f86a2) (w 0x11dc49d45d588ee 0xd4c07c882c8baf 0x2a49dc3950736 0xadc49d498b84e2)) (q (w 0xb1c2eb817d0842 0xc5421482c30612 0x128425e85bd09ca 0x1fcc31a86e90de6) (w 0x121c3e387e30b6a 0x2fc1b845d7881e 0x20b41c082b7134b 0xe541cc82df01ee))) (q (q (w 0x1bf42eb86fb06a2 0x1bbc14f839f07be 0xebc34f83ab0072 0xc4c18d89568baf) (w 0xc2401b82d492af 0x22c20883f705ab 0x1b242d685b712ae 0x139421484310322)) (q (w 0x210437486f3097a 0x1f1c2da87f30c6a 0xbc403a44118756 0x7c33f81371367) (w 0x28c2988371014a 0xf842d1812100c6 0x1ba43798313062a 0xebc34f83ab0d76)))) (q (q (q (w 0x269433f40118022 0xfac184812d053a 0x20b402e865d0022 0xb1c06f804501ee) (w 0xe7c1a883950732 0x1be2008c3af0d3e 0xc5418c85bd0822 0x12f41d586e90de6)) (q (w 0x175c20886f48b7b 0x4437d83630dfa 0x1f0c3e385b50fc6 0xe4377829f0a2e) (w 0x163c13684908823 0x10dc4c1819108d2 0x16f420886f90bea 0x4437d84bd09ca))) (q (q (w 0x1ba437983af0756 0xe437786fd0d76 0x1f0c29e829f06c6 0x202c3f986350a2e) (w 0x1f1c3f185b51202 0x2592136c64f0a6e 0x1bfc1cf84118902 0xeca2c7c4a104da)) (q (w 0x1ba437984e5086e 0x1f8c1f587f30c6a 0x4a44c843b38f8e 0xe7c1d984bb0a1e) (w 0x1f8c18c83eb0dfe 0x119c3e843b38f8e 0x214c4b2869f0476 0xfac09183b3075a)))))) (q (q (q (q (q (w 0x12842c786f90632 0x1fcc31a839f0dfa 0x193c29b87c70fc6 0xece01c826d0dfe) (w 0x10a424081f5093d 0x1bcc2cf862b070e 0x1d22c7c6ff0dd2 0xdc41c0801f026e)) (q (w 0x20b409080a305e2 0x163c1d6869f01ee 0xc6c1f086f90cba 0x1bf418983150632) (w 0xe5402280df07be 0x1bec1a8839f0732 0x2fc47d401f8dde 0xa741b883ad929e))) (q (q (w 0x11400f83eb0612 0xd441ca8399058e 0x1f8c13683b30df6 0x1f1c3e186350b6a) (w 0xa7c1cf85170fe6 0xa3a00fc0390dde 0x8ec130826d83ea 0x22fc25e829f8a02)) (q (w 0xecc20886fe8767 0x48c1f1831b0cba 0x1f1c460880b0fc6 0x167437c86fd1202) (w 0x23e22c7c4a1003e 0xecc37f85bd877e 0x48c1f1831b0cba 0x1f1c460880b0fc6)))) (q (q (q (w 0x1bbc37e858f1202 0x7c2ce86f90072 0xa9603682a48767 0x1bba2c7c29d1245) (w 0xa9637a86fb054a 0x17fc23682190a65 0x13f428084e50316 0x1fcc31a88bd11a2)) (q (w 0x26522ebc9011016 0x1bdc2eb84c7099a 0x1bf435d86f3054a 0x167437c86ed0072) (w 0x180c3f987ff0766 0x197418a83131202 0x1f1c3f183e30636 0xa7c45e42a5803e))) (q (q (w 0xa7e09189011016 0xa8c14f84c70b15 0x1bf437486f3054a 0x167437c86ed0072) (w 0x1fcc3ff88c10766 0xf8c18d865d062a 0xa9600f87c70fc6 0x1fcc31a89a709c9)) (q (w 0xecc25d899e8767 0xc6c32e83130dea 0x1bfc3e387e307c6 0x26e22ebc59d0df2) (w 0x1ffc2eb87d18546 0x1bf437682a50fe6 0xeb44bb42a5803e 0xe541cc82df012a))))) (q (q (q (q (w 0x34c17d8074875b 0xeb446f841d06e2 0xd44091812d0cfe 0xeb40598400875b) (w 0x1bec1a884b1096a 0x230414f84bb097a 0x1f1c3f183e30626 0x16f42508410853f)) (q (w 0x16f624089ae875b 0x268c258899f0801 0x1bec1a883b30976 0x197414f86ff075a) (w 0x1f8c1f183130636 0x167437c87c71182 0x1bbc152801f0dfa 0x814434401f8072))) (q (q (w 0xa7e0e281b28073 0x264a05cc0b9093d 0x1b42cc42a5897a 0xece111820c875b) (w 0x16622ebc4bb0965 0x1844238485385da 0x6fc0c3821b0a66 0x18d424985f509d6)) (q (w 0x23742f085df0a6e 0xd6a434c42b07c6 0x2554468c39b012e 0x1bc447cc3b505ba) (w 0x50446148fb803e 0x230e00f86f10602 0x1a7a491c33107e5 0x1bfc25e83d91186)))) (q (q (q (w 0x1bf437686ef0686 0x248a1ecc6fb11f6 0x230e00f86f112fa 0xbac07b835b0729) (w 0x1a7c0a083f30fbe 0x1be423484ff04d6 0x1bf437d84bd1186 0x1bc437b89011016)) (q (w 0xee448b435b803e 0x7c378835b073e 0x202c37e86fb097a 0x814255435b9202) (w 0xd6c37788c38686 0x1bb41ec87f31082 0x1bf437f86fb097a 0x37c3fd435b8dce))) (q (q (w 0xd6a1ecc399096a 0xd6e00f86f1011e 0xd9247dc2a306c9 0x258c33f49178672) (w 0xe6419c84aa929f 0xd6c1ba894e92c7 0x1bec37e801f0de2 0xfe4253435b8dfe)) (q (w 0x1bc4047835a929f 0xf0448c435b803e 0xd6e00f86f106b6 0xd6c00f897d0de1) (w 0x7e00f86f1011e 0x10f21adc2f908b9 0x1f8c1f5491992be 0x25de27c845292bf))))))) (q (q (q (q (q (q (w 0x217a010c02102a5 0xe641cd8339058e 0x108c010842090bf 0xc644b786f88043) (w 0xe7c460496f8626 0x255e22089569307 0x12624c8c2eb092d 0x17432e847703ea)) (q (w 0x25d24c9c01f0882 0xddc37680bb05ba 0xc641f5812d0cfe 0x1bc400f89930df2) (w 0x1f1c3f187f30ffe 0x264e23b845c92eb 0xfaa4d1c4030ba9 0x1f8c1518985023a))) (q (q (w 0xfaa4c2c3190f8e 0x1bb41bb867f025a 0x268c37c8319130a 0x1f1c3f189750dea) (w 0x25d637786f1003e 0x11fc4c2c0430365 0xf8a23fc45d08ca 0x255c00f49a58756)) (q (w 0x269e2f284f492af 0x119c23c84fd0976 0x202c1798497073e 0x11044ab83e30bba) (w 0x268c00f839f0dfe 0x255e23b84968bbb 0x1bc42ee859d0df1 0x17763778975073e)))) (q (q (q (w 0x1442468c8d10729 0x14424d1c47d1072 0x1a7c13c89bb88f6 0x1f1c3f183eb0252) (w 0x135c4d449bd8632 0x21dc22085110932 0x261423249a988ea 0x260a4c2c39b1346)) (q (w 0xefc34f89838252 0x1bc437785dd12ea 0x24660c489188bbb 0xd4c4bac0f70731) (w 0x1a7c49d82df105a 0xadc37f88c1075e 0x7c0be84410842 0x24fc1bb867f025a))) (q (q (w 0x5f400f83010882 0x24ee18c87b0905b 0x14f430a89410919 0xc04096867f06ee) (w 0x24ec4a0c319003e 0x5f441686f908d2 0x12a2416c6ff0dee 0x14cc0d784c503fe)) (q (w 0x131635d86f30ac6 0x168c1d584c309f9 0x12440db842f098a 0xb344778455091a) (w 0x1be40e3831908d2 0x18541fb86e90de6 0x1fcc420853d0c7e 0xb3637b89010c06))))) (q (q (q (q (w 0xa8c18189770115 0x1b242fe85b7030a 0x230418a83ab0b3e 0x14f42ed83f707d6) (w 0x180c3f988411136 0x1f44376408b9202 0x22c096867f06ee 0x1f1c48a82cd090e)) (q (w 0x1bcc37f882d0dea 0x1bec00f84e10dd2 0x177437b86f10dde 0xe5424089908117) (w 0x1104210893f06da 0x2504431869e830b 0xb3618c83eb0252 0x130e21484ed0fd1))) (q (q (w 0x61437c87af0599 0x18f20c2c01f0602 0xd742d142cd8546 0x18c25383150a62) (w 0xfac46080a9014a 0x142c4d7854b0976 0x176c35d86e90de6 0x2963f988410a7a)) (q (w 0x294096848111ed 0xddc42f867f01be 0x210430182cd0dda 0x14f43f989010bb6) (w 0x22c0c286f507ee 0x1bc437786fb003e 0x22e2ee86f702fa 0xe7c00f896f1251)))) (q (q (q (w 0x19fc1bb86ec814b 0x1bd4460812d059a 0x22c1cf801f014a 0xb74475408b8de2) (w 0x14b42ae81ae814b 0x1fcc42084a68153 0x37c19c88b0830b 0x48c056812106ce)) (q (w 0xed446882eb07e6 0x245429c83790cfe 0xdcc37686ef0f8e 0x1062045c08b003e) (w 0x9f428841af8852 0x9f42f942cd88fa 0xd2429844c584f6 0x168c37388cf035a))) (q (q (w 0x1aec37486f30742 0xcd4251455d88b2 0x19fc31d81330cba 0x1be4376844106ee) (w 0x1bec00f859d1356 0x1a7a2b1c08b0746 0xb361cf83a5059a 0x119c34f84c50a25)) (q (w 0x1674246839f074a 0x14f437c86150632 0x10a42768441088a 0x7c2b186ff0116) (w 0x16741cf89bc8b6f 0x1f6417989a88bbb 0x16dc00f85dd0df2 0x1be22b1c5630dfe)))))) (q (q (q (q (q (w 0x177618983190fb2 0xc2437c83130939 0x8414e818d0f2e 0x1f1c2da84210846) (w 0x16de2db856302fa 0x16dc16485630ded 0x26522b1c6f10116 0xc4c18d865d08ee)) (q (w 0xe8c2ce83e30df2 0x22c29e85db0de2 0x17f609683e68b6f 0xddc23d867f1012) (w 0x22c29e85db0de2 0x7c2db86ff09da 0x1f461a188fa8f2f 0xa9c150855d0bf9))) (q (q (w 0x1bdc16483f7082a 0x176c37884290f2e 0x210444d861b0a7a 0x19fc48086030fe6) (w 0x24543e886ed06ee 0x22c2b186f50f8e 0x23123cbc01f0df6 0x17741f583e30262)) (q (w 0x1bc42db86ff08f6 0xddc33f853d0bb6 0x1f1c48a87d10dda 0x1bec04585630dea) (w 0x2e22dbc797003e 0x1bc205cc1330626 0x19fc29e85db0bfa 0x1f44376813386ee)))) (q (q (q (w 0x158c37a87c7122a 0x177600f86fb0116 0xb2415382a10ab9 0x542ae45fd87ee) (w 0x17f4184841b062a 0x1bdc16483f70bba 0x226c42086030b6e 0x1fcc48085b50c36)) (q (w 0x1bc42b186f50f8e 0x24e2184c6fb0116 0xdcc376834306f2 0x1bec00f83090ac7) (w 0xcc44ab408b8116 0x24fc1b680b28613 0x126a2dbc7a707fe 0xf9c1f183cd0626))) (q (q (w 0x1b4429880e8bbb 0x1e5e1dd880e8bfb 0x11a446e47d180da 0x131434f47e98632) (w 0x20261cf83a50a1e 0x12c437c84410801 0x1bdc21484ed0fd2 0x20b605581208fd3)) (q (w 0x231617c82ef0729 0x2312475c0a306e1 0x4a44af48ef86a2 0xc64261869f0c3a) (w 0x110422286f9098a 0x19fc096863a8987 0x1876378801f06ee 0x1eb419c80b30115))))) (q (q (q (q (w 0xcc46d48f78de2 0xf8c4d887d7062a 0x1f1c2ed89150c36 0x23dc37b82c90a7a) (w 0xe8c30e86ed0f5a 0x187637886bb0de6 0x1fa41f180b90df1 0x16d4008859d1182)) (q (w 0x14f43e385db0a72 0xddc47780b30cfe 0x1bbc378801f06a2 0x1172008c08b0c3a) (w 0x17143db841507ea 0x166437a82a306ca 0x2cc036833905ba 0xc644bf406d8dde))) (q (q (w 0xa8c48b84b08173 0x11043d6c6f50802 0x185448a80b90df2 0x1b437b853d0f8e) (w 0x1bc400f842909da 0x44376808b0c3a 0x24541d5834e80db 0xa8c3e3859d0b6a)) (q (w 0xa8c32d47e98632 0x22c18085b70dea 0x196e03680110dda 0x269424888c91231) (w 0xc6423480b90fd2 0x16d429e86150bb6 0x264205cc7c7122a 0x24da3f4c395118a)))) (q (q (q (w 0xf8c1cf87e90672 0xabc1b247e98dde 0x133422983ab0606 0x1fa4189849708ce) (w 0xc0437a893f07ea 0x1bdc37f86ed0942 0xc0e4d2834e855f 0x14f431f889109f9)) (q (w 0xeac2c5434f8626 0x12ec1818315069e 0x10041b283390962 0x1be4157840f0546) (w 0x16d448a86030172 0x1f1c48085db0c7e 0x1b432d86f70a7a 0x1bfc30e80110dda))) (q (q (w 0x138435d86e90de6 0x1bc400f808b0942 0x11ec4a9867e8023 0x4400f86f106ee) (w 0x1edc20a406d8116 0x12cc2e283f50173 0xd64151809906ca 0x17f405986f50672)) (q (w 0xabe37684d10852 0x23dc2da8915136d 0x1bd415186f10f8e 0x441c182af0b6e) (w 0x1bb4180808b003e 0x21dc37c42af80da 0x134447b82af073e 0x1bb40458011003e)))))))) (q (q (q (q (q (q (q (w 0x1f44377406d80da 0x22c008801f00da 0x1be4404859c80db 0x13443788441088a) (w 0xabe0458011003e 0x1bc42ce899f0df1 0x22c008801f09a2 0xc0c12588088607)) (q (w 0x134437882af09ea 0xabe0458011003e 0x20c40481690419 0x12c4259833906aa) (w 0x134437882af0802 0x1bdc0458011003e 0xabc3d6408380da 0x1f1c48a80830dda))) (q (q (w 0x22c008801f09a2 0x23bc3cb408380da 0x74426189a6855f 0xc0c1cf880f0a1e) (w 0x22c00884d10de2 0x194c2584303803e 0xc0c37a84010546 0x20c37782af0dda)) (q (w 0x22c00884d100da 0x1440394011803e 0x1b649a84b0803f 0x46008808f0115) (w 0xd94041c2c70da9 0x1bb2045c343118e 0xf8c189808b1296 0x14f43e385db122a)))) (q (q (q (w 0x22e00886eb0c76 0x26e2181c4bb09e9 0xc34375434f853a 0x4437582d70022) (w 0x14f42ed83e30626 0x1bec37f808b0dde 0xc4c041408b8de2 0x186c1f183650712)) (q (w 0x14f43e385db122a 0xd0c261c0110dd6 0x1bec37881330dda 0x13361b687c08267) (w 0x1bac1dd82d7072a 0xb5c468458b8022 0x1bbc2c585b58776 0x22c00886eb0266))) (q (q (w 0x4ce0e481b28117 0x129c2568217099d 0x162e23e850c842f 0xe6a2dbc2e70365) (w 0xb643f845c5877a 0x187623d89648bfb 0x194e1f183131025 0x1f1c3f180110dd6)) (q (w 0xc323cbc6f10cb7 0xb8c18647ad85ce 0x1fa616c89928fa3 0x4437582b1061d) (w 0xac419387be9013 0x1e5c0be88090116 0xc3a404c0110dd6 0x1f1c48a834f869e))))) (q (q (q (q (w 0x1772448c0110dd6 0x224437645dd88ce 0x232625e85009123 0x1bc4404892b1121) (w 0x6c2d382aa9013 0xc7c25f84170aa6 0x1be448786490856 0x1bd400886e90de6)) (q (w 0x1272448c7f31136 0xa7420a8429079a 0xf8c44886f5061e 0xfdc00886eb1182) (w 0x1fcc44d853d0bb6 0x1bec1b186fd0dea 0x224616b830a879b 0x176c1e6831307c5))) (q (q (w 0x6dc22a43cd8a7a 0x60c0af846b091e 0x130427584170b3e 0x1924215831f097e) (w 0x1aec37486f30df2 0x14f4318861507ee 0x240430187f31136 0x177422948ef8dea)) (q (w 0xc4c37b830b058e 0xf442645dd87c6 0x125c233845308aa 0xd1c00c84290862) (w 0xd941b48415067a 0x23bc2ee829d0836 0xf3437683e30626 0x1bac35d86e90de6)))) (q (q (q (w 0x14f42ed83f70022 0x1fcc44d87c7122a 0x1bf437a89010c06 0x169a19ec6fb0dee) (w 0x202419e43478aa6 0x22e04586f10f2e 0x105a19ec2771339 0x139a0b9c43302e6)) (q (w 0xefc4cd43cd845a 0xcf428745dd8d3e 0x2026163830c8f2f 0x231e0598339118e) (w 0x22c463855f0ddd 0xc4c00886eb0dfe 0x23de37887af07c6 0x130a47dc2d90759))) (q (q (w 0x1f4437745fb8bf6 0xc4c47b86ed0bf6 0x22c37887af07c6 0xe222fdc0110dd6) (w 0x132a31bc8d50c6e 0x24da265c59f0c56 0x13f410e84cb06be 0x14f43e3863f122a)) (q (w 0x11a437486f3120a 0x252c37686f90dee 0x1ebc1f383e3063e 0x128437886ff0bf6) (w 0x132e37e86f90116 0x17ee378894d0df9 0x169c31e80170559 0x1bcc261833b0aa6)))))) (q (q (q (q (q (w 0xf8c207831f0dd2 0xab63d780110df2 0xab437781290bb9 0xab63d783e709a2) (w 0x1bac187829d0ca1 0x100425883390022 0x1ebc1f18313055a 0x134432d85fb0dda)) (q (w 0x22c37886fd0996 0x1ebc42483e2855b 0x132e00886eb0562 0x1bc22a9c3ff0f7d) (w 0xce426144cb8996 0x26822eec6ed131a 0xc2c29885fb853a 0x168c31b82c7059e))) (q (q (w 0x13f4189831f0976 0x245430d860307c6 0xcec1a285db0c7e 0x130c29e87c71202) (w 0x1bcc2ee86f708d2 0x1bfc37c86bb0dd2 0x177637680110dd6 0x71a1d6c2e30759)) (q (w 0x15542d5816d12e6 0x13f418f84c70d92 0x176c31f860307c6 0x1bdc234853d1202) (w 0x132c2ee86ef075a 0x1bac37486f3081e 0x138437c84a10022 0x1bc404582ad0dfe)))) (q (q (q (w 0x6f40c381e4838f 0x1bdc4828469091e 0xc7c2d188c70ae2 0xf8c27583130646) (w 0x131c2ed86150c62 0x1ba437986490a7a 0x1bd421580110dd6 0x12ec32441e58df2)) (q (w 0xd442af84010962 0xab437f81e50dde 0x7960e386f10116 0x57c28181bd091d) (w 0x105c2cf81830fde 0xf8c27583f5063e 0x18c431f889b0962 0x12ec26485db0c2a))) (q (q (w 0x14f43f983390676 0x1ba437984c30c92 0x1be437a842b0d76 0xc4c2c7830a875b) (w 0x1f1c2ed891507c6 0x1bac37782e30a7a 0x14ca2afc4a10022 0x123c27581bd030e)) (q (w 0x1854318831f0b46 0x241446e84c9098e 0x1bdc23486490a7a 0x79437683ad0abe) (w 0x1bfc0e386f50856 0x1bc435d86e90de6 0x71e15686f90116 0x79600888fb0dd5))))) (q (q (q (q (w 0xb3c18585fb11b5 0xe1c2448453058e 0xa6c2aa862902da 0xf8c189831f0d92) (w 0x176c31889150c06 0x14f43e389010676 0x1bcc0f286f70986 0x1be425086bb0dd2)) (q (w 0x44375840f09ee 0xc4c2b941e58dda 0x1ebc19dc3e30537 0x1bac26581e50dde) (w 0x71c15686f10022 0x22d41c541e58116 0xa7448780f307ea 0x1f1c25d861b061e))) (q (q (w 0xf8c18986e70c92 0xe1e00886eb0f5e 0xb8c14e892710d1 0xfd4200864d089e) (w 0x18d42fa84bb0962 0x1bcc2ed85df0bde 0xcec37a86f90d76 0xe1c377835109ee)) (q (w 0xe3219dc0110dd6 0x3cc1c3c7c70c36 0x192431c890e875b 0x130c48a89168987) (w 0xc4c187829d0f8e 0x4437587af07c6 0x71c0f2833b0dda 0x71e04586f1055a)))) (q (q (q (w 0x125a0f2c2d90f45 0x251c05942ad85de 0xbbc186433b85b2 0x1bac19384970997) (w 0x157e0e384410022 0xc2a251c32f0945 0xa74193857185b2 0x200c059833906ca)) (q (w 0x2ce32986ed0bb6 0x15cc24b84ed00d9 0x1974197830d05de 0x2cc20088c1025e) (w 0x157c4a680110dd6 0x1bf40e3808b0de2 0x157e15887c08167 0x1004321836d061d))) (q (q (w 0x1bac045833b0abe 0xc9c05984e10022 0x22e00886eb038e 0xdea19dc0bb0f51) (w 0x22e04580b309c2 0x227a265c4cb113d 0x110c469458f85de 0xce41de83988bbb)) (q (w 0xd9c06f86ef0d3e 0xff4373833b11c2 0x200c2f387c30176 0xc3c375433b8bb6) (w 0xac448f45df8022 0x138400886eb0bbe 0x177e00886eb064e 0x177c376833b07cd))))))) (q (q (q (w 0x71c059808b0b7a 0xa6c1f5408b8de2 0xe8c377853d0bb6 0x1bac37f86f10116) (w 0x110401040b38022 0xa6e1ab8974838f 0x1bb4008855f0dd5 0x25c04888e48677)) (q (w 0x4440986ea8b7b 0x14f42ed83eb0626 0x6c20a45df8de2 0x114c2ae8489082e) (w 0xfdc4778217070a 0x1f1c30d86f509ee 0x226c48088550c06 0xc7c2cf862b0fe6))) (w 0xe8437486f30df2 0x10bc08b0de2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,70375053058094),(15,6494033124652764766344),(16,127558852821160),(28,316950433269082897175210844186),(54,1099011914909565142),(65,114363101438023),(69,1008876691584155694),(71,16309297198),(80,66497856865312223794495628),(82,139103993348315),(84,2028384577127457100133599765872650),(89,9298167889841197793312),(92,1914087023150121030),(120,12765570287955624935483),(125,133606099656750),(126,14631010459),(127,14362984543),(153,15906201738),(159,15100780689),(169,11275657350),(170,94018043199622),(171,123709823779005),(172,124804368777350),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,194621209362531),(185,1612355193965133865),(188,10847144907794660253702),(189,24361566302),(190,16242262243),(191,15436415143),(194,4722888963654916227154),(200,1787984033285210178),(213,2170465435547780508135207559380998),(215,1612416766616059942),(216,10994736874783114616842),(217,11544125578),(227,1121528813870399656),(242,15772278929),(260,11289920815357093109778),(262,12081062034),(263,16241819827),(264,16241811602),(267,344405636829372117168475725545710513954862),(295,136351858401432),(310,1085470876638642321),(333,1094495670428213395),(335,12684976266),(338,940873120095347694268727517276),(341,12027664488512367419398),(342,132506722107595),(343,1139547611231641815),(358,76473228839516006880337966),(360,1486237360290619402),(361,1486246156383641610),(362,827043686533885362014318616646),(385,136904768422005),(388,132506923630817),(395,62476312257366017395436925937101897794),(413,1040401888975700014),(414,139100905865262),(419,1472732059369275458),(421,12470404365078758055954),(422,12470512451469814947858),(423,1540345435662303319),(429,129207784677578),(451,4722789871818260430874),(470,4722789871818260430907),(473,16443138194),(486,113643749955257345633574951),(492,777500098112323837167787278395),(508,194620672491619),(509,194621209395299),(510,157236001505306),(512,15705358563),(513,16242229475),(514,12416606354),(520,1139547061408899292),(541,1058466873409249419),(542,13282196222757367775272),(543,932356733094903854),(568,1639378441399517228),(569,1639378441600868396),(575,129207784521883),(593,132506722099345),(609,4929219814427195732430548265123886),(610,1139514620849135662),(613,1117025214175772879),(614,14430134479),(615,13724936103172250435636),(642,11326598117525976858630),(651,28992077918),(658,14351864145614343323654),(659,2941243),(660,14499438098204019736582),(661,14647012050793696149510),(662,14315123789751604543522),(663,14942159955973048975366),(664,15089733908562725388294),(665,15089887040847405711394),(666,3449143),(667,3481969),(668,3514655),(669,3547451),(670,27717009502),(671,3547421),(672,16174932170),(676,963869287847886934),(677,576512431497625622),(679,14647165183078376472610),(680,14794739135668052885538),(681,9150679567226556440774),(682,3187043),(683,2213875028713502097430),(687,15503909071),(689,75263933882367815954685998),(692,3481903),(693,3547439),(696,129206576603334),(697,14698545359),(699,1844890605994411081750),(701,3547447),(704,3383611),(705,3416379),(709,1139544861915447469),(711,1117025214175772875),(714,80273610948709),(715,3187015),(716,1094504467595583690),(717,3318099),(718,4722875442960161013839),(719,1824012830304174146),(720,1035908187906162790),(721,1837523629186285634),(722,1089951383434608754),(725,3187019),(727,32039412249651836778266630),(728,3383631),(729,1040449725516660871),(730,1139543761330290895),(731,1058459725510049963),(733,1080944184179867760),(734,1040449725315375251),(735,13208413754460270772294),(736,2842967),(737,16175161551),(738,120410080518298),(739,557121681185835137880675434521),(741,3383643),(742,576514084926357529),(744,1121528814205984976),(746,132506923581659),(747,133605830836341),(748,702641815480746012),(750,132506990731433),(751,8670978591335073038368),(753,129207382008018),(754,136901614207022),(756,1116972981198831736),(759,3383655),(761,98967590600750),(762,1693419988130340967),(766,1058472920455184591),(768,3383659),(769,3416427),(771,3481963),(777,1053922586415644778),(780,24764219486),(781,3514715),(782,1139547061408850140),(783,3383667),(784,3039535),(785,3039595),(791,3210003717241516040217),(794,3449209),(797,68725987041312),(798,8590647366),(800,1414180314733232170),(801,1135043461848514770),(803,4722789854223926706202),(805,14630510638),(807,28455207006),(830,684627416971264024),(846,23287824478),(862,1693419988130209817),(864,80273610948666),(866,927821796849270862),(868,1747451636638875714),(870,981864992377716826),(872,1008886590141939807),(873,9664323630),(874,114363102478407),(876,123709084524590),(877,12685041810),(879,132506990543009),(880,316950433232094833437697228829),(882,1135006073687965820),(971,1139544860908650542),(972,196819561537603),(973,196819561537571),(974,557121681554770019354866761774),(975,2941231),(976,9150621011627119288416),(977,13893189777),(978,123151745507355),(979,1094503917638443206),(980,1288079525166710806),(981,126458467762203),(982,129206576603275),(984,576514084926259232),(985,3088743),(986,4464634545523806453830),(987,3481959),(988,1914086473058533414),(989,25301090398),(990,1058466873409683663),(991,1117024664487215302),(992,1695942),(993,3547423),(994,1360143715536330794),(995,28723642462),(996,13960339527),(997,15034171487),(998,123708951281809),(999,138555110105273),(1000,129207314809039),(1001,13577348635934796931113),(1002,8892375605098747134086),(1003,12765709902292852490266),(1004,1139543212648366288),(1005,7490080713748104462364),(1006,9335043381186522202252),(1007,1013430877135569050),(1008,103914385932346),(1009,3514721),(1010,2842939),(1011,2580767),(1012,132506923581647),(1013,1134987379708313724),(1014,1008886590141939808),(1015,20771479616325677961960456857401491490),(1016,1040449725382910154),(1017,28186771550),(1018,123709823770784),(1019,139103322103968),(1020,139102919450778),(1021,1414228693312036890),(1022,157783676993558),(1023,3449175),(1024,3468379737510031605782),(1026,157783677091862),(1027,117658147283078),(1028,13960339531),(1029,3416445),(1030,1139547611231699122),(1031,1139547611231781084),(1032,1094504467595583658),(1033,15772287183),(1034,3416411),(1035,136354475286653),(1036,136355549806721),(1037,139104395854000),(1038,121509995208902),(1039,1013424279260807328),(1040,123708951281824),(1041,13825204270),(1042,14631485535),(1043,136354072559711),(1044,13208413754460270542886),(1045,136353267253343),(1046,1288081172622163993),(1047,15034138719),(1048,126458870415455),(1049,1117019166458519654),(1050,126454307012635),(1051,9298167939323382202461),(1052,129206173802669),(1053,37783396492999086157127754),(1054,127007553347719),(1055,94905289007684416478355482),(1056,3449203),(1057,132506721845357),(1058,1035947767102824487),(1059,118211393175687),(1060,13893156945),(1061,1364647315700596783),(1062,247613397955916365074981273606),(1063,2028404384168011861222355525255174),(1064,13873000952519625441336),(1065,1094504467595583709),(1066,3416435),(1067,38690238458685343312314418),(1068,1630414672786972770),(1069,14020628948305098670140),(1070,1035945575932575878),(1071,7505387898412236316570225952514146),(1072,136347495784491),(1073,139102986149997),(1074,1612345298024710191),(1075,3121467),(1077,129207314800838),(1078,13872496541113814605880),(1079,1139543212648317098),(1080,15034073183),(1081,4722789871818260496410),(1082,139102985822269),(1083,1139544862318485724),(1084,123155503636504),(1085,1666395090623021115),(1086,139102919475402),(1087,15033163822),(1088,32644945066126123295129626),(1089,139104060407989),(1090,1414193508939948058),(1091,13355929156954310008879),(1092,2974007),(1093,761196307687768200),(1094,139102986403949),(1095,1950091627960090666),(1096,120410483581126),(1097,132506990280809),(1098,9298086821201158496334),(1099,114852675792884724251983932),(1100,1094495120404332698),(1101,3449191),(1102,127008023109834),(1103,1117025214578606288),(1104,1914089222441615402),(1105,2028404386283890317982686632820742),(1106,138555110105277),(1107,316950432973840415854866948125),(1108,139104597410017),(1109,3023201),(1110,1139544861244612796),(1111,139104597278923),(1112,14698561690),(1113,98416760938634),(1115,2842911),(1116,123709823385745),(1117,15101296785),(1118,576527280542302264),(1119,4722929499351238295608),(1120,576514084926357536),(1121,13651113095329869389883),(1122,15906595026),(1124,114852675792889122835365948),(1125,1099011915513651410),(1126,134156727500883),(1127,503678057627796674783938580335646133010491),(1128,1089992070801309898),(1129,132506990739625),(1130,13356005721448725102666),(1131,109412682498185),(1132,1121528813870252208),(1135,132506722214096),(1136,10551960980964577091606),(1137,702645114417455128),(1139,10551947470165225160721),(1140,114363102093451),(1141,118211594469399),(1142,139103993348303),(1144,8560329705974331457735),(1145,111225898279994892219064399),(1146,106390194929471083222999072),(1148,1090000317541212374),(1150,810746350761476242),(1151,4722789871266356789270),(1152,27918336094),(1153,132505983910064),(1155,25569525854),(1156,4722929496601989464156),(1157,55616491349509745386070151),(1158,15200693646216236204092),(1159,594280736814521845436060844078),(1160,139103322103961),(1161,4722875449008146071632),(1162,3514711),(1165,4722789853673566847002),(1166,4722911482203815600222),(1167,1139547061341700304),(1168,576512433108434966),(1169,132506252443808),(1170,38690238400127003955519517),(1174,2454431560583631633385445453561890),(1175,38690238422652149052342320),(1176,238047623168022),(1177,133597307232307),(1179,188022797295698),(1181,4722875442960160907296),(1182,282281160218219458583758716934),(1183,1044962122311319758),(1185,79171347136545),(1186,132506722246864),(1187,968389932321726666),(1188,15772426447),(1191,111838699131638170830815314),(1192,129758143275051),(1194,129207717552338),(1196,123709823778973),(1197,13355712599),(1198,134156726722611),(1200,10551947485558857768985),(1201,111833755868118619438080050),(1202,1139547061408858332),(1203,284758853980834212433132970063),(1204,139104060407969),(1205,1715904447336759322),(1206,139104395952289),(1208,120960977617105),(1212,1058466873409659034),(1213,986404330831208603),(1214,123705863299118),(1216,963833548283469870),(1217,995365892903387165),(1218,9335110971469044867274),(1219,12765709900643585114141),(1220,1139545411738632373),(1221,851274898848587915),(1222,9298276039463637147858),(1223,1139547061408727249),(1226,132506990542993),(1227,139104060407965),(1228,9335137922139785224238),(1233,1139539913106604205),(1235,1121530463204507694),(1238,139104060145821),(1241,936860333661888648),(1242,13466573562360965169186),(1245,139103993299132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209567,get4 s2209567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac10b85df0ded 0x1bc4059853d0bb6 0x11742db845e842f 0x14c2166c475059a) (w 0x105430883490036 0x11cc46781ad082e 0x125c0dd86e70852 0xb1c240845308b2)) (q (w 0x13dc35d86e90616 0x1bdc1fb84870dde 0x119c40484528037 0xa7420a8429092e) (w 0x226c1f583130036 0x176c30d860310aa 0x14f43e389010fe6 0x85c16686f707ee))) (q (q (w 0x1bec19d86f50806 0x22c05986f10dde 0x139200dc0110dd6 0x245431241ad8c62) (w 0xd9418987c8842f 0x1f1c2ed891507d6 0x1bc400886eb0a7a 0x1bbc37d801b0686)) (q (w 0xac416b83108037 0xb3600886eb0036 0x24541f58313069d 0x1bc429e87c70bb6) (w 0x4437582cd0dda 0x122424b86f8859b 0x119c14e84150852 0xfac2298313061e)))) (q (q (q (w 0x1fcc2ed86031136 0x1bdc1fb853d1202 0x1bc41ca87bd058e 0x44375808b073e) (w 0x1bec16686f50036 0xd2617189848677 0xfac42f831312f5 0x24042ed860310aa)) (q (w 0xd2437b83f70a7a 0x2cc045839f0de2 0x100c00886eb0036 0xcec37d82cd0dea) (w 0x134426186fc8037 0xc3418788af053a 0x6c1cf80110dd6 0xfac189808b0166))) (q (q (w 0x218c22942cd8de2 0x1554186816d058e 0xfac189831f0d92 0x1f1c48087e30c06) (w 0x1bac37486f30df2 0x6c250839f0022 0xe9434f83a10166 0x266437b86f10116)) (q (w 0x22c37780b3081e 0xc2a19dc5df0de2 0xacc21f434985de 0xa741b286ed06aa) (w 0xb3419c830f061a 0xc4c00886eb0036 0x227a166c6f107d6 0xc4c1668481101e))))) (q (q (q (q (w 0x1f1c48a87e307d6 0x2cc00d839f0676 0xe5200dc6f10116 0xb3616b87f912f6) (w 0x2cc19dc08b073e 0x6e00886eb0036 0x1bc400d83130f61 0x2ce45584928037)) (q (w 0x1bba1a7c2b11121 0x22c37f83a30ae6 0xca400886eb0de2 0x44375812f0cba) (w 0xd9a1c2c6f10036 0x26041c7443f8686 0xc3418782c70562 0x1d40ca84c48987))) (q (q (w 0xd0c1b244c580f2 0xbc4262851086cb 0x48c1cf830d05de 0xe1404583a50d3e) (w 0x4437586f10036 0x4437586ef0652 0x22e378801b1286 0x22c008833b0dd5)) (q (w 0x443758329070a 0x6e00d86f11286 0x6c045c32512b1 0x6c1e180110dd6) (w 0x1bbc1d486e08677 0xcee19d869f0dfe 0x15ca1c2c7e504b9 0x1bac00d84c5864a)))) (q (q (q (w 0x1bea19dc33b0022 0xcee00d833b011e 0x6a2aec4010c85 0xf0430e45638ac6) (w 0x158c00d833b0b6f 0xfdc48745df8df6 0xc3c261829d0dea 0x44375801b064a)) (q (w 0xfcc0a0869f01c6 0x4437583250782 0x1f1c30d801b0676 0x177c37b85630dfa) (w 0x144a261c6fb0dde 0x125c0cb84ed067a 0xf04289c4810936 0x1bac00d833b064a))) (q (q (w 0xf0420845638022 0x130c2b1801b0676 0x158e3dd84ea8987 0x130e00d808f0985) (w 0xcec26183b70599 0x6c00886eb064a 0x111c27687968023 0xb3617c850c8037)) (q (w 0xcee22384ed067a 0x125c2838483134d 0x148437e85130676 0x147437f85230df2) (w 0x1444469833c8677 0x6e179801b0902 0x148c37c85210dfa 0xcf619d851d0dfe)))))) (q (q (q (q (q (w 0x1bc2261c4d70a19 0x7d4369433d867a 0x177e008851b0df2 0x11dc37689670ded) (w 0x1bf428d86f906e6 0x177c24d84670a32 0x110437a80fb0df6 0x1bf428d86f90dd6)) (q (w 0x1bbc4a280110a32 0x1bfc28d86f9067a 0x1be419e83310022 0x3ee00886ff0a36) (w 0x142a2efc3c107e5 0x25f42ef45fb88f6 0x4407d833d0dd6 0x184645d86d281f7))) (q (q (w 0xcf407d86d90dd5 0x135428740fb8022 0x187626a850c867b 0xcea312c53b04b9) (w 0xcee29186f9064e 0x422f2c4830bc9 0x1e7219dc0fb0676 0x1bec1b986ed0686)) (q (w 0x4428c86fd011e 0x18ae176830c8c53 0x1bbc314863787e6 0x4428d86f90656) (w 0x1bfc19d86f101f6 0x1bec2e383f28c53 0xf0419286ed0cfe 0x1bbc1b98379011e)))) (q (q (q (w 0x18a419d86f101f6 0x18a4047841081f7 0x3ec37e851f0df2 0xf0419d86f10022) (w 0x3ee314833b0de2 0x148437e83bb0a25 0x147437f85230df2 0x1bf437c86ff0036)) (q (w 0x4429085230a3a 0xed4308401b81f6 0x6c37880fb0dd6 0xcee17588d08037) (w 0x3ee00d857301f5 0x1bc429183270df1 0x6c00880fb064a 0x6e26e84f48023))) (q (q (w 0x3ee26484c70fdd 0x1192208c0e90715 0x9ac28144dd87fe 0x171e15987c08a27) (w 0x10e621b84390fdd 0x14c2308c32f0619 0x206a314c0eb01de 0x8842874639866a)) (q (w 0xe6c04b83948c93 0x194619683f28c9b 0x1d403c819511ad 0x13ac3d984188ca7) (w 0x45c04681188cb7 0x11840b581b2811b 0x12e425a840109be 0x1dac25e80388cbb))))) (q (q (q (q (w 0xeec3b7826b0cba 0x23143b6864d073e 0x2428a837705ae 0x21c42de809501be) (w 0x3dc355882f06a6 0x21fa01cc7cb0e12 0x25aa32ec55702ee 0x12ec2308501033e)) (q (w 0x1dac25c84b50802 0x1dbc135865d040a 0x2314326839f0776 0x25406f851505ae) (w 0x21c41a985bd1062 0x1c2407b86ab105e 0xe443c80ab0f96 0xe5c04886d08073))) (q (q (w 0x20fc433889686a7 0xacc187439784d6 0x19361dd83988b7b 0x21c4417884706a5) (w 0xb9418843538f96 0xd4e17983528cbb 0xc2a34fc2050951 0x20bc32e837106a6)) (q (w 0x21c416b88710f96 0xe436843538f96 0xe741ca82f311d2 0x20bc1a982d70566) (w 0xe643887cb07a2 0x20bc1b687c110e1 0xc9c18540398072 0xd4e179839a8567)))) (q (q (q (w 0xe7625c83b30961 0xdc21d9c46d09fd 0xd4425c42bd857a 0x12c411184b888db) (w 0x6e4427465d86a2 0x197410684b88d77 0x64c0a9465d86a2 0x1d9a0c9c421084e)) (q (w 0x1172213c7090352 0x106a099c4650266 0xd4c18646d1853a 0x1b6615881928da7) (w 0xaaa166c2cd0a1d 0x21b21a3c291068e 0x215425546e18f66 0x1bae2b581da8dcf))) (q (q (w 0x213a377c2050465 0x1092379c297080e 0x180c2f846f58562 0xe6c17c84628be3) (w 0x10a4247446385ba 0x1be60bb87648def 0x96237ec4410845 0x12a23cbc1fb04ca)) (q (w 0x1b6c286479d87ee 0x12cc258809908f6 0xbbc23247af89a2 0xdb415d47b388be) (w 0x6cc00187ad0326 0x5a417a84770892 0x2643d9820d02d6 0x1f2617081b28f77))))))) (q (q (q (q (q (q (w 0x13d43dd87cb88ba 0x1ecc106840502d6 0x1eee25984b10132 0x1f96034805b0cc5) (w 0x1a923f7c05300f9 0x1aca401c70301c2 0x23ca417c71101c2 0x223c28b48318a46)) (q (w 0x2c00385a490bf 0x2c00386c090c7 0x1f3c2594867801a 0x126417a849c90d3) (w 0x21e61ff842290e3 0xc6e18d83230e71 0xc8e1d183a50d71 0x126202ac05500f9))) (q (q (w 0x17b40b6487f88ea 0xaf2448c533111f 0xebc3b042bd86aa 0x1cea191c3230d52) (w 0x13442864895912a 0x1cc17b807a9157 0x22d625d88cc915f 0xfa2191c323106d)) (q (w 0x10ac24743e98632 0x63c0c6828e906f 0x11d44c48876918f 0x2336179851090ef) (w 0x126a467c4410931 0x11d428648db83d6 0x239612584f491bb 0x244a477c2c90719)))) (q (q (q (w 0x142a479c51b08d2 0x6a422a48f78776 0x59c226802091f7 0xaec0028358920b) (w 0x243e004820c8577 0x1e52489c3ff0f5d 0x205e40b876f0a42 0x1ee61fb87b90c9d)) (q (w 0x24821c3c0e9070d 0x1f9248bc23d03f6 0x12b248cc32b066e 0x85e1a1843f042e) (w 0x20b2493c44710e1 0x22342484929824a 0x14f42ce8615073e 0xf0c1f9492b8632))) (q (q (w 0x24e61dc87de926b 0x3c24a0c2f51199 0x3447e40f187ae 0x232628c88c891fb) (w 0x24da44bc51b112d 0xf4c21f493787b6 0x250e1eb8986887f 0x1bca4a2c12512c1)) (q (w 0x148c1f446f382a2 0xe5e28d839687d3 0x22fa48ec51f1239 0x148c2ce48bf8a32) (w 0x10e620484388b3b 0x24b207dc40b01f5 0xf3c495492d8812 0x30c00280c49257))))) (q (q (q (q (w 0x3161e983648187 0xa921b2c3cf07d1 0xf3c2ce42a58a3e 0x1676291892a87d3) (w 0x24ae3b781290d71 0xe624a5c4df0965 0xffc478494d873e 0xfdc20b48f18f4e)) (q (w 0x255e17186d292a7 0x108a4acc5ed07f5 0x1f2c22f495f889a 0x19a418e87308f97) (w 0x2c00685e892c3 0xb9c42e4967800e 0x10fc3a1496b8006 0x1d424b7c76b0ea6))) (q (q (w 0x218a4b9c74d097a 0x342f487eb097a 0x5622f4c0070016 0x25d6003800b001a) (w 0x12c2054c1b90151 0xce44a6497786a2 0x146448388c8929b 0xe2c45a8500920f)) (q (w 0x14f430d863f116b 0x111400d497b8f8e 0x81411a401b8496 0x2394123897492fb) (w 0xed401c48e589ea 0x26061eb868892ff 0xf74342498592fe 0x2c006867c930f)))) (q (q (q (w 0x1c3094989800e 0x552309c00d0016 0x1b124c8c00d000e 0x264e006800b000e) (w 0x12624ccc1770e69 0x1272284c4f50a12 0x266e0f884471282 0x267624088cd0935)) (q (w 0x13d24cfc4810a19 0x1aa224ac50d092a 0x12544ce49a181c2 0x23ec31184a8892b) (w 0x76a311c20507ee 0xfdc0bb84a90c42 0x77410281c70b42 0x7ac2f981a912ea))) (q (q (w 0x55443786130d82 0x34005800710c6 0x12ec26884d712ea 0x26740f5899b092a) (w 0x12a42148302892b 0x1edc42084170607 0x161c2c283f702ee 0x6a40e382590b42)) (q (w 0x21bc30985f3040a 0x218c0aa886704c2 0x1c4ba88fd101a 0x9cc13b800d0016) (w 0x21042a245f3892a 0x1b0626884f48c43 0x1d4a440c1a91101 0x26824cdc7310592)))))) (q (q (q (q (q (w 0x111c28449a181e6 0x125624a85f303e2 0x125414684f30931 0x1426277850c851b) (w 0x142424cc2870931 0x8ca146c495051a 0x14260bb88fb1112 0x12522f9c4f30929)) (q (w 0xfdc28445e58bca 0x842d08867040a 0x20342d285f30bca 0x23f400680070c26) (w 0x11d424189750016 0x92c123823b08ce 0x1cea146c28d092a 0x2ac343449580be))) (q (q (w 0x1c3f645098176 0x1ec22f2c00b001a 0x38c35045f38a42 0x4ac09686689113) (w 0x269e005800e934b 0x2c00680070b41 0x218e00688628b43 0x115a4d4c05b0cbd)) (q (w 0x145a4d5c467058e 0xcbc24e46eb8dd6 0x26c61a888b0935f 0x1aea4dbc51b0c9d) (w 0xa3a35dc1db006a 0x38449449b98476 0x26fe1018238937b 0x1a439840818102)))) (q (q (q (w 0x250e45b89429383 0x1bba4b7c91512dd 0x18c42bd84e70826 0x23ea209c53d0a2e) (w 0xc7449749c388d2 0xe141c6492f8a36 0x27161d5859e870b 0x168a27dc4fb09cd)) (q (w 0x17ac0b649c78756 0x12f426488909393 0x272e21b85a29123 0x11c200cc01902f1) (w 0x14ca0ddc48f0376 0x105a4e6c23f047a 0x1a7a4e7c42b02ee 0x11524e8c74d12e6))) (q (q (w 0xb9418649d38c0e 0x275e077852493ab 0x26da4ecc44109e9 0xc3a4edc46913a6) (w 0x2776195849d083a 0x145a4efc3370935 0x3cc3eb46258c4a 0x278616382e30e82)) (q (w 0x1182421c4291085 0xb8c41249e385b2 0x3cc32349e581fe 0x12e24f3c741104a) (w 0x11441c649e986b2 0x205445a44518a06 0x5043ef48b59016 0x38435389eb8772))))) (q (q (q (q (w 0x27b6079874101be 0x21424f7c0b70a49 0x94c49048518976 0x3cc1cd874093e3) (w 0x62427349f381be 0x27de1d2841093eb 0x133a4fcc94107e5 0x37c4b144cf86be)) (q (w 0x279c480864710aa 0x279e268850e92c7 0x15224fdc2f30619 0x119c42d49fd84ee) (w 0x191a42dc8110f76 0x145c2bd82030102 0x26be21489ae8103 0x26ba42dc3ff10b5))) (q (q (w 0x1b4c3a049af83ea 0x27fe12e80df01e6 0x1cb2500c4c71259 0x16fc3a54a0380d2) (w 0x4cc197829d07ea 0x19944b5830d0622 0x25ae376874700b6 0x10c1ce86d306b1)) (q (w 0xffc26e81330012 0x1d444f0896b09bb 0x5c4119496b8e0a 0x281e2968a05847e) (w 0x1d3c376896b1405 0x1fcc44d87c70c36 0x1d443a1851d0072 0x1d0416b89fe92d7)))) (q (q (q (w 0x1d240d4825d01e6 0x62427d49ff9406 0x14941fa852d11f6 0x8cc0fc820310d2) (w 0x76c0ee828f0476 0x13ee13482610352 0x282607582031235 0x14b409e817109f5)) (q (w 0x19402d85250cca 0x9a43538a0900c2 0x6a43cb89ff04d6 0x1d1438d896b0e92) (w 0x15ac3a786ed0d8e 0x18c428b853b0af6 0x147448086030a7a 0x1c1401c87510e86))) (q (q (w 0x25ae08f823889f7 0x25ac0ba81710de5 0x246c12c80ef04d2 0x14ec2bd87971412) (w 0xe7c4b14a0b8a2e 0x2dc3794963920e 0x104c11c823f0162 0x81428b857b02ee)) (q (w 0x14cc0b886ee8827 0x104c1fc85ed139a 0x1d14227896304ca 0x69c28b857b0d8e) (w 0x104e1028a0b0342 0x282c20981a90e91 0x1d344b989d1040a 0x1d3c3f9884109f6)))))))) (q (q (q (q (q (q (q (w 0x147401c87050dda 0x1b4a209c7510e86 0x37c034872d13c2 0x1d4427dc0f30e82) (w 0xfec0c4841692c7 0x14c429285ed0a5a 0x5dc0ed806100ca 0x1c144f084dc92e7)) (q (w 0x25cc3a38a0309bb 0x113c4b1825d04d2 0x1bb436387450e36 0x1f1c30d8a090942) (w 0x1e5c3f9889b0ad6 0x1d4428e85170a76 0x93428449638e0a 0x4f40c3828f046e))) (q (q (w 0x16c29286650a5a 0x76c0ee806100ca 0x25ce36387450e36 0x5c429680610a49) (w 0x9a4353897302ea 0x258c4ff826104d6 0x15ac2bd853b0f2e 0x1d1438d85171412)) (q (w 0x147438286ed0d8e 0x3ac4eb49638ea2 0x106c21a82aa92e7 0x169c45183fb082e) (w 0x14bc294825b0bd6 0x204032806909f6 0x1c6c42d874702ee 0x67c25086c70e8a)))) (q (q (q (w 0x6a43a481a1034e 0x145c29d87c70c36 0x1fcc44d853d0c7e 0x10d63a1851d0072) (w 0x1aec1fa818b082d 0x2784058874708ca 0x1cb411c823309ba 0x75c032806903b2)) (q (w 0x226c21a826504a2 0x1fcc30d856b0af6 0x1d1438d87c70a2e 0x67c3a8851d0d8e) (w 0x1d0c4b181a90e92 0x10d637687050072 0x5d40b889730a59 0x9643cb896b04d2))) (q (q (w 0x145c29d857b1236 0x1cb40f2866489bb 0x6a43a4806900b6 0x1d3410284dd09f7) (w 0x1d0c28e8413086a 0x1b1c3a2871b0072 0x104e38287510dda 0x52419683b507e5)) (q (w 0x3fc412805b0cca 0x1e5e05889ee886b 0x7d442dc90307e5 0x16c48c86650292) (w 0x160c480851b0e96 0x16c09f866492c7 0x258c12e826b0d4e 0x105a21ac43513da))))) (q (q (q (q (w 0x5c4451496387f6 0x27460d081a702ea 0x1d4437684fb0869 0x18da209c7050826) (w 0x6a442f44358292 0x14c44ac817289f7 0x13ea3a8c2031146 0x1ebc406874903f2)) (q (w 0x13d4214841707ea 0x1fcc44d817709a2 0x12a426784ac8f5f 0x217e31683f9099f) (w 0x256629685330aaa 0xffc25988510845 0x115c1df888c90a3 0xee07a803b0e82))) (q (q (w 0x9e407ac0e10d4d 0xa3c09c80f4911b 0x904343888d13af 0x77408f82370476) (w 0x5dc4f0c25d03b6 0xfec00b841a93db 0x4c11b89cd0bda 0x27b40d381a10ea2)) (q (w 0x5dc36387450e36 0x27860d489e08ea3 0x68411e8013109d 0x28141198239034e) (w 0x1b1c3a2871b04b2 0x8143a8484f82ee 0x15ec44d89e1109e 0x1fcc04085830ad6)))) (q (q (q (w 0x2060bb89010a2e 0x275a3a8c27313f9 0x77411b888d0476 0x213e12e81db023e) (w 0x1a1c427819f0f65 0x7e425984bb0d7a 0x1d241ff87f30c6a 0x24042c1856b13c2)) (q (w 0x2043a385170af6 0x1e5c29646878a42 0x69c0d086bd847a 0x96450282330472) (w 0x1b1c3a2871b0d0e 0x145c2bd89010b06 0x119c4d646878a42 0x14bc2f5816d11f6))) (q (q (w 0x1d2407a82790076 0x8b44e8885104ba 0x1d1438d81f90406 0x5bc3a384a10d8e) (w 0x123c3a540f582ea 0x108c43784670852 0x754427c3ff1022 0x13ec12c8749033e)) (q (w 0x1d1c343816f01ea 0x240430185830102 0x14f430a87f30c6a 0x1af411c40f58a42) (w 0x1b1c3a2871b0dde 0x12a2343c205140a 0x17ac0af83f90982 0x1304075852e8983)))))) (q (q (q (q (q (w 0x69c0d0868702ea 0x221427d8259140a 0x15ec07a874d040a 0x240428b858310aa) (w 0x1b1c3a2871b0102 0xe420986ed0e0a 0x2063a1874f0a42 0x10ac3a581f110fd)) (q (w 0x11d430e40f58852 0x3d43a587510a92 0x148427540f58856 0x1d2c0f5887e8d0f) (w 0x3d6214842b01ea 0x104a343c6350d0d 0x100235ec3ff014a 0x7e4455880d08fa))) (q (q (w 0x92c11987510a92 0x103c3d7823b048e 0x152628b857b02ee 0x1d34102896b1109) (w 0x145c2c1857b0a92 0x1d2c29181771202 0x11144724549851a 0x1d4613b87510f5f)) (q (w 0x1d4447d84671155 0x143a43fc4d107ea 0x1b410682730776 0x181c43f84b10132) (w 0x13440fc82590b0e 0x104c48987490352 0x21fa446c6ed0e0a 0x1d24446880d02f6)))) (q (q (q (w 0xa343a585231226 0xe43a185490e8e 0x20438286ed0826 0x15ec4b5864682f7) (w 0x223610285230a2e 0x11f40dd842911c9 0x1d44297850d0c1e 0x12a425684bb0112)) (q (w 0x13dc363871b07ea 0x1d24146874b0a46 0x108c23386f68c1f 0x5d40ea860f08be) (w 0x67c0d3888d02de 0x215430a874904b2 0x14f427d86470b06 0x5ec3a682051202))) (q (q (w 0xe438285490e8e 0xa343a585230dda 0x2063a184130102 0x5ee03280610a5d) (w 0x15260f084fb82be 0x1a1c0ed81bd1399 0x105c1fd85ed04a2 0x76a307c89b02ee)) (q (w 0x183a343c1bd0342 0x1b1c3a2844f01ea 0x175c273460f8942 0x175e3a1874f0a42) (w 0x228c2b7805903cd 0x175c21584330a9e 0x1d1438d82370026 0x7e43a781770d8e))))) (q (q (q (q (w 0x8fc27d405983f6 0x10ce36387450e36 0x76c307840100b2 0x103c0fd820304a2) (w 0x1a1c31a87430e9e 0x3d44b1405982ee 0x246a07ac4a1089e 0x1d240d484fb823e)) (q (w 0x8e44e685ed01ea 0x226c34380590466 0x145c3f9856b0af6 0x1b1c3a2874f0a42) (w 0x1660bb87430072 0x3d645582f913cd 0x984209870500b2 0x1e5a02cc6ed0102))) (q (q (w 0x8f429684fb034e 0x1bbc2b7c239140a 0x145c2b5857b0d0e 0x1d1438d874f0a42) (w 0xaaa2ebc2050d8e 0xc6418f860b0b2e 0x148c20c84930376 0x15f405382428b2f)) (q (w 0x165c21785510d76 0x75c10c81770026 0x1bbc11c84fb0352 0x15ec44d86150d0e) (w 0x145c3f9853d0ad6 0x1384146874b0a46 0x1643a682050bae 0x1b1c3a2871b02ee)))) (q (q (q (w 0x104c27b86ed0e0a 0x16604087430072 0x228c3a08037071d 0xce427381890d7a) (w 0xffc25984b90976 0x186c36387450e36 0x7e43f986350f8e 0x15ec11b801303b6)) (q (w 0x1c1428b856b0dda 0x228c25d89f4814f 0x116423380370a1a 0x5ec2f544e791f6) (w 0x1d24273857d82da 0x10cc11b8013014e 0x80c129825103b6 0x1b1c3a2871b03f6))) (q (q (w 0x15ec480860304c2 0x15ac34387f30c6a 0x1d343a785210a2e 0x20402c87470bae) (w 0x1c1437680390e86 0x15bc11940a78826 0x1d1438d8687014e 0x15ac04086ed0d8e)) (q (w 0x1d3c29085170af6 0x29e38280390e86 0x115c47d80371279 0xdc22c44338382) (w 0x228c296855502da 0x8b442887490866 0x7e40fd820304a2 0x1d1c36387450e36))))))) (q (q (q (q (q (q (w 0x12840b8817502de 0x3cc0528740845b 0xec353425187fe 0x47c11a403b81ce) (w 0x1c6c075843289cf 0x39413744338d8e 0x1544292856f8b22 0x8f421985978a5a)) (q (w 0x9443a4803b09ce 0x1b1c3a2871b1236 0x180c3a3826109ee 0x128428b857b1202) (w 0x754427874884a3 0x8b4128819f0352 0x18d448086030e8e 0x5bc29e86150fe6))) (q (q (w 0x13ea0eac17102ea 0x25e2116c521040a 0x1a43a0872d077e 0x37c13386a701e6) (w 0x39425f834a84a3 0x9bc25484ad01d2 0x166c2f6859107f2 0x94426089cd0aa2)) (q (w 0x113c11689f1122e 0x215427b86c70e8a 0x1484102891b1202 0x15ec08f897c845b) (w 0x27ca128c5210a2e 0x115c35382c7078e 0x8f42cb81c104ce 0x8b43a4803b04a2)))) (q (q (q (w 0x1b1c3a2871b1236 0x2404301826109ee 0x7643a682050a42 0x29c0ba817103aa) (w 0x1bb4382874f0a42 0x2043a180390826 0x21fc3a440a780b2 0x8143a68913101a)) (q (w 0x98407a41d583f2 0x8b605384130102 0x182a128c5ed10bd 0x61c0c581bb0f2e) (w 0x6a40d382510a66 0x8cc11c821909f6 0x1b1c3a2871b0d0e 0x15ec2b5890110aa))) (q (q (w 0x148c29e86150a2e 0x1b1c38d86288377 0x123c162843c8697 0xb160de81c10922) (w 0xb142a8856f0de5 0x18b412884cf0076 0x27c410c834b0bfe 0x1b1c3a2891b023e)) (q (w 0x1d2c270826109ee 0x14f430a8855051a 0x1d1c480860303aa 0x864042897c8077) (w 0x12ac1fc85ed0a62 0x6844ac821d0952 0x5c401d81a9034e 0x8b43a681bb02ea))))) (q (q (q (q (w 0x180c42a857b03aa 0x1d1438d89010a2e 0xe427b87050d8e 0x16427087470102) (w 0xa343a585230dda 0xee3a18413014e 0x194202cc4750935 0xf0449140818292)) (q (w 0x177a053c147010b 0x19940bac149065a 0x104c3768a0300b6 0x3cc45a403b8076) (w 0x10c36941bb8746 0x1fec0dd41d588ca 0xb2407841bb81e6 0x70c0e78460843b))) (q (q (w 0x8b6242849a839f 0x6a412c4251866a 0x104e1e389e68697 0x1052219c9b508e5) (w 0xb24443443d8542 0x133e40484568957 0x1d2273c1451171 0x12f435c44fb81a6)) (q (w 0x82628282088adf 0xdae148829506d5 0x21e0a780870411 0x195a104c3a30a01) (w 0xc64338450580b6 0x1da218dc31b0cc6 0x7cc24e45918a36 0x26420f9c32f088e)))) (q (q (q (w 0x11ec4f145978016 0x175e30c84928b37 0x2ce18c80b306c9 0x183e33b83a30ccd) (w 0x1a9230cc1f90c8d 0x1392316c72f01d2 0x1d02328c40d0812 0xa403946658176)) (q (w 0x1c00689a68d0f 0x1b1e11188fc8d7b 0x1bb600180050201 0x45237bc09f01b9) (w 0x1b1213dc09f04f6 0x1e1a382c0f901ee 0x814323472d90c2 0x1d0e01480dc8e83))) (q (q (w 0x1d1639b84690e71 0x2c003800d0bb1 0x1c00685ba8bb3 0xe8c3ac45bb8016) (w 0x1f5c13747478f12 0x1d3e26984f48e97 0x1d460fc89cd1241 0x165a320c1a90c81)) (q (w 0x1a823fdc1970386 0x5dc4a948098252 0x1e0c1468786909f 0x16c33748518f12) (w 0x21860f5897490bf 0x21fe13b827312e9 0x221e094812f0cad 0x257a446c2730599)))))) (q (q (q (q (q (w 0x23f44f448ab82a6 0x20fe070883e9173 0x1e3a48bc12f0cbd 0x1e0a49ec5230a3a) (w 0x7da4b1c7110352 0x1c0a0fbc16902d6 0x4a4470497980d2 0x269e09386aa9323)) (q (w 0x22e600689751171 0x3400580070d99 0x4b40948678935b 0x275e23a85dc936b) (w 0x27863af80f30e29 0xebe35283af0e7d 0x278e0f481f50b75 0x27a6097812d0ca9))) (q (q (w 0x1a924f6c3a307d1 0x1aca4f7c6850262 0xa3a4f8c6930262 0x218a4f9c13d03d2) (w 0xb8c09949f584e2 0x242424484e493fb 0x26b24ffc7f30c6a 0x2032501c27504e2)) (q (w 0x200c2a54a0991fa 0xd8418b4a0b80d2 0x283623a87ca86c3 0x1d824f9c27513e5) (w 0x197a507c71701e6 0x48402d866701e6 0x284e13a898a9423 0x1e2a20fc41f0939)))) (q (q (q (w 0x1efa50ac78f117e 0x6a43c44a178562 0x28543c64a198e2e 0x25e4079872e942b) (w 0x162a50dc12100d2 0x10ac2b1458b84ee 0x287e09e8114943b 0x7c4510c44310e1)) (q (w 0x1f8c4ff83e29447 0xc7c1b049ff8f8e 0x17cc460891d0c62 0xa3a1b0c42b0a7a) (w 0x1c1a2f9c1391426 0xa3a509c6a101c6 0x10ac2eb4a2583ba 0x23843d486a88baf))) (q (q (w 0x28a62348908944f 0x278a24ac4950ce5 0xf2c4fb49e383de 0xf461e8899093ef) (w 0x23d200dc1690035 0x147c41b43cf879e 0x2a60a680a8906f 0x2742448c1511121)) (q (w 0x102c21948f5829e 0x56e0ad82c48867 0xc5a162c14f1145 0xf2c0dd43178ca2) (w 0xf2e29083ce8377 0x23ba104c51d0411 0x103444843cf87aa 0x2ce29180b287ab))))) (q (q (q (q (w 0x94210bc3d3042d 0x14740dd41ed83da 0x7260e485968377 0x2382128c4690ecd) (w 0x3a435c40ad815a 0x199c095868887a7 0x194609586568b2f 0x1ae2448c05b0ced)) (q (w 0x49435948a3824a 0xcee19d83f291df 0x23824c8c2710bc9 0x9c414749d1824a) (w 0x238c09286509457 0xdae1b5871a8ca3 0x19a2471c4bd0d31 0x167a443c887134e))) (q (q (w 0x23bc34943218642 0x269e09286aa91df 0x10422d4c5a90555 0x16042e5825b12ba) (w 0x28be1a88954945b 0x1ad2518c3510729 0x1e12519c695024a 0x1e1635a8713107e)) (q (w 0xf3a41fc3c10a21 0x7bc1474a3581d2 0x124c18f80fa946f 0x1e643cd891d106e) (w 0x226c29e86150856 0x23fc39744938fe6 0x4dc06e47998e06 0xac06e4137813a)))) (q (q (q (w 0x20de023830c8f37 0x247a2c7c58f0615 0xb0420c4a39864e 0x21bc0e28a0c9477) (w 0x19261118648947b 0x12e251fc04510b9 0x2802520c095012e 0x280645e85630992)) (q (w 0x1cba4eac32f13a9 0x100a521c3d707ba 0xb8c4358133056a 0xf7439c42b58006) (w 0x291e1eb8756948b 0x1b12524c3d70ec1 0xf7439f46c587ba 0x1b361eb86cc9497))) (q (q (w 0x190a526c3d70eb5 0x18d42724a4f86e6 0x191621585150c8a 0x20ec528c3d70eb9) (w 0x1d6241dca4d148e 0x191415243d787ae 0x19161ee873a854b 0xa92529c3dd0e6d)) (q (w 0xbbc46842a5897a 0xcac1b9891e94ab 0x296617c889e94af 0x208a1eec3dd0e05) (w 0xe41f981490fca 0xce442b8a4a94b7 0xbd4120839512ca 0xdd4415898705d6))))))))) (q (q (q (q (q (q (q (q (w 0x3fc01c851506e6 0x296c32282050c8a 0x51c4c3464587ba 0xe5242bc0390482) (w 0x251e32282d7128e 0xc944a383db0075 0x2a21edc6450072 0x114c01e840902ee)) (q (w 0x7f420a841b09fe 0x119c0b98455040a 0x227c1fb879d053a 0x202c2af8a470b1e) (w 0x18cc2f786010c3e 0x260412084e90c62 0x209401c851506ea 0x294441384bd1486))) (q (q (w 0x1ed201ec3db07ae 0x12f4521883b0106 0x294452383f7149a 0x290c412803d142e) (w 0x5f41ed83d7104e 0x105c1e6879c807b 0x185c2f7861f0c6a 0x10ac1fb848d0c2a)) (q (w 0x293450b8469148e 0x5f401e83130656 0x209401c851507ae 0x294441384bd1486) (w 0x11dc44f403d87b6 0x2a616c87f10107 0x20a41e6c1770c95 0xc2c318829d0bde)))) (q (q (q (w 0x291c52182d90bea 0x20940548a4d0bfa 0x294441384bd1486 0xf61ed8a49007a) (w 0xe412081471301 0xe4192803c882b 0xe41b983db1486 0xe201ec3db104a)) (q (w 0xf3420b445394ae 0x21b421586310bde 0x291c1fb8453149a 0x20941f984150abe) (w 0xe401e8a4314a2 0xdcc1ed882707ae 0xc941ed88250072 0x10561ed80391486))) (q (q (w 0x105401c83730b6d 0xf61ed8825007a 0x8d436280a30b65 0x12ec25a81f9012a) (w 0x18142bd863509d2 0x261c12085150c12 0x248a1edc03906ea 0x235452284158dbe)) (q (w 0x114163803907b6 0xf41a88399072a 0x231432183f50802 0xd44529882b1496) (w 0xd441ca82d7007a 0xf41a88971007a 0x16ce2b980fe87b7 0xc3407f460587b6))))) (q (q (q (q (w 0xe419286048c2f 0x11621edc3db01fe 0xfd41ee88230352 0x22cc318846d0c02) (w 0x215c25d810709d2 0x23141f9850b0a22 0x1454529882b12e2 0x114163803907b6)) (q (w 0xf41a88399072a 0xf41a8839505ae 0x3fc19285b3020f 0xe2083c039020e) (w 0x41c2d9839586e6 0x41c1ca80ff064a 0x28bc01c41078072 0x185a1cac107007a))) (q (q (w 0xe5407f89e5064a 0x1b7a07fc039020e 0xe563f8810785de 0x163c1edc36d149d) (w 0xdcc1ca840108a6 0x290a1cac03907e6 0xf7607f88250abe 0xa744148177011d)) (q (w 0x17bc01e8a430616 0x2604120886d0c62 0xe41b9882706ea 0x1b32229c0ff104a) (w 0xb6c32183550b7a 0xf74523840108a6 0xf41b98395149a 0x3fc5218039104a)))) (q (q (q (w 0xfcc22982ef12d2 0xe541ee8a47149a 0xf44128a430072 0x290c01c832501fe) (w 0xf3432d403d81fe 0x904523829d0856 0xb644c087f10616 0x2934413851506ea)) (q (w 0x290c1b9803d0152 0xc9407f8039104a 0xf601c80ff1486 0xbb43f840ff92fe) (w 0xe4195839594b2 0x3fc5218825007a 0x285c1528a46879b 0xf5c0be83cd149a))) (q (q (w 0x29245288827073e 0xf44128a430782 0xd6a152c0ff0072 0x100c01e83cd85da) (w 0x209452182a50bfa 0xf401c83ed01fe 0x1fc41b6855c854b 0x290c1f782ed1042)) (q (w 0xf41e08825054a 0xe41f680ff0072 0xfbc01e43d7807a 0x1b842df43dd8072) (w 0x20844c2829d0482 0x209401e803906ea 0x291c07f8a43104e 0x29341e683f507fe)))))) (q (q (q (q (q (w 0x209401e83dd072a 0x3fc52183d7054a 0xdcc01e803907da 0xe601c80ff104a) (w 0xf607280e70a49 0x1104211818d124d 0x14643c740e5838e 0xf3c3b040e78a3e)) (q (w 0x1d8207fc7890e7e 0x146c3c6418d87a6 0x17433341c78a32 0xe43cc803911fe) (w 0xe4079838a854b 0xf363d488b7072b 0xf4e4f489a50d15 0x6a428c826b0c49))) (q (q (w 0x1cfc39e86a50c5a 0xe121ebc0390e6e 0xf7601c80e904d6 0x19e4229c2410ac5) (w 0xf7228ac0390d6e 0x114c344455d8592 0xe428a855d0ebe 0x1d7c2ae86b688a7)) (q (w 0x2492229c4530a32 0x71c3ad86a908d2 0x95444b455d8072 0x186c31f8457079e) (w 0x26dc3e3853d0c0e 0x95601c84690a36 0x25ea10ec21d0eb5 0x214a2c7c0390c32)))) (q (q (q (w 0x146448045b385f2 0x6a440a83dd0d6e 0xe407982c9079e 0x9ac28c858e87bb) (w 0x3cc1ee86b10f0e 0x1164499838887bb 0x160416481a90696 0xd2e01c86010b96)) (q (w 0x240a1c4c2c90709 0x1a741e7458185e6 0x3cc2f7c7310ece 0xe446045fd8072) (w 0x17f61cf85fd0c03 0x422f7c0390bdd 0x7d42c046058352 0x19ba30cc6630c2f))) (q (q (w 0x240440a83cf0c2e 0x186401c80f3073e 0xe7c2fe85ef025e 0xbcc52c45ef81e6) (w 0x186603480108bfb 0x160230fc0390e62 0x952319c2ed039e 0x3a42c742558592)) (q (w 0x95410e463584d6 0x956079858e843b 0xe43c189630711 0x6ee2c181ba8713) (w 0x191617982fb00f1 0x1e52325c1411269 0xf74008465b81ce 0x10a446f43dd8072))))) (q (q (q (q (w 0x1d640d4855d08a6 0xe7c2d983d707ba 0x441ba837307da 0x227c35943d78072) (w 0x1adc35785150856 0x227c0e343dd8c6a 0x227c3ad43dd87ba 0x1d5c28c8241143a)) (q (w 0xbe41ee875f0d12 0xdcc1ba83c307ae 0xf5e01c839f07da 0x1d42128c2510ed1) (w 0x1b242d184b50f2e 0x131c1678339063e 0x3c41ca83e30976 0x20543f1826913fe))) (q (q (w 0x24043e3858f0e72 0x1cf439b80f30bde 0x147439987190d86 0xe41cf83d70c3e) (w 0x187c28e85ee859f 0x8743c143dd87ae 0x147448083e9102a 0x187c16783dd0072)) (q (w 0x199a10ec39f07ae 0x23043ad812f132a 0xe7c10e872f07d2 0x187c28e82f905e6) (w 0x20b210ec03907ae 0x3cc1f385e70f86 0x14741cf8685025a 0xf4c46042cf8072)))) (q (q (q (w 0xf7601c839f0c2e 0xb3c229c0390c31 0x1a22167c3770c3e 0x8741bb82cf0b9a) (w 0xf5c1cf861f0a3a 0x17409a421d8072 0x14b42a6879711fe 0x190c1fa81730aa2)) (q (w 0x99413482cb0672 0x226c12a80f1072a 0x1db448087f3102a 0x1c7c36787310eca) (w 0x205c06487530ec6 0x124c39c41358072 0x8fc14781dd03ea 0x9a43318a010476))) (q (q (w 0x23042c7812f04c2 0xe407986c30e32 0x3c20b9c73d0e6a 0x240440a8173060a) (w 0xe43e387e307c6 0x9561f4875a82e7 0x4d444f81730e5e 0x40c1c088170272)) (q (w 0x5ce1eb861e826b 0x99601c85cd0d09 0x23041f4812d0d25 0x994165c3dd0072) (w 0x5cc1cf83770a3a 0xbcc17c85b3026a 0x8741cf83d70792 0x5ce16488d4826b))))))) (q (q (q (q (q (q (w 0x21a414781f51121 0x97c1fa826103f2 0x4450c845904ba 0x87601c8789031a) (w 0x181c10e80e71201 0x174c2e788150a76 0x1cfc3c480ff0592 0xe40c687950ec2)) (q (w 0x1e3c1208a1c831b 0x16cc2fe878101ce 0xf0c3ca8699031a 0xe7c1b9837507de) (w 0xeb2073c039026a 0x1cfc3b087890592 0x227c3c7418d8072 0x205c0c685b307d2))) (q (q (w 0x1dbc179873f073e 0x63607382f9026a 0x1cfc3b7839f0595 0x19dc02f86fe843b) (w 0x1dbc10e893d0c2e 0x39c0c683770e7e 0xe429e40e7826a 0x63651a86aa826b)) (q (w 0x3c63b3899b01e1 0x87601c87fd0241 0x3c601c869d01e1 0xe4355869d0821) (w 0xb2e3f3825e84cb 0xb3e39e851f0e71 0xc163af851f0eb5 0xeb639885210e79)))) (q (q (q (w 0xf262f2852112cd 0x1f921ebc1f103d6 0x1d9a1eec58103ea 0x440d4872d0a42) (w 0x14843a944938072 0x147c3bd45158ebe 0x3cc12d454d8efe 0x15762d985fc8aa3)) (q (w 0x20543b3818d0e61 0xe41cf89010782 0x3c61cf80f0831b 0x10cc0c088db0bc9) (w 0xb3430384d50956 0x98413382630b9e 0xbe40748385079e 0x1d9c35584931336))) (q (q (w 0xbcc1e086cf0e62 0x13dc1cf8011031a 0xf1c01c848701ce 0x2064078418d81ce) (w 0x3c6073818d0782 0x12c418b83f50879 0x12ec1af86311136 0xce448e853d0fe6)) (q (w 0x16cc13287650f42 0x1db427b84a1073e 0x15743b488190e3e 0x39c07883c10e62) (w 0x3c607383c70072 0x63601c83dd0021 0x1a94132c3e90d65 0x206401c88c10252))))) (q (q (q (q (w 0x3c41cf818d07be 0x260a078c0e7078e 0x1aa43af87530a42 0xe407380f10782) (w 0xe12078c0e7078e 0x1aac4cd80e90c0a 0x63601c83730ece 0x14ec1a5862d04b9)) (q (w 0xc5e0d485e70bb6 0x3cc2a8895d0715 0x176c2e585e70a76 0xc5c1f3434b8072) (w 0xe1601c873713de 0x1ac41e7c0e91459 0xc5e01c85db062e 0xf9c1f1831913e1))) (q (q (w 0xe221c2c039070a 0x148c39c86b301d2 0x100218bc317070a 0xc5c00843858f5e) (w 0xddc1cf818d051a 0x39c26882cd04c2 0x9520c6c03901e2 0x6343978753051a)) (q (w 0x39c0788373073e 0x1a920c6c0e7078e 0x95601c862d145a 0x9541328039079d) (w 0x996034873884ab 0x176c4da83e70a46 0x187c008803904aa 0xddc2688373051a)))) (q (q (q (w 0x41212ac03904c2 0xb5404d82a7007a 0x182c30685ab0a9e 0x20c405981bf08e2) (w 0x14fc2d885370852 0x179c2ed85e10d82 0xc641b281810496 0x162c139875b135a)) (q (w 0x1aa43ab8131051a 0x1b2c39787530d12 0x98412a871d0eaa 0x13dc1cf85b3059a) (w 0xddc07384d106e6 0xe40c6844f01e2 0x196a01ec0e7078e 0x494342409b838e))) (q (q (w 0x5dc33640b38d4a 0x1cc428e873e81cf 0x1cdc3a2845481e3 0x9443b741058e7e) (w 0x24f42c8876e8263 0xe44bc8010831b 0x1a0201ec03d04a3 0x1f0c3044255825a)) (q (w 0xb5601c8872854f 0x1cf218bc9751411 0xe40904365912a 0xe2601c83ea8243) (w 0xe2a1c6c0390719 0xe41f2438b8072 0xf7601c83e2879f 0xd9a1b4c03906d1)))))) (q (q (q (q (q (w 0xe41c743678072 0xf8e01c88be871f 0x24821f2c03911c1 0xe445e43e78072) (w 0x10f601c851687d7 0x2402238c0390fe5 0xe43e344ab8072 0x14de01c864e8a2f)) (q (w 0x152a29ec0391235 0xe4453453f8072 0x4601c80108a97 0xe1a2a7c0390f61) (w 0xe420843878072 0x154601c88f28823 0x6122aec0390f71 0xe448e41858072))) (q (q (w 0x164601c89288b1f 0x241a2d5c0391211 0xe432345b18072 0x173601c89bc8b67) (w 0x26da2e7c039125d 0xe44ed45e18072 0x114601c84508bcf 0x13722f7c0391169)) (q (w 0xe437544dd8072 0x181601c86248bfb 0xd8230bc0390e81 0xe450e43618072) (w 0x187e01c8a148c33 0x289a312c0391451 0xe4508462d8072 0x193e01c89d08c8f)))) (q (q (q (w 0x158a056c0390159 0xe450545638072 0x1a7601c8a1a8cb7 0x24ea1b5c03906d5) (w 0xe42eb46c58072 0x1b3601c88008baf 0x1e4a01cc03911fd 0x148c28e878b051a)) (q (w 0xb1c45b838c8dbf 0x38c3a6830d128a 0x1bae195862a8dc3 0x1e4c35a83a90dc1) (w 0x15cc3ae828d0282 0xdcc1f983790d2a 0x19ca370c32b0dd6 0x1b8439d814900ba))) (q (q (w 0x7d424a86fa80bb 0x17437083f31206 0x1104472405d8662 0x125624284770802) (w 0x1182370c91506d1 0x56417082ff0082 0x82c0bf80c30046 0x7d40f5802f11fa)) (q (w 0x100422389490572 0x125424d85d1092e 0xdcc25a84b10662 0x1f94047402386f2) (w 0x252423b849b03ea 0x2392017c3310802 0xbc2e88441090a 0x41c1f9402f8662))))) (q (q (q (q (w 0x17243e181208083 0xec28480c386ce 0x48c020839b01be 0x8c19c837907e6) (w 0xcc41b9802f00da 0x21c414589228047 0x8b2011c02309da 0x8c02e402f83d6)) (q (w 0x10618687e48047 0x44176890303ea 0xcea011c02307da 0xa141b9805d876a) (w 0xfbc52a849a820f 0x1720acc28f07e2 0x41c1b981590516 0x248a02ec0230942))) (q (q (w 0x1741448107876a 0x150c2c1888480bb 0x1d8434480ad04d6 0x8c4d0828d0d52) (w 0x1740918141028e 0x4843d48888815b 0x15143ff843e82b3 0x48c0a0802302b2)) (q (w 0x174056870682ff 0x174284817e80bb 0xea02ec14706c6 0x213202ec05d06e6) (w 0x176a044c35d0112 0x2b629083dd026a 0x9c4086888b10c5 0x6242fe417f84ea)))) (q (q (q (w 0x17d40d484190486 0xa641af85af0556 0x15fc2d385b9069a 0x7ec0bd85290002) (w 0x5dc11c82370406 0x19439d889d0efa 0x18c43db838d00d2 0x14dc1b1861b0af6)) (q (w 0xb5428b843d026a 0x28c36e8727100e 0x218a000c52301be 0x27c03989f303de) (w 0x462065c0cb019a 0x218c0008271073e 0x7a40fa81ef0f16 0x17ca000c6950196))) (q (q (w 0x4039802901a2 0x114389875d0df6 0xc018804b01f2 0x218a000c6730d2a) (w 0xbcc08c4045848a 0x1cea066c0cb00ea 0x14c35a40d193da 0x1161248044845b)) (q (w 0x740bf822d0199 0x1a5404880010b4a 0x1a1a000c6b50ce6 0x9c4431801d83de) (w 0x8b4065811104ea 0xbcc08940cb8d6a 0x19cc00080ca819b 0x4b409781290d2a)))))))) (q (q (q (q (q (q (q (w 0xc4c05640018246 0xe7c06b879100fa 0x27cc08b8111049a 0x32e0f4805104ea) (w 0x1e2c19480d10eb9 0xbac19a879306a6 0xa4147807d04f2 0x11404f886303de)) (q (w 0xa44fa40d18196 0x11406880dd0222 0x28dc43140d18196 0x5fe022809f021e) (w 0xa40378a2b10c5 0x114068817f01ba 0x4a433986b50196 0x32e0008123025e))) (q (q (w 0x424147806f01b9 0xbcc03e40d1821a 0x43608c810981b6 0x14413a89f301b2) (w 0x1d0c431417f83d2 0x42e02282710216 0xbb418683e90e75 0x37408c8071073e)) (q (w 0x7bc3c58863013e 0x344085828f03ea 0x19cc35a817f008a 0x4091812f0252) (w 0x4b434a40018196 0xcdc42d40018002 0x4fc3b5404583ea 0x23d411b40cb8002)))) (q (q (q (w 0x32c095867281a3 0x19ca065ca330d2a 0x1ad448181f5024e 0x1dac09183f30786) (w 0x43b583310002 0x5fe1e289f88217 0x18142338951070d 0x38413585130eba)) (q (w 0x1ad43c2839f076a 0x8b6389813f09ce 0x8b4144c05b0ce5 0x4d429d863f045b) (w 0x1dac3c9851b087a 0x1e2c37d80cb0002 0xde44c7410b8216 0x1dac091810b07e6))) (q (q (w 0x42c1e080cb0002 0x1132000c0010ed6 0x6a429e40cb82d2 0x148436f87908217) (w 0xaae0de85328533 0x247a15cc475107d 0xb8619883090886 0x30a03bc2fd00ed)) (q (w 0x23141cd833901be 0x56438340c385de 0x11d446641598c5a 0xbfe175845c85fb) (w 0x21bc31981c50a21 0xea431a433b8906 0xd4e28d873e869b 0x12aa1c3c3a90bdd))))) (q (q (q (q (w 0x54422c438d8dce 0x38c2c843ed829a 0xfbe197849a81c7 0x248a1f8c8a10a6d) (w 0x110c24e44858786 0x1256123874e8887 0x2432289c6070a6d 0x1696234851b026a)) (q (w 0x139a2b9c3290ae5 0x135c16645a78782 0x174609d84848b73 0xc2a1f8c2c907e1) (w 0xf044b245ef85e6 0x18b637085168be7 0x1162319c4bd0b55 0x19941b445138a26))) (q (q (w 0xbb445d40c5818a 0xa7431e803a8c6b 0xde404d832d0616 0x1fdc31a81f506ea) (w 0x1d6c07987108c6b 0x1a1e498843c8ccb 0x38a29ec2050a79 0xbbc1f740e39286)) (q (w 0x180236ec30d03ea 0x1dac29186df874a 0x409e81490d6a 0x1b841bb86528dc3) (w 0x1e4416b82f10eba 0xa74238889b1052 0xc3436e878b02ee 0xc3c158877d0022)))) (q (q (q (w 0x1e441b9876a8ca7 0x1e2c329851f0a46 0x16c00846538dba 0xc3a329c6530ce6) (w 0x194e329874d12b6 0x1b7628881c508bd 0x9e4370c14102fd 0x1e2c01187908dcf)) (q (w 0x19ca375c51b0a32 0x1a5237dc05b027e 0x4438985cd045a 0x14ec3e181350c7e) (w 0x1bec35a422d887a 0x14fa116c011045a 0x1a5435a80ab01c2 0x8b43c989110dce))) (q (q (w 0x1c4c229873b0002 0x177c0a482888003 0x1bac3c983250022 0x6229873b0002) (w 0x16c33983290ca5 0xa64229873b0022 0x752000c0010ed6 0xbac4d941d585c6)) (q (w 0xa260558038845b 0xa6602c81970fb1 0x1f2329c3bf132d 0x4b434746738286) (w 0x25341b346958eca 0x1bae23887ff0c02 0xc6e18d89610ed1 0x1c2237dc18b0de5)))))) (q (q (q (q (q (w 0x124e39684930a42 0xeb61d6828d01e1 0x18ba37fc331092d 0xc51f462f833e) (w 0x16ec28f89668e27 0xd4e1a987388e3f 0x1c9e4b385190dc9 0x1cee33485210ce9)) (q (w 0xa3a3a0c5190e79 0x12c23a1c1ef0492 0x50c3a1474589a2 0x5160a286348e87) (w 0x2a231ac1990059 0x146c31240a98656 0x175e28f85d68c4b 0x312044c2950111))) (q (q (w 0xbe406140c586c6 0x186628f86188187 0x1b12319c5190c65 0x91400346c58a46) (w 0xca42de474d8492 0x1d4617a830c8e9f 0xe6a1d9c2690765 0x17ce1db85f305de)) (q (w 0x147c35b80e10e29 0x147c338475d905e 0x146433a47618cea 0x9cc19e476b8cee) (w 0x1c5428c8716867b 0x1dfe09386a88efb 0x1e1635b851f0d65 0x1e2e388851f0e29)))) (q (q (q (w 0x1e464da89a70d15 0x125a324c64911f9 0x11dc17f849b0ff6 0x2ac34447938f66) (w 0x90405583e68f2b 0x3fa3ccc68b0eda 0xfc08c40ff941e 0xfaa07ec10101fa)) (q (w 0x3cc381479d8482 0x243c0d947a18e5e 0x1a2c055853e8f53 0x1c0c14486848f63) (w 0x2f409b47b58e5e 0x1ee61d1873e826f 0x1cba07ec0fd0229 0x72423247b98f72))) (q (q (w 0x11ec23041c988ba 0x1196174839b0086 0x11ec288829f08c1 0xa7e1dd846505ba) (w 0x237a0e7c2ed039d 0x5dc008446585e6 0x1f6618c87108f8f 0x7a3f1c4d30f75)) (q (w 0x110423247e7804a 0xfd405c853688cb 0x1fce4d08a128173 0x1fee33781270d61) (w 0x110a3fec1a90c09 0x21d4461480183e2 0x201e42a8583110a 0xd0c21f85c10821))))) (q (q (q (q (w 0xaf600282bc8823 0x26fa2e0c2410cf1 0x60c20b40b5816a 0x11f436e48218316) (w 0x233c17a88d88dbb 0x20961ff8a409047 0x209e17687f10079 0x1f12415ca2310c1)) (q (w 0x674015482d8352 0xe3e079838e9063 0x25ba41dc05b0ce1 0x4ca426c5170a9e) (w 0xbcc315485785b2 0x218e48a836690c3 0xb9e173883708c1 0x21a6290851d10a1))) (q (q (w 0x21b617982f9093d 0xb6c02688370091 0x66c4af404d91d2 0x67422642db8846) (w 0xf7424486328847 0x1a8241bc1350bb6 0x13fc10c853304d2 0x62c34d86ad0912)) (q (w 0x124410c82aa8913 0x85426042ab89fe 0x11a4237843910df 0x271c4e284890556) (w 0x163c272818b086e 0x12f4351869b0d5a 0x18fc31886150756 0x147c2388841026a)))) (q (q (q (w 0xaac1f186b68557 0x6b2155c6ab0d6e 0x1aac1558135106e 0x6b635b84bd0a3e) (w 0xce419f89550d51 0x14cc2f683f9030a 0x18cc10c846f0872 0x1a8c34d86ad0b62)) (q (w 0x12f431286b10a3e 0x147c27484e50316 0x18c2155c4bd0b1e 0x147c15583ab826a) (w 0x1aa2155c6b7035a 0x10e435883a711f2 0x1226351869b08d2 0x13fc24882611449))) (q (q (w 0x139411d823d0912 0xfcc1ba831307c6 0x18c430a839f0942 0x51c28f81350c7e) (w 0x1adc15581ad097a 0x6b42e083e2835b 0x1f142be41ad8d6e 0x77c2a442ab8352)) (q (w 0x1e12155c9c30556 0x12261b983c11246 0xa341b180a706fd 0x12241e0896c89d3) (w 0x248a244c4e90d4e 0x1f0c47344e992da 0x2344354843f0b92 0xbac40786a10d6a))))))) (q (q (q (q (q (w 0x19e405785df05ea 0x195c1b986a706f2 0x12243c283c11176 0x15262e386d88913) (w 0x6ca2bec2f3104d 0xd5436d45c185ce 0x13443a285c98966 0x9d400646a393ce)) (q (w 0x24c1b846a784e2 0x13b425884b5083a 0x164412088048127 0x7544fe45918156) (w 0x14dc30384ce83ab 0x139c0a28580899f 0x107e20f830e828b 0x162273c1470fe9))) (q (q (w 0x1bf41bf405985fa 0x8041a084ac85fb 0x182c30685250322 0x62424584730866) (w 0xb0c01b8017037e 0x14dc3db89530bfa 0xfdc28984ab10aa 0x16dc471858e806f)) (q (w 0x6fe34b84a10323 0x2e627b80b90c85 0x11ec4d185c108c1 0x405c86990782) (w 0xdb4347842b037e 0xb642b887f1053a 0x1a141b986970a3e 0x22a41b683488173)))) (q (q (q (w 0xc942c784bb0962 0x1a1452b86930802 0x6fe34783730d2e 0x57c19088bb0ca9) (w 0x86c2638187036e 0x18642a8848f08ae 0x19ec21584690b1e 0x4d430a868d0d06)) (q (w 0x1a4428c85370c0e 0xbb416383730d2e 0x61c44f8692830f 0x1a14192837305de) (w 0x61e0df86990d1e 0x6fc0c383db0615 0x61e2008685064a 0x14dc3db86d50b7d))) (q (q (w 0x1a5c34283250a3e 0x6e449641b786e6 0x139427f84550432 0xd74318863f0c0e) (w 0x18cc0c281350a6e 0x119c25e851907c6 0x19ec51c889f0d32 0x1a3c1fb86970d06)) (q (w 0xbbc4b28698830b 0x163c0db84bd05da 0x41fb81850d26 0xdcc34b868f030e) (w 0x157c3488685064a 0x2e434941858d0a 0x1a1419281850152 0x17c32a40a986e6))))) (q (q (w 0x23e01e88bb011e 0x2e60548301145e 0x2e434b81910001 0x20a05cc3730d1e) (w 0xdcc05c86930662 0xcc423b84148107 0x12f41d584e48173 0x1a642be85190002)) (w 0x10a405c83c1076a 0x20c1b986970612 0x30b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,46),(12,10847144907794660253719),(13,1135044011537260713),(14,761196308224680076),(15,6494033124652764766344),(16,127558852821160),(17,136905372737650),(23,16174940333),(27,11693395901397533929811390012770551132068507861026),(28,576510784042172438),(29,1753174),(30,1094496220117393614),(32,114362766458927),(34,132506251952273),(38,114363102011531),(42,7674638263316085088392),(44,1139543212648005808),(46,136905372737697),(54,1099011914909565142),(59,1067467472708444296),(64,123709823770769),(65,8671005666267272249368),(66,139104395993248),(67,282270278373146871828672757766),(68,247616118444865889210602700806),(69,123709823770781),(70,8117414157133615882380),(71,601706869213796939809199611928),(73,75264598438096210168004755),(77,138555110064257),(80,66497856865312223794495628),(82,139103993348315),(83,139104395993241),(84,1013428123859533848),(86,66526963794000),(89,927827295346475041),(90,1396163717200396307),(92,132506923573468),(97,1067473514048782358),(98,1540350927046369350),(101,136355549880501),(102,7711459685072970612876),(104,6287794585089327899150326666977302),(113,562999986703540249),(114,136905372786914),(115,1035907082286850064),(120,1135030265225158734),(122,139104933011644),(125,2535600817311215543840439949131810),(126,66498963705985443386523794),(127,104581381609640746623664220),(130,896344759624742151614636867626),(131,132506252435616),(132,66799977621737040052887692),(133,4722848400468722704410),(134,3813551096499689358700330731315340),(144,157232310468630),(152,9298240005718076661856),(153,129207784521866),(154,3383424),(155,64986551913254707258335368),(159,15100780689),(162,1085491219147202705),(169,11275657350),(170,94018043199622),(171,123709823779005),(172,1288149350664634390),(173,911232676960712175905661231149),(175,14905419600110310195234),(176,92918531571846),(177,95117554827398),(178,99515601338502),(182,194621209362531),(185,109412398870107956041179215),(186,139103322103953),(188,10847144907794660253702),(189,1823994136123162642),(190,16242262243),(191,1139534413400637597),(194,8892389113149923721240),(198,138554573062273),(201,127008761233542),(213,2170465435547780508135207559380998),(214,9150287690829002579996),(215,1612416766616059942),(216,10994736874783114616842),(217,11544125578),(221,126039482375448200147861563),(227,136355549028477),(228,1058470170803470504),(231,129207448772781),(234,129207784661199),(242,15772278929),(246,16174653585),(249,1121528812259319953),(251,131953543487632),(260,14020088509750865256508),(262,12081062034),(263,16241819827),(264,16241811602),(267,4243192539750297124886),(270,252222472001372182),(278,111611168825480),(295,136351858401432),(296,1687610),(298,83569393745953),(306,131955220676655),(310,1085470876638642321),(317,76472675473257231524511897),(324,576510784042172441),(326,16980582641),(332,1139543212648169641),(333,1094495670428213395),(335,16980467931),(338,65894057876144377401966614),(339,2973983),(341,33069842127296783900039142623167811798091285413906),(342,132506722107595),(343,1139547611231641815),(345,132505044336838),(346,1090000317138460807),(348,1139543212648308924),(349,981902380672598215),(350,8966153565948462940307),(354,247607957310045204831870730246),(357,1292565532004139034),(358,16980541628),(359,1117024662808698958),(360,1486237360290619402),(361,1486246156383641610),(362,576511335945879578),(365,9150666051479267647654),(368,9335169526511544574121),(371,1062978718636040331),(382,8892371099301103059096),(383,129758144512209),(385,111834825621627466419028018),(386,1117024663614005338),(395,9335174031206992150696),(397,1080987069696835665),(401,1135030266030686301),(413,1139543212648317101),(414,139104530170037),(419,30226318708691661895557126),(420,130306088231110),(421,106696706686524288022315067),(422,8965694149300729634845),(423,1040451924875935951),(425,1135039061318180942),(429,129207784677578),(432,21270163250965454835942612282781483040),(434,9298276038911934242894),(435,188022327492630),(436,188022327394326),(437,188030850195478),(450,9187577555674530676905),(451,8458366497383761163933457907425306),(452,1585337444088807456),(453,1558296054712647706),(454,576524531696025650),(455,1558295504352788539),(458,1558296054712647739),(459,309519165923766777377276010522),(462,133605831098514),(470,1085490669324083278),(471,9298086840441269624910),(473,114852675792886373519155245),(484,9150593965844059193473),(485,12987052816778052313120),(486,3394610782212584636438),(487,1585320401323032608),(488,1288082823701569558),(489,123155504037921),(490,37783396502000237560561704),(491,9150670551227517247617),(492,777500098112323837167787278395),(494,1585337444088905808),(497,68727597850680),(498,1288061931168702486),(499,70372502683670),(500,62128917282895),(501,70376865300536),(502,199018785882147),(503,1085497266461343889),(504,4722852930459380867114),(508,194620672491619),(509,194621209395299),(510,157236001505306),(512,15705358563),(513,16242229475),(514,12416606354),(520,34760011924705550136483862),(521,1139547611231387805),(527,8892371089405028728999),(529,136355549880457),(531,1053965464549842987),(538,123709018464401),(540,2535600816102142132265419658395682),(541,1058466873409249419),(542,3539072),(543,1540294300586926102),(545,1085494517749383337),(552,63145347830456800377835441619514777626),(553,79),(561,1058470171944239258),(562,136905372786909),(566,1094498968963571890),(568,3440768),(575,129207784521883),(578,132506251952285),(580,9335065899184591740956),(585,1117021365481775147),(586,136905507012789),(588,132506990739641),(593,132506722099345),(597,3408000),(608,549957784193497929607120731413282958934050),(609,1139547610761625781),(610,15101288655),(613,1117025214175772879),(614,14430134479),(615,7674777850162031976490),(622,2596457944502815885657300934148130),(627,123709823770777),(628,139104395993308),(637,7674566194726326902924),(642,85771571027996),(644,14362542103),(649,576519582752784426),(650,1117015867520983130),(651,3506304),(658,14351864145614343323654),(659,2941243),(660,14499438098204019736582),(661,14647012050793696149510),(662,14315123789751604543522),(663,14942159955973048975366),(664,15089733908562725388294),(665,15089887040847405711394),(666,3449143),(667,3473536),(668,3514655),(669,3547451),(670,576523978181787674),(671,70370891874326),(672,16174932170),(676,127008761372879),(677,38690238400125353480118301),(678,1117024664419311718),(679,70375254392864),(680,563012083009781840),(681,9150679567226556440774),(682,3187043),(683,2213875028713502097430),(686,4722884455657577693222),(687,15503909071),(689,70376865202232),(692,3481903),(693,3547439),(695,9297861641219789971484),(697,14698537105),(699,1844890605994411081750),(701,3547447),(704,16175046832),(705,3416379),(709,139104597401773),(711,66528239034471),(712,544963044648894489),(714,80273610948709),(715,981868291314892833),(716,1094504467595583690),(717,139103993192618),(718,9334899240155895947312),(719,1824012830304174146),(720,1035926881885814886),(721,1837523629186285634),(722,563013732679901244),(723,139103321661585),(724,15052930516600733884422),(725,576529479565672540),(727,32039412249651836778266630),(728,563016481593065532),(729,576493741612089370),(730,1139543761330290895),(731,1139547061408850145),(732,139104932561077),(733,1080962878159519856),(734,118211460325511),(735,13208413754460270772294),(737,16175161551),(738,120410080518298),(739,14430101639),(740,9003105606938956292285),(741,3383643),(742,157234122432537),(743,4612194984014454849553),(744,132506251927705),(746,132506923581659),(747,544997684231667760),(748,810742502202245148),(750,132506990731433),(751,139103322112160),(752,28455182449),(753,129207382008018),(754,1008905284121591904),(755,563012083009732650),(756,76171477310752275358351477),(759,121509928059078),(760,2974055),(761,9335169527060629250202),(762,1693419988130340967),(765,139104597401820),(766,576487143736950822),(768,70375254491168),(769,3416427),(770,576493741612023834),(771,3481963),(775,9298140877039728304144),(776,132505044336785),(777,1053941280395296874),(779,576523978249035802),(781,3514715),(782,1139544312226742453),(783,9298276038914215903288),(784,3039519),(785,35063092006408789804146735),(786,563013732679901276),(788,15089733922307694616582),(789,14832763087),(790,70374583222294),(791,6309178319365556379673),(793,563016481593196636),(794,101715027239046),(795,123709018464416),(796,139104395591825),(797,68725987041312),(798,8590647366),(800,11585037213481465954351),(802,121507847340177),(803,10552519474048621871126),(804,1139531664017686696),(805,15101198493),(806,139102919475354),(807,1288061930967343126),(808,85772108693537),(809,139104060399773),(813,7600761190282103619606),(814,1094498968963571858),(818,131956025983003),(825,7674638252319962136712),(830,684627416971264024),(835,70372099932182),(842,1035951069798907937),(846,10552519508133482332182),(847,1666395641519816763),(849,9335174031210079551703),(851,103915124400275),(861,3367548648892260790728930442054176270729756678),(862,810742502202146832),(864,1139547611231748280),(866,62128917176352),(867,134702188298408),(868,1747451636638875714),(870,391851652635901974),(872,1612398074918617126),(873,120410416431258),(876,1040455773166624902),(877,12685041810),(878,1139539913509404845),(879,576514084724539421),(880,139103321948317),(882,1135006073687965820),(883,16980385949),(885,66194370797589734313164822),(886,14631002247),(887,1396179110363332646),(889,29922832695026112912244742),(890,1044962121573064870),(891,55617266144289887205113992),(892,1035951066040360999),(893,259997331267128355574866067462),(895,132506990739681),(898,8080601732130087682126),(905,1035945575932190859),(911,9150666023438097121409),(915,9298276004824792498305),(918,136355146301483),(925,1117015862554927120),(928,1117005965943611470),(929,103365435662481),(930,1139547611231699154),(931,9298212975316300472413),(933,57495520299320238845096499909224529946),(934,101716369547399),(935,118211392708743),(936,15906496714),(942,1117024659453255707),(944,1117024658647949328),(949,1135043455203942416),(958,138555109154874),(959,981870486713802769),(962,1117024659453255708),(965,136355549028410),(968,123155772538913),(969,132506923581620),(970,119856968712215),(971,1751936541212729354),(972,9150593950447943024690),(973,455612715245090992391564951686),(974,70376865300505),(975,2941231),(976,119860592492571),(977,13893189777),(978,123151745507355),(979,1094503917638443206),(980,98968060395691),(981,126458467762203),(982,129206576603275),(983,9187577554025263235241),(984,8264825962540426330138),(985,15772434602),(986,8043708241232077111328),(987,3481959),(988,9298140911124588765262),(989,1121530463943221474),(990,1058466873409683663),(991,1117024664487215302),(992,1695942),(993,3547423),(994,1360143715536330794),(995,843815),(996,129206240772267),(997,129758144512172),(998,123708951281809),(999,138555110105273),(1000,129207314809039),(1001,13577348635934796931113),(1002,8892375605098747134086),(1003,12765709902292852490266),(1004,1080917242319331386),(1005,7490080713748104462364),(1006,9335043381186522202252),(1007,1013430877135569050),(1008,103914385932346),(1009,1121529913650462901),(1010,13825605679),(1011,53199119357155449502834823),(1012,132506923581647),(1013,1134987379708313724),(1014,1008886590141939808),(1015,7674638256169058181256),(1016,1040449725382910154),(1017,14631010331),(1018,123709823770784),(1019,139103322103968),(1020,139102919450778),(1021,1053928084376207393),(1022,4722848401019082498074),(1023,3449175),(1024,132506654998697),(1025,113260167282715),(1027,1032518465439183130984138104858),(1028,85768417001505),(1029,3416445),(1030,1139547611231699122),(1031,1139547611231781084),(1032,1094504467595583658),(1033,15772287183),(1034,3416411),(1035,138555109933185),(1036,136355549806721),(1037,139104395854000),(1038,121509995208902),(1039,1013424279260807328),(1040,1612345298024603689),(1041,136905372786864),(1042,1094503917570711699),(1043,8966158072847431033040),(1044,13208413754460270542886),(1045,1085494519024484529),(1046,11142315362309506465839),(1047,131951865233435),(1048,128102769434758),(1049,1117019166458519654),(1050,126454307012635),(1052,129206173802669),(1053,131951059927087),(1054,127007553347719),(1055,139104060448956),(1056,3449203),(1057,132502963200105),(1058,1035947767102824487),(1059,118211393175687),(1060,13893156945),(1061,1364647315700596783),(1062,599230686903766729116694609942),(1063,13208386729564038815791),(1064,1053910490579599466),(1065,1094504467595583709),(1066,3416435),(1067,129207784562826),(1068,1630414672786972770),(1069,1085491219214500000),(1070,1035945575932575878),(1071,128652524994607),(1072,1810639),(1073,235851083300886),(1074,1612345298024710191),(1075,98967590600762),(1076,1053913238821748833),(1077,129207314800838),(1078,132506722214064),(1079,4505254168113135039341533031769144145050140706),(1080,16175136944),(1083,1139543212648267957),(1084,1094503917638443174),(1085,1666395090623021115),(1086,139102919475402),(1087,139103456174248),(1088,32644945066126123295170586),(1089,139104060407989),(1090,1414193508939948058),(1091,123155772473377),(1094,16980541621),(1095,224308023312483),(1097,132506990280809),(1099,14020088508102268911676),(1100,1094495120404332698),(1101,3449191),(1102,127008023109834),(1103,1117025214578606288),(1105,1134992876326101017),(1106,138555110105277),(1109,9150666051479267508358),(1110,1139544861244612796),(1111,96767761850504),(1112,14698561690),(1116,8966099522201434030248),(1117,15101296785),(1122,15906595026),(1123,103365435777184),(1124,14020088512500852293692),(1125,1099011915513651410),(1126,139104060317884),(1127,1121528814205984944),(1129,132506990739625),(1131,109412682498185),(1132,1121528813870252208),(1133,132506990543021),(1134,1139544862318485692),(1140,114363102093451),(1141,118211594469399),(1142,139103993348303),(1143,1080949682677350433),(1144,8966176093294126874830),(1147,139104597410011),(1148,1090000317541212374),(1149,13355929156955920621615),(1150,98968060395688),(1154,1117024664487215277),(1157,55616491349509745386070151),(1160,139103322103961),(1161,1139547611231772903),(1162,3514711),(1163,79171347234849),(1164,132506252353583),(1167,1139547061341700304),(1169,132506252443808),(1171,136905372336297),(1173,1135030261869674529),(1174,299613227610234528381664591906),(1176,238047623168022),(1179,22951944274),(1180,1013430323420307610),(1183,1044962122311319758),(1184,16980254908),(1189,9298276039463032750258),(1191,111838699131638170830815314),(1193,13208386729564038815782),(1194,129207717552338),(1195,129207314800794),(1196,4125806661722910743014263376384913609589063714),(1199,9150666051479267508390),(1201,1080992560945946667),(1203,1116991675178483832),(1205,170427658059803),(1209,14351864159359312551942),(1210,124806650757288),(1211,1099011914909573335),(1212,13824901167),(1214,1396179110363332630),(1220,810742502202212376),(1221,851274898848587915),(1222,9298276039463637147858),(1224,8264992619920727711840),(1225,927840490828922958),(1228,1035941169227751463),(1230,139104395690160),(1231,139104597450940),(1234,123154966257689),(1236,9664151599),(1237,1630433370859986986),(1238,981883686357368922),(1239,132505043869801),(1240,133605361377434),(1242,85772108308513),(1244,103365905481785),(1245,139103993299132),(1248,123159127523375),(1252,222109000056931),(1253,123314898221722502496419906),(1254,15089981642828732006434),(1255,13208413754460270772271),(1257,1914089222441812010),(1258,1085487920612253835),(1259,1139543212648358057),(1260,1121530463808970936),(1262,8892371099851597406384),(1263,1085497267669303441),(1264,136354072559643),(1265,98967925956720),(1269,123709756252314),(1273,101166680875153),(1275,12765583798204147130397),(1277,14832754890),(1281,981888633891168346),(1282,1396182408294162473),(1283,7870342485614900686633916969615394),(1286,1139543212648317100),(1287,138553095847963),(1292,1135035757279698987),(1295,8117414155484147122321),(1296,132506654736553),(1303,1094503917168582871),(1304,1094495670428688586),(1308,1139547061341700303),(1309,13208337187767570735142),(1310,1139543212648317117),(1312,133605830647955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209567 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42d8826b0d01 0xbe434c867910a6 0x61e1cf83c10786 0x14b419f8555129d) (w 0x64625e81c10872 0x167c0af82690d01 0x8640c88633074e 0x210434686830cf6)) (q (w 0x10dc0c5851f08e2 0x10e42cf886e8323 0x140427f83a708de 0x1a34341867b0322) (w 0x210409a863f097a 0x10dc0c5851f08e2 0x129c1fa87be8317 0x1a244aa833906da))) (q (q (w 0x18c442084e50316 0x12f41f1813508e2 0x20c207844f0002 0x1a4c1b986970a3e) (w 0xdb44c6418b830a 0xdcc27b818b0aa6 0x1f220c2c1850106 0xffc22e88110dba)) (q (w 0x61434c85b708f6 0xdcc34b8083030e 0xe9c4e689ca8107 0xf5431283eb09ca) (w 0x18c40b983f10346 0x4d430a84690fa6 0x5ce28f85370c0e 0x22ec32a81e30b9d)))) (q (q (q (w 0x19ec0b98689076a 0xf620b9c68d0d06 0x61e25d818586a2 0x1a4c0c5c4670dfd) (w 0x13942d284ff0852 0x12f40c280008323 0xdcc34b81910976 0x10f429d83b50d02)) (q (w 0x1a4409a863f0c62 0x5cc00841858106 0x19e40a089230d26 0xdcc34b818504d6) (w 0x103c04186910152 0x19320b9c3b50d02 0x6161b985f306a2 0x28c20c3c1870001))) (q (q (w 0x984000851105de 0x19fc0d487fd0a7a 0x5cc34c818501be 0xed404186810d22) (w 0x1a64274869282e7 0xed40b985190a3e 0x19fa0b9c3730d2e 0x1954054818580be)) (q (w 0x68e1e081919176 0x16c20c2c1850ca9 0x209c33c800104d6 0xcc40c8839f0786) (w 0x5cc34083730d2e 0x6120c8c1a30d32 0x11a42a58679027e 0x1a6428c81910d26))))) (q (q (q (q (w 0x5cc34482c90346 0x1a441b986970d02 0x22ea0b9c0a90106 0x12ec32a8977007a) (w 0xc042a8858f063a 0x20c20080a90d22 0x1a3c1b986970856 0x1724258418582e6)) (q (w 0x12ec2c741918a1e 0x1a3c1b986970322 0xf0404181730802 0x61634981850d32) (w 0x14cc23581a508a9 0x181c2df82a10b46 0x226c10d8821097e 0x11c42b1858f0a6e))) (q (q (w 0x61400083f70d02 0x19ec349851f0856 0x20c348868d0d06 0x1a5c0b9868f0152) (w 0x210434f418586e6 0x1a6428c84bd08e2 0x1a3c00083f7123e 0x50433c41918d2e)) (q (w 0x68e1cf83b11246 0x146427e8467113d 0x8f449641a58d2e 0x13941d981a50346) (w 0xcc4341867b07d6 0x4d431f8631030a 0x20c34886810a32 0xdcc34b81730d1e)))) (q (q (q (w 0x12ec4bb808e8347 0x100418086990346 0x61419886810322 0x20c34880a902e6) (w 0xdcc0b9891f06e6 0xe52041c1850662 0xffc2ea408f873e 0x5ce1d086c88153)) (q (w 0x13720c2c3bf0fb9 0x67c26e41918352 0x64434882e90092 0x147433d86830d1a) (w 0x410281850d32 0x19fc02580f91362 0xfd423140498d02 0x8144588339095a))) (q (q (w 0x11c442080010d02 0x410284dd033e 0x1a0c340867f0d1a 0x68e34c851d0cf6) (w 0xad40d2c0690d09 0x68c07b867d0cfe 0x21ac0d241a38092 0x1a3c0bb841b053a)) (q (w 0x1432e83f507fe 0xa6a0d2c5370f6e 0x14740d2867d077a 0x12433f81a30d32) (w 0xb1c1de8a308093 0x423683f508b2 0x64430381f9040a 0xaaa0d1c1a90a6e)))))) (q (q (q (q (q (w 0x181c10281fb0406 0x10f429b81910ad6 0x6de2368000834b 0x12428e81a30d21) (w 0x1a34341867b0d32 0x2024c6810cfe 0xe6c51880df0a7a 0x14dc3038457058e)) (q (w 0x1a5c14686928347 0x68a0dfc5210a46 0x26ec34841a38352 0x144423381bf0346) (w 0xf4c02483bf04f2 0x1a2c33f86810f22 0x6fc34c40498246 0x6ec00041a38a3a))) (q (q (w 0x68e0d1868a8377 0x1db20dfc05b0ccd 0x1d4a0e0c675025e 0x1cc20f1c75b0a46) (w 0x806378866900be 0x141429f80e11351 0x258c29184268437 0x9a60088493051a)) (q (w 0x19ba14dc339126d 0x1a402d873702ea 0x904068859082eb 0x148c43440d181c2) (w 0xa841bc87668543 0x155c057803a8557 0x1ac4074826b06e6 0x1a443bc8177090a)))) (q (q (q (w 0x5f4155875901ca 0x21442508205020e 0x1d9c270802300ba 0x342155c7830542) (w 0x173405585450a6a 0x1c8c3b981410d62 0x1d9c04282a10ece 0x29c34840d18542)) (q (w 0x1cb428c8a1901a2 0xa843b3870f0556 0x5d43c440d18f06 0xa843b380d10a36) (w 0xde4042878a81a3 0x2141bc877c810b 0x2862042c0d10352 0x6a413487090a3a))) (q (q (w 0xd0c01d426981a2 0x1214350837301c6 0x1c4408380230e0e 0x1a0450c877d0a36) (w 0x3440d48269010a 0x38e09286a0810b 0x6a413487f712f1 0x1cfa042c08501a2)) (q (w 0x146c33842b58e82 0x147437242c38cee 0x5244d442c98bca 0x21406881a904d2) (w 0x1d9428e8780810b 0x19dc28e866881a3 0xa86150876684d3 0xba63e2879f109d))))) (q (q (q (q (w 0xec1bb80ab0345 0x159c29a82390176 0x276406887c502ee 0x205c16482470446) (w 0x7ac0f881dd03f2 0xc24111899e8613 0xc2414683c9010a 0xc260f881eb010a)) (q (w 0x7ac0f883c10c91 0x212c3e2431d8612 0x25d439380e50b42 0x7e4042823b043e) (w 0xc860f581f103ba 0x17419fc05b0ed5 0xd7602d80e68683 0xde41b985090aee))) (q (q (w 0xc74190833f13b2 0x7d40f583090d8e 0x7740fc808503e2 0xc7602d82c28613) (w 0x22ec034862b06a5 0xdfe18e83218666 0x1d821d0c309031a 0xeae0a483a780b6)) (q (w 0x15343b081ef12bd 0x76c3e2805b02de 0x1d7412f85870ad2 0x12bc40c878b02fe) (w 0xb34111820f01ea 0x77418483a10516 0x1532184c1f9010a 0x8cc0b7817705b6)))) (q (q (q (w 0x1d7412f85850a6a 0x1e2c147817f0476 0xcc440d417f8756 0x5fe0fc84af02fe) (w 0x83c0bf83c10a1d 0xb320bfc309010a 0x83a0bfc17f0446 0x5fc16dc5b901ea)) (q (w 0xb6e16d881882ff 0x5fc16d83091339 0xb6e0a4833e82ff 0x5dc20c85f108ad) (w 0x10a4068829d058e 0x2364187830d08ce 0x9a419783ef0946 0x205c034805b01e2))) (q (q (w 0xc24042818d0542 0x13cc14743a182fe 0x132c15a43b180ba 0x246424e83b100d2) (w 0x66412688d68763 0xcb403d828f061e 0x16c1a982c30292 0xbf20ccc09b00d2)) (q (w 0x277420f81450a92 0x1a402d82b50ed6 0x66448c83b111b2 0x6660a4885a828b) (w 0xb0e05580830a11 0xc240bf81450741 0x5fe1928636828b 0xccc03c82fb07e5))))))) (q (q (q (q (q (q (w 0x177a03cc17f0fca 0xa1403c417f8666 0x1e60a28283028a 0xe6217ec1f10019) (w 0x110c48f4309876e 0xa3436d83c905fa 0x1e40a2822104ee 0xfbc0e882c885fb)) (q (w 0x3c413481f503e6 0x7ce40b806900b6 0x16c1d6832f0e75 0xa3417e833380d2) (w 0x1e40a2822103e6 0x1c24290871483e7 0x1c2428e871685fb 0x10043d7897486a7))) (q (q (w 0x83c04c84d10e8a 0x20640c682770db6 0x51403c81f30442 0x39424a817c80f3) (w 0x25ac12f40998882 0x11520a2c57b0a76 0x17e430489531086 0xfdc1a98205028a)) (q (w 0x5dc15080850002 0x83e02d826883e7 0x249c26982c903da 0x100440b80790966) (w 0x1aaa0f9c1f3081e 0x83a164c6b90a3a 0x208a0f9c1f303ea 0x83e07280991056)))) (q (q (q (w 0x205c10781f301a1 0x83e2c0892283e7 0x216a1d0c1f30682 0xcdc0cc43b18656) (w 0xd720ccc1f30742 0x8c250817d01ca 0xcde0cc81f503e6 0x62a155c2ab0e1d)) (q (w 0xfdc17484550852 0x76c2b286030046 0x62c02d866c8317 0x5f407283370556) (w 0x77424380230942 0x2140cc81f503e6 0x76e25c80008317 0x6640fa805f0ed5))) (q (q (w 0xcac31b42ab8316 0x62c15582b505d3 0x7cc0cc81f50682 0x62c27483c10317) (w 0x220c0e583c88333 0x120414685110936 0x16c39d41cb9002 0x6640c5828d03e7)) (q (w 0x188c0e588328557 0xcf428780010976 0xbf4233832f0542 0x6641d681f507de) (w 0xaac0c58273051a 0xf240ce80768397 0xfbc19784830396 0xa3415581f50946))))) (q (q (q (q (w 0x1de0cc83ad0316 0x8144a9852704b1 0x9dc13983c88397 0x1cec4d7884e8557) (w 0x5dc0a2805b0bf2 0x186c1ca4145840a 0xcde32085890686 0x145419b85490075)) (q (w 0xa34102839f0776 0xcdc0a28832866f 0x5f417e83ad051a 0x1dc15080850942) (w 0x5160cc818b051a 0x135419388db0791 0x514000899f0a0e 0xa340cc83ad0556))) (q (q (w 0x17720a2c0770316 0x141c24d433785f2 0xcdc20084b3064e 0x72c17e433783e2) (w 0x20cc466817704c2 0x234c2ee849b0852 0x1da0e5c1f1051a 0xcdc00081cb05f2)) (q (w 0xa841d68077028a 0x62c03c80850332 0x5160f5899c80ef 0x277a03bc06900ed) (w 0x148c384418b83ea 0x148c35541998e22 0x148c2f241cb8d66 0x9cc2dc42fd8b76)))) (q (q (q (w 0x19a4291883a866f 0x7bc17e434180b6 0x148c3bd435d83d2 0x4f41a043a18eca) (w 0x38416543b380ee 0x2141d981cb0b9a 0x1dc0cc8001040a 0x68c0a183408597)) (q (w 0xd02165c0770596 0xd7603b833706ba 0xefc0c281d30a21 0x19040e580df03c6) (w 0x14e42c185cd04be 0x2ac4be85790aea 0x92c12682fd0346 0xb2c1ae828f0476))) (q (q (w 0xcdc0428001040a 0x61607a80770332 0x5640df88070a85 0x192c32880c30fe6) (w 0xf0428889411176 0x142401d80f50002 0x30e0c2837906e6 0xf0406188bb1351)) (q (w 0x5d415040c3830a 0xf0445d40c38186 0x13441c2831682eb 0xa143fb4185901a) (w 0xd020dfc0c30fca 0x16d406241d380ee 0x108449f803b053a 0x74a062c44506ee)))))) (q (q (q (q (q (w 0x31400041bf837e 0xfdc181884e818b 0x17340d180c50742 0x1edc29c89151082) (w 0x9642c385890b0a 0x614000817d040a 0x66417e81cb0496 0x1dc03c80850542)) (q (w 0x9e4139827704c2 0x5d40df40798186 0x5fc1d3407980f2 0x1dc40c80858756) (w 0x1354446407980f2 0x31619684348187 0x16c3b08069059e 0x9e417a851082fb))) (q (q (w 0x1c7a0bfc3c507e6 0x6320c2c27704e6 0xc7403b80790642 0x118203bc07700f2) (w 0x11ec01d82610c5e 0xdcc4a082eb0912 0x5fc0ba89a90bbe 0x195203cc07706fe)) (q (w 0x5d403c81bf80b6 0x11dc3e5407986fe 0x11942018331005e 0x1e401189230942) (w 0x5240df402380ee 0x18842e640798046 0x81420684070952 0x201c1cf83cc82eb)))) (q (q (q (w 0x38433385430686 0x197c32b88f90b9a 0x48c01d850900b6 0x403c81410292) (w 0xdcc01180771226 0x8c02e8149063a 0x6fe3d6885680f3 0xa1407a8403064a)) (q (w 0x52402e831d00ee 0x5243f280790046 0x7fc12d40238046 0x7d419f405d84c6) (w 0x8c04d820f0136 0xe9a03cc02305b6 0x1dc147814900b2 0x1e14092821c8293))) (q (q (w 0xc141e280ab01e6 0x89c46e88ad0a1e 0x9cc03b81490476 0x52415c878a8293) (w 0x1a4a0a4c27300ee 0x1a5c15c81d38a3e 0x9cc01180770292 0x7fe1e088768293)) (q (w 0x8c34b851f0d26 0x7fc03b420f80ee 0xf0403c41ff80f2 0x5240ff81f71176) (w 0x214c000414980f2 0x98e1ff87ca83ef 0xcfa150c47700ed 0x16444ac42b98316))))) (q (q (q (q (w 0x215412f81a102ea 0x4941f285430b06 0x81437087850eba 0x257c1ff80ab0002) (w 0x5c40bb854d0f16 0x26c0e38185041e 0x5240b7814b03fe 0x1dc011844f0426)) (q (w 0x1c7c23e883e8293 0x8c0c280770292 0x1dc4ba8a0c82df 0x7ac13b805882e3) (w 0x52403b816f02e2 0xcac02f82b482df 0x62c3b581eb0936 0x1dc0a4872708f2))) (q (q (w 0x17e011816f0136 0x21204dc1d30d2d 0x1dc02f807913ae 0x19416240858046) (w 0xb120a4c1a70342 0x1f14032806103be 0x1e3439487750292 0x14d42b482410472)) (q (w 0x3842a28547043a 0x1e2c0bb85cd024a 0x1b9c3c241498156 0x1e402f81810292) (w 0x26c04280230a9a 0x8c02f807905c2 0x5f4053802380ee 0x1e60a3892280bf)))) (q (q (q (w 0x5f2042c3750075 0x1dc23b805f0572 0x8e011837902fa 0x80418d8887079d) (w 0x78c1a588130ce6 0x9e41cf82f305f6 0x142c47b840304c2 0x65c222819d0a1a)) (q (w 0x1dc23d819909da 0x78a02fc023031a 0x414f8205042e 0x1f2c1fa805f0d82) (w 0x2ec0cc824d05fa 0x1dc23d83770076 0xa3a02fc023031a 0x26e13b8511039e))) (q (q (w 0x26c02f82730985 0x1dc011818d08f6 0x1a4078405f849a 0x8c02f828d0b86) (w 0xa8c068405f80ee 0x170c41186cd01e2 0xd4c16480bb01c2 0x48c03b8023051a)) (q (w 0xec02f81390516 0x10440f1409b86ee 0x3d41cf83bb0002 0x6640e580bb1376) (w 0xddc01d809b031a 0x4e414280770046 0xcbc1d6405f80be 0x8c02d806904d2)))))))) (q (q (q (q (q (q (q (w 0x100c17681c88137 0x1dc23e8511081e 0x8c0c682fd04ee 0xefc4d28646814f) (w 0x1f0c2e681cb13e6 0x841fa84a90c4e 0x410280a70742 0x13c427684d10a22)) (q (w 0x9dc2c5847d0976 0x6640c6807705fa 0x8c02f81a30156 0x135c23d850c814f) (w 0xb9c01e40f184e6 0x117423084030366 0x111417683bb08f6 0xbcc0b384f506fa))) (q (q (w 0x17341e381ca81eb 0xfd425486270f86 0x141c00087cb040a 0x66407a84bb09a2) (w 0x92c0b3805f0346 0x8c0c680f1014e 0x1f0c32740f580ee 0x9e425481cb0c4e)) (q (w 0x1dc3e5851107ea 0x66410280ab031a 0x1344000847b0046 0x59c02f81a30976) (w 0x8c0c680f1014e 0x3d42fd80f500ee 0x29e0118077031a 0x9b41e940f18542)))) (q (q (q (w 0x7d41f740f58246 0x26420a3c6470d3a 0xf4c09680f503da 0x12d41be8351028e) (w 0x173411c82c903f2 0x105c2fc87c30af6 0xd4c21484f3088e 0x3c402f81a30156)) (q (w 0xffc068817707ea 0x29c14680770f76 0x126427a405f8046 0x70c04d849a81a3) (w 0x17c201845f0f96 0x1dc07880d10882 0x125a02fc0a7051a 0x17c27684770136))) (q (q (w 0x17e03b80a7051a 0x7ca04dc03d101d 0x275c155805903ea 0x17c40b80771032) (w 0x7ac3e540a78046 0x205c40c847500b2 0x28f403b802300be 0x17c40b881900ee)) (q (w 0xccc14c40d18046 0x206403b881710fe 0x3c6068802300be 0x3c402c861d07ad) (w 0x11d405380d10806 0x8c02f8819102e 0x2011c01100ee 0x7643434059857a))))) (q (q (q (q (w 0x17e011853d040a 0x1f8a03bc8110001 0xddc34240a787fe 0x2ec055803b01a3) (w 0x14b40ad825881e3 0x60c0bb81d90bfe 0x25f411c862912e6 0x1b0c39c80f100be)) (q (w 0x1a403287190e66 0x185410284e10426 0x11c429a8979026a 0x7d4011843d0a76) (w 0x20a3c7e50002 0x82c000414986a2 0x5be26a800082b7 0x20b8c4b30001))) (q (q (w 0x12d400041758962 0x61625b800082fb 0x136a0c5c3ff0001 0x8c1c4418d8942) (w 0x66601184ea832f 0x20cec02309c9 0xd5400041a386ae 0x70e01184908367)) (q (w 0x140a0e3c0230919 0x8c24741c98046 0x73e01184fe8397 0x8420e9c02307b9) (w 0x226400041e38942 0x7ce250840283db 0xf9a0ffc0230c01 0x8c31e42018046)))) (q (q (q (w 0x83e4c680008417 0x4d2108c7a70001 0x8c1f541358046 0x85e011843c8427) (w 0x12aa10ec02308e1 0x8c28b425f8046 0x9b6011853684d3 0x2142c0230a7d)) (q (w 0xabc000428b8b32 0x1b60368000851b 0x214cc4a111f1 0x1974000429f8aa6) (w 0xa8e3dd80008543 0x1572155c0230a9d 0x203400042af8046 0xae64a58000856b))) (q (q (w 0x17a215ec8f10001 0x128400d42c98942 0xb2e01185aa8037 0x16ca167c39d0001) (w 0x26c400042db8046 0xb9e011845085c3 0x217dc4130001 0x8c26e42fd9226)) (q (w 0xc1601185fc8607 0x185a18ec0230c09 0x8c1b043218046 0xcc6250861e864b) (w 0x2199c8cb0001 0x8c2b14337945e 0xd06011865a867f 0x201cc0230071)))))) (q (q (q (q (q (w 0xf400043439482 0xd2e5188000807b 0xd3216ac02305a9 0xa921a6c0010046) (w 0x12841b242a58046 0xd4e45c800086a3 0xa221aac0230a79 0x21e400042898046)) (q (w 0xd7624a800086af 0x1b7a1b0c0230a25 0x8c37543658046 0xdfe011862c86fb) (w 0xe1a1c2c4a109b1 0xe321c3c0010046 0xc5c00043898046 0xcf619e8000862f))) (q (q (w 0x1e72085c0230215 0x8c3cc438d8046 0xe8601187b4873b 0x21d3c0230f61) (w 0x8c3fe43ab8d46 0xece4128000875b 0xede01184a11099 0x133a049c0930001)) (q (w 0x8c01b43bb8046 0x2a60548000806f 0x6920c8c0230321 0x8c10d41a58046) (w 0x86e30e80008047 0x2061c0c30001 0x26c000426384c6 0x605380008137)))) (q (q (q (w 0x972053c4a1028d 0x3a41d4826b05ce 0x9b41fb89d281d3 0x1c3c157870c828f) (w 0x234080811684bb 0x1db44fb86b68203 0xb9e2158952822f 0xea6387884f0e19)) (q (w 0x1ac21e2c2050401 0x81408543c98252 0x5f425d8212879b 0xf563ff821c879f) (w 0x6ec12f43d7887e 0xf6e04a817c87b3 0x22a1eec1f902f9 0xf0c3fa408b8786))) (q (q (w 0x9dc0a2413b8276 0x45e08b875e828b 0x6611a80190465 0x3e3f6812f001d) (w 0x1d4a119c8c702a5 0x17a11ac6a90252 0x1c2407086f1023a 0x46c02f43c38252)) (q (w 0xfae00883e7823a 0xb821e1c3c30d42 0xf72150c2a10686 0xc4c15543438976) (w 0xfc6420821c87bb 0x97a013c02701b9 0xffe44b83f79016 0x199a201c469028d))))) (q (q (q (q (w 0x62c0c94411825e 0x105609c81128827 0xe2e19187f30715 0x196433781a50ced) (w 0x107e32f86610cd6 0x108632f83950ccd 0x1c521c8c39106b1 0xdbc3e04117822e)) (q (w 0x109e48b870886df 0x31e001836f018d 0xbcc0f7898b01f9 0x13c4f9807500e6) (w 0x1f94008407581f2 0x1d609c80750867 0x2c21981ef0ce5 0x444066827104ea))) (q (q (w 0x354069804f00ea 0xc0608139019e 0x15ec10b4075818e 0x38419040c1846e) (w 0x1aac07083a6818f 0x336091813d0286 0x39446780991055 0x1c6c05d836a8133)) (q (w 0x440d48360819f 0x34e38082970526 0x3561de80f70229 0x21ea072c18b0fd1) (w 0x1c8a1b5c295052e 0x1c62072c0d301ca 0x39637480e500d2 0xe3a21ac1451419)))) (q (q (q (w 0xdaa149c2950526 0x1c04072829587e2 0x9b63db826c81cb 0xa4437481770836) (w 0x3960728721052e 0xa4614b829110c9 0x1c0214bc0690dd1 0x62c0ea4295852a)) (q (w 0x524171887c86d7 0x1784149872b0e3a 0xa442fb87b70c36 0x1c8c067855f0e42) (w 0x1c64069829507aa 0x1c943748701052e 0x1416740cf81ca 0x2e414f40d38316))) (q (q (w 0x34c1ac855f007a 0x13b41514005800a 0x8440c580050173 0x62c16740058826) (w 0x3961b682ba81a7 0xbfc0fb81570a21 0xaf20abc18b08f6 0x5d4107837309da)) (q (w 0x55c002818b01ca 0x39614582d9000b 0x8340c581690041 0x62c17a81be82af) (w 0x126a002c0e5000a 0xb8c0f640e5866a 0x7b60448366837f 0xa74158820b0075))))))) (q (q (q (q (q (q (w 0x1dbc09f867683ef 0xa46451812d0256 0x98a052c18b0149 0x11dc17f8477005e) (w 0x84405c818b053e 0x2412017c18b056e 0xb6404d87cb0676 0x62c052847b0516)) (q (w 0x2e60d9820e8137 0x32e10680cb02ad 0x32c15c81691155 0x11dc01780b90316) (w 0x2e40aa80470516 0x11e0c587b3005e 0x240c9836d059d 0x1ea205cc18b005e))) (q (q (w 0xd5c0ad815302ce 0x5540d9809303b6 0x1ecc01780470172 0xcca017c09b0316) (w 0x5c2023c20f02de 0x9b420b40938976 0x18c3cb81728137 0x33c15581ff062a)) (q (w 0x1ef417987d08173 0x2440db80590802 0x6aa02cc097012a 0x33c2954091819e) (w 0x54e067852e8197 0x167a0aac0cf0a61 0x33c2924157819e 0x5be067852882b7)))) (q (q (q (w 0x1aea07dc0cf01f5 0x33c18141ab819e 0x5ee067817a836f 0xb12108c0cf0f2d) (w 0x33c0434263819e 0x9b60678324810f 0xda0d2c0cf0349 0x33c0b94037819e)) (q (w 0x33e067819082e7 0x64610983430401 0xd9203ac00900e9 0xb94369428b8252) (w 0xa5620f86708527 0x139a14bc2bf0bdd 0x118214fc651076a 0xa4c02182e50ea2))) (q (q (w 0x39c157866c8087 0xa74150805b0cde 0xc4ea831110ba 0x44021840105ca) (w 0x100415087128547 0xaba158c2930086 0x5dc0aa842d0b52 0x1c4438686bf0752)) (q (w 0xddc3c342af879a 0x1740eb81ab140a 0x5dc1aa82050642 0x1de438786b10d22) (w 0x2ac15786d70ee6 0x4c05d803b0162 0x15ac2bd853b1136 0xac410b821d050a))))) (q (q (q (q (w 0x3e406f80310602 0xa4c02182a30022 0x75e38982928027 0x5dc15782070471) (w 0x17c386870f00ca 0x87444d82170af6 0xac40eb8363023a 0xc0402182a30026)) (q (w 0xa4c06f80110062 0x3e42b988868027 0xcb414f40318526 0xa4c18680f90062) (w 0x2ec142403185ca 0x4c44e803b01be 0x4e018829305ca 0xe62018c30706d1))) (q (q (w 0x10c451d40438292 0x1fac012822c83af 0xef407b86770696 0xdd43b7892b025e) (w 0xa4434c812305c2 0x1b943a686f6845b 0x14c03981ef03d2 0x24ac0978677004a)) (q (w 0x1fac1ba81230ede 0xf6a149c2910d32 0x27408c8415114a 0xa7c430803c853f) (w 0x24ac097867700a6 0x6cc1ba83770ede 0xa4434c81230526 0xf9c38b422d845a)))) (q (q (q (w 0x218a116c22d0022 0xe341008269094a 0x222149c241015e 0x7fc01980170582) (w 0x176c09683fd032e 0x2bc1b38539026a 0x1a12044c269122a 0x14b2057c73d0482)) (q (w 0x4bc338419782b6 0x14413e8118853f 0xde01b814684fb 0x1f20a3c1a7032d) (w 0xb619485bd005a 0x28605083bd0079 0x65e00883e70d01 0x92e0f7824b051d))) (q (q (w 0x112400081a50d21 0xbec07a86990d26 0x91c138835d0d02 0x65c33d868d02d2) (w 0x441ef812d136a 0x1a041ec869881eb 0x2624125826104f2 0xf4c344812301ea)) (q (w 0x4b402489b5032e 0x18d403e404987be 0x27cc05083290e9e 0x5ac13a805103d2) (w 0xf4c09181970092 0x12609689b507be 0xb5207ac24f13e5 0xd1c08d85f506be)))))) (q (q (q (q (q (w 0x75c1f08319002e 0x5dc21585d70832 0x87444d81350c62 0xf7c024838082d7) (w 0x65e19c82d48093 0x75e113821f02f9 0x1a2a10fc3f5139d 0x103429640838106)) (q (w 0x6840d384a902b6 0x89e379814d040a 0xc740d081a704c5 0x93e10b853b04b6) (w 0x3f212dc6f9046d 0x6cc0a48753011e 0x9a40eb861b0672 0x23e1128709078a))) (q (q (w 0xa3a0ebc18b04b5 0x9042f28271011e 0x20c055876d01ea 0xa3c4f98990811f) (w 0xf1401680a081eb 0x91c14085e500a2 0x1c2404780f50476 0x12404180ab0246)) (q (w 0x1be437a89c0805b 0x2ac10b857b046e 0x66c0c780110106 0x2884200408f8476) (w 0x6940fc87690572 0x5a43b186cf073a 0x1da2050c76f0ece 0x1d8c3678927034a)))) (q (q (q (w 0x282112c76f0ece 0x9e4112839d040a 0x48c047828f0e12 0x23e01680110092) (w 0x8142bd81d70571 0xe7410b824103f2 0x57a050c0ab0eda 0x12ec0e7846f02f6)) (q (w 0x10a443884f50ed2 0x75e3b787630d9e 0x5c423384bb039d 0x75c20b42258f96) (w 0xfd40c587650df2 0x87431f889b044a 0x80c0fd876f026a 0x6040b381f9040a))) (q (q (w 0x1be4498821682cf 0x60400d802e8303 0x2ac00880a102ce 0x9840b480490106) (w 0x1c24091828f04f2 0x6e047802d0092 0xd5c050c6f90181 0x66c0c78709078a)) (q (w 0xb4047801b0476 0x4402480830156 0x284008401b827e 0x23e0d2876e805b) (w 0x23a050c7670186 0x1d8c36787670b72 0x4224408f8ed2 0x23c1f380c186ba))))) (q (q (q (q (w 0x4404182410eda 0x282047c0490e12 0x1c243b487630d9e 0x23c1e2802d005e) (w 0x179405582710e12 0x7d40f781e9027e 0x4402480830036 0x860c580208037)) (q (w 0x1abc002818b0541 0x85c2bd823702ee 0x49405586a107ce 0x6c3c880490106) (w 0x694350402d8022 0x1ab434d83c10522 0x1e4409286b10022 0x6c01680490106))) (q (q (w 0x22ec1b986b70482 0x20c00d8791024a 0x7d4322402d8092 0x1e4445d802d11de) (w 0x1f9200dc1230036 0x6c32883d30116 0x6b4359401b8022 0xdd400d402d8d72)) (q (w 0x20e02f89788093 0x23e05f807502c1 0x23c06e810f00e5 0x1d0c0148249026e) (w 0x23e091801b03de 0x9f400fc0d7003d 0x1f84147824510ce 0xe7c38383a30e2e)))) (q (q (q (w 0x35c02980728143 0x32039c28f01fa 0x3f206bc09d04fa 0xa3c12280d701b2) (w 0x9d437240d784f2 0x234039410f84e2 0x914372807380a2 0x23c06b810f051e)) (q (w 0x26b206bc1230036 0x280c147824500e6 0x179413a8072824b 0x4941d180f5048a) (w 0x48c00d804901ae 0x462039c39f011e 0xa8206bc05101b2 0x9144ba886707d6))) (q (q (w 0x1f9c0b141258036 0x23c07b80f9024a 0x6c091828f00e6 0x49406c8a1e824b) (w 0xe7c091801b051e 0x8141648388824b 0xc820b0c33906ee 0xa840b0839901be)) (q (w 0x9c413a897510ce 0x1cc092826104f2 0x1ce047801b073e 0xa841bb85b112cd) (w 0x9c413a810f12ea 0x23c00d826104f2 0x634287412580e6 0xa841f186e5077e))))))))) (q (q (q (q (q (q (q (q (w 0x8ec047897512ce 0x4941478245049a 0x35a0b0c01b0246 0xa3c00d8161077a) (w 0x40206bc123024a 0x2400680510212 0x36c17987ee8203 0x91408080d901fa)) (q (w 0x23c091801b051e 0x24c10440fd81ae 0x172c29d863f110a 0x3cc4ba83950ba6) (w 0x16c40c2409390ce 0xce41bb84df12ce 0x43c4ba85e50126 0x9d43538a030db6))) (q (q (w 0x3f4130827904e2 0x12400d807301ae 0x2fc4854073811e 0xe14315803c81af) (w 0x4441e380950456 0x1c41bb80d5011a 0x1be04f813700de 0x1c617988e90079)) (q (w 0x1c40f183850455 0x4641bb80f9078e 0x1bc0b2804b0222 0x12e122809f01ae) (w 0x25d443383e70541 0x3cc0cb81da80df 0x23f44ba86e50746 0x1b642ce899280e3)))) (q (q (q (w 0xc5c4b3816b0b42 0x1bc4d683e700e2 0x1c00685e50b2a 0x219c4f189750016) (w 0x6c02483630096 0x7a40ee808f0246 0x76a025c0730022 0xe8c1f380930672)) (q (w 0x25d42f2806f135a 0x1a9c36d810f10ce 0x12c130827904e2 0x23c03981e90022) (w 0x4a42f2404b8092 0x6cc0be406f8bb2 0x137c16d81f9040a 0x1c607084f704d6))) (q (q (w 0x15606d894100a9 0xa3c12680710ede 0x1c2400d812303d2 0x15400d40718252) (w 0x1ce09181e9051e 0x1d4c0a487cf02f9 0x9ac16d8205069a 0x1c420280731256)) (q (w 0x934094870901c2 0x1d0c03781e9051e 0x6c09180490096 0x101411d83ce80e3) (w 0x132405b814680e7 0x84c0c881b7140a 0x1fc26f817d03f2 0x8ec0da83e300e6))))) (q (q (q (q (w 0x48c0f4828f049a 0x85c2bd84f70036 0x15bc102838880e7 0x5241c5823480ff) (w 0x1cc19c807f011b 0x1a6c27b82690c36 0xa3c12686b70d5a 0x48c350801103d2)) (q (w 0x12400d874300de 0x1ae2039c0710096 0x7a4147807300aa 0x6c3a1806f0246) (w 0x156038804b0092 0x1c6024804b0785 0x9fa039c3c90ecd 0x33c008407f8c72))) (q (q (w 0x202434d86ad040a 0x31c384408f8252 0x23e039808f0d56 0x1bc014c029115d) (w 0xa0c091801b0096 0xd2a049c0550092 0x22041cf8323058e 0x1aac0398131072e)) (q (w 0x1d4a063c92b0ed2 0x31c41c834d05ba 0x4404982771256 0x12c355870901c2) (w 0x1c402a82610092 0x10ac1bb86b68127 0x8d415083f5082e 0x97c0bb87b70376)))) (q (q (q (w 0x1dc35780110bc2 0x1de09486b30036 0x14ec1cf81870645 0x1cc10b83ff0b4a) (w 0x7140e8892b00ee 0x2024130804904ee 0xa2039c1290d66 0x24c039806f03de)) (q (w 0x124025801b0246 0x392014c07100aa 0xa40fa805503a2 0x15401481f500fe) (w 0xfdc0e440298096 0xc8c19a849b08ce 0x23a02ac17d0292 0x15419a849b08ee))) (q (q (w 0x98411482211256 0xa3c13980490096 0x48c00d824503ea 0x6ec11a40558052) (w 0xb40be825f0292 0x1be49581291012 0xe1c0be81490ea5 0x1c24070825f0642)) (q (w 0x24ac130806f0d56 0x4a4359406f8092 0x8841bb806e80e3 0x1da2037c2730452) (w 0x1bc014407180e2 0x1be02580550036 0x1aba039c3390119 0x11c0ba8077843e)))))) (q (q (q (q (q (w 0x186c44d83c900e6 0x1adc134821d034a 0x1540388377005a 0x1ab434d88090022) (w 0x24ac00d80290252 0x76a03fc04b0092 0xf24039804700ee 0x8740d2861b1136)) (q (w 0x1c401686b704d2 0x4a4356869b1012 0x1fc11183771256 0x12c008804900aa) (w 0x86a016c01b0052 0x1c61e1833d05f2 0x12c014806f005a 0x9cc038402d8092))) (q (q (w 0x211c02c816480df 0x4c17181bf008e 0x186c3a980731382 0x31c0608269069a) (w 0x1bc495826b0642 0xb4355870901c2 0x12c02a802902d2 0x19a2009c0110092)) (q (w 0xb6008802980b6 0x1e6a023c0490026 0x27c3f2836f0b8e 0x221c12281690022) (w 0x48c00d80490026 0x1d3401380068097 0x1d40074027817e 0x4c443801b017a)))) (q (q (q (w 0x65414740558092 0x3202cc24901ba 0x154007805900ae 0x45408c803f0dda) (w 0x4c443801b0246 0x102006c04b0092 0x109a01fc2f105ee 0x25c04a817d0642)) (q (w 0x137c01f811301be 0x9e4130801106ee 0x1240098887001a 0xfe091801b0096) (w 0x19dc33383210375 0x97c014812f0cbe 0x3c027811301be 0x9e41308011007e))) (q (q (w 0x221c0068275004e 0x6c02580490026 0x3dc007400d8246 0x171201fc88701f2) (w 0x9c01f841505e2 0x221c00d812304ea 0x3402580490026 0xfc02b80268083)) (q (w 0x3402081150232 0x4c443801b0246 0x221a006c04b0092 0x340248013077a) (w 0x23240e9876e807f 0x27ec1cf803d0636 0x70409a85db0c7e 0x9841bb82ed10da))))) (q (q (q (q (w 0xac1e38059032a 0x221c00d81231062 0xfc00680490026 0x2184006402b80aa) (w 0xd441f4876e8083 0xf410983e30662 0xfc1cf849f0082 0xbe41e382f30476)) (q (w 0x221c006824d0382 0x48c02a802b01ba 0x10600d80490026 0x924020849b0899) (w 0xbe417980dd049a 0x6c02a81230056 0xac06e8287001a 0xae00d812300aa))) (q (q (w 0xfc0e686ed0221 0x48c025802704ea 0xac0248013110e 0xf8c01e40418036) (w 0x8b401f88610476 0x2fc001800d078e 0x104147824d0382 0x12c015802704ea)) (q (w 0x4c00d8123110e 0x36414740038092 0x1af409785e4801b 0x3a013c1f103d6) (w 0x183a003c0070016 0xb40be8149025e 0x6c001809d041a 0x12c0248013110e)))) (q (q (q (w 0xc4c0e9400b89ee 0x984006400f8936 0x18fc00784670392 0x48c01381350bb6) (w 0x124009801b0006 0x2c014800d8096 0x137c0088213097a 0x1384024801309ee)) (q (w 0x2c006400f8096 0x13dc27084df097a 0x224c0ce400b8096 0x18fc00581cf08ce) (w 0xa3c13081350c62 0x12c013800f0476 0xb409180490026 0x1a005c0490026))) (q (q (w 0x9e40a2828f0492 0x1e01388870246 0x363b7812f0ced 0x3400583770381) (w 0xc04e804b000e 0x12400988870036 0x2e1bb801a800f 0x1712007c60f0841)) (q (w 0x4bc007402785be 0x5f402f865e801f 0x1334097811d0236 0x83400880290fca) (w 0x221c00584df013a 0x124009804b09ee 0x2312014c0030036 0xc6c0e1402b8292))))))) (q (q (q (q (q (q (w 0xa3c33681dd0fe2 0x3644a0858f05de 0x12ec09a861508ce 0x2c0e085110a1e) (w 0x1c14f81230006 0x221c13c8047025e 0x1240098029001a 0xa400683c70036)) (q (w 0xe0248013110e 0x722003c4cd06e1 0x72c0af83e1037a 0x131c07d8157038e) (w 0x2b427c81c68017 0x8f40ce800b063e 0x202c30a8631047e 0x2e12f8135067e))) (q (q (w 0x9d4138801d0c25 0xc3a009c0530246 0x374012829703ee 0x1cda00dc2ed09f6) (w 0xe7c179801b07d2 0x7d404f87830232 0x48c4f9828f0c26 0x14c00987430006)) (q (w 0x14c091810c8037 0x6c122861303d2 0x7a400f80130e86 0x48c00d82450c26) (w 0x1a42009c0130e86 0x19ba009c013025a 0x4e1e48013025e 0x6c200dc2790599)))) (q (q (q (w 0x54c2968561140a 0x17401a82670422 0x2dc05883550642 0x7610283d101c2) (w 0x157c00fc0690e6d 0xc9c26540298022 0x1cda016c02906ee 0x1ac2016c02d08a6)) (q (w 0x1e24387801b003a 0x12f43e1857b0a76 0x1e0c2c782170976 0x1b5c0148779005a) (w 0x6e1bb87870ee6 0x4c0ff82a10e8d 0xa6200801b003b 0x1d0c1d282790d61))) (q (q (w 0x184c150885f0eb2 0x440ff839f067a 0x6c0098029028a 0x100400e40298802) (w 0xb427b826c805b 0x1dcc3bc80290f06 0x6c1bb87870026 0x1b142af87368053)) (q (w 0x184a016c0290026 0x23aa01fc145067a 0x37c1568285083a 0x1d1c0a480430696) (w 0xe7c400803f003a 0x4c15581ff0626 0xb43c180290036 0x4c01c870e8037))))) (q (q (q (q (w 0x1d6400d87490176 0x2ec0098284803b 0xdf2014c01b0e92 0x4c014802d81be) (w 0x6c3a4801d0176 0x76044820a8037 0x1a4400982890e1d 0x8e2014c7590036)) (q (w 0x1c3c15082050156 0x5dc01482170af6 0x1a442af84010ef2 0x72014c0110036) (w 0x1d2434887730dae 0x4400f801b0052 0x7607682848037 0xaac13489150061))) (q (q (w 0x5c01981ec8053 0xa140ff89150582 0xedc3a9826906fe 0xc61eb86cb0eaa) (w 0x1a6200dc01b0ecd 0x54c2ad403f8c76 0x1e943a9404182f2 0x1564031816e808f)) (q (w 0x25f411c823f02f2 0x12610b857b040a 0x12e39a86c50ef5 0x17b2027c4290339) (w 0x1561fd805382aa 0x1c2402bc70b0171 0x2ec017803a80b3 0xca40268856805f)))) (q (q (q (w 0xd6c1c8820e809b 0xb5c2a0405d8316 0xe7c06f804280bf 0x42021c1ff050a) (w 0xb8401d406f875a 0xb6016828480e3 0x1c2039c13f0fc9 0x79433640718176)) (q (w 0x103420581ce80eb 0x40c5879280ef 0x1fe3ec87028003 0x1752013c0f9004d) (w 0x179c371408983e6 0x2360a681510dae 0x23e16783b30731 0xe82049c69d0021))) (q (q (w 0x24a04ac37508a6 0x2ec049c2690a72 0x25604a80978076 0x1060c1814b0081) (w 0x441da88bb0fc9 0x37c4f54095812a 0x1a9204ec2850682 0x1a0204fc73701d2)) (q (w 0xfc34540b986ee 0xfe05583770f2a 0x4447d817b1391 0x1cfc13c851108ce) (w 0x1cdc145863b0d4a 0x114c39787310d86 0xbc01e8095081e 0x24c12f86030162)))))) (q (q (q (q (q (w 0x1c1c02c8702807b 0x254049803d0d7e 0x1d4c014872e807b 0xa438140bd8072) (w 0xec05d80bd0e12 0x342014c095007a 0x2ec055803b08a6 0x54024403d8126)) (q (w 0x27843d080eb0d96 0xa1401c869d0472 0x87429a82690a72 0xf3400c4039840a) (w 0x9bc0ae823d0982 0x1ccc398828b0c76 0x16342ac84530e7a 0xd4108816f02a6))) (q (q (w 0xd54190814d0372 0x210429a840f01e6 0x2dc0588205043a 0x64229872e8033) (w 0xa404a840f0072 0x5cc0ff4019807a 0x18c02c801d02b6 0x1c1c38183cb00ce)) (q (w 0x1c2c35f87150e12 0x4d42ed803d0032 0x69c0294019812a 0x33c0db84a907f2) (w 0x1b0c399873f06a2 0x7610e8841040a 0xf340d0817b0981 0x14d4502884106aa)))) (q (q (q (w 0x632014c205043a 0x4e41df850f04f6 0xa406f880304f2 0x2ac3428011003a) (w 0x6420780b1016e 0x1b0c38187330e7a 0x9ec4c9402988a6 0x1f9413c83bf0e86)) (q (w 0x15640da8179003a 0x56c0b781390a5a 0x8fc11e80af002a 0xcc06f80eb1006) (w 0xa414282010472 0x1b0c102821d0a6a 0x114c39e87330e06 0x1ba00ec019081e))) (q (q (w 0xe7c1d7851104c2 0x1cdc38281ff0056 0xadc22987310e06 0x524170837101be) (w 0x28c01780bb0076 0xa600c801d012a 0x1cc401680430075 0x25400e802908a6)) (q (w 0xddc345401d8032 0x3ac02082388053 0x264a015c20512fa 0x984147824b014e) (w 0x7644f9813d04b2 0x8ec00a802b0fca 0x25f411c80331006 0x1c0c10280f1050a))))) (q (q (q (q (w 0x85c29a853b08a6 0x5600e840f043a 0x6a409082a70209 0x231400d80df0132) (w 0xa341fa818b1162 0x1c0c00881490542 0xb6016803a805f 0x114c39880f1005e)) (q (w 0x6404a801d002a 0x662af803a802b 0xbe00a801d8176 0x5c149802b0d01) (w 0x9a448a813b06d2 0x1fcc019821d0a6a 0xc401d401793c2 0xda414e87cc8057))) (q (q (w 0xac00b8647006b 0x14e448a855f0076 0x542078269050a 0x21241554017805e) (w 0xe62af80148057 0x19a2015c1f70055 0xc2414a403d8ae6 0xc3c3e683390656)) (q (w 0x255c01e81f7126e 0xa1448a805b01be 0xe401d801504d2 0x5e008802f002e) (w 0x5e00b802b0029 0x157c01d808b0061 0x14e400a801d02b2 0xf741a7401d84d2)))) (q (q (q (w 0x2ac01d83730052 0x7400b80150176 0x4402d803c802f 0x20401180108053) (w 0x5c00e808b076a 0xac0144017802a 0x5e00a801d002e 0xfb41b08155111d)) (q (w 0x7612f86030352 0x7400d808b0fb5 0xb1c18080eb01c2 0xa42b9865e8053) (w 0x16c06f86d312ae 0x2ec142803300ca 0x441c18015081e 0x5e00a8019002e))) (q (q (w 0x1fcc045802b008d 0x5401d80bb050a 0x5600a855f002e 0x27a00bc3750585) (w 0x6640588150b06 0xa62014c3d70e0d 0x7dc3e0402b8006 0x1a0409d86a0805f)) (q (w 0xc632f812b024e 0xec05d811b0105 0x4401780150006 0xe61da88ba8067) (w 0x48c01881f50761 0x4e0098766807b 0x80c3a882c70039 0x42c1df82790a22)))))))) (q (q (q (q (q (q (w 0x18402d866f052a 0x15cc443811b00ca 0x54207801106d6 0x7dc18840418066) (w 0x42c101801d058e 0x46c0308065081e 0x5400980330022 0x1260c5804c8087)) (q (w 0x11a026c0330086 0x16ba029c0f30822 0x3400787d7068a 0x23b422780030076) (w 0x16c33386590cd2 0x9a430d806500c2 0x62c00a80110602 0x13402180530066))) (q (q (w 0x1cfa006c041002a 0x1a40468733034a 0x106009800f84ca 0x1d0c13781b51325) (w 0x4b40ad86850b1a 0x9840fd82030252 0x270403280610d86 0x10cc03483ad0216)) (q (w 0x10427b80c30236 0x4c008800d0066 0x9c0994041802a 0x270409486a505ba) (w 0x540c5801100d2 0x9e0198041001a 0xce4099800901a5 0x1ee43eb82d5058e)))) (q (q (q (w 0x9a430d818b0e7e 0x12ec02740098e5e 0x1cf43a1806d0042 0x1a1400482fd04f2) (w 0x1f94094812d0d4a 0x18c408d80691382 0x3400a8003026a 0xcc020818b0022)) (q (w 0xce41e74009804e 0x8ec126873d126e 0x4b40fa828f0d0a 0x27043f2826103f2) (w 0x46c1d6810b00d2 0x4c13489150086 0x54001803b0246 0x3600880090066))) (q (q (w 0xc006800106f5 0x60048033002a 0x4bc32f857312f1 0x5400880010e12) (w 0x138c19c81908013 0x2ec38a800b126e 0x245438486bf0e16 0x2e001803b04d2)) (q (w 0xa3c21481dd0395 0x984005824d09ea 0xe8c16581c90976 0x954019812308d2) (w 0x18fc30a80010e12 0x1092005c015026a 0x1f4119842303ee 0x2b403f8329107a))))) (q (q (q (q (w 0x14412680a10e2a 0x1d0c1a989f303d2 0x2c38b87e10186 0x48c38880090e0e) (w 0x4bc32f80330006 0x1c3c384880904aa 0xfba004c0150002 0xa744bc832f0692)) (q (w 0xec00481f50416 0x1c24097865f0006 0x260088001002a 0x1c2409780490cbd) (w 0xcc0048001002a 0x6008800112f2 0x10ca004c00f003d 0x2ca005c0010b4e))) (q (q (w 0x2c0bf800d80d2 0x48c008802f0012 0x11fa005c001002a 0x1741f987df05d6) (w 0x62c1bc820f0346 0x4ca007c005014a 0x24e421d808f0726 0x4e002818b0772)) (q (w 0x3c00980390ca1 0xc091800b000a 0x2e0008033002a 0x48c19581f7103d) (w 0x1a400c872e803f 0x17441cf83c101fe 0x9a430d825f00f2 0x2c00f81070022)))) (q (q (q (w 0x6600a81230002 0x6400681230909 0x2c00a8011003e 0x2a400240198002) (w 0x4019800b0032 0x11a41fa8858800b 0x7dc38b81930616 0x204196883d0782)) (q (w 0x180c002870f0062 0x25e4000801504be 0x1438880050022 0x4c07186808017) (w 0xc091800b001e 0x140008033002a 0x2c01e82508017 0x600a8001000a))) (q (q (w 0x5dc3b880cf0f01 0x8141e6896b0296 0x1fe2002c21d0a6a 0x400283cd01be) (w 0x5dc02540058036 0x8141e6896b0df2 0x6c10e8535000a 0x21144b540058002)) (q (w 0x8141e686410017 0x14d429d83e7000a 0x6c000821d042e 0x1dc40d28780800b) (w 0x98c03b8776801f 0x7840ef823904a6 0x234007882d02ee 0xdf43b4401381de)))))) (q (q (q (q (w 0x4d431f801b0026 0x85c2b5821d0a6a 0x1941fe80df0176 0x4e00882690a72) (w 0xefc32989ab0735 0x7840ef8262802b 0x5dc11c882f0033 0x5435786ad105a)) (q (w 0x37c07780650026 0x6a405d83fd07ca 0x14150803b0036 0x14d413485390022) (w 0x180c10b856b043a 0x4e000840104be 0x8da00fc00f0ef5 0x20b40bb81dd1372))) (q (q (w 0x53c130801f0043 0x14d408d810b075a 0x48c10b856b043a 0x16b4168801c803f) (w 0x80c13080cb0042 0xeb40328061029e 0x2ec08d80690216 0x14d42b580130246)) (q (w 0xa8401d821d042e 0x6c00084010706 0x692009c011000a 0x199450786cb0eaa) (w 0x101c20b402781e6 0x226c00780190812 0x6a4182814f043a 0x1e3c31d875a801f)))) (q (w 0x8c4030800f0ed2 0x9c142810b016e 0x25ac0328018801f 0x199441681770eaa) (w 0x14d43d580f301de 0x9e10b856b043a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,1761313),(2,8855491120846409785391),(3,118211393142934),(4,9298240005716868292655),(5,93700237504241867579318299),(6,927827295346221089),(7,5111761500860577680396404927094816),(8,46),(9,1080992568463548475),(10,109417121713999877736587306),(11,15101255703),(12,279804674200931819076481794054),(13,15705309290),(14,2312459644815036283742985773989894),(15,623994323834992727804910772246),(16,6288294749741163163042634174685206),(17,702640709861376022),(19,72544035660995203474776091),(20,981847946524311574),(21,1058469622187974689),(22,986405972648132630),(24,1013423725275988001),(26,12618586370142676639766),(27,20605366676720917908702815054700265506),(28,15101288593),(29,1753174),(31,76171514123196523090280471),(34,132506251952273),(35,123159932829723),(42,34458297014635613919461382),(43,29319808788892431306457111),(47,16175030479),(56,120406858940439),(57,123708883836975),(58,1058472370161631248),(64,123709823770769),(66,15100747862),(67,34456525915544701768908806),(68,1085496718249386099),(69,15101190301),(72,264949393471234821048244518918),(75,119861130412064),(77,57181517660198),(78,8302021234740544405526),(83,9187406389748276551727),(90,1396163717200396307),(92,136903626539032),(98,15101190289),(101,1787947744971800582),(102,1008894836948598843),(103,37782879916581337239511074),(104,1121514518540304408),(114,132506990280849),(115,1035907082286850064),(120,136903022723095),(122,554652754681563242751472050272),(133,481917599077490714),(139,104581233990652157318070354),(154,413),(157,123708950945945),(159,15100780689),(164,120410953375858),(172,1288149350664634390),(173,1751918947952836614),(182,194621209362531),(184,134155586650226),(189,222654259019794),(192,8486511133002838695958),(204,206716307046456),(213,411077715827796721407849408258558233034758),(215,1612416766616059942),(234,129207784661199),(237,124258908258418),(242,15772278929),(249,15436898419),(255,6510313504),(261,712774),(264,213857293492234),(267,432),(270,420),(275,503637011892219260677503533414140478570502),(295,30225359365392793736527878),(296,1687610),(302,8634112117636982063142),(303,416),(305,30225322435874200030887942),(306,131955220676655),(308,428),(322,2147696662),(325,6510305309),(333,22952960087),(336,124259512541298),(338,8043708236829399711766),(341,6510215200),(345,132505044336838),(346,1139547610090455154),(348,9298276030114096889970),(353,15100739607),(361,1486246156383641610),(365,32989308665882),(368,120410952908914),(371,108203325485551235583762470),(372,132506252337312),(386,26391433527334),(398,32989308600346),(400,63225945612314),(411,1058469622188793970),(421,990912328974811250),(426,63225878364186),(446,8080367511959551344662),(467,1008889885857415194),(468,108207494967626950399967279),(469,9335174021863828021362),(470,481918149437284378),(477,936862529195171882),(486,517972784979501082),(501,7718002721),(503,1085497266461343889),(510,157236001505306),(512,15705358563),(513,4612203994514123972650),(537,1687696),(538,139104396075234),(593,132506722099345),(610,15101288655),(662,14315123789751604543522),(666,3449143),(668,3514655),(693,3547439),(701,3547447),(715,981868291314892833),(717,139103993192618),(723,139103321661585),(737,16175161551),(739,14430101639),(753,129207382008018),(769,3416427),(776,132505044336785),(781,3514715),(797,68725987041312),(803,10552519474048621871126),(808,85772108693537),(818,131956025983003),(842,1035951069798907937),(872,1612398074918617126),(887,1396179110363332646),(892,1035951066040360999),(893,259997331267128355574866067462),(929,103365435662481),(933,57495520299320238845096499909224529946),(959,981870486713802769),(976,119860592492571),(977,13893189777),(981,126458467762203),(988,9298140911124588765262),(994,1360143715536330794),(995,843815),(1000,129207314809039),(1002,8892375605098747134086),(1010,13825605679),(1017,14631010331),(1021,1053928084376207393),(1028,85768417001505),(1033,15772287183),(1038,121509995208902),(1040,1612345298024603689),(1044,13208413754460270542886),(1046,11142315362309506465839),(1050,126454307012635),(1053,131951059927087),(1056,3449203),(1058,1035947767102824487),(1075,98967590600762),(1080,16175136944),(1101,3449191),(1103,1117025214578606288),(1149,13355929156955920621615),(1160,139103322103961),(1162,3514711),(1171,136905372336297),(1195,129207314800794),(1205,170427658059803),(1212,13824901167),(1225,927840490828922958),(1228,1035941169227751463),(1236,9664151599),(1239,132505043869801),(1248,123159127523375),(1273,101166680875153),(1282,1396182408294162473),(1283,7870342485614900686633916969615394),(1308,1139547061341700303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209567 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x664204818904c5 0x6f41378103022e 0x76c18285930672 0x8bc030817b056a) (w 0x53c0fc81fb0462 0x42c1d680b1016e 0x3c27b8027050a 0x4d413486310c36)) (q (w 0x6c0d480010802 0x3e0098011000a 0x4a447d846b04dd 0x164c3b2877b02da) (w 0x13dc0bd80210bd6 0x98429a856b0c06 0x7c0a781fb0406 0xeb410e821704be))) (q (q (w 0xec08d80bb0216 0x1400781230006 0x1600d80010022 0x3e3ab863b0f01) (w 0x4e03489990471 0x140f981d5023e 0x4410e8535040a 0x29c39e40278002)) (q (w 0x14b40f48a051326 0x1d0c11d8219051e 0x68410886ef0286 0x1a14331806104c2) (w 0xd5436187331332 0x9c034805b0642 0x140ea80130156 0x7cc10e85350022)))) (q (q (q (w 0x2a013c2050002 0x87429a801101e6 0x3c2005c2050002 0xbe002803f0b36) (w 0xce3998a070e79 0x1d7c14582d30e95 0xf45028226807b 0x16342d68219005e)) (q (w 0x7640ad80cb0dde 0xec0a6819f0342 0xd5405880b700c2 0x1a414283fd0642) (w 0x113c10280270016 0x186c29c8011000a 0x874420853504d2 0x95c00c87c4804f))) (q (q (w 0x1cd43998739005f 0x1a403289570026 0x14d406f80ef00e2 0xf610b856b043a) (w 0x5240ff839f0bc5 0x14e401e83fd0076 0x194017404184d2 0x21143aa811f0472)) (q (w 0x3cc07787ab0cca 0x85c2b5821d0a6a 0x54402a402f8002 0x105c215873c8087) (w 0x1cd439c899901a2 0x126034821d1136 0x1d400381770da1 0x18401d80430092))))) (q (q (q (q (w 0x28c05880b70156 0xbc02d828507fa 0x1422780270082 0x226c13485390022) (w 0x25aa013c001043a 0x14d400886f9040a 0xba020c001043a 0x1cc2017c001007a)) (q (w 0x16c334806903ca 0x9e0088005004e 0x10ac121403d8236 0x10c2bf84171042) (w 0x8dc05a81fb02f6 0x1cd436189990472 0x87444d853504ca 0x2ec030806500d2))) (q (q (w 0x12e1f580268093 0x6aa026c12f00e9 0x10241278263037a 0x7ec021809b1042) (w 0x8e411b80b5029e 0x184026804f82ee 0xf4008804900ca 0x14d444d856b0096)) (q (w 0x14227821d042e 0xc01d80bb0002 0x98a01ec027025a 0xc1402181a11042) (w 0x18400c8203046e 0x440c086f900ca 0x87402585351136 0xf43b187650ed2)))) (q (q (q (w 0x2ec0008005089e 0x1601380030076 0x20d406780150f01 0x52c42281770ee2) (w 0x81406f80f312d6 0x87429a81a9079a 0x56000825f0c06 0x191c013c2a10059)) (q (w 0x9a429c8401023e 0xb600880150002 0x77414e81af0fa9 0xec18280070b8e) (w 0x8c433686630146 0x1a402d828507fa 0x14e40d4802d0216 0x410e889b04d2))) (q (q (w 0x9c3d0402d8022 0x9e00a811f00d2 0xcbc1f784670775 0x9e0fa81a9004e) (w 0xf6145863b04dd 0x1cbc20c829d000d 0x79c0c4803d0eae 0xa842b6858d037a)) (q (w 0xec0308211060a 0x53c0fd82310146 0x1a41d6828507fa 0xb403580270216) (w 0x87429c889b002a 0x4200848704d2 0x1400d80110352 0x8e40ea8844804f)))))) (q (q (q (q (q (w 0x14d408f80110026 0x8140f980f3043a 0xfc0ea80f08027 0x10d405d803b00d2) (w 0x14013801103e6 0x1bec20d402d8002 0x1c007829d0832 0x1bbc10c803303aa)) (q (w 0x69c0d0821103b2 0xc8429a889b029a 0x8140f9821d06aa 0x2c4051801100d2) (w 0xb405d803b016e 0x4c00281f3086a 0x4c1428001004e 0x3c2009c001004e))) (q (q (w 0xb600880690b86 0xc4c1a5845b113d 0xa840ff82ab073e 0x1c3dc81fe8067) (w 0x3c0bb841b053a 0x3e10e889b00d2 0x28e43f281f501c9 0xb4019800f08ea)) (q (w 0x28c22780610086 0x2ec01d80b70162 0x105a007c0110002 0x1e844228667135e) (w 0x10c170802d8f56 0x87444d806500b6 0x37c034844f0002 0xb41be803a8067)))) (q (q (q (w 0x226c032805b0086 0x1a42278001043a 0x3bc075803301be 0x4c007801101e6) (w 0x3c1428005004e 0x3e01380050026 0x4e00d80150021 0x3d200ac00f0081)) (q (w 0x8ec09c81f50e86 0x16c37786ab0cd2 0xe9c29a826104d6 0x1be43b7821d05b6) (w 0x4c00a8011086a 0x3c00281f3040a 0x17c4e040138002 0x3c02380050022))) (q (q (w 0x112c277828e802b 0x1d0c06684a302e2 0x7e4130866903ba 0xeb402d882d0e62) (w 0x442b580690216 0x100400d8217074e 0x40078765000a 0x1cc2009c0150026)) (q (w 0x4c00880690b86 0xfac007c005001e 0x1cd416386108027 0x184010801d0cda) (w 0x1a4101826100ca 0x15ac08d810b075a 0x4410e82170a6a 0x409180050036))))) (q (q (q (q (w 0x4bc001803b0176 0x3a00ac013001e 0x984127401d8236 0x10c11d8821051e) (w 0x26640fa80b5046e 0x14d43f287350e66 0xafa013c21d1136 0xcbc187807b004a)) (q (w 0x48c34a866d03ea 0x184013804f0006 0x226c2b5806900ca 0x48c10e82170a6a) (w 0x96001803b0176 0x542278011003a 0x14000812f0026 0x98418e4013801e))) (q (q (w 0x15ac0d4811b0042 0x87410b80110a6a 0xec05d81230036 0x9200ac7650006) (w 0x440c0820500b6 0x4c00a844f003a 0x3c001803b0176 0x1c0a002c0050002)) (q (w 0x3e38386bf00ae 0x242009c403006d 0x8e4032820703fa 0xea00ac21d0a6a) (w 0x5405d80ab0172 0xb9c21787150026 0x1afc38583a904ba 0x5dc10e889b0e1e)))) (q (q (q (w 0x1c5200ac0010e1a 0xa7417688290756 0x18ec38b80070f46 0xec1508707001e) (w 0x100438480a30176 0x197c0bb821d1136 0x54000870d00b6 0x1e00287110022)) (q (w 0x1940308215010d 0x6e1428239046e 0x440bb8015000e 0x410e85350e1a) (w 0x76a003c0050e22 0x100411c81f90536 0x87429a8269122a 0xc01d80bb0002))) (q (q (w 0x438687c7000e 0xaa40484015800a 0x10bc10381fd0026 0x5dc1d4823904ba) (w 0x1c3c38686bf0e16 0x4410e889b0a6a 0xc01d80bb002a 0x40028711000e)) (q (w 0x106414e82b2800f 0x127424d842905de 0xa840074013864e 0x3e20080bb0076) (w 0x3a00ac1f51351 0x87444d87090026 0x54000870d02ee 0x5dc00d8005000e))))))) (q (q (q (q (q (w 0x1410e85350e1a 0x197a007c0110002 0x25e402d84290946 0x3c00880010752) (w 0x1c002821d1136 0x10a41d482b8801f 0x9e44338871124e 0x8ec4f9828f04e2)) (q (w 0x5dc11c823703f2 0x2ec32f801103ea 0xc01d812f1012 0x226c003800f0246) (w 0x1c34200821d0a6a 0x1e00287090002 0x16c32f81e512f1 0x160088005000e))) (q (q (w 0x1e05d80850585 0x22c0ac400f800a 0x3c14280df12ae 0x4e1348539000a) (w 0x3c142401584a2 0x7cc0ea800b0037 0xa12005c0150002 0x440058015005e)) (q (w 0xcdc01d400b801e 0x274008401d8176 0x4fc3f94021800a 0x14012c285054a) (w 0x54005800f0042 0x7600e80048017 0x222013c32b0fa1 0x82016c00b0002)))) (q (q (q (w 0x14013802d003a 0x5c012400b8016 0x54009800b000a 0x2e009800b012e) (w 0x4e00180290075 0xac00983eb0015 0x2c001803b0176 0xcb44094013800a)) (q (w 0x5600580050062 0x165c333813b0efd 0xec05d8034802f 0x6ac127401d8006) (w 0x10c10a80191042 0x39c05a82370472 0x20ec336866b0cb2 0x3cc030806500b6))) (q (q (w 0x226c008801d002e 0x87448a856b0af6 0x2ec2278269042e 0x5400184c50076) (w 0x4002800b0026 0xe400240158b86 0x1244bc40178fca 0xec227800d0192)) (q (w 0x2c00180150026 0x5400280730002 0x11421940138022 0x1400a80130033) (w 0x12005c00b0246 0x31401140138116 0x44009800f000a 0x5c2628004801f))))) (q (q (q (w 0x1fcc00d40158022 0x82c14e881c802f 0xc01d832d0102 0x7c008401b800a) (w 0x19443fd80311222 0xc01d80bb0036 0x40028013001e 0x4fc00240018016)) (q (w 0xa12001c0010866 0xc00b4007800e 0x244bc400f802a 0x42004c00b0022) (w 0x400485a7001a 0x10cc002800f0006 0x50402240018002 0xc04584328007))) (q (w 0x1a001c001000a 0x1400a80030fe6 0x1417480188007 0x48c00140018002) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h27 h55 h59 h61 h95 h96 h97 h102 h108 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have good : Claims4 f s2209567 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1245,(R (R Z2537 u97 97) u114 114),Z3801⟩,⟨(R u1 Z417 1),(R u96 (R u95 Z1633 95) 96),(R u102 Z2793 102),(R Z3924 u93 93)⟩,⟨(R (R Z670 u79 79) u93 93),Z1958,(R Z3200 u61 61),(R Z4051 u93 93)⟩,⟨Z970,(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3589,Z4157⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1319 82),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨(R (R Z509 u66 66) u106 106),Z1752,Z2912,(R Z3945 u93 93)⟩,⟨(R (R u15 Z747 15) u31 31),Z2030,(R u63 Z3270 63),Z4091⟩,⟨Z1025,Z2330,Z3639,Z1025⟩⟩,⟨⟨(R u65 Z226 65),(R u27 Z1404 27),Z2678,Z3874⟩,⟨(R (R Z559 u79 79) u91 91),(R u34 Z1800 34),Z2969,(R Z3986 u93 93)⟩,⟨(R u96 Z819 96),Z2074,Z3460,Z4114⟩,⟨(R u18 Z1094 18),(R u102 Z2369 102),Z3718,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1500,(R (R Z2750 u119 119) u125 125),Z3904⟩,⟨(R u15 Z621 15),(R u102 Z1888 102),Z3071,Z4014⟩,⟨(R u82 Z901 82),(R u34 Z2134 34),Z3524,Z4132⟩,⟨Z1189,Z2450,Z3761,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1260,(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨(R u1 Z424 1),(R u96 (R u95 Z1638 95) 96),Z2871,Z3930⟩,⟨Z702,(R Z1979 u55 55),Z3221,(R Z4056 u93 93)⟩,⟨(R u18 Z983 18),(R Z2297 u61 61),Z3595,Z4161⟩⟩,⟨⟨Z184,(R u82 Z1332 82),Z2647,Z3847⟩,⟨(R u15 Z517 15),Z1766,(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨(R u15 Z781 15),(R u102 Z2041 102),Z3319,Z4099⟩,⟨Z1038,Z2339,Z3651,Z1038⟩⟩,⟨⟨(R Z244 u71 71),(R u96 Z1437 96),(R (R Z2696 u100 100) u114 114),Z3881⟩,⟨Z565,Z1866,Z2978,Z3996⟩,⟨(R u96 Z823 96),Z2083,Z3465,Z4119⟩,⟨(R u82 Z1109 82),(R Z2378 u106 106),Z3724,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z1509,Z2755,Z3909⟩,⟨Z628,Z1898,(R (R Z3094 u44 44) u59 59),(R Z4020 u87 87)⟩,⟨(R u82 Z907 82),(R (R Z2195 u44 44) u59 59),Z3540,Z4137⟩,⟨(R u96 Z1222 96),Z2459,Z3765,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1287 u91 91) u93 93),Z2597,Z3817⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),(R Z2883 u55 55),Z3935⟩,⟨Z718,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R Z4061 u93 93)⟩,⟨(R u82 Z999 82),Z2307,Z3602,Z4165⟩⟩,⟨⟨Z194,(R u27 Z1355 27),Z2655,Z3858⟩,⟨(R u27 (R u15 Z524 15) 27),Z1789,(R (R Z2959 u123 123) u125 125),Z3956⟩,⟨Z790,(R u102 Z2051 102),Z3327,Z4105⟩,⟨Z1046,Z2348,Z3680,Z1046⟩⟩,⟨⟨Z287,Z1452,Z2710,Z3885⟩,⟨Z599,(R Z1874 u38 38),Z2992,Z4000⟩,⟨(R u18 (R u1 Z840 1) 18),Z2102,Z3491,Z4123⟩,⟨(R u82 Z1120 82),(R u63 (R u15 Z2392 15) 63),Z3739,(R u82 Z1120 82)⟩⟩,⟨⟨Z398,(R u96 Z1538 96),(R Z2778 u38 38),Z3914⟩,⟨(R u15 Z633 15),(R u102 (R u98 Z1938 98) 102),(R u108 Z3113 108),(R Z4025 u87 87)⟩,⟨(R u27 Z922 27),(R (R Z2222 u111 111) u123 123),Z3551,Z4141⟩,⟨(R u96 Z1226 96),(R u108 Z2479 108),Z3786,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1299 18),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R u65 Z452 65),(R u34 Z1720 34),(R (R Z2907 u119 119) u128 128),Z3939⟩,⟨Z723,Z2019,(R u63 Z3265 63),Z4079⟩,⟨(R u82 Z1010 82),(R (R Z2325 u111 111) u125 125),Z3632,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2665,Z3863⟩,⟨(R u15 Z530 15),(R (R Z1793 u97 97) u100 100),(R (R Z2964 u123 123) u125 125),Z3960⟩,⟨(R u96 Z815 96),Z2064,Z3337,Z4110⟩,⟨(R u18 Z1081 18),Z2359,Z3703,(R u18 Z1081 18)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z1469 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨(R u108 Z607 108),(R u102 Z1881 102),(R (R Z3012 u106 106) u114 114),Z4008⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2112 u97 97) u106 106),Z3500,Z4128⟩,⟨(R u7 Z1141 7),(R u63 Z2399 63),Z3756,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z403 u71 71),(R u96 Z1542 96),Z2783,Z3918⟩,⟨Z653,(R u102 (R u98 Z1948 98) 102),Z3194,(R Z4030 u87 87)⟩,⟨Z940,(R u108 Z2268 108),Z3578,Z4153⟩,⟨Z1235,Z2511,Z3792,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1247 27),(R (R Z2538 u97 97) u114 114),Z3803⟩,⟨(R u1 Z420 1),(R u96 (R u95 Z1634 95) 96),Z2794,Z3926⟩,⟨Z671,Z1959,(R Z3201 u61 61),(R Z4053 u93 93)⟩,⟨(R u18 Z972 18),Z2276,Z3591,Z4158⟩⟩,⟨⟨(R Z139 u71 71),(R u82 Z1323 82),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨Z512,Z1763,Z2920,Z3947⟩,⟨Z777,Z2031,(R u63 Z3272 63),Z4093⟩,⟨Z1027,Z2332,Z3641,Z1027⟩⟩,⟨⟨(R u65 Z237 65),(R Z1420 u32 32),Z2680,Z3875⟩,⟨(R (R Z561 u79 79) u91 91),(R u34 Z1802 34),Z2971,Z3993⟩,⟨(R u96 Z820 96),Z2076,Z3462,Z4115⟩,⟨(R u82 Z1103 82),(R u102 Z2370 102),Z3719,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1506,(R Z2751 u125 125),Z3906⟩,⟨(R u15 Z622 15),Z1892,Z3086,Z4015⟩,⟨(R u82 Z902 82),Z2170,Z3525,Z4133⟩,⟨Z1192,(R Z2456 u44 44),Z3762,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1271,(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u1 Z426 1),(R u96 (R u95 Z1640 95) 96),Z2872,Z3931⟩,⟨Z703,(R (R Z2005 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R Z4057 u93 93)⟩,⟨(R u18 Z985 18),(R Z2299 u61 61),Z3596,Z4162⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1337,Z2652,Z3848⟩,⟨(R u27 (R u15 Z518 15) 27),Z1768,(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨(R u15 Z782 15),Z2045,Z3321,Z4101⟩,⟨Z1039,Z2341,Z3661,Z1039⟩⟩,⟨⟨Z275,(R u96 Z1438 96),(R (R Z2697 u100 100) u114 114),Z3882⟩,⟨Z593,Z1867,Z2989,Z3997⟩,⟨(R u18 (R u1 Z833 1) 18),Z2086,Z3467,Z4120⟩,⟨(R u82 Z1113 82),(R u63 Z2385 63),Z3733,(R u82 Z1113 82)⟩⟩,⟨⟨Z353,Z1510,Z2757,Z3910⟩,⟨(R u15 Z630 15),(R u102 (R u98 Z1932 98) 102),(R (R Z3096 u44 44) u59 59),(R Z4022 u87 87)⟩,⟨(R u82 Z910 82),(R Z2196 u59 59),Z3543,Z4138⟩,⟨(R u96 Z1223 96),(R Z2460 u44 44),Z3773,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1288,Z2598,Z3823⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),(R Z2884 u55 55),Z3936⟩,⟨Z719,Z2011,(R Z3229 u128 128),(R Z4062 u93 93)⟩,⟨(R u82 Z1000 82),Z2320,Z3603,Z4166⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2656,Z3859⟩,⟨(R u15 Z525 15),Z1790,(R (R Z2960 u123 123) u125 125),Z3957⟩,⟨Z795,(R u102 Z2052 102),Z3328,Z4106⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z2354 u38 38),Z3684,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u102 Z288 102),Z1453,(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨(R u108 Z600 108),(R Z1875 u38 38),Z2995,Z4003⟩,⟨(R u82 (R u65 Z859 65) 82),Z2103,Z3493,Z4124⟩,⟨(R u82 Z1121 82),(R u63 Z2394 63),Z3741,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z400 u71 71),(R u96 Z1539 96),(R Z2779 u38 38),Z3915⟩,⟨(R u15 Z634 15),(R u102 (R u98 Z1942 98) 102),(R u108 Z3117 108),(R Z4026 u87 87)⟩,⟨(R u27 Z926 27),(R u108 Z2255 108),Z3560,Z4143⟩,⟨Z1227,(R (R Z2485 u111 111) u128 128),Z3787,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1303 18),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z471,(R (R u34 (R Z1729 u2 2) 34) u38 38),(R (R Z2909 u119 119) u128 128),Z3941⟩,⟨(R u15 (R u7 Z726 7) 15),Z2020,(R u63 Z3266 63),Z4081⟩,⟨(R u82 Z1011 82),(R (R Z2326 u111 111) u125 125),Z3633,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1394,Z2670,Z3866⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R Z1794 u97 97) u100 100),Z2965,(R Z3981 u87 87)⟩,⟨Z816,Z2065,Z3339,Z4111⟩,⟨(R u18 Z1083 18),(R u102 Z2363 102),Z3704,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R (R Z1470 u31 31) u61 61),Z2732,Z3899⟩,⟨(R u108 Z611 108),(R u102 Z1882 102),(R (R Z3015 u106 106) u114 114),Z4010⟩,⟨(R u18 Z890 18),(R (R Z2114 u97 97) u106 106),Z3505,Z4129⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 (R u15 Z2401 15) 63),Z3758,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z404 u71 71),Z1545,(R u102 Z2787 102),Z3920⟩,⟨(R (R Z665 u79 79) u93 93),(R u102 (R u98 Z1949 98) 102),Z3195,(R Z4031 u87 87)⟩,⟨Z953,(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3579,Z4154⟩,⟨(R u27 Z1236 27),Z2512,Z3794,(R u27 Z1236 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u27 Z1248 27),(R (R Z2539 u97 97) u114 114),Z3805⟩,⟨(R u1 Z421 1),(R u96 (R u95 Z1635 95) 96),(R u102 Z2795 102),Z3928⟩,⟨Z694,(R u7 Z1962 7),(R Z3202 u61 61),(R Z4054 u93 93)⟩,⟨(R u18 Z974 18),Z2281,Z3593,Z4159⟩⟩,⟨⟨Z172,(R u82 Z1328 82),(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨(R u15 Z513 15),Z1764,Z2922,Z3949⟩,⟨(R u15 Z778 15),(R u102 Z2039 102),Z3317,Z4095⟩,⟨Z1032,Z2333,Z3642,Z1032⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1432 96),Z2682,Z3876⟩,⟨(R (R Z563 u79 79) u91 91),(R u34 Z1811 34),Z2972,Z3994⟩,⟨Z821,Z2077,Z3463,Z4116⟩,⟨(R u82 Z1107 82),Z2371,Z3721,(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1507,(R (R Z2752 u119 119) u125 125),Z3907⟩,⟨Z624,Z1893,(R (R Z3092 u44 44) u59 59),Z4016⟩,⟨(R u82 Z903 82),(R (R Z2191 u44 44) u59 59),Z3538,Z4135⟩,⟨(R Z1203 u32 32),(R Z2457 u44 44),Z3763,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1282 u91 91) u93 93),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u65 Z437 65),(R u96 Z1643 96),(R Z2880 u55 55),Z3932⟩,⟨Z705,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R Z4059 u93 93)⟩,⟨(R u82 Z997 82),(R Z2300 u61 61),Z3598,Z4163⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u27 Z1343 27),Z2653,Z3849⟩,⟨(R u15 Z519 15),Z1769,(R (R Z2938 u59 59) u61 61),Z3953⟩,⟨(R u15 Z784 15),Z2046,Z3323,Z4103⟩,⟨Z1043,Z2342,Z3665,Z1043⟩⟩,⟨⟨(R u102 Z277 102),(R u96 Z1439 96),(R (R Z2699 u100 100) u114 114),Z3883⟩,⟨Z594,Z1868,Z2990,Z3998⟩,⟨(R u18 (R u1 Z836 1) 18),Z2088,Z3472,Z4121⟩,⟨(R u82 Z1114 82),(R u63 Z2388 63),Z3735,(R u82 Z1114 82)⟩⟩,⟨⟨(R u7 Z361 7),(R Z1521 u32 32),Z2762,Z3912⟩,⟨(R u15 Z631 15),(R u102 (R u98 Z1936 98) 102),(R u108 Z3111 108),(R Z4023 u87 87)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 Z2198 108),Z3545,Z4139⟩,⟨Z1224,(R u108 Z2472 108),Z3774,Z1224⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u18 Z1290 18),(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),Z2898,Z3937⟩,⟨Z720,Z2016,(R u63 Z3235 63),(R Z4063 u93 93)⟩,⟨(R u82 Z1008 82),(R (R Z2323 u111 111) u125 125),Z3613,Z4167⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2657,Z3860⟩,⟨(R u27 Z528 27),Z1791,(R (R Z2961 u123 123) u125 125),Z3958⟩,⟨(R Z803 u32 32),(R u102 Z2053 102),Z3333,Z4108⟩,⟨Z1076,(R u102 Z2357 102),Z3686,Z1076⟩⟩,⟨⟨(R u102 Z289 102),Z1455,(R (R Z2722 u55 55) u61 61),Z3895⟩,⟨(R u108 Z601 108),(R Z1877 u38 38),Z2998,Z4006⟩,⟨(R u82 (R u65 Z862 65) 82),Z2106,Z3495,Z4125⟩,⟨Z1130,(R u63 Z2396 63),Z3745,Z1130⟩⟩,⟨⟨(R Z401 u71 71),(R u96 Z1540 96),Z2781,Z3916⟩,⟨Z638,(R u102 (R u98 Z1943 98) 102),(R (R Z3119 u123 123) u128 128),(R Z4028 u87 87)⟩,⟨(R u27 Z934 27),(R u108 Z2256 108),Z3574,Z4149⟩,⟨(R u96 Z1228 96),Z2488,Z3789,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1306 18),Z2623,Z3831⟩,⟨Z486,Z1746,(R (R Z2910 u119 119) u128 128),Z3942⟩,⟨(R u15 (R u7 Z729 7) 15),Z2021,(R u63 Z3267 63),Z4083⟩,⟨(R u82 Z1012 82),(R (R Z2328 u111 111) u125 125),Z3635,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u27 Z1398 27),Z2671,Z3868⟩,⟨Z542,(R (R Z1795 u97 97) u100 100),Z2966,(R Z3982 u87 87)⟩,⟨(R u96 Z817 96),Z2067,Z3341,Z4112⟩,⟨(R u18 Z1087 18),(R u102 Z2364 102),Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R (R Z1471 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),(R Z3900 u87 87)⟩,⟨Z612,(R u102 Z1886 102),(R (R Z3016 u106 106) u114 114),Z4011⟩,⟨(R u18 Z891 18),(R u34 Z2122 34),Z3517,Z4130⟩,⟨Z1182,(R u63 (R u15 Z2402 15) 63),Z3759,Z1182⟩⟩,⟨⟨Z405,Z1546,Z2788,Z3921⟩,⟨(R (R Z667 u79 79) u93 93),(R u102 (R u98 Z1950 98) 102),(R Z3198 u61 61),(R Z4032 u87 87)⟩,⟨(R (R Z964 u87 87) u91 91),(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3585,Z4155⟩,⟨(R u27 Z1239 27),Z2513,Z3799,(R u27 Z1239 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u27 Z1251 27),(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨(R u1 Z423 1),(R u96 (R u95 Z1637 95) 96),Z2859,Z3929⟩,⟨Z700,(R u7 Z1965 7),Z3220,(R Z4055 u93 93)⟩,⟨(R u18 Z981 18),Z2285,Z3594,Z4160⟩⟩,⟨⟨Z175,(R u82 Z1329 82),(R (R Z2646 u119 119) u123 123),Z3841⟩,⟨(R u27 Z515 27),Z1765,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨(R u15 Z779 15),(R u102 Z2040 102),Z3318,Z4097⟩,⟨Z1037,Z2335,Z3644,Z1037⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1433 96),Z2691,Z3880⟩,⟨(R (R Z564 u79 79) u91 91),Z1852,Z2977,Z3995⟩,⟨(R u96 Z822 96),Z2080,Z3464,Z4118⟩,⟨(R u82 Z1108 82),(R u102 Z2375 102),Z3722,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z1508,Z2753,Z3908⟩,⟨Z626,Z1894,(R Z3093 u59 59),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z906 82),(R (R Z2193 u44 44) u59 59),Z3539,Z4136⟩,⟨(R Z1208 u32 32),(R Z2458 u44 44),Z3764,(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1283 u91 91) u93 93),Z2594,Z3816⟩,⟨(R u65 Z441 65),(R (R u96 Z1658 96) u128 128),(R Z2881 u55 55),Z3934⟩,⟨Z714,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z3226 u125 125) u128 128),(R Z4060 u93 93)⟩,⟨(R u82 Z998 82),(R Z2302 u61 61),Z3601,Z4164⟩⟩,⟨⟨(R (R Z193 u66 66) u100 100),(R u27 Z1344 27),Z2654,Z3854⟩,⟨(R u27 Z522 27),Z1770,Z2947,Z3955⟩,⟨(R u15 Z786 15),Z2047,Z3325,Z4104⟩,⟨Z1044,Z2345,Z3670,Z1044⟩⟩,⟨⟨(R u102 Z282 102),(R Z1444 u91 91),Z2700,Z3884⟩,⟨(R u108 Z595 108),Z1872,Z2991,Z3999⟩,⟨(R u18 (R u1 Z838 1) 18),Z2089,Z3488,Z4122⟩,⟨(R u82 Z1115 82),(R u63 Z2390 63),Z3738,(R u82 Z1115 82)⟩⟩,⟨⟨Z391,(R Z1526 u32 32),Z2768,Z3913⟩,⟨(R u15 Z632 15),(R u102 (R u98 Z1937 98) 102),Z3112,(R Z4024 u87 87)⟩,⟨Z917,(R u108 Z2205 108),Z3547,Z4140⟩,⟨(R u96 Z1225 96),(R u108 Z2474 108),Z3784,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u18 Z1297 18),(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z3938⟩,⟨Z721,Z2017,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4064 u93 93)⟩,⟨(R u82 Z1009 82),(R Z2324 u111 111),Z3620,(R u82 Z1009 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2664,Z3861⟩,⟨(R u27 (R u15 Z529 15) 27),Z1792,(R Z2963 u125 125),Z3959⟩,⟨Z814,Z2057,Z3335,Z4109⟩,⟨(R u18 Z1077 18),Z2358,Z3697,(R u18 Z1077 18)⟩⟩,⟨⟨(R u102 Z293 102),Z1464,(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨Z605,(R u102 Z1880 102),Z3004,Z4007⟩,⟨(R u82 (R u65 Z864 65) 82),Z2109,Z3496,Z4127⟩,⟨(R u7 Z1132 7),(R u63 (R u15 Z2398 15) 63),Z3749,(R u7 Z1132 7)⟩⟩,⟨⟨(R Z402 u71 71),(R u96 Z1541 96),(R u102 Z2782 102),Z3917⟩,⟨Z651,(R u102 (R u98 Z1944 98) 102),Z3177,(R Z4029 u87 87)⟩,⟨(R u27 Z935 27),(R u108 Z2259 108),Z3575,Z4151⟩,⟨(R Z1231 u87 87),Z2499,Z3791,(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1316 82),Z2630,Z3833⟩,⟨Z497,Z1751,(R Z2911 u128 128),(R Z3943 u87 87)⟩,⟨(R u15 (R u7 Z735 7) 15),Z2028,(R u63 Z3269 63),Z4085⟩,⟨Z1023,Z2329,Z3637,Z1023⟩⟩,⟨⟨(R u65 Z225 65),(R u27 Z1403 27),Z2673,Z3873⟩,⟨Z547,(R (R Z1796 u97 97) u100 100),Z2968,(R Z3985 u93 93)⟩,⟨Z818,Z2070,Z3458,Z4113⟩,⟨(R u18 Z1089 18),Z2365,Z3716,(R u18 Z1089 18)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1473 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),(R Z3902 u93 93)⟩,⟨Z618,(R u102 Z1887 102),(R (R Z3017 u106 106) u114 114),Z4012⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2125 34),Z3521,Z4131⟩,⟨Z1186,Z2435,Z3760,Z1186⟩⟩,⟨⟨Z406,(R Z1551 u93 93),(R u102 Z2789 102),(R Z3922 u87 87)⟩,⟨(R (R Z668 u79 79) u93 93),(R u102 Z1955 102),(R Z3199 u61 61),(R Z4033 u87 87)⟩,⟨(R (R Z965 u87 87) u91 91),(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3586,Z4156⟩,⟨Z1242,Z2525,Z3800,Z1242⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
