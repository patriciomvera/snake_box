import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2574600 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369683030) (lf 90119) (lf 90119)) (lf 25841543503883) (lf 123709085524113) (lf 3244315)) (node (lf 25840603766799) (lf 132504104607919) (lf 123709622493337) (lf 3539287)) (node (lf 118207768879239) (lf 66524816023577) (lf 136904835670185) (lf 123154966773776)) (node (lf 864778000343957648) (lf 1745101) (lf 16443662549) (lf 15033720928))) (node (node (node (lf 2617319431) (lf 16107044965) (lf 2617319431) (lf 2617319431)) (lf 7315234859) (lf 14430134419) (lf 3309863)) (node (lf 783713206178758790) (lf 11289920812058490978322) (lf 53332555767837) (lf 3457383)) (node (lf 7969822186296669536392) (lf 9150449853405433495704) (lf 129758144315562) (lf 123155503644696)) (node (lf 1384611) (lf 7047159881) (lf 1117025763931635894) (lf 123156980039726))) (node (node (lf 1122313) (lf 1360113478899417126) (lf 1540279456911474758) (lf 3506487)) (node (lf 10403094675) (lf 93091568025198314593337364) (lf 860261) (lf 3359091)) (node (lf 15944730714125) (lf 12953559197) (lf 1657386792527724592) (lf 10469810204)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 16443613373) (lf 128655075131446))) (node (node (lf 5033287691) (lf 35737416622121) (lf 66526426882073) (lf 3342661)) (node (lf 30238650343447) (lf 1396146124410372118) (lf 1044962122311188646) (lf 3244411)) (node (lf 10671595665) (lf 106115490054320) (lf 7718199347) (lf 126454441230366)) (node (lf 2751782921) (lf 6510223437) (lf 3514795) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 11745468587) (lf 1008921229187940496) (lf 3440927)) (node (lf 3154239499) (lf 132503030833297) (lf 136904298930329) (lf 3375457)) (node (lf 100615985488007) (lf 106115288719529) (lf 1925227) (lf 133050571571216)) (node (lf 1008911880117485712) (lf 5839069255) (lf 16443416757) (lf 15704809578))) (node (node (node (lf 4764852231) (lf 16644874360) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 7852433491) (lf 3359023)) (node (lf 11879456911) (lf 12282388627) (lf 1585320401323098192) (lf 3211625)) (node (lf 1270030489893355530) (lf 12013887643) (lf 16175177963) (lf 128653061865496)) (node (lf 1482921) (lf 14564335817) (lf 1693419988130267192) (lf 128654538260526))) (node (node (lf 9740205152083657170950) (lf 97318524510375) (lf 14564384979) (lf 3375425)) (node (lf 12013723795) (lf 16443154611) (lf 1908965) (lf 3309941)) (node (lf 10478020865789331144716) (lf 1548445) (lf 132506789224625) (lf 133051376877596)) (node (lf 127005338443943) (lf 7315628109) (lf 1933500) (lf 12885450816))) (node (node (lf 13624254603) (lf 62125695688721) (lf 66526963769369) (lf 3342667)) (node (lf 30238650327059) (lf 12282388631) (lf 66527500755017) (lf 3416479)) (node (lf 15100797081) (lf 680003) (lf 16443662515) (lf 136350046027806)) (node (lf 7046897705) (lf 7583965257) (lf 3326217) (lf 15435874371)))) (node (node (node (node (lf 1335435) (lf 126458870415456) (lf 1335435) (lf 1335435)) (lf 11745452171) (lf 1728595) (lf 3178789)) (node (lf 96216999387275) (lf 132504104607889) (lf 9150562459341049888920) (lf 3514795)) (node (lf 7896026205551489900690) (lf 106115288703129) (lf 7181459531) (lf 10200834072)) (node (lf 811043) (lf 118210990497927) (lf 2040023) (lf 16241680498))) (node (node (node (lf 10134560903) (lf 136354877866086) (lf 10134560903) (lf 10134560903)) (lf 11611234445) (lf 7852433429) (lf 3522863)) (node (lf 7674638247921714299016) (lf 1482805) (lf 15101264080) (lf 3342701)) (node (lf 10671579283) (lf 103366039781530) (lf 15906726061) (lf 86871887822876)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 16712114409) (lf 105565330604086))) (node (node (lf 92919001325703) (lf 96768768688294) (lf 972895731106496662) (lf 3506497)) (node (lf 14161436819) (lf 16443220149) (lf 57731273252903) (lf 3424633)) (node (lf 157232243359766) (lf 35738222010417) (lf 132506722107568) (lf 100066161770526)) (node (lf 127005875364007) (lf 15906513101) (lf 3195139) (lf 12885729344))) (node (node (lf 11476885643) (lf 62126769446929) (lf 119311441764505) (lf 3490127)) (node (lf 47832447049751) (lf 66524279136309) (lf 108807456308923179341512744) (lf 86871082516496)) (node (lf 10537345169) (lf 1728707) (lf 16309313715) (lf 12215148598)) (node (lf 11342766217) (lf 7583965201) (lf 3522833) (lf 16107044931)))) (node (node (node (node (lf 873787397950750854) (lf 136354475212896) (lf 873787397950750854) (lf 873787397950750854)) (lf 8633859947400709554314) (lf 14430150867) (lf 3309861)) (node (lf 96217938911371) (lf 8855301943827497287824) (lf 1720474) (lf 3309923)) (node (lf 48929945346057) (lf 136902151184537) (lf 130307900137643) (lf 105563317338136)) (node (lf 1859747) (lf 5973286983) (lf 1990839) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 133057014022256) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 16443449557) (lf 3424565)) (node (lf 3422740499) (lf 7852171315) (lf 8634112179769926238370) (lf 3457393)) (node (lf 1302683) (lf 35738221912093) (lf 8855504637150434525356) (lf 105563585773596)) (node (lf 30239724199943) (lf 15772262603) (lf 136905641238745) (lf 123157516910646))) (node (node (lf 1138699) (lf 1450033) (lf 53332287348809) (lf 3195205)) (node (lf 10182981059645284720658) (lf 30239992635415) (lf 1612345298024710182) (lf 3539321)) (node (lf 10671579287) (lf 175926222979120) (lf 7852679219) (lf 117658348077086)) (node (lf 8486322021408760414342) (lf 183623811153934) (lf 3326211) (lf 131954281152576))) (node (node (lf 24740957888523) (lf 106114751783081) (lf 136903762043081) (lf 3359063)) (node (lf 87421443301511) (lf 66524279136297) (lf 132506789404841) (lf 105562780467216)) (node (lf 12953264273) (lf 1679555) (lf 66528306159701) (lf 1597603)) (node (lf 15637815465) (lf 132506252353741) (lf 3326231) (lf 16643981379))))) (node (node (node (node (node (lf 155659) (lf 126458199326806) (lf 155659) (lf 155659)) (lf 58827026571307) (lf 132505178546321) (lf 3391773)) (node (lf 2080514063) (lf 132503030849681) (lf 136903762026649) (lf 3211609)) (node (lf 118209782161559) (lf 66524279021593) (lf 9150666052579048063176) (lf 126453501706256)) (node (lf 1008893188419813520) (lf 1876173) (lf 16443662517) (lf 15435874339))) (node (node (node (lf 4764803079) (lf 16108003440) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 16309182611) (lf 3326247)) (node (lf 1187857) (lf 12282405043) (lf 53332555702301) (lf 3506535)) (node (lf 1269787) (lf 12685041835) (lf 129207784521898) (lf 10201374744)) (node (lf 1417379) (lf 5973286921) (lf 2039929) (lf 11677769774))) (node (node (lf 13745036271623) (lf 1360113478899417102) (lf 1540279456911474710) (lf 3522871)) (node (lf 12013707411) (lf 12416622771) (lf 893029) (lf 3178869)) (node (lf 33537051025421) (lf 1581245) (lf 1657386792259289136) (lf 126454307012636)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 1999084) (lf 131953610063926))) (node (node (lf 2885902347) (lf 62125695688745) (lf 66526963769429) (lf 3162439)) (node (lf 47830836387863) (lf 12416639155) (lf 1908841) (lf 3277179)) (node (lf 15100797085) (lf 1597507) (lf 13651113095330339110962) (lf 128653464518686)) (node (lf 3825606697) (lf 7583965261) (lf 3547567) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 1080978823225868432) (lf 3473695)) (node (lf 2080497671) (lf 106114751733905) (lf 136903761928345) (lf 3440993)) (node (lf 118208171532423) (lf 106115288719513) (lf 7315742819) (lf 136349106503696)) (node (lf 319523) (lf 6912925767) (lf 9150688575524852891828) (lf 16107044899))) (node (node (node (lf 2617434119) (lf 128658296356966) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 5704933397) (lf 3440943)) (node (lf 14026940559) (lf 16308953267) (lf 193520556802136) (lf 3309929)) (node (lf 87421711769747) (lf 12617924778) (lf 132507057873101) (lf 131951596797976)) (node (lf 1876137) (lf 15638077641) (lf 1693419988130136120) (lf 131953073193006))) (node (node (lf 84122371432583) (lf 97318524510351) (lf 14564384967) (lf 3408193)) (node (lf 14161207443) (lf 12685090997) (lf 1941733) (lf 3342709)) (node (lf 1302559) (lf 12953559221) (lf 132506990739664) (lf 10603487262)) (node (lf 100616656707719) (lf 7315496973) (lf 16376496316) (lf 13087801408))) (node (node (lf 10403045515) (lf 62126769446957) (lf 103972048106303450790821912) (lf 3359055)) (node (lf 47830836371475) (lf 828762948696850582) (lf 66527500754985) (lf 3383707)) (node (lf 12953313425) (lf 811075) (lf 134706483716307) (lf 11677319203)) (node (lf 7046766601) (lf 5436416017) (lf 3391755) (lf 15436636262)))) (node (node (node (node (lf 1597579) (lf 128657893703776) (lf 1597579) (lf 1597579)) (lf 15772016811) (lf 63227757764691) (lf 3195173)) (node (lf 87420906365063) (lf 7084346957107568115856) (lf 9150593986187843141784) (lf 3539297)) (node (lf 7896026202252887867526) (lf 136902151184565) (lf 7181262891) (lf 10939990040)) (node (lf 1368227) (lf 127007083520135) (lf 2039991) (lf 16643981347))) (node (node (node (lf 11208302727) (lf 131957099724906) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 14564368595) (lf 3277107)) (node (lf 1204243) (lf 3825639475) (lf 1859683) (lf 3285391)) (node (lf 10671579283) (lf 11946770586) (lf 16175177933) (lf 10469269532)) (node (lf 1368103) (lf 1663051) (lf 16712114393) (lf 12214362166))) (node (node (lf 110511187370119) (lf 96768768688270) (lf 1777753) (lf 3522881)) (node (lf 15944596496403) (lf 16443154581) (lf 1612345848116297798) (lf 3449251)) (node (lf 157232243359758) (lf 1441187618913452080) (lf 1990771) (lf 105563719991326)) (node (lf 127005338427527) (lf 15906480269) (lf 3227907) (lf 15369502784))) (node (node (lf 13624369291) (lf 106114751783085) (lf 123709622509769) (lf 3539279)) (node (lf 84022336846697872777953286) (lf 35737953558569) (lf 108807751456828358694338600) (lf 10939924496)) (node (lf 12953297049) (lf 1859779) (lf 16309182643) (lf 12885426211)) (node (lf 15637749927) (lf 62128917192781) (lf 3178773) (lf 16107724912)))) (node (node (node (node (lf 1105927) (lf 15435874405) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 16309199059) (lf 3326245)) (node (lf 96217938911367) (lf 8855301943827363070096) (lf 1654938) (lf 3342691)) (node (lf 10330573028832560988180) (lf 136901614182553) (lf 129207851638955) (lf 10201096216)) (node (lf 368681) (lf 7047028807) (lf 1892567) (lf 11677491246))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 16443416725) (lf 3359031)) (node (lf 5570224147) (lf 4094107701) (lf 8929260084949279064226) (lf 3482023)) (node (lf 1269907) (lf 1423171020843745308) (lf 1974385) (lf 10469531676)) (node (lf 56628540203047) (lf 13758980235) (lf 1121530463204868280) (lf 12214640694))) (node (node (lf 1812045835) (lf 35737416622125) (lf 66526963769431) (lf 3227973)) (node (lf 10182981059645553156114) (lf 1396146674501828646) (lf 15638257891) (lf 3162491)) (node (lf 10671579279) (lf 1441187618913452080) (lf 64329148424243) (lf 123155906297886)) (node (lf 1384489) (lf 183623811121166) (lf 3350935) (lf 133053792796736))) (node (node (lf 42333143965709) (lf 97318524493969) (lf 119311441666201) (lf 3424599)) (node (lf 100615985504407) (lf 66524279136281) (lf 136905372803273) (lf 9664225296)) (node (lf 15100747921) (lf 1679561) (lf 66528306159669) (lf 14362001443)) (node (lf 15637881001) (lf 123709085556881) (lf 3424537) (lf 16644595832))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128657222615126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 132506252353681) (lf 3359007)) (node (lf 3154255887) (lf 106114751766673) (lf 136904298930377) (lf 3244381)) (node (lf 100615985488019) (lf 106115288719541) (lf 9150634525732254580904) (lf 128652524994576)) (node (lf 1008911880251736216) (lf 1026937276964864194) (lf 16712114389) (lf 15436374118))) (node (node (node (lf 1543626759) (lf 16241279077) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 8929188018558074372242) (lf 3162411)) (node (lf 10035389090457605750796) (lf 12148170899) (lf 1567303803253391388) (lf 3539303)) (node (lf 17044376608787) (lf 12685041819) (lf 1941613) (lf 15369175064)) (node (lf 1482915) (lf 7047028745) (lf 66527500640313) (lf 15369355310))) (node (node (lf 22541666230281) (lf 1360113478899384334) (lf 1540279456911376406) (lf 3277117)) (node (lf 14161191059) (lf 12685058227) (lf 958565) (lf 3195253)) (node (lf 51129237069837) (lf 1548469) (lf 132507057856721) (lf 128653330300956)) (node (lf 100617059377319) (lf 7315497035) (lf 16376496316) (lf 133053121708086))) (node (node (lf 5033385995) (lf 35737416622097) (lf 66526963769417) (lf 3162443)) (node (lf 47830433718279) (lf 100617327796375) (lf 66528037642343) (lf 3309947)) (node (lf 10671562897) (lf 581699) (lf 16443662563) (lf 131951999451166)) (node (lf 7046832169) (lf 5436448785) (lf 3178761) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 15033213024) (lf 1597575) (lf 1597575)) (lf 11611234443) (lf 1080987069898653840) (lf 3490079)) (node (lf 3154370575) (lf 132504104607913) (lf 9150593986187843240136) (lf 3473761)) (node (lf 118209782210711) (lf 101717107875993) (lf 7315742795) (lf 85772107743256)) (node (lf 352291) (lf 5839052807) (lf 2040051) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 6241853525) (lf 3457327)) (node (lf 11879456905) (lf 16308920467) (lf 193520556802128) (lf 3342697)) (node (lf 10671595675) (lf 12617924762) (lf 132507057873069) (lf 133051108442136)) (node (lf 1482925) (lf 15638143177) (lf 13872496542763149099064) (lf 133052584837166))) (node (node (lf 92918464454791) (lf 97318524477583) (lf 14430134471) (lf 3440961)) (node (lf 12013756563) (lf 16443187381) (lf 2007269) (lf 3252619)) (node (lf 1288046537603203086) (lf 12953559213) (lf 132506990739632) (lf 10940039198)) (node (lf 127004935774343) (lf 14027432139) (lf 3162371) (lf 117660629778496))) (node (node (lf 11476787339) (lf 35737416572945) (lf 123709622509781) (lf 3440975)) (node (lf 30238650327047) (lf 1515577) (lf 66528037642313) (lf 83572547584016)) (node (lf 15100797073) (lf 1630403) (lf 134706483585203) (lf 11678277678)) (node (lf 11879653543) (lf 7584096337) (lf 3457297) (lf 15704342595)))) (node (node (node (node (lf 1335443) (lf 131956428636256) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 63227757748243) (lf 3227941)) (node (lf 96216999387271) (lf 8855234388183685070992) (lf 14161633435) (lf 3162467)) (node (lf 7896026205551489900678) (lf 106115288604825) (lf 130307900334283) (lf 95667712540696)) (node (lf 1400995) (lf 963880284776317062) (lf 1990887) (lf 16644333688))) (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 16443416787) (lf 3309875)) (node (lf 3422724115) (lf 4094074931) (lf 63229100089443) (lf 3375473)) (node (lf 10671579275) (lf 1548349) (lf 16175177901) (lf 95667980976156)) (node (lf 30239724216359) (lf 7181262859) (lf 16712114361) (lf 13087719478))) (node (node (lf 92919001391241) (lf 96768768655502) (lf 53332287348821) (lf 3547567)) (node (lf 29139004497941) (lf 1499191) (lf 1612345848116297766) (lf 3473785)) (node (lf 157232243326990) (lf 175926223011896) (lf 7852679267) (lf 10603749406)) (node (lf 8486322024707362447522) (lf 5436399631) (lf 3285391) (lf 126456722931776))) (node (node (lf 13624500363) (lf 97318524526737) (lf 136904298930391) (lf 3293523)) (node (lf 87421443301523) (lf 35737953558553) (lf 108807751488355205353373736) (lf 95667175669776)) (node (lf 15100780697) (lf 11953940565911115726914) (lf 1099011914909499570) (lf 12886237248)) (node (lf 12416589993) (lf 53331750395921) (lf 3277077) (lf 16241279043)))) (node (node (node (node (lf 1006706695) (lf 15704342629) (lf 1006706695) (lf 1006706695)) (lf 4094009387) (lf 14295916691) (lf 3162407)) (node (lf 711647915559436422) (lf 1466419) (lf 14094516378) (lf 3359079)) (node (lf 10330573028832560988168) (lf 9150449853405433594008) (lf 129758144512202) (lf 13087473688)) (node (lf 434217) (lf 4899528713) (lf 1892535) (lf 13087653934))) (node (node (node (lf 13356032135) (lf 136355683172466) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1761367) (lf 3424567)) (node (lf 3422773267) (lf 4094074901) (lf 8929278099347788546210) (lf 3506545)) (node (lf 1269899) (lf 12953559221) (lf 1657386792527921232) (lf 117658213859356)) (node (lf 56628003266567) (lf 15772246155) (lf 942187) (lf 15369420854))) (node (node (lf 1812062219) (lf 26941189365777) (lf 53332287348761) (lf 3260741)) (node (lf 954862087519248530) (lf 1396146674501828630) (lf 128108608643239) (lf 3187075)) (node (lf 87421510402190) (lf 106115557171377) (lf 7718330451) (lf 10604027934)) (node (lf 3288670247) (lf 183623408467982) (lf 3449251) (lf 136352327729216))) (node (node (lf 918828892453707914) (lf 132503030849705) (lf 136903762043033) (lf 3473751)) (node (lf 118208171548823) (lf 66524816023605) (lf 136905372803241) (lf 13087408144)) (node (lf 15101075609) (lf 1745097) (lf 13724904574675183108148) (lf 14362632278)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 3490073) (lf 123159664394326))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 10994736873683535806474) (lf 1080987069898653896) (lf 3408159)) (node (lf 2080497675) (lf 132504104607917) (lf 123709622395033) (lf 3318163)) (node (lf 118208171532435) (lf 101717107974297) (lf 9150666052578913616040) (lf 131951059927056)) (node (lf 1008911880251736208) (lf 1630279) (lf 16712114357) (lf 15704342563))) (node (node (node (lf 2617368583) (lf 16242221170) (lf 2617368583) (lf 2617368583)) (lf 4094009357) (lf 1744981) (lf 3309867)) (node (lf 10035389090457605750792) (lf 16308936883) (lf 1843297) (lf 3178857)) (node (lf 17044376608779) (lf 12684976283) (lf 13429720636300764741676) (lf 126454038577176)) (node (lf 1417385) (lf 14027399367) (lf 1693419988130267224) (lf 126455514972206))) (node (node (lf 40133852274697) (lf 1360112928808026126) (lf 1540278906820018198) (lf 3350935)) (node (lf 10403111059) (lf 12148170901) (lf 1876195) (lf 3277173)) (node (lf 51131384569869) (lf 1548461) (lf 132507057660081) (lf 131951865233436)) (node (lf 96218610196615) (lf 6241787981) (lf 1999036) (lf 136351656640566))) (node (node (lf 80396297311661228071944203) (lf 62126769446959) (lf 53332287234073) (lf 3293515)) (node (lf 47832447000599) (lf 12282388647) (lf 62129454243881) (lf 3342715)) (node (lf 12953313433) (lf 614467) (lf 16443662547) (lf 133051511095326)) (node (lf 3825541129) (lf 6510223433) (lf 3293449) (lf 1876163)))) (node (node (node (node (lf 1204363) (lf 15369764960) (lf 1204363) (lf 1204363)) (lf 15772000427) (lf 1080987069898621072) (lf 3522847)) (node (lf 87420906365067) (lf 132503030800529) (lf 9150593986187843240088) (lf 3490145)) (node (lf 118209782145159) (lf 136901614297257) (lf 7315742763) (lf 86871619387416)) (node (lf 417827) (lf 98531217821732469624815622) (lf 2040039) (lf 16241279011))) (node (node (node (lf 9597689991) (lf 133056342933606) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 7852466261) (lf 3506479)) (node (lf 14027202705) (lf 8929043885775664726162) (lf 193520556769360) (lf 3244397)) (node (lf 1286299) (lf 12617859226) (lf 15906726093) (lf 136349643374616)) (node (lf 1876141) (lf 14564270217) (lf 1693419987324829752) (lf 136351119769646))) (node (node (lf 110510650499207) (lf 792729753094504590) (lf 14430134423) (lf 3473729)) (node (lf 14161240211) (lf 12685058197) (lf 1892455) (lf 3375481)) (node (lf 1288046537603203086) (lf 1581121) (lf 132506990543024) (lf 95668115193886)) (node (lf 100617059360903) (lf 15906480331) (lf 3187075) (lf 123158187999296))) (node (node (lf 13624270987) (lf 62126769446953) (lf 136903762043093) (lf 3457359)) (node (lf 47830836371463) (lf 35737953558581) (lf 66528037642281) (lf 85771570872336)) (node (lf 15101075615) (lf 1663171) (lf 16309313747) (lf 12214255651)) (node (lf 12416524455) (lf 6510223377) (lf 3490065) (lf 15705071722)))) (node (node (node (node (lf 1597587) (lf 133055940280416) (lf 1597587) (lf 1597587)) (lf 15771984011) (lf 12470512450370236071954) (lf 3260709)) (node (lf 96217938927759) (lf 8855301943827497320592) (lf 1720522) (lf 3228003)) (node (lf 1253401) (lf 136902151184553) (lf 130307900334251) (lf 100065759117336)) (node (lf 1466531) (lf 1646665) (lf 1990871) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 14295916693) (lf 3326259)) (node (lf 1812127763) (lf 3557187605) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 10671579275) (lf 35738221977629) (lf 15906480301) (lf 100066027552796)) (node (lf 56628003282983) (lf 12175328511995280900106) (lf 16712016057) (lf 117659958689846))) (node (node (lf 110512261243017) (lf 96218677297294) (lf 66526426882133) (lf 3178821)) (node (lf 46731190542357) (lf 31339772698647) (lf 1612345848116068390) (lf 3506553)) (node (lf 1288046537603203086) (lf 175926223011888) (lf 7852679251) (lf 13087522846)) (node (lf 8486285992611741450374) (lf 183623811153990) (lf 3293443) (lf 128655746220096))) (node (node (lf 15944059559947) (lf 132503030849709) (lf 123709622509721) (lf 3342675)) (node (lf 100615582834835) (lf 66524816023607) (lf 132506789404873) (lf 100065222246416)) (node (lf 15101075613) (lf 1646787) (lf 2007157) (lf 1335363)) (node (lf 11879653513) (lf 62128917192721) (lf 3326229) (lf 16241942642)))) (node (node (node (node (lf 1543577607) (lf 15705350250) (lf 1543577607) (lf 1543577607)) (lf 3020251149) (lf 16309215443) (lf 3211559)) (node (lf 783705509597364358) (lf 63225610018867) (lf 14094516378) (lf 3424615)) (node (lf 12416393367) (lf 9150418326558640242840) (lf 129758144512170) (lf 117657945423896)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 1761463) (lf 117659421818926))) (node (node (lf 7305658333200028598407) (lf 26941189316623) (lf 48934106488855) (lf 3473719)) (node (lf 5570453523) (lf 7852236853) (lf 827491) (lf 3539313)) (node (lf 1286173) (lf 12953559213) (lf 1657386792527921200) (lf 123155772080156)) (node (lf 88858040197222780681601030) (lf 1053954476615417994) (lf 25368084586) (lf 126456051843126))) (node (node (lf 2885804043) (lf 62125695688749) (lf 66526426882121) (lf 3293509)) (node (lf 1237015) (lf 1396146674501730326) (lf 15504007335) (lf 3219847)) (node (lf 10671595673) (lf 12953526449) (lf 7718330419) (lf 15369224222)) (node (lf 3825541159) (lf 1712209) (lf 3482023) (lf 14362001475))) (node (node (lf 1171471) (lf 106114751783057) (lf 136904298930389) (lf 3490135)) (node (lf 100615582834823) (lf 66524816023593) (lf 132506789159081) (lf 117657408552976)) (node (lf 15101075601) (lf 1876169) (lf 16712114419) (lf 15033172003)) (node (lf 1400875) (lf 132506252353737) (lf 3522841) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe38082690f41 0x1e62420c4c30a4d 0x1be2421c26904e2 0x210e42186f504ce) (w 0x150a422c3ed07ad 0x20412148479086 0x212e375869c9093 0x1924302c6eb0c09)) (q (w 0x18aa427c151109b 0x139440c48518da6 0x11a439348539022 0x192242bc4e510ab) (w 0x11a439548598dd6 0x194a42dc83b102a 0x1b4c304485d8bc6 0x2154408485f8d3e))) (q (q (w 0x178432848559062 0x1b42430c60d06b2 0x219632688638da6 0x1ada433c3590b52) (w 0xe12434c6d10da6 0x1bac314447b88f6 0x1b44369868a90d7 0x16ac437c4af10db)) (q (w 0x21ce27285a690e3 0x55443ac6050d11 0x21e637586ce90ef 0x21ee2ee86d10b55) (w 0x1bc243ec84b0d9d 0x1a8243fc76507ee 0x216431446a18bbe 0x216643c863a8c53)))) (q (q (q (w 0x183a440c6eb0d69 0x1b34357460f8bc6 0x221629386151107 0xdd429388830cb5) (w 0x17be34885ee8a4f 0x84c12b48838d7a 0x22260dd8240910f 0x1ad2445c56b0a39)) (q (w 0x99c1ac488d90d6 0x18b435d860a911f 0x224e1fb84ae9123 0x62423c4e5108d) (w 0x57244ac197055a 0xbdc16d4897821a 0x1a76440869c9133 0x226e2d788690a7d))) (q (q (w 0x55244ec89102a5 0x14a42a5489f81c2 0x228e294851c9143 0x22961ab884d02a9) (w 0x62453c3110361 0x62454c7e10efa 0x1e5c3da87710132 0x22b6348868e9157)) (q (w 0x1aec33748af8ca2 0x19c634886709163 0x177431e48b38c5e 0x1f2c3ba80188bbb) (w 0x1e043f280188eeb 0xdd42ed86608f03 0xc5445347e58c36 0x11c6238847a914f))))) (q (q (q (q (w 0x91423dc5df0c59 0xdc424b462d8c9e 0x1bac31d48b586de 0x22de42c82de8c77) (w 0x192245cc8650b55 0x22f616f88bb8c76 0xb7c45fc5e10c81 0x13342e148c18c1a)) (q (w 0x1b4c33d48c38996 0x1114462c6090cf7 0x19e63758678918f 0x177430448c98d9e) (w 0x150c2f186be9197 0x183445f82e0919b 0x111c2f18680917f 0x1dc400c46538ca6))) (q (q (w 0x178c31847718f6a 0x233e33d866c8bc7 0x202a468c3db088a 0x234e3e687b705ee) (w 0x1ee43db845b0f8d 0x235e33c868891ab 0x20622f0c5e10c19 0x18363dc87cf05ee)) (q (w 0x1e7c19e82790361 0x236611a88010efa 0x18ca46dc8c7029d 0x175630b82a10baa) (w 0x18ce400877d0361 0xcaa3bec65706e9 0x171246ec195032e 0x229c46fc4cb099a)))) (q (q (q (w 0x176c30d48a791ba 0x32c24c45db833e 0x23761a1832c8c37 0xd5a470c86b0d11) (w 0x4e40ae48e3915e 0x239e109825091cb 0x23a609a809902b9 0xd82475c2130a41)) (q (w 0x22140cf48ed8502 0x23be3168356910b 0x1a24478c6eb0cd5 0x53247ac3db11e7) (w 0x22c4305414d9196 0x19f247cc3db11ef 0x214431e48fb8d42 0x214647c81548c7b))) (q (q (w 0x231c0aa48f98e9e 0x23fe3a7879f11fb 0x552468c8d10eb1 0x2144468490190c2) (w 0x1db43ce801890a3 0x234616380dc8edb 0x552481c21104a5 0x75a482c2451122)) (q (w 0xeac28241d78326 0xcaa483c54f0a9a 0x1542484c33d0546 0x1ae2485c3a9075a) (w 0x116c3d7490d8bbe 0x6a418e490f8f3e 0x6b418f431d8642 0x9941ac4321834e)))))) (q (q (q (q (q (w 0x244e446853e9223 0xa4a360c6eb0d81 0x7bc0ea46eb83ea 0x245e20c8384922b) (w 0x7fc48cc29d0655 0x166c2cb882e9237 0x200c2ca8808923b 0xb2c196491d923a)) (q (w 0x18f4123491f8586 0x248636e85cc8c7b 0x248e0cf80050c22 0x16a2101c203040a) (w 0x11a42d5420589c6 0x20c42cd880a924b 0x163c2c88802924f 0xd5a493c9271253))) (q (q (w 0x1644404492b8c92 0x165c405492d8b1a 0x24c6496883d125f 0x24ce3db85991011) (w 0x24cc2cf85970f89 0x90c31483569267 0x173c2e68004926b 0x4cc30d815c8b9b)) (q (w 0xb7c42c85ae8b9f 0x24de19a835490b3 0x24e60c9819504ad 0x24ee17a82f70e5d) (w 0x1e620eac19303a9 0x126249ec79705ee 0xbec2d5493f8272 0x249617d89249283)))) (q (q (q (w 0x13624a1c0df02b9 0x131c25d49458376 0x1cc29149478332 0x149428f494980e2) (w 0x10224a6c1ff1297 0x253e2a6854f0756 0x2546036806f0a45 0xd624a9c88d0489)) (q (w 0x13942d7495585ee 0x2566294851e92af 0x193a440c8810cd5 0x15dc2e145df8bbe) (w 0x177e2ef86b892b7 0x25762bb83350b8d 0x1d4a4afc5290b85 0x16443db496185ee))) (q (q (w 0x163425d49638b26 0x167425d49658b1e 0x244c12149678b32 0x4ec210849e9227) (w 0x25ae21c858a92d3 0xd544b6c8bb05b9 0x3840a682dc92df 0xb242e3414d85f6)) (q (w 0x256e292895a92e3 0x12624b9c5770b8d 0xb442e149758276 0x8d412949778b92) (w 0x7b41294979845e 0x7b401d81d892f7 0x162a4bec25304ae 0x25fe2e485c305a2))))) (q (q (q (q (w 0x1c7a4c0c5770b89 0xb5446982fb02ce 0x261620d84969307 0xf4424b85670b85) (w 0x10924c3c985070a 0xc241b04989886a 0x26362a385389317 0x17224c7c27b04a9)) (q (w 0x264e19a89918a4a 0x90a27bc4f70a95 0xdc424f488d911a 0x15dc2d5499586de) (w 0x266627184d2932f 0x1c82332c6dd0cc9 0x24dc196499b81ce 0x26761a185c6926f))) (q (q (w 0xd0c4cfc5850b8d 0x1eac13287069343 0x269611e82671347 0x1ad24d1c8431345) (w 0xbec3ee49a78cf2 0x26ae20f849e9353 0x16a234fc6d30d3d 0x22de17d84e5116e)) (q (w 0x19aa25ac4b509b1 0xa6a335c5ab10f2 0x7e42824879835a 0xe124d6c54b0a9e) (w 0xe121d7c439075e 0xe124d7c46d08e6 0x1b3c4cb4485890a 0x26c623085aa932f)))) (q (q (q (w 0xa5e14c81a7052d 0xcca14cc4e303f9 0x85412b49b3853a 0x22364468540936b) (w 0x62318c8cd0c61 0x195a389c71d0e26 0x195e1ba80051242 0x35c06980470086)) (q (w 0x62021c11b023a 0xffc1c240478342 0x686155833281a7 0x17223f2c7e5033d) (w 0x10e42e148cd866a 0x1e5c17a87149243 0x12e626384b8936f 0x1af2471c8e30955))) (q (q (w 0xee424d49b98d22 0x26f622e84aa9377 0xb744dfc8bb06b1 0x270e04086f69383) (w 0x17540cf49c58f2e 0x271e15c85590bab 0x27260a888c50885 0x4724e5c0e302a1)) (q (w 0x12ea022c0450606 0xefa181c5970b36 0x1ce24c849700e6 0x12ee16e88cb02a9) (w 0x2736164856d0b15 0xcb245cc8b906a9 0xa342a649cf8272 0x111446b84ae93a3))))))) (q (q (q (q (q (q (w 0x121c240838491af 0x121623f848493a7 0xcaa069c3f901a5 0x12ba4eac2c905a2) (w 0xfbc0a9887590ea 0x21bc2d749d78106 0x245a437c4e508d2 0x25ec12b49d986de)) (q (w 0x276e297851c92f7 0x1502347c9b90d1d 0xfb425649b987da 0x277e1de852293bb) (w 0x278625788f307ad 0xb724f1c29d05b9 0x23140aa49e59196 0x21d40a849e78886))) (q (q (w 0x27ae1f6853c93d3 0x3c4463c8c702a1 0x27be10b81a093db 0x75a4f8c3e7095d) (w 0x19841ba49f383da 0x27d609181508cc3 0x16ba4fbc3010f31 0x1eac27284d310fa)) (q (w 0x39c46b49f98f4e 0x14f434e84d293f7 0x19fa34ec4e507da 0x5ec205467f8d22) (w 0x20c07888f893fb 0x5a41ef86f50e9e 0x190a4ffc4b102f6 0x27fc38a46438caa)))) (q (q (q (w 0x2114440853c9403 0x11845004a0387da 0x4e43a74a0188a6 0x48c50089ed140b) (w 0x139450187a10932 0x16643cb85250f56 0x1e7c1c5858d0f5e 0xa341b04a078b2e)) (q (w 0xecc2948a069413 0x26162ca87a7130a 0xe14503c3cf092d 0x26163d2879d130a) (w 0xe2c29e89a70881 0x11024d3c90f07da 0x3c40a84a0b8716 0x283e1e884b0941b))) (q (q (w 0x134a508c41b0709 0x14ac5084a1389ca 0x196e32d8374942b 0x13943cf8525134d) (w 0x269e3d387af0f56 0x24f417d817d0e29 0x5ec4214a178f2e 0x1c540be879906b2)) (q (w 0x1b5450b85af08c2 0x14f435c86bb0c9e 0x269c3d084b107be 0x139429783850866) (w 0x14943ce87a50f56 0x16543d389850822 0x1ebc2cb879f0b32 0x1e944c28a150b1a))))) (q (q (q (q (w 0x15fc2e146b98f3a 0x269e1dc8496930b 0x285622280e30e29 0x149a32fc65f06e9) (w 0x21b42d34a19844a 0x1aec30581529437 0x20c1ed866f8cde 0x23d647a84ae943b)) (q (w 0x127a50fc3570f31 0x38c46b4a21827a 0x289607882dc9447 0x289e3d38a130f55) (w 0x28a62d7886506a9 0xcb2515c5810b85 0x1ae42e143418682 0x28be4d38384945b))) (q (q (w 0x19b4518c38b07ad 0x285c2d486d10da6 0x15dc21c84b107be 0x28bc3d387ab09ca) (w 0x1e7c2cc879d0f4a 0x14741d9858d0f5e 0x1ae42cb8a2d0aca 0x280433583d6945f)) (q (w 0x26b41ef838b142e 0x1e5c3d387a5145e 0x16343d7879f0b32 0x159428e83b30aee) (w 0x19ae35c8597145a 0x19b4500c38b1089 0x15dc43986d10da6 0x16041c246d18766)))) (q (q (q (w 0x1b443d589ad079a 0x147433587a1121e 0x1e743d28a2d0aca 0x1ebc3cf87a70d72) (w 0x19ae2ca85970b1a 0x1102368c17d108d 0x48c1994a2d9192 0x28ce18088b8945f)) (q (w 0xd6251ac08302a5 0x20c37a4a3785ea 0x251e1b989469473 0x12e2468c0c311a1) (w 0x13342c544b98332 0x12f60cc84bc8b17 0xaba1b6c36d0729 0x65410c42af832e))) (q (q (w 0xe561b884248433 0x14e20ecc19303b1 0xdbc1df44258996 0x140e2648502877f) (w 0x1412283c4c90a0d 0xd3c4d145058992 0x24560c989148a73 0x26221d7c4cd075d)) (q (w 0x13344b5498986e2 0x25960cc896492d7 0x27324b3c19912cd 0x66418149a3899a) (w 0x13c626084f08607 0xe3a2bec4c50af9 0xd9c1db438f86ca 0x81e0c68206876f)))))) (q (q (q (q (q (w 0x13d2279c4c109e5 0x63c15044f58982 0x6fe0c581be8543 0x70a20bc369082d) (w 0x62c0e041c38316 0x6460c884b68383 0x26d225bc4cb1319 0xd0c453498d8132)) (q (w 0x260e4c1880a914f 0x271a49cc93912f9 0x634101497d898a 0x26d622e89fa8407) (w 0x122ebc5d70009 0x174400245d98bb2 0x162e980048ba3 0x67a033c5eb00cd))) (q (q (w 0x184c0cf45d38c22 0x184630a819e8bd7 0x67a309c617033d 0x18e4160419f8c32) (w 0x185632c83748583 0x16fa1bac65d06e9 0x1b8c2df46178dc2 0x18e637285be8c33)) (q (w 0x16fa32cc6e70b7d 0x1ba430145bf8db6 0x19e37480668c07 0xb022fdc6d30bf5) (w 0x1aec2f642c18da6 0x17f634885fc8bdb 0x17fa2f8c6550be1 0x1b7434a45ff8caa)))) (q (q (q (w 0x197636e86628cab 0x189230ec6dd0c39 0x1b742df46258dba 0x198e36f86c48b7f) (w 0x17aa2e8c6df0ba1 0x1b7c30a45eb8dbe 0x1a4636686968c2b 0x1842002c6cd0009)) (q (w 0x1b3432d46118d9a 0x184e35986128cb7 0x179a1bac6b306e9 0x1a1c33345e78d0e) (w 0x19d634386748ccf 0x197a2ebc6870bad 0x191c2f4465f8d0e 0x17de32385f68bd3))) (q (q (w 0x188a2fcc6470bf1 0x191c31b46238c8e 0x176632385d88c6f 0x620c9c1930031) (w 0x66400c41a5834a 0x6560ca80188333 0x620cbc1970031 0x1ddc00c41a38346)) (q (w 0x1a1e3a680188c8f 0x6234ac7850031 0x1e3400c46978f22 0x1aee3ca80188d67) (w 0x62362c7890031 0x2c0d840198de6 0x4600881b08017 0x6c200ac0150361))))) (q (q (q (q (w 0xdac0c841b18ef2 0xdcc25c4191897e 0x12f626384bc897f 0x259a366c37312c9) (w 0x10d44d146d386e6 0xc0e1b983028db7 0x191a0ccc3730331 0x1f9c0d8464786c6)) (q (w 0x12de1e884b68363 0x1a52343c7570d0d 0x1fdc34b46958fd6 0x1ace3f986b28d2f) (w 0x1b1235dc7fb0d75 0x1bf400c46c58fde 0x1b760c7897c8033 0x1e943ce8a110cd5))) (q (q (w 0x117c22b865e8dbf 0x1b8e51688728dc3 0x15bc372c3b90a39 0x19ae33586b90dbe) (w 0x1ca1a8c3510b51 0x1e743d283850836 0x2c0cb466b8cd6 0x13ac3f246b98022)) (q (w 0x1c410c44e989d2 0x1b9e117821889d7 0x33c374c333065a 0x177c2a046f3801e) (w 0x23fa3a6c3570dfb 0x175c31a47778106 0x16ac46484428c6b 0x1e164ce87988ef3)))) (q (q (q (w 0x1a0432182dd05ea 0xaac3cb80e70886 0x1b840cf4789853a 0x1e4629989ac8f1b) (w 0x1e943ce83cd130d 0x1bd407887768f2b 0xe2c0b4817b0e9e 0x1e5425884530922)) (q (w 0x1e5c3cf866b0702 0x1e9c2cc85970b1a 0x1dde33783dc8cd7 0x1e562e382390849) (w 0x1762096c12d0659 0x1f960aa80ef01d6 0xf623f3c3011451 0x23261ef84051472))) (q (q (w 0x8624b2c90d0a81 0x21942d7496780da 0x138c4bec35910cb 0x261e2a7854b04b2) (w 0x4400a800b0ed9 0x271e1f885409347 0xfc4337c66f07b1 0xd0c2e449cd8106)) (q (w 0x19ae2ca866a93f7 0xfc41ec850d0a81 0x243432488f10106 0xcd445c4a118c9e) (w 0x1262516c5c90aee 0x110c0918a398822 0x28f607189c89477 0x1de20a6c29d0299)))))))) (q (q (q (q (q (q (q (w 0x22041eb477981ce 0x149428e4a3f8a7a 0x290e21a85c69483 0x14f2522c0e70885) (w 0x19f448685c30a4a 0x291e272838b0882 0x1de2524c0370325 0xcd41ad477985f6)) (q (w 0x197c355435b90ba 0x118407189e68d57 0xd544ae85aa93cf 0x2174526c6cf1497) (w 0x13c2527c6810cf2 0x17ae2f586a98d52 0x236a528c0e10f2d 0x1c5246dc38b0106))) (q (q (w 0x16a24fec46113fa 0x177443182dd0ab2 0x1e5c07081510c12 0x1c543d3859f09ca) (w 0x102c0b6817b0e9e 0x12c43d5866b0f5a 0x48c2cd859f142e 0x1e941c284190932)) (q (w 0x155c43d4a538f3a 0x21ee4e58a3d0c12 0x104452aca4f0885 0xc0443d81230932) (w 0x1d3c3cc871501c6 0x102c0b6817f02f6 0x1e7c4fe866b0f5a 0x27f63d784b114a6)))) (q (q (q (w 0x294e16e855b0b55 0x218c2ce8797142e 0x279c30487a70bba 0x38c04189cb11b6) (w 0x5bc38a874f08c2 0x118451948db82fa 0x22c44644a338e2a 0x101437a8a350c16)) (q (w 0x1d3c0b48a329193 0x170c19a85771192 0x236c3cc85290b92 0x126403983b30246) (w 0x19ac3d6879d092e 0x236e25884050dea 0x1c543a7808313cd 0x1ea2519c17d02de))) (q (q (w 0x170c2948a578b7a 0x1e941c288db086a 0x236e33587ad0f3a 0xecc09188c91409) (w 0x1e7c20c84970932 0xe144fe84b111b6 0x23263d7879d0f4a 0x48c180887b1409)) (q (w 0x1c5422984990f0a 0x10cc24084390f3e 0x1e941c288c908da 0x19ac3d687af0f3a) (w 0x232614a83608f0b 0x16143cac7950b85 0x27f6091849891b7 0xecc502c1230935))))) (q (q (q (q (w 0x296e2c285c294b3 0x297620883b3092d 0x25bc1aa85610ca5 0x171c3cc8335136e) (w 0x1c5407385851342 0x1e9c23f838b13fe 0x1e7c2c987970b1e 0x1e1433587ad0b22)) (q (w 0x194e3ce87a5070a 0x150a3c2c52d0a99 0x17222efc3590bbe 0xb442c549b785a2) (w 0x48c14e832c94bf 0x170c52f85c894c3 0x268e3d289a294bf 0xa41c74a63846a))) (q (q (w 0x299604586568053 0x19ca533c2350b91 0x297a534c35510ba 0x18543544a6b9242) (w 0x153c1d5854c8d53 0xf6401483d694db 0x111401283dc8053 0xf0c1eb4a6f871a)) (q (w 0x942ec4a71878e 0x19dc1ed83d700c2 0x110422280bb082e 0x2ee1e783be804b) (w 0x129632d86850949 0xeda32dc52b0dc9 0x1861ed83d700c2 0x14f42a183c91431)))) (q (q (q (w 0xc9c24c467789ca 0x297c2e4851f086a 0x1eac342c52912be 0x1e6c3d185090cee) (w 0x1b9626789470f5e 0x12aa356c5db0d59 0x172250cc355115e 0x21c2ec4a73864e)) (q (w 0xe24307866102a6 0x27a44f0869301d6 0x1284251801b095e 0x4ec39a874f0eda) (w 0xef4091812f0272 0x1e8c24b84990766 0x126a53ac76b0f36 0x29e609e8a77877a))) (q (q (w 0x218c220855710e5 0x29ee344868b0cf2 0xa244d1858914bd 0xb242c54a7d89f2) (w 0x228453e854e94ff 0x1eac37a852912be 0x29f61ef83ed07de 0x1fc540c3b307b1)) (q (w 0x2a0e09c815d0936 0x2a1606f80f10e9e 0x126409c89f50e9d 0x19e454284430822) (w 0x1a4c344860f11e2 0x2a1e2bb899c950b 0x110a542ca85095d 0x29f45424a898aae)))))) (q (q (q (q (q (w 0x243c3cf859d0f2e 0x29f63d685bd0f52 0x14a44d6837d14bd 0x1e941ef83ed0f56) (w 0x291c2bb86e2950b 0x29ec2548a750822 0x243c3d786850f56 0x1e7c3d3838b128e)) (q (w 0x16f43d48a7d150a 0x1b9c19946e38f5a 0x291e30781508dcf 0x1b9a53ac3250b8d) (w 0xf3c2e185c90ada 0xcba373c3bf092a 0x15b41964a7b8686 0x1d41df4a7d8b8e))) (q (q (w 0x2a2e2ca86e2950b 0x170a546c5650a3d 0x13fc5314a8f8a4a 0x22842e48a6d0b06) (w 0xfb43d5852912be 0x27b43cb4a6387be 0x48c09c874f0b32 0x2a2c3d3838b0932)) (q (w 0x2a463cf890f0dc6 0x94220842910e5 0x1a2c478867910c6 0xe2c1f684a90d12) (w 0x2a4e097832c8953 0xecc36f8a6307ad 0x1b7e1c5849b1376 0x222e294888b12bd)))) (q (q (q (w 0x29c434c866700c1 0x289c1f684a90322 0x1b7c24a888b0f56 0x154c3b5879b0f52) (w 0x110433e86a11162 0x12a63d3838b0822 0xd0c3cc893d06a9 0x1d40d0832f066a)) (q (w 0x1a0442e849b0dce 0x1a6604386568ccf 0x54c53884a107ce 0x27d407584ab095e) (w 0x1db439a874f0036 0x48c09e812f0272 0x1e8c25485090cce 0x183c211876b0f36))) (q (q (w 0x1a2c33e88b10d02 0xe2c20884410cf6 0x2a4437187af0f4e 0x12a63cf8a8b121e) (w 0x199e3d283030d09 0x11c42cf8a510e29 0x27a41c380df08a2 0xecc1dc874f13c2)) (q (w 0x126424b81230272 0x12ba342c7a50f3a 0x1b7e29e86bd115a 0x13941f68a5f0a4a) (w 0x166c3d787ab0f4e 0x1eac1f686850832 0x1eb42de87a90cce 0x1b9425646858952))))) (q (q (q (q (w 0x22c4478868d0d6a 0x404228838707ae 0x4ec1d987a70eda 0xfb424c84970b36) (w 0x1b8e53c86670f56 0xcbc372c2c5055d 0x1464445c3330dcf 0x195a49ec49b121f)) (q (w 0x12b40a980870946 0x4bc4fa873501d2 0x2a0c3a7893d0246 0x23c4456859f0f2e) (w 0x1afc35a86bd0c1e 0x1e6c3d185250a7a 0x1db400d83ed0ed6 0x1eb42de87a914f2))) (q (q (w 0x166c3d384e514be 0x108420c876d0202 0x118c23487150dc6 0x1eac342845308ca) (w 0x16f43d48a790cce 0x199e25487af0f5a 0x199a342c3250b91 0x2282254c4a90b2e)) (q (w 0x278a1d4c3a9075a 0x33c1ca46678c86 0xee44d386e38936 0x121c50a476d8702) (w 0x1044220493d88a6 0x1bce06886f293c7 0xe2c2224a15872a 0x29462ca87a6944f)))) (q (q (q (w 0x12c41ff83f90ca5 0x297c2978a5694c7 0x1e8432983810f5a 0x48c51a4a838952) (w 0xb240b4832d0e9e 0xc042e387150b16 0x183c1ab8359066a 0x210c2a086bf10ba)) (q (w 0x12a43d087af0f32 0x14644ea4a8b8dea 0x10442e384970b16 0x1ea45458a330686) (w 0xf7c20086f50b7a 0x1eb453184b10f56 0x1e8452f85250f5e 0x2a46541837d0952))) (q (q (w 0x33c54ac3bf0935 0x2a5e0398395001e 0x28ee0718a3b10f5 0x5b437a83f11515) (w 0xc045278a3b0e9e 0xdf452f85250f32 0x1e8454184870e2a 0x1ebc54884530952)) (q (w 0x146424b4a3b8f5a 0x162c20889d51523 0xd0c37a85c71466 0x14a43d58a3b02fe) (w 0x1e843ce8a5f152e 0xdf41bd87af0952 0x232251dc79f1506 0x171c2c581a9059a))))))) (q (q (q (q (q (q (w 0x16f43d483430a62 0x1eb452f85251516 0x298c3d583df06fa 0x28ec23984b10802) (w 0x232625487a11506 0x9bc07380e5037d 0xd6422284d70c46 0x217433c884b0d36)) (q (w 0x27e436c86cf0322 0x1e9c27283010b5e 0xd52072c4610f56 0x15b43c441bf92ba) (w 0x2a1419946238822 0x1e2609c869b8936 0x1d3c51e81230d35 0x1cc20886230f12))) (q (q (w 0x121c1d4879f0e2a 0x1e74531845308e6 0x1e84464866b06f6 0x3943cc469b8952) (w 0x3960b4816f0e2a 0x23c438a86b50da1 0x20c47c83db01c6 0x1e9c1c580e50e9e)) (q (w 0x154c3d785090b2a 0x1bd41ef869b0f56 0x1e84464866b0802 0x118431140e58952) (w 0x1cc0b487890e2a 0x188e3ce866b06f6 0x28441ac8599142d 0x1e6442186230e9e)))) (q (q (q (w 0x1ea403984111466 0x12c420086f501ca 0x19ac1bd87af0f3a 0x1eac25487a11192) (w 0x165c3cf40e58d36 0x1502072c8c901ca 0x218c48685ab12b6 0xc041ac864d0c9e)) (q (w 0x1bd43cc884307e2 0x27da311c16d02de 0x1b3c37a85af02fe 0x24f447f86790106) (w 0x1d3c07184e50716 0x1a6c3d584530c46 0x1c54239879f0f5e 0x232433580e5090e))) (q (q (w 0x232452884a90f42 0x12a6043892281cb 0x287a311c2ed06a9 0x13ec53689d104b2) (w 0xee411783851346 0x147c2c28587066a 0x14a44af85c90a3a 0x1df2335c7a50f3a)) (q (w 0x2282030c0610cca 0xf7c1f687ab09f6 0x1a6e35584f289f7 0x257a368c5330b85) (w 0x1eac1c28789886a 0x1e943ce83ed09f6 0x23c4518879e89f7 0x1e9c33586490b22))))) (q (q (q (q (w 0x292464c0e50b1e 0x5741ab807f028e 0x1e6439a86f51086 0x59c0af816501be) (w 0x1a3438a8447095a 0x117442e85f10cf6 0x2784339866d1162 0x104446487ab1402)) (q (w 0x126427d849b0766 0x163c3d3838b1376 0x4e42c8879f01ca 0x1ea4072858f128e) (w 0x1e843d6874f0b7a 0x10540758446828f 0xf9c1f0869889f7 0x11041eb83dd0826))) (q (q (w 0x1a661c58a6f09f6 0x11be23c846f0709 0x122c241c4830709 0x11540438a648e6b) (w 0xe2c27d869907ba 0xeda27dc3e107ce 0x14ac2a546998cd2 0x1b8e37184969193)) (q (w 0x19fc33884fb07ad 0xee44ed44fb8716 0x14c41a385c891ff 0x256e1a285c6927b) (w 0x163c072495d8b0e 0x19441d984fa93b7 0x1e8c294866b0a3a 0x13ee072876b0f36)))) (q (q (q (w 0xc3c38a89b50f2d 0x1f4058430f8636 0x7e42e384070692 0x111a203c5b10a02) (w 0x183c33d89f51472 0xecc50086730cda 0x101c2dd85850dc6 0x117437a871500aa)) (q (w 0x23e446b807f0106 0x29e447f879701e2 0xfb4187814b0b26 0x1eb44a384fb0f56) (w 0x1e7c4ed87a70716 0x1ea449e895d1346 0xaba187c0e50f42 0x101e195832f019a))) (q (q (w 0x16f40728591061d 0x120a187c1470f5a 0x288c38a848b11fe 0xe2c27d87ab07da) (w 0x1e7c4ed87a7128e 0x3943d687a50f3a 0xc3c072859108a6 0x1e840a385bd0f52)) (q (w 0xecc37141478f5a 0xe2c32983d706fa 0x1d3a187c79f0eda 0x126409181391396) (w 0x19ec07384470822 0x19cc33687150c1e 0x1e5c187838b13fe 0x1e7c2c785930f4e)))))) (q (q (q (q (q (w 0x12c41ef85bd0f52 0x16440a380e50f5a 0x1db452b430f81ca 0x51c187848508ea) (w 0x1eb407287a50f3a 0xc3e1d98a40828f 0x2322241c0d31141 0x8e42e3448b81a6)) (q (w 0x194e070815089f7 0x51a335c139065d 0xd82072c0e50b1a 0x11745224147867e) (w 0x1d3e46d83848deb 0x1f923b5ca5b0709 0x15023d0c153024e 0x14bc52f47a38d1e))) (q (q (w 0x248424647a5870a 0x172a246c5290752 0x19e422047a78db6 0x1eae43684aa8f53) (w 0x1f96135826f0bb5 0x5522adc55b05b9 0x33424c486d81e2 0x236e1e7854a9193)) (q (w 0x14a41d489210709 0x268e27c89d091f3 0x12624dac2ad0665 0x171c2ba89d1864a) (w 0x12ba4edc5810836 0x107424c49f588b6 0x27e650d84ae93ef 0x27fe1c0853314bd)))) (q (q (q (w 0x150a508c3810849 0xfdc4498a178d1e 0x287e23a86e29437 0x171a511c0e10975) (w 0x190c16f4a318b06 0x28ee06883949467 0x152a520c3cd0dc5 0x16e629985c30b72)) (q (w 0x1e8e1fb87a31125 0x26e250bca17095d 0x32c0c94a45921a 0x8441974a518076) (w 0x298e18087c694af 0xcca532c23d013d 0x23c41ed4a838426 0x2a2e10b8332950b))) (q (q (w 0x286623483011431 0x174a54cc6290485 0x67a54dc25b04c2 0x127a130c25b04c2) (w 0xb141994a9d8272 0x1dc2550c32f153f 0x2a8e3de80150022 0xcba552c3ef0ded)) (q (w 0x2c5514aa7825e 0x2aa61a485c89547 0x94a555c09504a9 0x84c1974aad8506) (w 0x4cc07a815c955f 0x2ace16285c69563 0x2ad624d80cf092d 0x168247ec0e311f9))))) (q (q (q (q (w 0x1dc255bc4b90aea 0x2aee09a8ab98262 0x124a479c8f307b1 0x1262247c48f06fa) (w 0x124e097834914fa 0xcb2551c7bd1545 0x166c46a4abd855a 0x258c3e34abf8b1e)) (q (w 0x25f2560c46908ba 0x135a4bec26709ca 0x172243ec5af10fa 0x2b1611a8ac3846e) (w 0xcaa563c1c904a1 0x2a92564c32f019a 0x162a552c797012e 0x15f2565c567086a))) (q (q (w 0xaba364c2b90d92 0x9dc4834acd8592 0x1ad42a14acf834e 0x18c6318824495a3) (w 0x65a45ec8bd06b1 0x8744914ad38192 0x2b5e108888a95ab 0x2b660ca819304ad)) (q (w 0xaba45ec2f51179 0x2b6e1978333067a 0x2b7638f81070e25 0x248e0de81b71245) (w 0x90417081ff1365 0x2b7e31285d29367 0x90251bc267146d 0xa1c0a346298c52)))) (q (q (q (w 0x192431d82da95c3 0x2b96133893495c7 0x2b9e09980cb02b9 0x2ba6003800f0225) (w 0x1262575c1bb1021 0x1262576c3850836 0x6cc1204a439486 0x2bc629b85c895df)) (q (w 0x2bce28f83cf0a45 0x244a57ac3f11439 0x234378491384ce 0xe2c1ed4af7810a) (w 0x2bee1f8854295f3 0x1ee236fc3ed0dbd 0xfc43804aeb95d6 0x23ce47984ae95fb))) (q (q (w 0xe2c47e4aff87da 0x2c0e07884429603 0x2c163df8b010e2d 0x147a583c0e11201) (w 0x3c425d452d8a5a 0x1d4c5348a009613 0x29a63ac87650ec2 0xf72585c3ed07b1)) (q (w 0x1d4a586c82d0716 0x15742694b0f811a 0x19e4425855d8882 0x9fc3ed4b118716) (w 0x2c34b4b138e12 0x27ea58ac8270022 0x9cc0054b178a4a 0x9cc58a4b1984f2))))))))) (q (q (q (q (q (q (q (q (w 0x9cc35c4b1b84f2 0x4e41994b1d84f2 0x6540c98250963f 0x2c860d880110016) (w 0x94c128806b1491 0x2c82591cac91493 0x2c8c1974b21802a 0x2c961c587609647)) (q (w 0x1d7c00580110d0d 0x1dd2593c75f002a 0x8440058b29802a 0x2ca2595c7d30412) (w 0x2ca63e9800b0022 0x692596c09b0ee9 0x2cb2597c0990136 0x1eac2d54b2d8132))) (q (q (w 0x2cc622d87cc8f57 0xcaa599c0d1093d 0x1b4c171851f0472 0xe2c3e64b35841e) (w 0x16542cb8b378faa 0x2cee165832a9673 0x2cf60fa81ef04a1 0x126259fc347080d)) (q (w 0x13ec2e14b4181a2 0x5725a1c6db09f7 0xe2c3d44b45813e 0x2b3e29a8ace8f53) (w 0x82c5a3c5310a3d 0x8244bc832e8417 0x2cee1618b3a9693 0x10225a5c3ed095d)))) (q (q (q (w 0xfc44374b4d8702 0x2d460698550969f 0x15325a9c8f107b1 0x26c0ae4b558a52) (w 0x12625acc10b16af 0x2d640ca8b5b8842 0x2d761088139132a 0x2d7e18983170015)) (q (w 0x5725b0c3cf135d 0xabc1964b638072 0x2d9e5698b4496cb 0x2d925b1c10b16c5) (w 0xabc1994b65923e 0x2dae2bf85c496d3 0x171a5b6c38b0f7d 0xd141954b6f859a))) (q (q (w 0x2dce0f7825496e3 0x2ada5bac2130a45 0x165425c4ab78b2a 0x33c56485750426) (w 0x1e8a067c017157a 0x71c55544b988d2 0x71c04a824e9557 0x10041c24abd84f6)) (q (w 0xec12a4b7787f6 0x840244b79806a 0x179c0cf40218746 0x294053821f0042) (w 0x179e1be8b4c843f 0x1036206837b081d 0x99c207c4e50a7d 0xa241478b26969b))))) (q (q (q (q (w 0x110446783d696f7 0x2a9e1a48aa6919f 0x15025bec34306c1 0x2e061ab8b7f9326) (w 0xf6c1d180230091 0x8e1f780a7095e 0x26de29489b712bd 0x2e0e2c383450b89)) (q (w 0x1d8c2c685bd0ecd 0x2e1e5c18529170b 0x22843b1c5bd0ec5 0x13f45aa8b849713) (w 0x2e2e06984b0970b 0x61a5c4cb890ecd 0x2e2c5c485471552 0xa340fa85bb0b0a))) (q (q (w 0x1d7c3ab8b8516f6 0x1d8a5c2c58d09fa 0x1d9c5c285b312be 0xa345be4b858b1a) (w 0x1d8e3b187669713 0x2e165c38b85164d 0x170a5c3c5290b89 0x100c1c24b8d8a8a)) (q (w 0x2e460978498971f 0x9121d6c3ad0a0d 0x11843bc45079166 0x1c5c2cf871e8ef3) (w 0x1f1c23087169727 0x1c4c23086ba972b 0x116c2308720972f 0x1cbc22e88189733)))) (q (q (q (w 0x11a438f4b9b9732 0xe2c26b4b9d8ffa 0xdf41c0840a973f 0x202a5d1c4b11743) (w 0x22a25d2cb9b173a 0x11743944ba78b3e 0x117440b4ba99026 0x1b41284bab8e5a)) (q (w 0x2ebe1ef84b0975b 0x164c2cf8b310fb9 0x1da422d87589663 0x9525d8c5930b3e) (w 0x101457b4bad975a 0x2ed62ca87669767 0x7ce0fc81f304a9 0x225c09a8131174d))) (q (q (w 0x2ee604c8902976f 0xcb4197821115a5 0xd941c4869a9777 0x84c4ea469b8982) (w 0x2efe1f687c2977b 0x5525e0c06900f9 0x2340a94bc3811a 0x3d407c8770978b)) (q (w 0x12f61b984bc81eb 0x1b4a366c4c70d99 0x131c18146d3898e 0x12de11b84b68607) (w 0x2afa528c37114a1 0x2e645ce4abf8b3a 0x860f080209733 0x1ae207ac0fb01e9)))))) (q (q (q (q (q (w 0x156436440fb802a 0x1ae60d78ace83c3 0x1ca0d7c1af1669 0xe2c34d46c9916a) (w 0x248e0c589228d37 0x2a5a274c4c109d1 0x11fc50f4a97916a 0x4440048114943f)) (q (w 0x3ee0d880fa8223 0x2b5a067c2ad019d 0x8cc2124115801e 0x5ac0bc8110959f) (w 0xfbc04283da8223 0xc840a34ad78716 0x29fe2b48a7e828f 0xd824a1c07f1285))) (q (q (w 0xc141b04b358642 0x15325e3cb21173b 0x2d9a5e4c4c90996 0x16740eb4bcb801e) (w 0xecc5854bcd8352 0xe2c1f683da979f 0x1d6c0bf86f097a3 0x17125e9c3ed07e2)) (q (w 0x1ab4279435d86ba 0x1ad44258a1289e7 0x20bc272883c8d5b 0x2f5e00a8ad897ab) (w 0x2c00880150d75 0xf3446d4bd99052 0xf4e1e9807c91b7 0x24245edc4eb0659)))) (q (q (q (w 0x27ea5eec33d035a 0xa344c54bdf8a52 0x2f8629a85c89317 0x220e57d8883014d) (w 0x2c00880150331 0xa8c07d44c7898e 0x2f9600a819297c7 0xd825f3c3f10e11)) (q (w 0x92619e89090492 0xd82322c6130c89 0x1eda5f4c31704f2 0x13942d44beb972a) (w 0x4ec599832c97db 0x2fbe1098b229667 0x2fc609381250bb1 0x95a5f9c12f0935))) (q (q (w 0xa2c5f14bf5812a 0xaac1954bf7850a 0x1724508858a97f3 0x22b45a54a118b8e) (w 0x2ff60e7825697f7 0x221a5ffc3c30cbd 0x2b0c5084c0192a2 0x300e13486f09587)) (q (w 0x92602c13b1491 0x39c42c40258716 0x131a42cc2fb08c2 0xcb2603cb3b167a) (w 0x42c56e4c09868a 0x18b41a94add887a 0x4400a87129817 0x3036392800b0e4a))))) (q (q (q (q (w 0x54008800b0d89 0x8245644c0f903e 0x5400581949823 0x30560e382509827) (w 0x6544ac85bd181d 0x54008800b162a 0x15fc2c384c70362 0xa1c50485c7099a)) (q (w 0x52504c34306c2 0x1aac27a4c179186 0x1aae1a1832a89eb 0x5400581b1032a) (w 0x14d460cc01101f6 0x282418b83130996 0x306c1ae854c9837 0xd7650485b70b6a))) (q (q (w 0x1c7a2dac3430b89 0x1e022dbc0f101c2 0x282600880150016 0x16dc38b80e30f6d) (w 0x203e4078a089837 0x2c52470c8e10485 0x6ec4824a09802a 0x90c45983d8962b)) (q (w 0x1f1c0dd8830983b 0x308604683dc983f 0x3c416f4c238716 0x309e07888be984b) (w 0x16a42aac55509a9 0x2d1e1078b469853 0x1d6a615c38b0eed 0x7fc1204c2d811a)))) (q (q (q (w 0x30c61338356985f 0x2412619c2f506a9 0x2044804c35811a 0x18dc3654c3784ca) (w 0x269442187d88c6f 0xbd44b68a368d97 0x25b604b8aac9087 0x54a556c1c704a9)) (q (w 0x2043ac4c398102 0x30f61098aa69877 0x81a61fc6770959 0x9ec319405f80be) (w 0x17c1224c4184ea 0x11944f8405f8482 0xbe417885da93e3 0x310e046875885f3))) (q (q (w 0x25d2522ca450c9d 0xf242934c458846 0x240e04889028a4f 0x127a623c64305b5) (w 0x312621185750a36 0x312e13e82770c65 0x14ac626c3b90a41 0x12ce259894a8a57)) (q (w 0x18ca627c27115f5 0x6cc1274c51862a 0x31562c688d298a7 0x2d5262bc0ed0b99) (w 0x28c43194c5989f2 0x31764c8854098b7 0x28d262fc64f121a 0x19246194c618c0a))))))) (q (q (q (q (q (q (w 0x13f42dd4c638c0a 0x15dc4af4c658636 0x31a61fb854098cf 0x2732635c57f0b8d) (w 0xfb44374c6d8766 0x31c62bb8bec98df 0x12b4349860f1469 0x816431820498e7)) (q (w 0x1bfa62bc0e918ad 0x1b1c2be4c7582d6 0x31de046879e8d8f 0x153a63cc5810b8d) (w 0x306c3ac4c7b8a52 0x31fe22984b098fb 0x11aa640c8910485 0x1482235c6150d06))) (q (q (w 0x2e3a341c22d046e 0xb2c2e24b8f87fa 0x3dc4544c83859a 0xd641f68c5e990b) (w 0x322604283d8990f 0x15f227bc40309ed 0x10be2d485af085e 0x1542645c0850dfd)) (q (w 0xff43b54c8d8806 0x323e27f838487fb 0xd462728351081d 0x1a0a648c43500e5) (w 0x214121468380de 0xbdc1aa4c9384ca 0x18d631a82a0992b 0x255264bc86d0f61)))) (q (q (q (w 0x21dc257495584ca 0x326603f88a490ef 0xb7264dc8cb1849 0x18040944a6194c2) (w 0x2344804005800a 0x1806046886c8253 0x22460aa8891048d 0x2c264ec233065d)) (q (w 0x2044824c9f87be 0x328e42681529943 0x32961b28369088d 0x392653c21301c9) (w 0x1fc0d9823f04aa 0x2f431a4ca984b2 0x20c3824635831e 0x32b6640886c9957))) (q (q (w 0xd62657ca4901c9 0x1272136c2f304da 0x1a241d9867913c6 0x2832658c4af13c2) (w 0xcea659c0f113ca 0x204452433b8c8a 0x32d617782608c8b 0x2fd265bc4530241)) (q (w 0xf9c46b4bf58426 0x19121f3c38908b2 0xfb4383464584ca 0x84c5174cb987de) (w 0xbd4073896e945f 0x82413a82529977 0x32fe0468750997b 0x298e49d8a630e2d))))) (q (q (q (q (w 0x24ee49d89a90e31 0x10f460d80e70e1d 0x14b6107852c9353 0x304a660c0e31785) (w 0x482609c1b10022 0x3ea661c0550636 0x18d2662c289051e 0x8645644cc78572)) (q (w 0xcaa664c2af001e 0x29141ab4bdb97b6 0x16f441c4a4584ce 0x2822666c8331997) (w 0xd1c64e4a09904e 0x333e0428708993b 0x334613280851269 0x1bda669c34717c1))) (q (q (w 0x86266ac70b05ee 0x327424e80750a32 0x171c19685c90db6 0x32765538349025e) (w 0x1f124b2c9650c15 0x146405d4cd78b7a 0x26e266cc0750177 0x16f43624cdb84ce)) (q (w 0x16f44194cdd8d2e 0x33862de87da99bf 0x1f62671c5bd0fad 0x16f440f4ce587da) (w 0x20bc2de882a903f 0x27aa674c38b19cf 0x2c3a347c9dd0d1e 0x10ec06e4ceb84ce)))) (q (q (q (w 0x10ec46840c18182 0xf2428683b699db 0x33be66d8b0b13ba 0x33c625184a10cc1) (w 0x2022679c33706a9 0x16f44024cf58b7a 0x6ec2838af899ef 0x33e605f86dc8a0f)) (q (w 0x20e267dc8f115ad 0x79c2e94cfd8a52 0x22ec6124cff8b9a 0x445f18c089a03) (w 0x335e66b87c09a07 0xb8265accb506a9 0x2574157463d8c7a 0x341e48d88989a0b))) (q (q (w 0x9647886790049 0x16ba5cfc1bb173d 0x2a6a684c2f708b6 0x5435946558caa) (w 0xb8200ac0110016 0x195a54dc32b053a 0x33843eb46578826 0x342e1168c1299c3)) (q (w 0x237c508828d01f5 0x33dc4044d0d8686 0x204c2de88169a1f 0x344e1a68be09a23) (w 0xa52601cc030ec9 0x8a68ac1a9035a 0x223268bccf10bd2 0x12ba446c1ff0a4a)))))) (q (q (q (q (q (w 0x19cc1ec48e191c2 0xdbc1de80469a33 0x1da422d8a1a9a37 0x300c3b286f10eb2) (w 0xd8414881829a3b 0x5641180149a3f 0x21d666083ed10e9 0x23f4690c38b1059)) (q (w 0xcaa43ac08d10ea 0x304c3554d239826 0x1f52692c8df17c6 0x30e43ac4d2789ca) (w 0xfb442d4d298dfe 0x216e25384ab095a 0x34ae57b8cb910ed 0x2c0243ac45d10e9))) (q (q (w 0xc1468f4d2d811a 0xcac1968c13025e 0xd0c46f8d1317c6 0x347c2ce88749a3f) (w 0x2f7243ac4a7022e 0x2f8c1958c13136e 0x347e1a188df1a26 0x2e441968a431475)) (q (w 0xa346954a3b825e 0x21d41848b7d0516 0x20e243ac45d01c6 0xfbc3844d2b87da) (w 0x2bfe0468afe9a5f 0x202a698c3cf0935 0x21da699c59f0b26 0x2f7243bc08d07da)))) (q (q (q (w 0xfbc5a94bdd8546 0x10d424c4d358d12 0x34e610b85229a6f 0x2f9269dc4691a65) (w 0x2f9600881b10016 0x347c5c4c3091711 0x1b2269ec23d1a3f 0x162c29b8d3f886a)) (q (w 0x17226a0c5c70b92 0x1b7a1a6c34d0a62 0x343c2728aff061e 0x167c6998803100e) (w 0x21d469d859d128e 0x1d9243ac5991a7a 0x2c443444aff87da 0x1d64588c3ed095e))) (q (q (w 0x164c3b484e50b3e 0x166468f87650ece 0x21d42ce8761047a 0xa5243ac8751762) (w 0x9a42a14bb1846e 0x90a68fc4e507ee 0x9a450d4d3395ee 0x227644e82429a77)) (q (w 0x2f7267dccfb0d11 0x2f8c3558c13136e 0x34f61a188df15c2 0x8f469e8bb10b91) (w 0x20ea6a1c34316fa 0x54a6a2c70b18d2 0x351e53d812315ee 0x178c307824303fe))))) (q (q (q (q (w 0x1c2c6a280810d7e 0x201a6a2cb7d04b2 0x3526257854108b6 0x181465c890d0d12) (w 0x2df412c8d470c16 0x22b435a8d489a8f 0x2bdc121862f10d6 0x35146a381ff1972)) (q (w 0x167c2c985c90a4a 0x2df412c8d43051a 0x23444e4d438686 0xcb46a2c1ff0246) (w 0x9646a18bf70d56 0x2fde1a188df16fa 0x16646a1c5bd0e59 0xc14606893d0e52))) (q (q (w 0x21d45fb830b0612 0x2df41468d3c97ef 0x13942cf8d1c981b 0x16743b085930ed2) (w 0xc2c0bc8c0d0eca 0x8f443a8bf70e1e 0x2ea65d4880490eb 0x30211dc23b07a5)) (q (w 0x8f436540c185a6 0x3f607e8adc87a7 0x2eda365c2d51351 0xb2c5b749a9887a) (w 0x122e1c1848a95bb 0x13ca483cbc9120d 0x10cc5d144f38982 0x149e261852696df)))) (q (q (q (w 0x87a51dc3491475 0xde4245421f831a 0x92618282488917 0x126a5dbc3ef07b1) (w 0x132c07d4bf780de 0x2426484851f0656 0x2f2417181af1a45 0x42408281949793)) (q (w 0xe541c08a949a3b 0x32e44704d238932 0xa34174815d00fe 0xcb40ff822d17c6) (w 0x5ac1a188df14f6 0x21d40b38ba504b2 0x2df443a8139094e 0x8cc60948e18b26))) (q (q (w 0xc142e4866b1a7b 0x237c43a88e10612 0x345456148758686 0xd2c68a8b9c91c3) (w 0x8b611682188697 0x1e0243ac59f10e9 0x42408282e91516 0xc245be415982b2)) (q (w 0x2f745c4880e9a8f 0x127a407c34317c2 0x19ac1ca8b898a32 0xbac15481391486) (w 0x23845d881ed02b2 0x149444d82ed16fa 0x2e6c40c83430b92 0x5ac41f87fd02ce)))))))) (q (q (q (q (q (q (q (w 0x16740b7881510a6 0x20fe29485c882b3 0x8f40ac8343101e 0x2be20acc87502de) (w 0x226e2a1880f9102 0xd020acc59902b1 0x5643b14341825e 0x1724292840e91c3)) (q (w 0xd0c3b48c030eca 0xc141af8bc89807 0xc161a18c0d0612 0x1adc431897310e5) (w 0x1d8418287651806 0x1da411e83430b3a 0x238443a875b02fe 0x1d6c0be870f08c2))) (q (q (w 0x5643ac876910ea 0x203e4078afa91c3 0x3442470c59911c1 0x34346a34bc990ea) (w 0x29ec1968d3d0466 0x300e1a185c911be 0x25ac4c48a0f0d91 0xd0c2e4813b0b8e)) (q (w 0x2f2411e8bdd1806 0x300e51d81829793 0x54c0ff812314f5 0x1afc2f1860f0486) (w 0x172442985250a7e 0x2df46068259102a 0x1c040408c030616 0xd0c0ac8875047a)))) (q (q (q (w 0x2e94696872082b3 0x1674408815902f2 0x56643a87fd11c2 0x171c4b58ba30b15) (w 0xd0c182834b0617 0x5640bf8bc9047a 0xcaa0acc5930b32 0x2f34175430585c6)) (q (w 0xcf45ec434b858a 0xfc440748e1867e 0x2e8e65287de901f 0x2f2640284610e51) (w 0x21a6207886910e5 0x65a439c1c511cd 0x3fc1754bcd8552 0x242610989089807))) (q (q (w 0x1c0a0acc15901c9 0x562606c82d04d2 0x281c2e441598b3e 0xbac0638989152e) (w 0x2f8c60482490b12 0x9cc13c8ac30b8e 0x5641a188df06be 0xc246a08d248493)) (q (w 0xd0c1248b7d173a 0x242413c88728493 0x922184c343069a 0x5644a383090b3e) (w 0xa0435c8bc68493 0x166412443099316 0xd0c46f81590612 0x201c22d881482b3))))) (q (q (q (q (w 0x16740ac42499076 0xc260e28bac82b3 0x1c4c1a6c30112f9 0xd7e34a87750d66) (w 0x1ae63ba83010e25 0x91a0ebc1f103ad 0x16ba0f8c24119d6 0x2174431888f1a4e)) (q (w 0x242625786930d16 0xd5c4c5cbfb0ca1 0x2e761968ac3866a 0x2f1e19783471a05) (w 0x32961998c091655 0x1f6c2cf8b110f99 0x33ae3ea84e50b32 0x2f1e5e3820d1a05))) (q (q (w 0x33ae0ac8b3119d5 0x1c9c18083ed1211 0x340e29285ca9213 0x1cb42de8a790e51) (w 0x1664484897d0602 0x242667580e502b2 0x24241af82a91739 0x394675826702b2)) (q (w 0x4f409d835e9213 0xd7e07281591212 0x2e4a484c3351255 0xb541af845b08d2) (w 0x7fc19a893486bf 0x2e76199892b865a 0xfb4686c38b13c1 0x126c1d983bd1a1e)))) (q (q (q (w 0x126a688c5990b3e 0x29e44154d2580ea 0x1664688882f0b7a 0xcb415481949a23) (w 0x26545618d41865e 0x39467582671a22 0x1a5a688c13d1587 0x13942cc8ba71622)) (q (w 0x2b0c688813b0d2a 0x207e40f88269587 0x2c4624d83bd1a1d 0x2b0c22d85990b3e) (w 0x40e0818c849a23 0x1924175886b15dd 0x7fc6098357061a 0x30244008335068e))) (q (q (w 0xaa42cf8d410666 0x34440818ba7002e 0xd7c0728ceb04ce 0x2e9a081cac308b6) (w 0x116c081813d0276 0xef466f41039586 0x40c2cc88390936 0x126c28c85c286bf)) (q (w 0x2b0e18088b90aee 0x59403f89a511dd 0x18a41ab4aef82ba 0xe2c64f89e08c53) (w 0x269455a83b30142 0x2bbc4dd807d0c52 0xbac0d989f303ae 0x2b0c395830d01ee)))))) (q (q (q (q (q (w 0xd241a381ff1826 0x30244038249066a 0x167c6a086e90666 0xd7c35980170552) (w 0x5643ec80e5094e 0x286081882d1046 0x4f40ebc13b0d65 0x28608180a106bf)) (q (w 0x139413383ed142d 0x269621184988207 0x338a3d4c7a90d11 0x2ca43ed81c51802) (w 0x84419982ab128e 0x7142658bc693e7 0x2b0e1088c010a3e 0xcd41ab82591759))) (q (q (w 0x25fa577c211065e 0x12641dd8419084a 0x12bc22d8b110936 0xfb45778651115a) (w 0x2b0c40f8bc7038a 0xd1c155894713e6 0x8441978333068a 0x1664417497f82b2)) (q (w 0x277e10a89de93e7 0x25fe09e897f0141 0x2bbe10982a90665 0x26540cb81950665) (w 0x2e9e6a187289623 0x28a2600c0cb12e9 0xaa460082eb05da 0x304c0e28ce108b6)))) (q (q (q (w 0xd1c2cc8d0f103e 0x35041998c09066a 0x28a600b82a915de 0xe2c36f830f13c1) (w 0x13945144c8587da 0x20ac2de89f29453 0x2c442cf8a2915de 0x20ae4bf80a102b2)) (q (w 0x1a5c2de8c850d89 0x664454845b0b32 0x4ec34a859f09ca 0x337a34ac97f1056) (w 0xaac4a388391586 0x332a415c2110666 0x2bbc4bfc8330b32 0x1a54050882b0d66))) (q (q (w 0x188e19a86228143 0x28634a835f0141 0x20da1afc099112d 0x20f424d85bd077a) (w 0x29c434c46958b32 0xe2c4ee8a010bb2 0x194447888ad0112 0x14241ab81bd0c92)) (q (w 0x8641338b9d0c52 0x20c43fc87930f5e 0x7fc35d80b31016 0x166441e41bd8666) (w 0x6f457788370b7a 0xaa419a8333045e 0x1a5435d87fb1a82 0x28441d81590fba))))) (q (q (q (q (w 0x4d435d41bd8b3e 0x4f435d46958262 0x2860de80a10276 0xd2a0dec0550161) (w 0xdbc0cb434b923e 0x2bbc10983330a46 0x3de07b82ea8d33 0xc223c8c7910709)) (q (w 0x714128430984fa 0x295c6a0479384fa 0x20ae0cb86e88f5f 0x6f638481bd0e59) (w 0x2b2a44bc2c91565 0x1df24f9c95f136e 0x1641ca85cd084e 0xaa45884059801e))) (q (q (w 0x167c6874a298dd2 0x1fb42744a5788b6 0x6f42de84d70f0e 0xf7412c825b047e) (w 0x1a8417e830106ae 0x19f4527885d1162 0xf7c1f783e10d02 0xe2c2138cb10882)) (q (w 0x167c2088d0f072a 0x295c670849b0766 0x2f1c197833519ce 0x1bcc037807500d2) (w 0x126407281591452 0x2844f988c30936 0xc245e340698932 0x207c24d89ff077e)))) (q (q (q (w 0x1262034c0a100d2 0x1664050806913e6 0x14741b7819480d3 0x337429489591292) (w 0x251c034813b027a 0x195a034c5990142 0xecc3bb423f882a 0x135e16582ea882b)) (q (w 0xcca274c52f0b85 0xaa437446578422 0x28a64c4879493e7 0x27da52bc13d0935) (w 0xf3c37141338266 0x132c2a549f78702 0xba419944c98992 0x132e1dd8a5685d3))) (q (q (w 0x29c644782670c59 0x125a559c42112e9 0x11244d343bd877a 0x29cc28f4ac3935e) (w 0x321623987a49623 0x304a365c6cb18f9 0x107c4d34c7d850e 0x11b446187a5135e)) (q (w 0x32c65ae8332993f 0x29da665cae902b9 0x9c44e34137826e 0x10e2fd8042938f) (w 0x29de37b8c4f0f85 0x1ec266ec58d080d 0x3844274ce39276 0x34d42564c339866))))))) (q (q (q (q (q (q (w 0x31ce1f78c7299d7 0x54200cc0850031 0x14a45364d119182 0x34d6133835294db) (w 0x19226a1ca6306b1 0x50c0524b5396a6 0x35260dd88ee9a8f 0x352e38181bb0ded)) (q (w 0xcb4153820901f5 0x298c6054d4d865e 0x353e0708bc29817 0x2c8a6a8c2110329) (w 0x354e1aa8259066a 0x1f0a617c259185d 0x99c6aac82d0376 0x254e4a98afa9aaf))) (q (q (w 0x2402460c8c11785 0x103a6acc08304e2 0x214318450b8a16 0x1f6437c83d307e2) (w 0x357607088c09ab7 0x35726a9cd5306b1 0x21ac6994d5f8376 0x1f0c57a86f69a67)) (q (w 0xa3463e4af58ea2 0xa9c13c80fa98fb 0x237c10986ab1646 0x13f42a54d618686) (w 0x35964268c309ac7 0xb7c12c807f18a5 0x183c321835902aa 0xd412b4c5390ba)))) (q (q (q (w 0x359e15482e5032e 0x12125fec03517f9 0x94c0724d698b72 0x306c36587509ad7) (w 0x35b646284468d97 0xec26b7c38b088d 0x1a021d8c039005e 0xdc0ec4a339466)) (q (w 0xc5c1898b209ae3 0x1edc58a88029ae7 0x30ec37f4b158eb2 0x35d604181549877) (w 0x22926bbc57f1339 0x35ee0418d7984e2 0x1502542ca850c91 0x1a2435a84ad0792))) (q (q (w 0x2343b34d7d87e6 0x360604683da9aff 0x1c226c1c3f7014d 0x317c1ac4d8584e2) (w 0x3206640815498bf 0x2344484d878102 0x89c00f8cfe9b13 0x29c0a980b700b6)) (q (w 0xaec0408155014a 0xac0ef8ad4844f 0x91412180b700c6 0x183c2f1815502a6) (w 0x18c2ec4ad58576 0x91412180b70056 0x18144358bc302a6 0x7a42794cff811a))))) (q (q (q (q (w 0xd6456a83569b17 0x163c4174ad590ba 0x2a2e09a8a8a9b1b 0x25ea6c7c0e11265) (w 0x364e0728d918426 0x26c26cac2330b91 0x18144318649037e 0x29aa0dfc3010c12)) (q (w 0x209c4d78475079e 0x19245254d978fee 0x292e304860510c6 0x223a526c6491499) (w 0x16743e2498b9316 0x366e25888169b33 0x366a20ac415092d 0x24226cdc3df07da))) (q (q (w 0xf1433085cb19fe 0x150c2a0839b0a4a 0x10d46cd8d8107b2 0x1afc33984270866) (w 0x1e3c133808d15aa 0x22721cdc8250fea 0x20d429081ff140a 0xf1629283b30a1a)) (q (w 0x33fc12185130cb1 0x150435f86b50bc6 0xf643c787f5078a 0x209c23a8c84878b) (w 0xfb447a45138fee 0x144e23685128b97 0xd5c66d83351a05 0x1a4c346885d121a)))) (q (q (q (w 0x23d61f68267095e 0xa862be86370541 0x15f621c845311e9 0x330431bc16d0ecd) (w 0x1814486854117ce 0xc041a986490c9e 0x20f43968525066a 0x120453585c71012)) (q (w 0x15f440b89af08fe 0xe043fb882704ce 0xe04364447f8872 0x11fc41c895f0866) (w 0x16fc3be44398872 0x15f6134884888ff 0x21263ed82591931 0x209c5048be316e1))) (q (q (w 0x19cc2f880a691eb 0x321609c849a9213 0x326615480c70665 0x2f8c128868304ad) (w 0x1f72341c21105ca 0xb8c1994cff80d2 0x2d244bd801085c7 0x22041ec4d038422)) (q (w 0x2a5c1e7854c9b3b 0x33aa6cfc4fd190a 0x16543ea4ceb87de 0x42c08387749b43) (w 0xff620183fc9b47 0xfe424584f90f21 0x120a201c37b0702 0x2e143b44483991e)))))) (q (q (q (q (q (w 0x323e4ae86328917 0x46008800b17ad 0x101a5ebc2110325 0x95c0724da59676) (w 0x86403a8a569b4f 0x36ae45982469b53 0x2ade2ba86d3156d 0x36b638c80e70f61)) (q (w 0x392671ca6319c5 0x14a43644daf910e 0x1d45b44db18a66 0x23dc51a4b69801e) (w 0x48c3374db387b2 0x19be24b84990766 0x16ec1658b731641 0x14d42a285470b8e))) (q (q (w 0x34c3b580e50b0a 0x230c1fc83ff1766 0xffe03f84b1116a 0x22c42238a5d07b9) (w 0x3c4304860b0cf6 0x48c3bb454590da 0x2c8624b84990766 0x35b25b9c3b307b9)) (q (w 0x2e342dd4db58716 0x4ce0998384971b 0x22f26dbcdb10b85 0xc9c24d4db981c2) (w 0x36f613883569b77 0x36fe23080e30885 0x1bbc38680e31ae9 0xcca6e0c17f02fa)))) (q (q (q (w 0x26c45481311682 0x31041284dc38132 0xb14004800f013a 0x54c091832f0666) (w 0xd5c32486050eb2 0x23aa620c07f0f9a 0x1ec4424dc58a4a 0x150415d833903be)) (q (w 0x223c1ab8245014a 0x21742f185f10d6a 0x31526e3c67311e2 0x1e143194dc98b32) (w 0x312c1288ac709ba 0x164c0ac44dd8426 0x218643081528f0b 0x2b526e5c4f90aa1))) (q (q (w 0x32d44524dcd811a 0x32d60aa86050c92 0x259e10c89671995 0x82419f82731645) (w 0x373e01c836c867f 0x1d6436589e50ca5 0x51a6e8c71f0f6e 0x1c4121821904b2)) (q (w 0x1aac196847b03fe 0x288c0aa829d0c16 0x1edc38f86cb05f6 0x1d643cf83431016) (w 0x1504287857c828f 0x9a4305890d08f6 0x37560e482549ba7 0x99c447808d1531))))) (q (q (q (q (w 0x375e13381289533 0x942556caad15b1 0x23926b8c2531ae2 0x1fc38f88bd01be) (w 0x59464548bd84ce 0x1e7c3db81bb117a 0x178c32189b2917b 0x2c5e58b85409367)) (q (w 0x9a41fb89b30d7e 0x57406f816b0dfe 0x6ec45e87cd0272 0x310c03f879f0f6e) (w 0x5b462148bd8f3e 0x1e7c45e87fd1916 0x54c0938c56917b 0x1f7c3bd8759162a))) (q (q (w 0x174c0b28c438f6e 0x17840b8873d0672 0xbcc177862f0e3e 0x29c412288ef05ea) (w 0x1dec3ff87cd04ce 0x1e7c3db81bb099e 0x2c5412c8b7c9917 0x322c0b581790d96)) (q (w 0x376645e879f099e 0x7ac024c3a50091 0x17bc1fb8d830c62 0x7ae13482450c5e) (w 0x29c26edc17d0ff9 0x9b419c819f05de 0x1dec3ff87cd11de 0x9a4122886b0c92)))) (q (q (q (w 0x17942eb81eb1bb6 0x1f7c3bd8c43024e 0x18bc2f08d29016e 0x3b436581bb048a) (w 0x9a445e8b1501c2 0x133c3cf8dd90dfe 0x89a136c7590f6e 0x1f3453888ef07e2)) (q (w 0x1b2c136873d02e6 0x1dec3ff8759162a 0x17842f784cf0fbe 0x1bfc13482450c5e) (w 0x1e7c3db81bb1bb2 0x5bc3e64227917a 0x1e7c0b4871f146e 0x7ac2f4866084db))) (q (q (w 0x7c1d28119085a 0x360c4498631095a 0x9b43fe83f71afa 0x22b42f787df0ffe) (w 0x91443586490c5e 0x1e7c0dd86ff04d2 0x21042c68cf4803f 0x8ac40586110d5e)) (q (w 0x18c42a084e50796 0x21ac35a877b0ffe 0x2940f381bb048a 0x91431785ef014e) (w 0xacc1f881bb04d2 0x89c00f82df05c2 0x9a4122862b0bba 0x6ec45e8dd90dfe)))))))))) (q (q (q (q (q (w 0x322200fc79f0f6e 0x4e424d83b307e2 0x1f3451b864911e2 0x5b40b7871f0dfe) (w 0x4663cf87b702d2 0x202c2e485250971 0x1c7c12c858f03cf 0x59c5be83430dfe)) (q (w 0x1ff400f880302d6 0x260c64341eb8232 0x89e3cf82670b1e 0x14942e18d3714bd) (w 0x243409c858f19b6 0x89c19a8c310c9e 0x1e7c3db81eb0f9a 0x1ff400f88030b2a))) (q (q (w 0x32dc44941eb8232 0x22b415787fd0186 0x1b2c317832d02fa 0x15f40fb812301be) (w 0x7fc685889d1902 0x2df41a18d15080e 0x200437f8c3b04d2 0x7ac3ac879f0a76)) (q (w 0x30e00f88030b2a 0x89e0ff808d1901 0x884279422b94f6 0x150c0da8b9908ce) (w 0x30d443b8c810a82 0x182c486808d07da 0xac4115812302a2 0x96414582850c66)))) (q (q (q (w 0x5e438f877b16fa 0x5e4365817f0ffa 0x7c3cf87b70186 0xaba061c1eb0eb2) (w 0xcbc162822b81a2 0x48c0ff8b9d0932 0x181443581530486 0x163c469888f0c92)) (q (w 0x1f3413381eb0eb2 0x200c2ca879f0186 0x1d643cf808d003e 0xfdc256401f83d6) (w 0x150c02480a68187 0x6d462b85e507e2 0x29c403180ed01c2 0x30ec6948c370afa))) (q (q (w 0x1edc3ef877b0eb2 0x1924435860504ce 0x223c32785ed121a 0x1bfc3cf801f05da) (w 0x2e7208cc1190093 0xc6c0ae86db00fe 0x4e424c8189023e 0xd241a385c30c66)) (q (w 0x150462f85250596 0x12408c87fd07ee 0x2434133834f0dfe 0x7c176888f0c9e) (w 0x163c18e40498f3e 0x7c1a7880302ca 0xa7458f41198092 0x6ec12082db03fe))))) (q (q (q (q (w 0x21ac13387b70232 0xbb444786490c76 0x322a08cc79f003e 0x1243cf834f011a) (w 0xc7208fc1190eb2 0x7c1a7858f02f6 0x9b63658bc283d7 0x12408f81eb1005)) (q (w 0x2fc43348cee823f 0x54c12180ed00c6 0x99c3ef877b1202 0x1924478886b0c0a) (w 0x1944456864f121a 0x1cf43fe808d111e 0x1e7c00f82ed0f6e 0x47c0b881190eb2))) (q (q (w 0x4643ac826d0092 0x1e7c44786490c0a 0x3692024c01f05da 0x2c54640859503fe) (w 0x1243e68343003e 0x1bfc134814b1876 0x36546d241198f3e 0x13941348952823f)) (q (w 0x5e440586ff1876 0x1b2c46041eb8632 0x165440181bb03d6 0x7c176879f0f6e) (w 0x7ae0a580490f9a 0x218c492817f0ff9 0x288c0aa85590c12 0xbb43db880b18ee)))) (w 0x1f3400f81eb1012 0x1b2c08c871f0092 0x1198296 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19948530528354027813552134),(5,1026919682631073927),(8,68915929865478614002499726),(10,1080962878159519856),(12,5387097863744825712655),(15,7896035225946360258646),(16,1188999232510689289),(17,58492806812863092119915089178528981006),(18,8376917447770183825685918350065698),(20,100957333674372041076719688),(33,4694442991860514126867617576783566700420407306),(34,84629271881429188815798289),(35,873791246241448070),(36,7896026214344965144641),(44,329428892308288283059520311762498661531654),(47,91284894117780385517895718),(48,6774587281134231325916529580097602),(51,126033247002113479417102347),(52,9150620989088540336225),(57,128656954982594),(80,9150666050926625734753),(93,130305752391818),(96,134700644655253),(97,1585329197751697425),(103,1099011912359075987),(105,8892357587952331268290),(114,1425454),(122,716156463526002742),(123,6789226075724599992467),(125,1026919683100868776),(126,968361341193633816),(129,36574175471427284732747823),(136,963876435344416913),(138,1089971177127100555),(140,614082943732296551746719367199),(143,1089974476333301933),(148,2398328957552807895062),(150,103366039691421),(153,8412634141899722317971),(155,15771885707),(163,41210814483076320751234942077055451150),(166,54103894787535516960235534),(172,16644579511),(200,194621209395299),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(207,14905419600110310195234),(208,133602945089690),(209,873793445264703622),(210,873797843311214726),(215,129205032902829),(216,107214464712872),(222,4908858160339018662918310913572880),(223,1292599619347816473),(224,10847144907794660253702),(225,10847144912192706764806),(234,1035927981531660455),(235,1080949131982192752),(236,1035927981128999046),(240,222109201236019),(243,5030567476866111330841250790318097),(245,73450139567803067328544799),(248,91280983642259673844105254),(249,128104850071694),(257,2170465435547780508135207559380998),(258,1896143544348737592),(259,1342130966025822218),(261,129207784300717),(268,1053937981860438154),(271,3033037474736217297269997036726999103628779534),(275,770141927713792022),(277,1089987120515678387),(278,1053939631262097546),(285,130302598029450),(287,19109680895795185690677187267669344262),(292,9150666047630171045977),(304,122105197422654854925770786),(331,1080969475564880016),(332,6789194545579405934697),(336,4317051569788533760018),(343,1089971177462849682),(352,127243722429311588778786836),(369,101717107884186),(372,100616723710103),(380,123617129618052973334986786),(385,1859799),(386,103366509650090),(388,1085468127255666827),(389,74962330121226302499750032),(391,129207783759947),(398,1116998273120780440),(400,1116994424628682904),(413,30225396227354094496661532),(415,106665581338797),(416,12953469085),(421,57128497300369406602428550),(422,36574175471422335386771481),(424,7627097171416228316220263823319101),(429,1950162546862784560),(430,16712081601),(431,7932924206644854997131),(438,117661167575174),(442,14794739153262386675778),(455,12027736550504451858438),(458,1089988771796639890),(461,599227362099058003644449677343),(468,132506923507913),(470,1117024664621359272),(471,1103501219409182857),(472,8560262142083443318919),(475,1486246156249423882),(478,15772303499),(479,128656552321162),(482,6774924005057227229143384566521870),(489,1080969473349263407),(499,53332153016342),(510,75264524664629064541683857),(511,9187564039927107928079),(513,614091105937177056825088426153),(515,1089974476131958954),(518,131956429430928),(519,13577348635934797389872),(522,945794406735364110),(523,1522279351851835410),(530,1080994218401956012),(535,113652751966364216383176756),(540,8929201529900201680943),(565,2434136767347830231678982132613144),(567,9187505488733838868674),(568,8412692696941886718105),(573,3481903),(575,34458297019166705230348354),(577,596758131740184376055030104233),(578,9187505493132019597506),(581,1085462078800461854),(582,9150670557277784318166),(583,1117015867454570648),(585,1990813),(594,30226576963107594317611036),(596,16616688715104353167133543610252910598),(601,129204025663587),(602,13208386729563971436582),(603,130307833077937),(605,2066283061724846407694),(606,16242262243),(607,15705358563),(611,124806650757288),(612,16175112400),(613,1679499),(619,6973693518111768363158),(622,596758131850873848794443014230),(628,16376488141),(629,1053937981860438171),(632,13282160193960348811304),(634,2434166482744992868098160277864488),(635,1085497268072161425),(637,1999021),(641,1117024664621465800),(642,1117020816129196200),(643,31133049948863736691679246),(645,111225640025577310462435376),(649,8929282601297477558386),(659,32947139713123221101887532),(661,132506923409578),(662,132506923581613),(668,1080959577744744497),(674,391851654179446798),(682,13208395741161340067878),(685,93696068076206599713513494),(686,886468435529128895567408848966),(702,11142342353119804121105),(709,1117027414004367540),(730,16376496321),(731,963853886832238615),(732,1121528812930728141),(735,26106282090),(741,508960090112966670),(742,14351864145614343323654),(743,10671513742),(744,14499438098204019736582),(745,14315123789751604543522),(746,282280554021248159845097685010),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,3449143),(751,4169432579004432842800),(752,3514655),(753,3547439),(755,123159598211216),(756,3350793),(757,2271889873848535090615370251567138),(758,3481873),(759,3514641),(760,3547409),(763,3350805),(764,3350807),(765,3449113),(766,3514649),(767,3547417),(768,1288077325875142687),(769,3416349),(770,3383583),(774,9150593972441799458873),(775,3547423),(777,14794739135668052885538),(778,14499591248083033849922),(779,26576044138),(780,26844479594),(781,10336002195),(782,3186983),(785,175934545535041),(786,3186987),(788,2398346971951317467174),(790,1445681871819423758),(792,34155991687194967395319822),(793,963869287847886934),(794,34456821063449881121734662),(795,1089994814613504030),(796,27112915050),(797,3383607),(798,16624574905800796888285198),(801,3547447),(802,2398346971400487747601),(803,80273610948675),(809,1288059732078313497),(810,107295856132375647535620130),(811,97868280184971),(812,27381350506),(813,132506923581645),(814,3187015),(815,14942313105852063088706),(816,15052993570294320398402),(817,3219829),(818,3187019),(819,1950157048700657686),(821,12617859231),(823,115454089879566),(824,3514703),(826,3318099),(827,500915750973232424705161973518060919259202),(828,3383639),(829,3449175),(831,3514711),(833,581900733988161334595084804235),(834,15839158427),(835,711649014735487006),(839,508966138500882524),(840,3252579),(842,1116980129165262968),(843,1089951383434608754),(844,71032730654935730143445126),(845,36271648796553706417479720),(846,36574175493948582075834438),(847,3449191),(848,3481959),(852,2271889873848535144671761798807592),(853,12953469098),(854,13614242124081880907846),(857,1080944184179867760),(860,58034047809302028981575737),(861,1116972981198831736),(864,3383667),(866,1053922586415644778),(867,1801504180029521972),(868,15705194700),(869,963870386419859479),(870,2040035),(872,16376537293),(873,1859767),(877,136355885244595),(878,526949196901974034),(879,508966138500882520),(880,122408203798455938494070850),(881,133055269994698),(882,1089975025887764626),(883,8929043885225304866962),(884,1053940181017772170),(885,7084382987553988771984),(889,128657021845651),(890,12618009843415447429145),(894,1445717610041311280),(905,684627416971264024),(922,9187505488733100589209),(934,4169450593402942357552),(935,75264487762133717532344514),(945,133056611729438),(949,9187541523577433555138),(950,133056679297229),(952,819735405792378934),(954,864771402066083904),(955,333304857412976654),(956,4464634531228745654297),(958,14315123807345938333762),(960,1008886590141939808),(962,1581239),(964,132506923475155),(966,20106601897586841678289148997976522786),(968,614091105752709608941368705218),(969,1085468127255675049),(970,134156526633164),(976,1012721393541574235948121825294),(977,4169450602750334599185),(978,74962330098709955241115842),(979,1117022464121471155),(980,1589827299216908370),(981,4464634536726975152184),(983,7158183477946310934662),(1010,123616834470152191827386402),(1011,4464580488581832212505),(1031,34155991790799199368519694),(1039,16242262245),(1045,70729318567867413383168134),(1055,16175161532),(1056,1639370194860736556),(1057,34154552728568326877552662),(1058,1504264404458881094),(1059,911181903773496907051444265040),(1060,599221013984257034767646842902),(1061,3383655),(1062,2629919),(1063,176473696845846),(1064,64683360916870705436606478),(1065,9150621011627119288416),(1066,9150621011629736509529),(1067,69518842983037269615321177),(1068,4464580488031405129753),(1069,12987624852550708895836),(1070,3547457),(1071,2941215),(1072,2398328957551734112270),(1073,3449209),(1074,1445722007819452472),(1075,4464634540573453647920),(1076,36574286196933771584536624),(1077,3383599),(1078,1288077325875011598),(1079,36574175471427284195803161),(1080,4464634536726706651192),(1081,1058446529558601897),(1082,106115153797167),(1083,4169401058203879596054),(1084,8855301946026721869968),(1085,299616249371394748043229347865),(1086,36573843430029008950460454),(1087,8855148803293056737310),(1088,3023183),(1089,34155991687194965381857288),(1090,269902968788123804504984715298),(1091,129204361674894),(1092,11142297321521979711530),(1093,1089971176791556242),(1094,71635164107590728847581198),(1095,1441214007528063023),(1096,1734183115005848895502),(1097,1585329197751664657),(1098,1094481374092542086),(1099,1482931),(1100,11437526296992653131814),(1101,34155991790799201516257294),(1102,1771099123350428139534),(1103,1288059732078305294),(1104,132506923630800),(1105,132506923581642),(1106,2398346971950243561486),(1107,106115288629401),(1108,963850593868234838),(1109,55011991514685236757053486),(1110,3514721),(1111,2892097),(1112,3481935),(1113,2744623),(1114,195),(1115,299616552525258912430752473110),(1116,4464634531777360658488),(1117,2629943),(1119,1292563332980850710),(1120,2066283060076048801814),(1121,229),(1122,2810143),(1123,3247018808625449877526),(1124,14094327955),(1125,2547999),(1126,1933373),(1127,3247018815225808371782),(1128,116560246309013),(1129,9150548936445525671993),(1130,9150593984536427307062),(1131,3579064714900986707990),(1132,7896075762191498395694),(1133,132506722083019),(1134,12953469082),(1135,1876156),(1136,1116998823144915064),(1137,3579082729848245289008),(1138,10671538318),(1139,129204428857510),(1140,96217938968715),(1141,129758144315567),(1142,1085473625686343855),(1143,2398346971951317434382),(1144,3383631),(1145,436897547735875598),(1146,8929048384976641654898),(1147,2744607),(1148,8892389114799325806786),(1149,2941271),(1150,3247018808625449869326),(1151,15772434637),(1152,2398328957551734079502),(1153,96768768483467),(1154,1771099121151404851214),(1155,9150670557827942449320),(1156,12359678843745009254408),(1157,132505715417264),(1158,3481969),(1159,73148756901833528474550418),(1160,1441187618644942865),(1161,34156139369243293977493518),(1162,1035929631336022183),(1163,8412683687543608770754),(1164,12617859123),(1165,12616884267),(1166,7651246166),(1167,12416622746),(1168,15839469781),(1169,2089335797133173826439968242941962),(1170,13872496542762679066649),(1171,8053899350),(1172,16710942806),(1173,53803508452914286905647118),(1174,16711041110),(1175,136355750281302),(1176,8053997654),(1177,7651115062),(1178,2398346971951317467150),(1179,1441249747628728376),(1180,8486322025257252348046),(1181,1116998270905163831),(1182,1925293),(1183,1720479),(1184,13872496542762075086873),(1185,87421509361679),(1186,13208332681418425950255),(1187,16242229475),(1188,129207784136843),(1189,129207784259693),(1190,129207783759915),(1191,8892393616199057277072),(1192,129207784038539),(1194,11806461178466844139537),(1195,13872496541113814548536),(1196,132506923581610),(1197,1999029),(1198,2039989),(1199,16376537323),(1200,7084261359569871495198),(1201,16710811702),(1202,1292595222710714416),(1203,4746613740603850056077746822660248),(1204,14430060691),(1205,1117027414004408500),(1206,1085463728873529489),(1207,2398346976349900914710),(1208,12617949363),(1209,1540213),(1210,1720467),(1211,1933493),(1212,103915594293390),(1213,96218677321870),(1214,36574175471422335386845231),(1215,131957100306544),(1216,15839232117),(1217,9150548918297141125175),(1218,16712098028),(1219,72846488431799447537066040),(1220,1103514963975757970),(1221,4169401058205087760431),(1222,1058442130840871051),(1223,788222854663643278),(1224,1540205),(1225,892989),(1226,1597594),(1227,1855617744771940408),(1228,1612416766616289350),(1229,8264825944947636494359),(1230,1999041),(1231,16711852220),(1232,16711852225),(1233,1085497268072095913),(1234,16308715667),(1235,15772303565),(1236,968374535870070918),(1237,133605092835482),(1238,74962293209726508034818248),(1239,8412728726839155589314),(1240,13872496542762007986201),(1241,130871901818182681642713110),(1242,133602072543379),(1243,16175161525),(1244,1657386792527863856),(1245,15772262554),(1246,1585320401323089945),(1247,170978420654128),(1248,2398328961401300058134),(1249,6715263390866586460175),(1250,6715398548333900587023),(1251,1657386792527601681),(1252,3247018815222519644182),(1253,1288077324264357913),(1254,508947441903681553),(1255,12617924767),(1256,14094409907),(1257,8412728726838417309849),(1258,16443154602),(1259,436897544447148049),(1260,8412683687543608795336),(1261,16309305557),(1262,193521630584924),(1263,129207784300683),(1264,436897547735875654),(1265,1540347076943732806),(1266,1292563883072307222),(1267,4464503924087350042638),(1268,3579064711049407315990),(1269,1657386792527921249),(1270,3247018808627060531226),(1271,1094503914349478027),(1272,193522167455817),(1273,8633900480895726542986),(1274,1585333595798167632),(1275,133056813514957),(1276,4464634540575601393744),(1277,1933505),(1278,1720347),(1279,136355684163789),(1280,12322934004627232448586),(1281,4169450606599229489222),(1282,1654811),(1283,15906521293),(1284,1089970077414260850),(1285,1540287703315832914),(1286,1288077325875011610),(1287,130307229155533),(1288,74962330121231250302075052),(1289,13208413754460270772294),(1290,8929278091650200658094),(1291,4169432588351825379376),(1292,4464548965583463874585),(1293,4169432588351825117201),(1294,360326455177199633),(1295,1121529363223486666),(1296,14094516363),(1297,2066283061724846432270),(1298,11437373169657520209951),(1299,1540287703315832854),(1300,73148867577800420365009042),(1301,16309387477),(1302,9039967512156099321912),(1303,129204563075099),(1304,16308994229),(1305,1544765462204956694),(1306,157232243359761),(1307,11806425149669825175577),(1308,1261651),(1309,16242098333),(1310,3247018815222519644185),(1311,4169450606598088638534),(1312,1089988771796623565),(1313,14295728282),(1314,4169450602748791193647),(1315,238046348001302),(1316,7158129430352400441490),(1317,1292599619414925368),(1318,1855549572836237368),(1319,1544801198547673144),(1320,116009685147786),(1321,7626953570371634206016490371997718),(1322,36573253062157757336453142),(1323,1654923),(1324,614427),(1325,16712040661),(1326,680011),(1327,136355684122836),(1328,11437828033219884441622),(1329,1116992773347090489),(1330,648596970684858415),(1331,15839142061),(1332,39881505357652687154403996675447652382),(1333,136355684122841),(1334,132506923376816),(1335,12619077197077225750535),(1336,4169256925423617753102),(1337,15839092891),(1338,16376029339),(1339,111230030661435568656228406),(1340,1925259),(1341,12953403546),(1342,133604824285338),(1343,136355885252787),(1344,183632065593358),(1345,129204563075226),(1346,176476985540622),(1347,1581173),(1348,12618099930801560543254),(1349,129204562944139),(1350,1103515515208163498),(1351,1998957),(1352,130307900194987),(1353,12617924765),(1354,128656551919754),(1355,1089999767047143628),(1356,4169256925423617785887),(1357,11437828095892047314966),(1358,14094516383),(1359,103915996922010),(1360,12148097178),(1361,819754099772031030),(1362,55011991501149145550733358),(1363,1392797),(1364,1933469),(1365,792729753027223687),(1366,58639396293446314056859786),(1367,129205234163866),(1368,87421443268750),(1369,1761427),(1370,1654931),(1371,614092012926716688527108096178),(1372,6715331000392441970742),(1373,819742553758810166),(1374,788223404620783751),(1375,127008626122806),(1376,819708464468508697),(1377,8670996659068152242370),(1378,1450157),(1379,1040428282691272873),(1380,12617859219),(1381,136355885244596),(1382,1103514961828012178),(1383,1080994218401956011),(1384,1855545175863590960),(1385,873796744135131270),(1386,8782530966338704686193726175043598),(1387,12322888965331752443921),(1388,7158124910807975280774),(1389,8929093426470473384082),(1390,1515701),(1391,11031603344631304355874),(1392,132504104665261),(1393,1445686270402904102),(1394,4169256927622641041422),(1395,116009148244110),(1396,963870386017198219),(1397,8486511180284925698087),(1398,8966144552701491953818),(1399,1058446529491320979),(1400,13758857389),(1401,129207784546474),(1402,72542264503368491418959898),(1403,86871082655759),(1404,1504258906229702670),(1405,1657386792259026961),(1406,1008885488952279121),(1407,1080950778497736734),(1408,3800425643782212624398),(1409,12617969311018801094687),(1410,569507429804273955088338509838),(1411,19647110851798349423779854),(1412,3209985700644520189966),(1413,1504264404458881038),(1414,100954161410866409458188302),(1415,864777994169081871),(1416,129758144512155),(1417,8929021365024385925136),(1419,1657430773328379952),(1420,8412584591307564245127),(1421,73147133340642768407642226),(1422,564559297937638673671957897362),(1423,11946770591),(1424,115453418790926),(1425,873801693615481002),(1426,1035914781552861214),(1427,810742502202261534),(1428,864790096045736000),(1429,7084360468456138932288),(1430,7084337941660231131200),(1431,7158151948349799022735),(1432,864791740279365696),(1433,13557530771),(1434,74960522106096258035064984),(1435,1035945574924869696),(1436,133603548258368),(1437,12416622762),(1438,101716571013289),(1439,1089971177462800554),(1440,12013748371),(1441,136353603281069),(1442,52594139911488624389079174),(1443,15772434605),(1444,96218878525582),(1445,193521630584920),(1446,111225640025577860217970735),(1447,36574175471427282584936465),(1448,72846340947976033335263408),(1449,176476985573390),(1450,132506923630768),(1451,788217356300238983),(1452,968370137823658119),(1453,14429667475),(1454,118209245438111),(1455,9187505475537685807239),(1456,71637267540893617756922050),(1457,968383331963191431),(1458,8929070910122409279634),(1459,480374841093338395980164317318),(1460,8929138462467418177675),(1461,136905507045564),(1462,1035927975692394550),(1463,1080987619922960528),(1464,12148162730),(1465,183632065511438),(1466,129207784521903),(1467,8412728724089973784721),(1468,96768768532615),(1469,8892141388778314014750),(1470,12953518256),(1471,1657386790648520752),(1472,13578244852258764759088),(1473,16712040629),(1474,1121528809910419486),(1475,134156593750204),(1476,1067482318397333658),(1477,8892357587952599728322),(1478,9187577559522083479736),(1479,8892357580805304238225),(1480,1720477),(1481,83568655515672),(1482,9150404799260976144438),(1483,74959009283906837427200087),(1485,1117015863091470423),(1486,6567734480320564944910),(1487,13208337187767973240879),(1488,131955691233424),(1489,188030850195478),(1490,1117015867252736089),(1491,133056611680280),(1492,8634085150470546735193),(1493,8929233021562488823895),(1494,96768768655499),(1495,15101263953),(1496,8855504605810728960144),(1497,8892344068353730928655),(1498,127004197142558),(1499,1504255606821888014),(1500,96768768598155),(1501,7158183473546855112838),(1502,134705946468527),(1503,1080963972637270070),(1504,918845935957803149),(1505,157233317142550),(1506,157233317142554),(1507,1026921331629965451),(1508,8634040080387332194393),(1509,480374841093338395980365693062),(1510,873798945037435014),(1511,1504313883556061198),(1512,12322934004627232448526),(1513,869281597085065246),(1514,9150675058121249792105),(1515,7158124924553548415110),(1516,1116991675178483832),(1517,1053945678844510380),(1518,1053948427959181486),(1519,16175161537),(1520,16174776493),(1521,1026921332368310440),(1522,1026919682631073959),(1523,1089950282312196177),(1524,1121502422705234089),(1525,9150548930945954291766),(1526,13872496542763753201720),(1527,1058452577677869231),(1528,123615100178952994481725446),(1529,1654941),(1530,1058442130840756359),(1531,10335936651),(1532,133603280740522),(1533,235852828254296),(1534,824254950485975175),(1535,122407429003676895716900930),(1536,1237139),(1537,6789226075724599992455),(1538,873795096478564507),(1539,1022418831984132266),(1540,12148162714),(1541,5030488237821493635886841556418574),(1542,8855473062466562695215),(1543,1053941280395296874),(1544,103365838479507),(1545,1026919682631098536),(1546,792729753094529159),(1547,98967590600851),(1548,1026926829993558184),(1549,963870386016215063),(1550,2951812344557387202574),(1551,9150620988537844391975),(1552,1504242962169978911),(1553,12322888959833321889823),(1554,11437373169657520111647),(1555,10588822941716789379103),(1556,931039112868091513011654033446),(1557,3800421133035759681550),(1558,1008893184392421391),(1559,1360184405720948774),(1560,1441214007528095791),(1561,2398346975798534291481),(1562,216198623187427350),(1564,1288055334031802385),(1566,15772016797),(1567,4103816254209124950405615668183955343363604546),(1568,291313611106064793134249056057444039884848),(1570,1990803),(1571,1950089428668399654),(1572,73753441172555982942978195),(1573,8892294512816187367510),(1574,129758144340138),(1575,1657386792259166225),(1576,64684652625860011387723862),(1577,1072108970797933207916078424086),(1578,8966081495708430155833),(1580,1085496718316142761),(1581,8966081493508736483414),(1582,1657428024549310512),(1583,6936484722457511919664),(1584,227051231723537),(1585,1292568831210217497),(1586,9187577559522083152025),(1587,16175161461),(1588,13577312604388260708369),(1589,16712097980),(1590,914292848843767825),(1591,4464621029226963206169),(1592,13873054991866326212664),(1593,436899743470403601),(1594,963876433800380432),(1596,16309199036),(1597,132506923434160),(1598,8892357570357997478059),(1599,15101198425),(1600,1771099123350428106766),(1601,15839207605),(1602,1654943),(1606,1085495067035435153),(1607,1121513966503526486),(1608,1103510565862080706),(1609,1360122824748253201),(1610,1441218405574606903),(1611,86445280471873255691771918),(1612,100616723685523),(1613,10588822942266880737311),(1614,16644423837),(1615,74962071799250879921062082),(1616,1771099121151404851217),(1617,176473696845838),(1618,7084351461256682750016),(1619,15771983918),(1620,3288653839),(1621,1053921484755689487),(1622,26296165934664916056399886),(1623,7158129427602614665262),(1624,968371788164882586),(1625,3209985700644520189978),(1626,67128042189048957772431842428108062734),(1628,131951059804241),(1629,3210026235790281293849),(1630,96218878451854),(1631,819741997224288271),(1632,1288077325338140697),(1633,75263602025642968384438417),(1634,8892357563211104788625),(1635,35365286378642323902906374),(1636,599233708111367034672929685676),(1637,64684246680382504472526987),(1638,133057015005296),(1639,1089950282311655439),(1640,292766964282376209),(1641,1974445),(1642,9150404794861318774800),(1643,133056611926070),(1644,15906463915),(1645,13577312604388260847663),(1646,1121499673523552426),(1647,131957099749488),(1648,133056612008000),(1649,1116998272919207993),(1650,1080969470195408960),(1651,133056612319334),(1652,1089999768119861319),(1653,436899746356011022),(1654,134702188167317),(1656,123314123386407213708361757),(1657,1441187618644992029),(1659,128657222688854),(1660,526966789557813288),(1661,13023865240132715405329),(1662,1090001417723068528),(1663,74961887183172657987985472),(1664,11843201539279130247199),(1665,8412526041762085585035),(1666,1121529360337494162),(1667,93698687540876768562208806),(1668,113643491624268673533354039),(1669,1026919682966642856),(1670,3800466176732373319754),(1671,133056612188246),(1672,2066283055127776673814),(1673,16174817453),(1674,1080963428250927248),(1675,263428182966041406194467411115144646759735649181507598),(1676,237499880914958),(1677,1058457524204880006),(1678,7158160953350030549130),(1679,111225640025575111036100625),(1680,1080990361923018823),(1681,8929278091646307811466),(1682,11476877451),(1683,8486367031562886520896),(1685,1090003058870198353),(1686,3800425643783286415385),(1687,1089950282312065105),(1688,15906480282),(1689,15237722252793272983594),(1690,11806425149670160793647),(1691,16443416730),(1692,129207784521867),(1693,4169432588351825109009),(1694,1067478468093370536),(1695,134705879621836),(1696,7158183477944901517446),(1697,11807033199947460124720),(1698,770200751653117983),(1699,673463562138358127848027463694),(1700,31132238202052500923998222),(1701,8486322008206566809616),(1702,8966144543903720997018),(1703,1288059733152096281),(1704,873794546454118534),(1705,11806790001720499380280),(1706,8855473083357954695207),(1707,72544035498842526474166311),(1708,4169256925422543880209),(1709,72542633375177580191539238),(1710,2066283060076048801817),(1711,3800281511003024515097),(1712,8966176072400855490732),(1713,1121528814205796521),(1714,1292595219824869423),(1715,58639654565881044645634186),(1716,75264524628598618792263874),(1717,96768432914478),(1718,1292580927314640918),(1719,1540287703248683030),(1720,8486322025807343861928),(1721,75264044855604722401665196),(1722,157232243326993),(1723,16712097985),(1724,34154552751075877976154126),(1725,4169256927621567135761),(1727,1089957978893049871),(1728,1504246260704862239),(1730,8928872712701510950961),(1731,1771099123350428106769),(1732,211692274780987414),(1733,297137347494716231541116469282),(1734,136905438937190),(1735,513457638600810519),(1736,129204361699470),(1737,129203958825006),(1738,12617883819),(1739,8929237560903023026290),(1740,133056410042422),(1741,1089989864730796113),(1742,202865264640014),(1743,5050919227134694731510700894920863),(1744,133603548512320),(1745,7932964730244871307328),(1746,1089974476333301930),(1747,93469629595694),(1748,128654538801323),(1749,1508731716511252494),(1750,7084369463005371957271),(1751,129203757498414),(1752,16175177938),(1753,2951812335210128875534),(1754,1292589723743305750),(1755,16376537298),(1756,2398324453952576544793),(1757,13557538987),(1758,1441214007528095761),(1759,12618117929806504124441),(1760,86446498006559651117916188),(1761,7895994686951637770326),(1762,129206173687917),(1763,3735528645998027023593271840337698645522653198),(1764,1094492370080809017),(1765,1085494517749383337),(1766,1072086299601892661888882589727),(1767,117661167575183),(1768,529893348768790945002611425306),(1769,86744597003439445391958033),(1770,1040428282691264654),(1771,4169256925423617695766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574600,get4 s2574600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304c136c20f1a1d 0x200408c83170626 0xd0c00f81eb1b4a 0x229a08cc0490f9a) (w 0x7c0f58119023e 0x46602487cd0686 0x1d6402481670f99 0x2d3c37f411f8232)) (q (w 0x7ae0b7816b0ffa 0x31d2162c2cd1339 0x79c3fe43cb84d2 0xd0c0b586ff02de) (w 0x1d641e5811f0e3e 0x1e7c02487cd0232 0x2dac1368da4823f 0xc5c18986330686))) (q (q (w 0x79c119866a83cf 0x47c18b83130c66 0x1f341a181190eb2 0x314200fc01f0092) (w 0xad42ea40498622 0x16a436c885d06aa 0x466137826b0dba 0x212c486850b09a9)) (q (w 0x4641ac86490c9e 0x2e42c6880b09ca 0x2014404877b0ffe 0x12cc207411f9006) (w 0x212c486811909aa 0x24c4324864f09ca 0x2e408f82131aa6 0x200c3f082db05be)))) (q (q (q (w 0x354a05cc7ff0ef6 0xd4440541198426 0x171c63585250aee 0x47e1aa83350b92) (w 0x18ec48686490d9e 0x200c40480b90c7e 0x1edc40485951b92 0x23aa05cc7cd003e)) (q (w 0x147a0f3c52f0772 0x7b4647426d8d9a 0xc46109888704a6 0x2c2c1ec8baf0ff9) (w 0x148c1d9831100fe 0x1cd413685310d9a 0x1f84687821303ce 0x234c2a9801f1002))) (q (q (w 0x1f343db82f50e3e 0x16f4420426d91e2 0x150c11287e50d62 0x12bc23583a113d6) (w 0x1ffc25084a307da 0xbbc17b87df0ef6 0x2e413686890d6a 0x27743e687b705ea)) (q (w 0x2e413686890ffa 0xfc462e42258e7a 0x9c41ab833504e2 0x1924112817b0dfe) (w 0x1c7c05c826d0d6a 0x8963e687b705ea 0x8a40ba8c690ff9 0x1bfc13883570676))))) (q (q (q (q (w 0x1ad4112813f02e2 0xbbc38f826d0c92 0x1dec3ff82f505e6 0x5c605c87cd0f6e) (w 0x343c16d82131231 0x46468742258c76 0x154c0b887e10c92 0x9b600f87cd0172)) (q (w 0x7b40a9807f110d 0x48c09c8c050eb2 0xd1414e86331506 0x89416d8213068e) (w 0x9b4302863b1a1e 0x154c00f87b70fc2 0x2c5a05cc1710172 0x4e46a6417187ee))) (q (q (w 0x7aa112c80117d2 0x202c0b3871f1306 0x9cc62d41eb844a 0xb6c4658a34844b) (w 0x229c10486ab053a 0x48c112836105da 0xd82112c8011a9a 0x60c1128279062a)) (q (w 0x129c0f587590146 0x2e944ab40a3827e 0x353436783171016 0x344416f81230c76) (w 0x1d640bc82ed0d96 0x1edc13f816b06c2 0x20242ca88031002 0x129c05c8cf7003e)))) (q (q (q (w 0x202c176886e844b 0x9b613c8be906c2 0x1c7c136812f1a99 0xfdc051873d02e6) (w 0x20043db82250dfe 0x7c40485951006 0x2e41a180b919ee 0x202c2bb88b68147)) (q (w 0x1c7c2ca8803133a 0x1ff40b7817d0d96 0x33dc40480b90146 0x33dc4048d770f6e) (w 0xcfc6b040a38172 0x1f8405c801f0146 0x9b60a98758844b 0xc461958897080d))) (q (q (w 0x28c10982250686 0x16d2051c01f0172 0x24341f885410a4a 0x48c3ac81530c16) (w 0x2b2437f89d5165e 0x236413f8633155e 0x94403f825904f2 0x1f841098887067e)) (q (w 0x28c0d9801f047a 0x125a112cd0f0173 0x374445383191686 0xa9c58c836105da) (w 0x1bfc4e683b3044a 0xa7406688a9012a 0x48c035801f1002 0x31c440142258eb2)))))) (q (q (q (q (q (w 0x202c68785950b8e 0x92c1b082ed1ae6 0x218c112832b0412 0x200403f81530c12) (w 0x1d6409180b9003e 0x1b2c52386d8844b 0xd8417680490b52 0x160c2728c1304f2)) (q (w 0x16342e3880b0aee 0x165440187591002 0xc4e00f832b0412 0x3341538b1d049d) (w 0x20043f083130652 0x48c05181b3003e 0x4e405c8d0f044a 0x16540f58802844b))) (q (q (w 0x2e4687801f0f6e 0x288c03f825483d7 0xd8417680490e3e 0x20043db8d4d04f2) (w 0xcb414e80a30366 0x7c112832f0412 0x304a024c1eb0eb2 0x171c1648a1117d2)) (q (w 0x12468741eb8412 0x952024c3430172 0x28c0d9801f012e 0x1b2c53086528173) (w 0x9643db80b90eb2 0x315205cc17b0e3e 0x1654401811f0092 0x192435a86cf1a1e)))) (q (q (q (w 0x47e28480490f9a 0x47c31d86050171 0x9c437f8355066a 0x1ff402487cd06b2) (w 0xcd42e4852513d6 0x243402487cd06aa 0x171c2bb85a90daa 0x13943e68355066a)) (q (w 0x142468785951006 0x27ac3fe40b98092 0x170c3ca8525141e 0x16bc2bb84530a76) (w 0x193c431890d0b52 0x200c27280b90c9a 0x2e62848d0f0b2a 0x26143ca83251a61))) (q (q (w 0x24c208fc57f18d6 0x343c62a85bd0172 0x28ba05cc0490a12 0x1d6462081530dca) (w 0xd5c3248dc30c0a 0x25742c68407066a 0x221c03f80490f9a 0x6cc109825104b2)) (q (w 0x7c05c88050146 0x1b946e18c40844b 0x9644438049066a 0x28c0d9821304a2) (w 0xc4e00f80b9100a 0x6a40d68bf50535 0x2b24203806b1152 0x221c024853b155e))))) (q (q (q (q (w 0x28c0d9821304a2 0xc5e00f80b9100a 0x22a419fc09b0eb1 0x2a0c091806b02a6) (w 0x6cc443807f0dca 0x46432486050146 0x2e4402822511a6 0x1f8400f80490f9a)) (q (w 0x4c41364351862e 0xc4c541426d8246 0x9b618b835104da 0x28c0d9888700fe) (w 0x234c08c86490c0a 0x1f3405c8805044a 0xc4e3f0801f0092 0x200c2b28a8f081d))) (q (q (w 0x94412c83130b2a 0x202c05181b30426 0x234c08c864f121a 0x1f3405c8805044a) (w 0xc4e3f0801f0092 0x103c401859504d9 0x2434189851f0a4a 0x464324864f0c0a)) (q (w 0x964112880b11a6 0x84c443825100fe 0x1243e680b9100a 0x1f8400f80a30366) (w 0xd144ea85c4803f 0x28e10989588093 0x373a05cc1e50bd5 0x372c12a84e1074e)))) (q (q (q (w 0x343a0f2c4f90392 0x89600f88070146 0x137410985290091 0x201c11284bd128e) (w 0x19740144225803e 0x16a41d084f10d4e 0x234c63383b30b56 0x163c47888631016)) (q (w 0xf7c1ab86490c9a 0xcd445082590f9a 0x76c27c8c591346 0x12459f8633080e) (w 0x14a42908947099e 0x9b600f8807097a 0x152c12c84e310cd 0x20fc40343138a9e))) (q (q (w 0x20fc25e4317803e 0xd4419a8cd086a3 0xd463e6828f0dfe 0xc5e3198345062d) (w 0x1e7c18b835118b1 0x251c00f8807044a 0x12f4136820f03fe 0x201c25e852913f6)) (q (w 0x16c002426d803e 0x816102864c80b7 0x16142e386231719 0x1bfc69b8b8e86a3) (w 0x1f3419a832719a2 0x1f844af8bdf0b92 0x201c294879f1002 0x343c4ac81ff003e))))))) (q (q (q (q (q (q (w 0x9b4112801f100e 0x83c0fc8316844b 0x201c4ac8c7b1142 0x343c112826d003e) (w 0x31ec6178958844b 0x247c29484ea84db 0x259a1e5cc831676 0x51a233c21900e2)) (q (w 0x1e7c2338759011a 0x7ec5aa831506ba 0x201c146834306c2 0x227c19f4147803e) (w 0x1a4c067860f1152 0x2e9443884af0aee 0x1fc38f880b0ffa 0x33c63c8b50819f))) (q (q (w 0x9545d6855107be 0xbb41ae88010fc2 0xd840f781fb062a 0x3742067c343051a) (w 0xa7419781230cd6 0x33c0a383430656 0xa341b082ed062a 0xd0c11287b70c66)) (q (w 0x241a067c01f100e 0x69c29a82870b2a 0x7c403835d044a 0xc562c1899c828f) (w 0x33e1128147019e 0x61a0a3ca7d0939 0xefc0a3812f0272 0x13fc5c58551171e)))) (q (q (q (w 0x200429983851216 0x2c8c10982110b02 0x17243f085831896 0x8942e385830c66) (w 0x51e00f8807019e 0x54c0aa80ed17e1 0x3212233c083067f 0x119c3ac8bb9077e)) (q (w 0x2e3c25686ff19e2 0x2e2c2a887fd07be 0xe141cb890b09fe 0x1b442ca84bf13b6) (w 0x1f843bd87ff12be 0x1cf440087b70fbe 0x18141a28c4b0692 0xd5432888ad0c92))) (q (q (w 0x201c112858d11a6 0x33c3e68335003e 0x1534102835488d7 0x15fc2e0880b11a6) (w 0x18cc625846b0aee 0x201c0a38335068a 0x33c3e68225003e 0x8162f48cf0828f)) (q (w 0x99425689251a2d 0x1bfc3fe808513e2 0x23c443185ed115a 0x19441ef8b8f01a6) (w 0xc4c324864d0c9e 0xd242e083550e7a 0x1f7c3f087ff066a 0x1b22069c5771002))))) (q (q (q (q (w 0x172429985290ace 0x160440588d301a6 0x7c40387b70afe 0x1e7c06787cd044a) (w 0x482069c1db028e 0xf7c02b855103ea 0x12ac256871f08a6 0x8a189c4ff1432)) (q (w 0x2e3c37f808504ca 0x15c09081f50aa2 0x16ac4928453174a 0x33c432f85e903c2) (w 0x1ff418984a30942 0x20043ef87e10ffe 0x193443188f103b6 0x1944456864f0bda))) (q (q (w 0xe5c1aa86490b46 0x1fc472402389fe 0x9643658c0b03eb 0x8c5c58b5113a6) (w 0xe1406e80df09fe 0x6ec4ed889905be 0x16546228803097e 0x201c40087b70fc2)) (q (w 0x18ec39e8225003e 0x1f341aa86490b46 0x1e7c4af86d1019e 0x201c2e383350692) (w 0x8942a98931003e 0x89431980d318aa 0xcaa011c147019e 0xd1418b8c0909d6)))) (q (q (q (w 0x89401181a9054e 0x7c4038cd3028e 0x8e0dd891c803f 0x1982067ca770f61) (w 0x36ca069c45508b2 0x163469141478106 0x89600480070b22 0xc4e1f483e30cc1)) (q (w 0xc5e210841f055d 0x221c541803b15a5 0x4542ca8938872f 0x12f427043e38422) (w 0x25ec0ec43e98b2a 0xf8c474446b84ae 0x12762e787711576 0x1a02259c59519ad))) (q (q (w 0x15cc222832d06b6 0x89424c8beb19c6 0x1ec400480071a46 0x12cc3df838b003e) (w 0x37c00387b5072e 0x42c5bc8259003e 0x12740ae816f02d2 0xe2c2ca87be844b)) (q (w 0x89609c822486b7 0x89404d80991571 0x2a0c2de87c0893b 0x126421180d10f8a) (w 0x26404d8771093a 0xecc6424225844a 0xe2c47883d7093b 0xac25a87c08967)))))) (q (q (q (q (q (w 0x34422380f31506 0x22ac33d869f0166 0xf5c472866d0136 0x45420883b301ea) (w 0x8f409c893f190a 0xe2c38b85530296 0x1a242568cf10bf2 0x1cdc37b83ef0966)) (q (w 0x1efc38b815f02ca 0x1eec55f8ac108b2 0xae11287b90f66 0x1ec41ab8259158d) (w 0x29ec19a83451546 0x1f041098aaf127a 0x1a4c42e81390b7a 0x12bc34484b30f7e))) (q (q (w 0x8943dc83ef0056 0x2ce2948a5e8057 0x4541cb8c011a45 0x1bdc04b813911ca) (w 0x10f42a987b50056 0x7c08588e48057 0x24fa079c09b0056 0x2aec08a87710842)) (q (w 0x154c015801f01e6 0x1f1409889a48057 0xdec03e40f38056 0xcc28280b102c2) (w 0x9542a88771038e 0x32f44b682830422 0xfbc1f686f70f86 0x1ee411e83df154a)))) (q (q (q (w 0x1f142c68595044a 0x1dc203ec0f30056 0x3cc47488e50136 0x3cc06f88d681e7) (w 0x163446a87b900fa 0x1efc1c582250b2e 0xac49987c50b2a 0x12bc2f6868c8057)) (q (w 0x1184580407d814a 0x8962398c9e81e7 0x267424c86db0659 0x4f435943978686) (w 0x1fcc3d78ac90967 0x8440eb44b5839e 0x73c3f987af096a 0xd141a3801483af))) (q (q (w 0xcca0ebc1c503ae 0x1ac5fb42e785ce 0x75c25cc257096b 0x8d400a44dd8422) (w 0xb2e1658251167a 0x337a182c30505d5 0x1d92275c83911ce 0x26c09183b31856)) (q (w 0x84c557852300fe 0x251c4168ccd110e 0x2c341d9852289e3 0x19242de88f11066) (w 0xc8c12b807f06ae 0x13ac12c84f1066a 0x167c40389471072 0x1acc0eb85990b3a))))) (q (q (q (q (w 0x1e143ec84dd0552 0xbac165830489bb 0x25fa0ebc1d709ba 0x75e0eb82cb8426) (w 0xd52182cadd1421 0x1ac35944dd909e 0x13ae0eb825717fa 0xccc27581cf0965)) (q (w 0x1d92259c1d71932 0x2c7404c87d9114a 0x9446b3807f04b2 0x12cc15182e504ae) (w 0x37c41187f3066a 0x359a259c1d71932 0xcbc172825700d6 0x75c3f984b30656))) (q (q (w 0x21b43b341d78596 0xbdc44742cb8f8a 0xb963e287db107a 0x1b9a259ca8301c9) (w 0x28ea275ca8b042e 0x159c24c44938926 0xefc037897a89e3 0x69c29a890689e7)) (q (w 0x906133824089f3 0x1c2a1c9c39309c1 0x1b22282c6ed05f6 0x142e24b8a070a32) (w 0x14d61a185c90d56 0x1aaa2bfc27d158d 0x15c425f85b50a2e 0x1b222b2c5950aca)))) (q (q (q (w 0x328c1ab45cf8832 0xf241d086608bcb 0x15042a184af085a 0x5ec40b83ed095a) (w 0x22c07487090bb2 0x54c0a88a35010e 0x1cb4302890d115a 0x30cc324864f0ca2)) (q (w 0x20943fa878f06ae 0x17ae6ce85408bd3 0x166c2c88bd50a79 0x20e44fd852507be) (w 0x184609e86968bf3 0x28d4305890d0bf1 0x5fc38484b10ece 0x1fdc20c89af1716))) (q (q (w 0xe5a2fcc123104e 0x297a2fcc5f90b22 0x188e1c08a0f125a 0x273430483b50085) (w 0x1f14070865305f6 0x5dc091874902b2 0x1cb441a849b1072 0x144c6cb883d13fe)) (q (w 0x188c229847508ee 0x1e3c1e0817f0e12 0x10f43b388250fea 0x10c2fc84968087) (w 0x24c40a685348a27 0x10f409184951266 0x1c24041817d0e5a 0x536289876702fe)))))))) (q (q (q (q (q (q (q (w 0x10c0a685f90931 0xabc0048bca8087 0x5ac0b7881710ea 0x1eb43fb8139065a) (w 0x4ec3798498829b 0xa1c1468a088a27 0x17e621e8d8e850f 0x2282029c0530241)) (q (w 0x482311cc7b03f2 0x16441ca80cb018a 0xdec02b87350636 0x21d4566405786fa) (w 0x2b5434946338b6a 0x18fe046826713ba 0x3712334c2f5160d 0x19cc1e246a78766))) (q (q (w 0x1fd43c7808d15aa 0x26fc44c43c5904a 0x345415746af85ee 0x18ce31988750a52) (w 0xb5e45282d711dd 0xcac09181ff1139 0x35940a946b1973a 0x2e743588123066a)) (q (w 0x81401046b184ce 0x29c25684af073a 0x17b4456824507b6 0x193c328886b11e2) (w 0x1e92010c3ef0c92 0x4b2102c481090e 0x15843bc412d8692 0xbd416f44818ab2)))) (q (q (q (w 0x18b4488448781c2 0x392316c2650102 0x1b6461446d5811a 0x35b443646dd8d4a) (w 0x9dc07d46e781e2 0xa8c3c982510e3f 0x1de61c4823e8e7b 0x8c605882310431)) (q (w 0x30823bdc34715e1 0x1d823cfcbc311ee 0x2bf440a47af811a 0x84c28f47b79972) (w 0x1fce1f883da8fc3 0x1bda400c39f1b15 0x39c22248058106 0x1aaa420c45d1047))) (q (q (w 0x10d454b484f912e 0x167c433c9ff0d92 0x22a6525865290df 0xbdc0298ba708d2) (w 0x205c67086970ec6 0x23b40388b5d0246 0xb4c19683851716 0x108416882cd13aa)) (q (w 0x1b6c21a844f0892 0x27fc36488671596 0x1f1441e87f7103e 0x236c54b42d190de) (w 0x16442d885850dc6 0x2ec6dd42d185a2 0x2e340f78b3d175a 0x16446db8a970866))))) (q (q (q (q (w 0x154436885c30b8e 0x301205dc4fd04fa 0x2ec50442d3864e 0x13ee168895d09f6) (w 0x32c20f2c27d03c9 0x45454a45b18272 0x21be3fb827d05a6 0x126c4378309077d)) (q (w 0x9f416984fb13fe 0xb442e383471412 0xb442e343098fee 0xb2a168c309068a) (w 0x26640fe43098106 0x182418680510d3e 0x1ddc0a9872d0a22 0x4e43b1808d1a5a))) (q (q (w 0x20d4691838b0246 0x126227dc009000e 0x48421b8ced14ea 0x7f427f83850872) (w 0xc3402880ff05d6 0x13ec47a44ff8fee 0x24cc67384f91b52 0xb44072859d0b3e)) (q (w 0x23d227dc5a305aa 0x13ec27c81cb1b52 0x13ee16885a30b3a 0x23d44ff81cb09fd) (w 0x124c2308da90e5a 0x167c49984f919c2 0x207c27d859d02b2 0x20f416a82d101ca)))) (q (q (q (w 0x2b5433944938b26 0x2ecc3848af904ca 0x12c4396817b07be 0x1fd43c7845308c2) (w 0x1d8c16880e5104a 0x2b543398af889f7 0x12c4132808107be 0x207c0bd89d30e12)) (q (w 0x1fdc41287f50f1e 0x2e9a27fc2d101ca 0x1d8c27d84ff1a5a 0x167467382d101ca) (w 0x1a5c5fb88e489f7 0x24fc09c86f305d2 0x205c6d489ff09f6 0x1a449984f919c2))) (q (q (w 0x20f4249859d02b2 0x124e16882d50b26 0x1ba427cc897055d 0x1bcc44584fb80ea) (w 0x20d649f8139190a 0x126424d86f309f5 0xc9c5f0821889f7 0x2cfa437c4fb027a)) (q (w 0x30e438448ab835a 0x1cb4324817b0c0a 0x101a45bcc3306aa 0x22ac2e38bdb0592) (w 0x1264379888a917b 0x22f419a88b70246 0x20d43b180e510de 0x1f1441e82f705a2)))))) (q (q (q (q (q (w 0x21bc45e48b78926 0x232e3ed834310df 0x22de24982d1116e 0x21be168849310dd) (w 0x234e07281231789 0xf7c0de48d985a2 0xf64037889f176e 0xecc5e083bf011a)) (q (w 0x181447888d90936 0x282417b83550c92 0xd141a3834919c2 0x1d8c43783350686) (w 0xb4407289ff106a 0x205c41e84930f8a 0x164454b41bd916e 0x1814660489f86fa))) (q (q (w 0x3194324892d174e 0x227c1c2843906a2 0x15442a683d10b82 0x21bc1a38a0909fa) (w 0x338441a876312ba 0x1fdc40f81bd06ba 0x6f624982d101ca 0xb443e286691195)) (q (w 0x20f21a8c1bd04b2 0x164c4998ce701e6 0x2341a882d50b3a 0x1b52079c2d101ca) (w 0x3c4496435185a2 0x163c67381bb186a 0xb440de825901ca 0x8c12244938f8a)))) (q (q (q (w 0x240432480f110d6 0x96407282f706b2 0x1f141a882d1037a 0xb444658493107a) (w 0x23d414781868047 0x27fc56284ff1b52 0x24cc51d8ce719c2 0x16742c9859f0f0a)) (q (w 0x3cc396802305aa 0x8e16881bd0296 0x7dc25881210311 0xb8c17484b7051e) (w 0x338421c85c311ea 0x10dc4c48da91476 0x167c3c286f3142a 0x39441a893f158a))) (q (q (w 0x6f401187670272 0x26bc5c5402385a2 0x6f648b86c881e7 0x10f454b42d193fe) (w 0x1704195435186f6 0x1e5452f8acd159e 0x109221bc37d06f6 0x10da21ccacf1156)) (q (w 0xb540118009125a 0x124e1bd8a96886f 0xd461be8351086d 0x1f142cf837d0925) (w 0x6b4157435186a2 0x2400386e90432 0x240038d22886f 0x1924466835489ff))))) (q (q (q (q (w 0x4e43b18a0d0c0a 0x338417b84ff0246 0x1d3c21c883d13f6 0x1fdc40f83510046) (w 0x282227fcd0f0f8a 0x21be1a38327157a 0x1c2452f8b830b92 0xecc0918763139a)) (q (w 0xe543718d23127e 0x13fc1c0889f93ee 0x2400380231072 0x23446688a489ff) (w 0x33843b1826701e2 0x27dc1ca89fb127e 0x2401188390702 0x10dc44548b79a1e))) (q (q (w 0x232e0048139086f 0x27ea21bc009086d 0x181432482e50872 0x1d8c21b8123141a) (w 0x39445b874f1196 0x8c41c8d0f09fe 0x1f143fb881f06a2 0x207c1a881bc886f)) (q (w 0x172227fc4370fee 0x27ec67086b10dca 0xb9468286b0916f 0xb96011883919c2) (w 0x86417283431179 0x181445b86490a6e 0x20e427f808d02a6 0x39400480070046)))) (q (q (q (w 0xb9609188cb0ec6 0xe1404683cf116d 0xb9424c849b0832 0x20e407288cb0ec6) (w 0x207c1a880090046 0x162a172c4370fee 0xe045668c090b22 0x126c1e785c30012)) (q (w 0x3a425444ff886e 0x5440a9826f04d6 0x1b6442e860f06b2 0x171c5ea85770b52) (w 0x257441e82f70b36 0x1fd43c782b1068a 0x6c0118839104a 0x1d8c09184370f8a))) (q (q (w 0x17a2254cce10272 0x171c19a886f1b0a 0x8c41c858b0246 0x1d8c1c082e50f8a) (w 0x13fc2548ce10272 0x119a254c4370b22 0x1afc3308b130c1e 0x27ac232846316fa)) (q (w 0x162c5ea89f9059a 0x205c1f68591107a 0x267402185250aee 0x12a41a7859b13f6) (w 0x4e409787630e92 0x1e3c1c083c109fe 0x8c41c88250fea 0x6f417284370f8a))))))) (q (q (q (q (q (q (w 0x1fdc40f8351086e 0xe0444f859f037b 0x2400380231072 0x1b2420c8a2885cb) (w 0xd440048023070a 0xb9617287f7103e 0x205c0a6804313ed 0x2f7443a834313f6)) (q (w 0x10e17280e5037a 0xc940a6c08d0d61 0x27dc09c85c90ec6 0x8c41c859f1a46) (w 0x3940de8009000e 0x10e0218ce105ca 0x1b24642839b0ec5 0x3940038839077e))) (q (q (w 0x564670838505ca 0x1fdc1a880430e9e 0x10e0de8023103e 0x1a5c0acc13b13e5) (w 0x132c5658794837b 0x2f1c0d480230932 0x8f40de881f027a 0x1b6c19941bd8086)) (q (w 0x126c26580750f2a 0x6f2172c13d0932 0x144c34b41bd8b26 0xe6e09d861086a3) (w 0x223a21bc3471411 0x8f4289446795c6 0x13fe02186970953 0xcc22f4c4cb0e9d)))) (q (q (q (w 0x295a106c347041a 0xe6c2128b8316d2 0x17a41bd81bd0086 0x207c3fb802309fe) (w 0x6b4157820c8bd3 0xe6c27f800f0bd2 0x8c17281bd0086 0x6f611e804306a2)) (q (w 0x2f1c26584f30935 0xe6c40f81150422 0x8360de80e50086 0x330c42e8dbd0e11) (w 0x233c1eb8bab0ce6 0x339c6cd84b10716 0xefc1e6858f0b66 0x32c20880231072))) (q (q (w 0x343c24d83b3018a 0xd1c50483351566 0x302420e858b065a 0x83434b849901a2) (w 0x170a1a8c0430736 0x8c1a8879513ee 0x10c10686971566 0x7ac196420d99c2)) (q (w 0x394106834314f6 0x207c021839b037a 0x1a6c03040238046 0x150c21684a308b2) (w 0x19cc1f689dd095e 0x2a5a021c6bf0d26 0x15042928a5b1482 0x1de20dec4b107be))))) (q (q (q (q (w 0x272c2228443024e 0xecc5d38a6f01c6 0x121450f84890782 0x10c40981bd08a6) (w 0xd5c3a286490c0a 0x207440f83350692 0x16f43f787ed0f0e 0x1a04339843d0046)) (q (w 0x2a5a021c5a30d7e 0x171c2c285c913ee 0x16f44198043037b 0x2a5a021c43d0046) (w 0x17242e385330b0a 0xa3c2a841eb887a 0x8361ef83ef0e0a 0x2a5c37183cd0a95))) (q (q (w 0x2ea463285850b82 0x12ba1a8c4fd08a6 0x129c0f58351041a 0x1a4c21e80230b7a) (w 0x2be467341eb89fa 0xfe4242858f07fe 0x16f43f7881f07be 0x35a4258420d8046)) (q (w 0x10c0f58813041a 0x1fbc40f8c0f03b6 0x19cc0a580230b7a 0x10f41a381bc8087) (w 0x7ac4ae804283d7 0x7ae14185508087 0x8361f688671065 0x172443389f70849)))) (q (q (q (w 0x32421a8c43d0b8e 0x16f43f7858b0702 0x348a1fcc3450046 0x3bc1ce807b00b2) (w 0x29409180b707b6 0x28d40418d75014e 0x12c41ef84050e0a 0x1e54039841d0866)) (q (w 0x20742e189f7152e 0x16f43f787ed0f0e 0x110202cc43d0046 0x21c04583d5047e) (w 0x12ac1f08cf10f42 0x204c4f8845b095e 0x18142f683f900b2 0xd5c3a286490c9e))) (q (q (w 0x1e1c40e83350692 0x1a4c34086730fda 0x8c2de8043106e 0x162c3bd8d3e80b3) (w 0x1642e38351035a 0x167467340438086 0x1ee2a184e500b3 0x1a202ccaf900b1)) (q (w 0xa0c2ce8255039e 0x16403f80830e0a 0x3734072807b1066 0x1f0440e87870fda) (w 0x8c2de883705ee 0x23c4021885d06b2 0x166346890d0d12 0x339c271838b0ab9)))))) (q (q (q (q (q (w 0x1c14141859d0aa2 0xf7c1f683ef1066 0x1a2433c884b00b2 0x1e1c3f68dcd01ca) (w 0xbdc3e0845b103a 0xd6401185bd106e 0x171a02cc04310ba 0x116c02c84af041a)) (q (w 0x20dc1ab8335087a 0x8c2de804310ba 0x28d40418d4680b3 0x1c143a2883307e2) (w 0x171c0bd817510ce 0xc0439480591026 0x10f401185bd106e 0xcd41ac85f10c1e))) (q (q (w 0x10e021885d06ae 0x2dc077814300b5 0x28d40418d75014a 0x16e2c78ce680b3) (w 0x21b430588b115f2 0x21e007815880f7 0x28f2053c6791511 0x1d8c18088b90aae)) (q (w 0x4245d38bc90246 0x338419a80ff05d2 0x16f42c988370686 0x2de2cf8d0f0046) (w 0x56617583251a45 0x72c2cf8da9016e 0x303c04387ef008e 0xd1401185bd068e)))) (q (q (q (w 0x9942028704816f 0x1d8c21980430962 0x5741728499152e 0x2fdc17483bb1026) (w 0x1c09e8a5700d2 0x16746878da9016e 0xd0c67083470b3e 0x8c2de8593106e)) (q (w 0x36a4171404381ca 0x5d620c8498816f 0x4f41a380b70085 0x1d8c09c8d22816f) (w 0x343c4d885571b7e 0x2dc2cf8ba70046 0x1924326867910c6 0x10c176830d06aa))) (q (q (w 0xd0c6708335010e 0x20dc1a28347181e 0x10e01185bd0b26 0x562043c2a901ed) (w 0xc34043804701fe 0x84425c4087838a 0x10c0e287ef010e 0x8c2de8347181e)) (q (w 0x33a2021c59f068a 0x192433c84410b3a 0xc0445c83550aae 0x343c0218ba71792) (w 0xd0c67083350b3e 0x8c2de8593106e 0x20dc1c5805a8087 0x39c2b08481088e))))) (q (q (q (q (w 0x192433c8d0f1976 0x10c3e082f506aa 0x338419a80230b7a 0x21e2c8805b8686) (w 0x13944098b8b1065 0x16a449281c108a6 0x17442ac861f1172 0x4944b7802702ea)) (q (w 0x3840aa8123024e 0x16c43b184871866 0x21c41b8ab3055e 0x1e1c40f823d00b6) (w 0x303c0ed87ef0fda 0x18ec3028345068e 0xd5432688630c92 0x1d1402187c105ea))) (q (q (w 0xcd401185bd0692 0x173a02dc34319c2 0x20d40c08b7707f6 0x2f2423488130962) (w 0x16c08b87ef103e 0x16f41a483430086 0x1d3a05bc4530046 0x604202840107f6)) (q (w 0x2ea207bc4b1106a 0x2dc41b80f70b22 0x45c3f7881f08a6 0xd241a1804300b6) (w 0x1d8a05bc0230b7a 0x25bc07080f7906a 0x21c41b88b90ab2 0xcd417a805b016e)))) (q (q (q (w 0x10c3e0834319c2 0x20aa02dc0230b7a 0x24fc64286f316d2 0x339a043c1391196) (w 0x226400f81bb0b36 0x19244b7863b01e2 0xcd445c83550ab2 0x16f402187c105ee)) (q (w 0x2de1a18ce10046 0x39405b80870ec5 0x16f402183450fde 0x2edc40940b78046) (w 0x59403f870502d2 0x25bc47880df02ba 0x22e41aa85590c92 0x4e402d8729066a))) (q (q (w 0x1f0417b8c850766 0x338401185bd0086 0xb4c0ba41598686 0x283c25b842501e6) (w 0xd1c23b85c30962 0x36403c814881e7 0x17dc2ed8bf10bb2 0x12bc255839f19e2)) (q (w 0x16bc00f80f31026 0x22b407680e901e2 0x1d8c4b7860310c6 0x15e4325864d0ca2) (w 0x5642bb85590af6 0xbdc05b88b906aa 0x1e1c40e881f106e 0x338419a87ef0fda))))))))) (q (q (q (q (q (q (q (q (w 0x76c1a487450686 0x1f041a28347181e 0x16f402d87290086 0xe2c4f140798046) (w 0xd5c12c82d30932 0x1a4c344885d0cf2 0xd0c67083350fde 0x16f403c85911a1e)) (q (w 0x16f44198b4b0046 0x1e42c78ce70046 0x15342e080ba816f 0x303c05b84fd04fa) (w 0x8c2de8345068e 0x27b43b140b780f2 0x222c1c581230272 0x36a42c7851319ce))) (q (q (w 0x10c3e085911a1e 0x16f405b834700f2 0x2046a440b78046 0x20c42840bb84ca) (w 0x164468780f10716 0x339c0b483df0ec6 0x5ec2c784b10e0a 0x1e405b88130912)) (q (w 0x16c39480430f82 0x151203cc0230b7a 0xb445d040b78716 0x3cc2c8858b06fa) (w 0x1fbc40f80b7003e 0x1ca402187c1068a 0x12c401185bd00b6 0x12b206cc07908a6)))) (q (q (q (w 0xcfc678866107ea 0x19243288605115a 0xbdc232846306aa 0x343c1f7807a81e7) (w 0x204c07988370b22 0x1e1c40e870501b2 0xd0c67083350fda 0x10c3e083490e8a)) (q (w 0x36603c80230b7a 0x34a0a4c4fd0aa1 0x52441987e507e6 0x1fb43c3881d07be) (w 0x19241aa82ef00f6 0x3c443688a50c0a 0x338419a85911a1e 0xd141a38c0f0686))) (q (q (w 0x204c03c80430f82 0x12b203dc0230b7a 0xcfc678866107c2 0x19243288605115a) (w 0xbdc232846306aa 0x2074409807b106e 0x338419a87ed0f0e 0x1f041a487450686)) (q (w 0x303c13d80790086 0xd1401185bd068e 0x16f402d872902f6 0x3c46bc407b8046) (w 0x166c0f28d0f1066 0xd0c6708335097a 0x1f041a28347181e 0x8c2de87050086))))) (q (q (q (q (w 0x1ee03d80d919ce 0xe5452880c51985 0x16141698499022a 0x15413d81fd0b76) (w 0x1fbc2c881f30636 0x10c1a28347181e 0x1e4229805b0e52 0x1ec03f80830e0a)) (q (w 0x30fa02ac0230b7a 0x323416840d387da 0x22b40f980d31066 0x7c3278651121a) (w 0x116c232846306aa 0x339c02a883705ee 0x1fbc3f6881d103e 0x1f041a18ce1066a))) (q (q (w 0x1c1413d80790086 0x303c03d807f0106 0xd1401185bd068e 0x20c382827b1baa) (w 0x8c2de8347181e 0x15603d807f068a 0x154409817b1955 0x16f402d872900f6)) (q (w 0x3e402340558046 0x242203dc15d1562 0x339c4198af904e2 0xd0c670858f1b3e) (w 0x16f41a28347181e 0x4840208d0f0046 0x92c22d88370636 0x204c1998d0f07de)))) (q (q (q (w 0x3140688421083a 0x12643828c0102d2 0x1fc04d80970d8a 0x1d8c09c811500f6) (w 0xd1c60787ef00aa 0x16c3948043068a 0x1e422980230b7a 0x5042bd82c08083)) (q (w 0x20dc0a980a5043e 0x193c2c786050bda 0xb6467386490c9a 0xd5c477893505ae) (w 0x99432280810176 0x21c1ef87050ec6 0x1fbc40e84b102f6 0x1f040ed8745066a))) (q (q (w 0x114c02080e50086 0x303c02d872900f2 0xd0c6708345068e 0x15601185bd0692) (w 0x207407b808101e5 0x3943a287ed0f0e 0x1f0402a88130082 0x16f41a480790086)) (q (w 0xd0c67083350046 0x144c27d888a80f7 0x234a04bc0430082 0x5943b180970082) (w 0x1924302807b0e0a 0x1f0419a82f706aa 0x338402d87290086 0x1ee01185bd0686)))))) (q (q (q (q (q (w 0x1ec04bc591106d 0xcca05dc0230b7a 0x31606e88d10276 0xe042c28c650e9d) (w 0x20d40c340d386fa 0x23465a40d99986 0x21c1e087630cbe 0x1fb43c3881d070a)) (q (w 0x116407287c1066a 0x37c4098d0f08aa 0x36a406980c501b2 0x15403d88370176) (w 0x1e42298ce10082 0x303c021805b0e52 0xd0c1a48345068e 0x207c01185bd0fde))) (q (q (w 0x20dc05d80d30926 0x1e422987ef00f6 0xd1c607805b0e52 0x207c01185bd068a) (w 0x26c084815c8083 0xc0443d40438272 0x8c2de8ba71792 0x343c09c87630246)) (q (w 0x1541838c0280ab 0x73c2cf8593106e 0x4ec36281ad17b6 0x16f4020832d027a) (w 0xc34175405b8046 0x172203cc0ff0396 0x1b1419580791a7a 0x1e6196813d0276)))) (q (q (q (w 0x164c2cf8055106d 0x10402d8079065a 0x15640f80230b7a 0x6f44fb86db00e5) (w 0x16f43f785c90b8e 0x167c02a80410046 0x20da02ac78519c2 0x16e5d38ce31152)) (q (w 0x1f04229847708ea 0x16f4091834f00aa 0x1e609c87630046 0x1cc20c8b8b0871) (w 0x172402a8079141e 0x8c2de87ef0082 0x27dc0394079903e 0x4ec3f780791312))) (q (q (w 0x171c2e480230b7a 0x27dc36440738082 0x171c2e4813b1312 0x11c402d40798082) (w 0x1fbc40f845308f2 0x48c1a780550f82 0x4e43b180230b7a 0x404029405b80f2)) (q (w 0x162c49282cd0e52 0x14a03dc577106e 0x194c0a8872901be 0x1ec16686d90c1e) (w 0xe1402d85910b16 0x1fbc40f8db10832 0x1b1409180550f82 0x4e43b1813b027a))))) (q (q (q (q (w 0x1042e380c10b92 0x16f40398813025e 0x15421c80790046 0x61202dc0410b92) (w 0x28d2025c0b10096 0x21e138807b92ca 0x96462f82f7012d 0x21c38280950096)) (q (w 0x14cc4198bdb07da 0x1e402d853707a2 0x8ec56680731026 0x1042e485c70a4a) (w 0x48c1a780550f82 0x4bc09d813d0d8a 0x4e43b180230b7a 0xcb406884f880b7))) (q (q (w 0x154020805b0932 0x1ce115849880b7 0x10d429a4079865a 0xca410c8be90b16) (w 0x8cc69e8079027a 0x25e4ce89fb080e 0x1d8c38283f100f5 0x4e4419825904fe)) (q (w 0x2f6c4768b7d0246 0x6b416482cd065a 0x27ec4ce8525012e 0x1f5c02a8041103e) (w 0x8e01185bd00b6 0x1c2a020ca690eb5 0x223c07240558106 0x54c52c83dc80b7)))) (q (q (q (w 0x1a0433e860f1162 0x1664011407b8882 0x2ee2c68022812f 0x3372060c3491525) (w 0x13244d640c58b26 0x3660d5848281a7 0x42079c3830805 0x130405c40118362)) (q (w 0x3de0d683ca8173 0x81202bc1ab00ad 0x4d468140ff8912 0x5261b4823e8283) (w 0x21a0acc00f09d5 0x214010408787e2 0x61e10982528043 0x3ca034c5a300d1))) (q (q (w 0xddc02b40f386f2 0x6ae23a822480af 0x7a0a0c0990281 0x33e42d541b18b2e) (w 0x9c66341bd8886 0x1746128a250b56 0x7162ca8022804f 0x7961c580830dcd)) (q (w 0x36820f9c0f916ad 0x9f42d787d909ca 0x1b3c1aa8b2b0fba 0x110c340867910ba) (w 0x170c25b84b0840b 0x9541028453174a 0xccc604843d0046 0xd0c04b8ce3066a))))))) (q (q (q (q (q (q (w 0x13c455b8411065a 0x3406f843d0046 0x8c2c6815d0076 0x57404b843d0226) (w 0x652089c15d0c36 0x2654102c4990846 0x84401181130136 0x2d415041138666)) (q (w 0x46c16e82b90862 0x118407382fb1282 0x1b3c34086430bfe 0x4e408940b58cf2) (w 0xccc1a389668227 0x25c0898139139e 0x165460f4113887a 0xccc69286e8841b))) (q (q (w 0x7cc10242258272 0x265419982250422 0x44e08980230272 0x7ce55b83730ae9) (w 0x6ec102c4e510b1 0x8fe22d87aa844b 0x8c4ce85670a69 0xd1c1a284c68497)) (q (w 0x3940dd8d8884ff 0x263a150c1ff1062 0x794373870b00fe 0x2f5c12942a98716) (w 0xaa403f81c703da 0x108c2088371016e 0xd145ec88310046 0x283205bc5c7068e)))) (q (q (q (w 0xa8419981231b6a 0x10442ca8831016e 0x1f1c089876901e2 0x2de01180bb012e) (w 0x2da150c13d0cad 0x24da05bc0230ace 0x1a044e4885d0246 0x1b22154cb0301e2)) (q (w 0x2af45ec42b986f6 0x3943858347064e 0x281c04680830b92 0xe2c15c83851642) (w 0x20c409e813b0d76 0x160c2c0859509e2 0x20a43b487fb03e6 0x10f401180b70b1a))) (q (q (w 0x30c459c40b78226 0x1654046879f161a 0x9ec1ab8b288583 0xb0407282d304b2) (w 0xf3419a83470f22 0x281c24b85c90766 0x182c458859506f2 0x48c0a886050c92)) (q (w 0x1f644e686f885a3 0x394169825906ae 0x22c432482d10582 0x48c0a8860b0c0a) (w 0x281c2e483350766 0xde424b83cd0f22 0x2af436a42c18b2a 0x27341c586f71642))))) (q (q (q (q (w 0x1f0c3df8aa30ee2 0xc9c3c882c101e2 0x17241d983cd068e 0x1b241bc8a07092e) (w 0x4f409185950b46 0x92c04b82b90276 0x13c42c08583099a 0x2dc2d1843d03e6)) (q (w 0x31fc02042b98046 0x17243c883351172 0xdec50383b3079a 0x1d4c17b86c9092e) (w 0x165415c87510eae 0x15dc1258113012e 0x10f40f98581099a 0x10601180b70b46))) (q (q (w 0x2e20f9c9610ea1 0x16ac1aa83a1056a 0x99c43186490b52 0x1824302818b04b6) (w 0x2f0c46089011612 0x2e215cc0f1011a 0x3c46b742c184b6 0xb5e1ad844085a3)) (q (w 0xafc3c642e38cf2 0xae41aa8223098a 0x6d40c5808d1202 0x2f0c30286491182) (w 0x76c0e0422381e2 0x35d40f28dd31a22 0x1be4091800b0036 0x126c4bb87d90eea)))) (q (q (q (w 0xb940bd83df079a 0x1dec2588a0f1716 0x1b8438c87cf0c42 0x168c229846108b6) (w 0x1f443e487d701e2 0xae63e983850782 0x190c367802710d9 0x272434086790c1e)) (q (w 0x154c3e482b90886 0x70215cc0f10046 0x309422386210716 0x18ec33c85d7033a) (w 0x19240c780bd0c6a 0xcb419a835512de 0x283402e808b0246 0x2f60788bc310da))) (q (q (w 0x198c30a84c1085d 0xf0411181c10c3e 0xcd415a88df070a 0xd54016838b03ba) (w 0x3094512844706b2 0x218c2ee867b0c92 0x3c405e86090c0a 0xb6154845f08ae)) (q (w 0x1b9c041817b0df5 0xb41b2871b0fc6 0xae4154846108b6 0xdc405b824b0aa6) (w 0x10420d84230822 0x281457a402d8046 0x12c45c5817b079a 0x10f422988d5172a)))))) (q (q (q (q (q (w 0x293c220419d8f7a 0xe141ad85a3033a 0x25c01687bd0f62 0xdc405b824b0226) (w 0x8c020841b0822 0x8c52782d6805b 0x1ec40208411016e 0x2a120cec24b012e)) (q (w 0x35640418359087e 0x1bdc1ef87c304e2 0x2e540bd84b11716 0x1ec40ce845311aa) (w 0x168c125843d012e 0x10420d8371016e 0x676016837f0046 0x10401185670f29))) (q (q (w 0x20420eec02d06f6 0x2f2111c38b0b2a 0x1f8c22386810c1e 0x7745c587cf0446) (w 0x10441b8824b0aa6 0xdfc01180410836 0x114c0ce80f1005a 0x1f22016c0b708b6)) (q (w 0x1b3c43680270552 0x1a0433c860f0c86 0x3c40168b031392 0x92c0118553033a) (w 0x9e0208411016e 0x2442016cb4b0eb5 0x2c9205ec2650042 0x293433c84410b2a)))) (q (q (q (w 0x1d820cec7530822 0x9c42ef84e50b2a 0x12c43b286f107be 0x1c3c3ad8b8b02f6) (w 0x674229846108b6 0x44c013875f0ea6 0x106c1b880b70496 0xd5a013c0230082)) (q (w 0x217430785f100b2 0x1f0c1ef86bf04e2 0x16945c584b1019e 0x1ecc21e845311aa) (w 0x335417b876f0f7a 0xd6c03d40598b46 0x168c66a80590106 0x8ec025405985ee))) (q (q (w 0xa8414187710a9e 0x1ec03f808d01ca 0x2e3c2ca87bf0716 0x106c211841106e2) (w 0xb8c344404b8f7a 0x30402587c31696 0x7cc02c817b0f72 0x8c208841b0226)) (q (w 0xdc412585a319c6 0x2dc01382f70082 0x1640bd88d5012e 0x10441b8843d05ee) (w 0x338c01180410836 0x2dc01381f30b46 0x12e04b81130496 0xa8465282831559))))) (q (q (q (q (w 0x2d2c03f80e50fb2 0x183c344886d1786 0x272434086790246 0x5ec3e7845b1606) (w 0x7946d0405981e2 0x12c3d880590df2 0x108c0138ce303e6 0x8c02083710822)) (q (w 0x168c1258113012e 0x25c0d88027816e 0x2d8424d40418046 0x237c60c404b94d6) (w 0x21438340598686 0x2de1c5879e80f7 0x2f0a067c89701f5 0x3c04e4113917e))) (q (q (w 0x7cc3b4419d8012 0x1f6417b883a8363 0x31bc3ec41dd8f86 0x1f3c3ea87dd0e32) (w 0x7ce4788d8083cb 0x88e63582391309 0x8e61ec8b0b15f9 0x1d92125c29d17b5)) (q (w 0x9f438f42a1811a 0xab462483328553 0xbdc4b742ad8276 0xbdc31d8a4c8573) (w 0x5b43e742d79132 0x1efc078876085c7 0x14c411785c885cb 0xc364588c2085d3)))) (q (q (q (w 0x1c9a18dc1c701c9 0x282c22187bf01ce 0xd6e03f83dc86a3 0xf5c1e1836700c1) (w 0xdfe33f8a2686f3 0xb921c0c5071059 0xe0e22184410716 0x103a1cec7a91695)) (q (w 0x74c12b439f8d5a 0xf0616480408777 0x6c417d817d0e1d 0x226a1e5c7690ea2) (w 0x9a428343cd89ca 0xa7402043d1810a 0x1cac08c805a87ab 0x372a02dc71d0e32))) (q (q (w 0x28ac06c43f3851a 0xca402040d98a52 0xfe6133854087eb 0x2fe21fdc93d0045) (w 0xfee1a383fb1b2a 0xffe3b484610e1d 0x704100825d0485 0x17d430e85cd0c26)) (q (w 0x10ac15b80db0be6 0x2fc08d804505be 0x177423d838b071a 0x23f451189e70bf6) (w 0x370404186090c16 0x1bbc39987410e76 0x5bc39880e102fe 0x1e1439b82fb08c2)))))))) (q (q (q (q (w 0xdcc1b7852281b7 0xade08c81c18426 0x110a1b9cac30961 0x100e33c863b0ab6) (w 0x10ae01182a70081 0x220a218c3a10a4d 0x2921d1c3a10746 0x17bc45680c3028a)) (q (w 0x32cc3ad40a587ee 0x6ac25841458f72 0x23e221cc7cf0f96 0x167c671443f93fe) (w 0x1f743ea871918de 0x11e645087d888af 0x120e63d86230525 0x1f720e2c5090389))) (q (q (w 0x16643d844878b1a 0x1f641f883d10913 0x116c24344938df2 0x282c2298b8b0f9e) (w 0x124c1ee866d0cf6 0x24c2ca87d5166e 0x106c596877501ca 0x12641d984110846)) (q (w 0x1fc3e587d30936 0x1dd2243c0070f9a 0x165c2438bf7134a 0xc103448782b6) (w 0xe2e985d50c4a 0x325a244c6e70911 0xf74339860f0b32 0x1f3403f849f0766)))) (q (w 0x48c20a44938b2e 0x1d4c03f84110926 0x16542438597166e 0x1d4c03f8b370912) (w 0x16542cb87cd090e 0x82b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312457168329683110405433559679010),(2,19948530528354027813552134),(5,1026919682631073927),(8,8412526041763293757582),(10,1080962878159519856),(12,5387097863744825712655),(15,14362787926),(16,6510901100098929594213157218484241),(17,1982698),(18,8376917447770183825685918350065698),(19,15704932439),(20,100957333674372041076719688),(21,100067303481398),(22,12987516721077057945630),(32,1917106),(33,100617059295367),(34,84629271881429188815798289),(35,873791246241448070),(36,15839174826),(37,614091407910364028254190846106),(41,65289410679054060817121415),(42,1116971880478400527),(43,9187568535829147361433),(44,106114953085096),(45,96722921064777190310608920),(47,91284894117780385517895718),(48,6774587281134231325916529580097602),(51,126033247002113479417102347),(52,1035928528602734689),(57,1089971177462849690),(60,1089974476131958938),(61,1080943082922696719),(62,29319698112926089977380876),(67,4169450585154323169297),(75,1917111),(80,9150666050926625734753),(81,132506923581615),(82,1062186709440144928164131512334),(83,15237537589268316872726),(89,1117025764670005460),(90,12655011432797665943577),(91,3800421133036833464342),(92,277330306866150144393750085666),(93,2040042),(94,2028481140682462758766438785417233),(96,1458333),(97,1585329197751697425),(98,136901815599274),(103,125356339462312),(105,9150670557827942711496),(108,73451135930701871549268137),(109,68009198499163411126124569),(114,1425454),(121,9150670557277851328681),(122,716156463526002742),(123,132503567769774),(125,1026919683100868776),(126,968361341193633816),(127,73148683083344133221793945),(129,36574175471427284732747823),(136,963876435344416913),(137,2029367053930492846102),(138,1089971177127100555),(140,11806974659750917578808),(143,1121529913986072755),(148,2398328957552807895062),(150,11946680477),(153,8412634141899722317971),(155,15771885707),(160,1026919682832326795),(162,554652149554246349471216975898),(163,360328654200455185),(164,2332724718724998253256490438705158),(166,801702860441378847),(172,8929282577654084747403),(184,13577672895107229417489),(186,14430150810),(195,129204428857486),(200,194621209395299),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(206,86871284777103),(207,14905419600110310195234),(208,133602945089690),(209,873793445264703622),(210,873797843311214726),(213,1058469622054576322),(215,129205032902829),(216,9150449851754554531870),(222,62480652685583583982843168605641965590),(223,1292599619347816473),(224,15772180655),(225,10847144912192706764806),(226,1892459),(234,1035927981531660455),(235,131953677688944),(236,1035927981128999046),(238,9150666030035837517881),(240,222109201236019),(242,614090803521236679886690058296),(243,15772262575),(245,1085495067505189009),(248,91280983642259673844105254),(249,1860030631267131423),(250,10671538191),(257,2170465435547780508135207559380998),(258,36574175471421784959795225),(259,1342130966025822218),(261,129207784300717),(262,9150679535333000208423),(268,1053937981860438154),(271,3033037474736217297269997036726999103628779534),(273,16712097965),(274,36574175471421784959868953),(275,770141927713792022),(277,1089987120515678387),(278,1053939631262097546),(280,4746598883509989897574609851596936),(284,12323433926726932578318),(285,130302598029450),(287,4464634536726975143992),(288,11142342363015744405542),(292,9150666047630171045977),(293,1053945678576058419),(304,122105197422654854925770786),(310,91282791770018201899229222),(319,15235260584),(323,8929309605300572397682),(331,1080969475564880016),(332,6789194545579405934697),(336,1080950779504091151),(340,8892357563211104788655),(342,134156727967891),(343,1089971177462849682),(347,1441281085119406136),(348,4464404832802530803734),(352,2271889873847502041422045460684834),(354,12953526453),(357,86447125146319662665621518),(360,12618036865013211652127),(361,873802243371294875),(363,4464508418342739394598),(369,864778549361115200),(370,8486322015906839584791),(371,100616723816602),(372,15772000427),(380,123617129618052973334986786),(385,1859799),(386,74962330121231250302116012),(388,708174849198650676556771614737),(389,74962330121226302499750032),(390,1914070528260694047),(391,129207783759947),(392,133053524918442),(393,15053052125886106181698),(394,16309035189),(395,968389930576674995),(397,92919940833326),(398,1116998273120780440),(400,1116994424628682904),(413,30225396227354094496661532),(415,1012721392766761445256419581966),(416,12953469085),(421,57128497300369406602428550),(422,36574175471422335386771481),(424,103371643899063401802555474),(429,183628039012422),(430,16712081601),(431,7932924206644854997131),(438,117661167575174),(441,8670996659068017967298),(442,14794739153262386675778),(444,826975986466621506997858140230),(447,1932100870897066006),(448,4868347791147605219670446240555022),(449,103371643899066700337438802),(455,12027736550504451858438),(457,8560329705973458714759),(458,1089988771796639890),(459,16644579482),(461,133051309932658),(462,4169428084752198066258),(463,36574175493948582075613232),(465,34155438284886500071055374),(468,132506923507913),(470,1117024664621359272),(471,1103501219409182857),(472,8560262142083443318919),(475,1486246156249423882),(477,1040427732599685255),(478,15772303499),(479,128656552321162),(480,16443588789),(482,599197437569307554348553068575),(485,9150598470542257758238),(486,36574175471421786637598734),(488,34155954825249610090799121),(489,1080969473349263407),(490,1916979),(497,6715403057437596565643),(499,53332153016342),(500,1053969871657287846),(505,1085494517749522601),(506,15704875163),(508,13577312604387119996975),(509,1499309),(510,75264524664629064541683857),(511,9150296712869919252510),(513,1022573837773095336522956595222),(515,1089974476131958954),(518,131956429430928),(519,13577348635934797389872),(522,133603548848192),(523,1522279351851835410),(530,1080994218401956012),(533,1917109),(535,113652751966364216383176756),(536,269902968972667826779395211308),(539,1089975025753456754),(540,8670938102925468893248),(543,74962330125735402369917122),(555,614087780653141183921541357632),(563,34154552733074675485499430),(565,8486322025257252274310),(567,9187505488733838868674),(568,8412692696941886718105),(572,8671014664119134322752),(573,3481903),(575,34458297019166705230348354),(576,4464630027627306311705),(577,72846451538350338552987792),(578,9187505493132019597506),(581,1085462078800461854),(582,9150670557277784318166),(583,1117015867454570648),(590,1302603),(594,30226576963107594317611036),(596,15704678447),(601,129204562903086),(602,1171595),(605,2066283061724846407694),(606,16242262243),(607,15705358563),(611,124806650757288),(619,6973693518111768363158),(622,2398346976348290105366),(628,16376488141),(632,16443662490),(634,2434166482744992868098160277864488),(635,1085497268072161425),(641,1117024664621465800),(642,9150269686871960772624),(645,15906521259),(659,32947139713123221101887532),(661,132506923409578),(662,132506923581613),(668,1080959577744744497),(682,13208395741161340067878),(690,16309313729),(702,11142342353119804121105),(703,1085494515534741673),(709,1117027414004367540),(730,16376496321),(731,963853886832238615),(732,1121528812930728141),(735,26106282090),(741,508960090112966670),(742,14351864145614343323654),(745,14315123789751604543522),(747,14942159955973048975366),(749,15089887040847405711394),(750,3449143),(751,4169432579004432842800),(752,3514655),(753,3547439),(754,2398346971950243594254),(755,123159598211216),(757,4169450593403546238990),(758,3481873),(764,968336594128019479),(765,3449113),(766,3514649),(767,3547417),(768,1288077325875142687),(770,3383583),(774,9150593972441799458873),(775,3547423),(777,14794739135668052885538),(779,26576044138),(780,26844479594),(782,3186983),(785,132506923434153),(786,3186987),(788,2398346971951317467174),(790,2398328957002448101393),(792,34155991687194967395319822),(793,40213913716649524423405440646519726127),(794,34456821063449881121734662),(795,1089994814613504030),(796,27112915050),(797,3383607),(798,16624574905800796888285198),(799,2292159902540341457798651953037343),(801,3547447),(803,80273610948675),(809,1288059732078313497),(810,107295856132375647535620130),(812,27381350506),(813,132506923581645),(814,3187015),(815,14942313105852063088706),(818,3187019),(819,1950157048700657686),(820,2398324453952106733582),(821,12617859231),(823,115454089879566),(824,3514703),(826,3318099),(827,500915750973232424705161973518060919259202),(828,3383639),(829,3449175),(831,3514711),(833,581900733988161334595084804235),(834,15839158427),(835,711649014735487006),(839,508966138500882524),(840,3252579),(842,1116980129165262968),(843,1089951383434608754),(844,71032730654935730143445126),(846,36574175493948582075834438),(847,3449191),(848,3481959),(851,129204361207883),(852,2271889873848535144671761798807592),(853,12953469098),(855,4464404830053416173606),(856,6567549832735775514638),(857,1080944184179867760),(860,58034047809302028981575737),(861,1116972981198831736),(864,3383667),(867,1801504180029521972),(868,15705194700),(869,963870386419859479),(870,2040035),(872,16376537293),(873,1859767),(874,11677196303),(878,130568453148416927244681254),(879,508966138500882520),(881,133055269994698),(882,1089975025887764626),(883,3210102802481504575502),(884,1053940181017772170),(885,7084382987553988771984),(890,12618009843415447429145),(894,1445717610041311280),(905,684627416971264024),(922,9187505488733100589209),(926,72846193171336169176514726),(934,4169450593402942357552),(949,9187541523577433555138),(950,133056679297229),(952,819735405792378934),(954,864771402066083904),(955,333304857412976654),(957,1679533),(958,14315123807345938333762),(960,1008886590141939808),(962,1581239),(964,132506923475155),(969,1085468127255675049),(970,134156526633164),(977,4169450602750334599185),(978,74962330098709955241115842),(979,1117022464121471155),(983,1035914782559297551),(987,131956428898385),(1008,129758144512175),(1011,4464580488581832212505),(1017,1504264402646474766),(1024,297137347494756763937762803746),(1026,819734300642762767),(1031,34155991790799199368519694),(1041,12617969311017995788313),(1045,70729318567867413383168134),(1055,16175161532),(1056,12618009843414642122777),(1057,34154552728568326877552662),(1058,1504264404458881094),(1059,911181903773496907051444265040),(1060,599221013984257034767646842902),(1061,3383655),(1062,2629919),(1063,12953493674),(1065,9150621011627119288416),(1066,9150621011629736509529),(1067,69518842983037269615321177),(1068,4464580488031405129753),(1069,12987624852550708895836),(1070,3547457),(1071,2941215),(1072,2398328957551734112270),(1073,3449209),(1074,1445722007819452472),(1076,36574286196933771584536624),(1077,3383599),(1078,1288077325875011598),(1080,4464634536726706651192),(1081,1058446529558601897),(1083,4169401058203879596054),(1084,8855301946026721869968),(1086,36573843430029008950460454),(1087,8855148803293056737310),(1088,3023183),(1090,269902968788123804504984715298),(1091,129204361674894),(1092,11142297321521979711530),(1093,1089971176791556242),(1094,71635164107590728847581198),(1095,1441214007528063023),(1096,1734183115005848895502),(1097,1585329197751664657),(1098,1094481374092542086),(1099,1482931),(1102,1771099123350428139534),(1104,132506923630800),(1105,132506923581642),(1106,2398346971950243561486),(1107,106115288629401),(1109,133053122191530),(1110,3514721),(1111,2892097),(1112,3481935),(1113,2744623),(1114,195),(1116,4464634531777360658488),(1117,2629943),(1119,1292563332980850710),(1120,2066283060076048801814),(1121,229),(1122,2810143),(1123,3247018808625449877526),(1124,14094327955),(1128,116560246309013),(1130,9150593984536427307062),(1131,3579064714900986707990),(1134,12953469082),(1135,1876156),(1136,1116998823144915064),(1137,3579082729848245289008),(1138,10671538318),(1139,129204428857510),(1140,96217938968715),(1141,129758144315567),(1143,2398346971951317434382),(1144,3383631),(1145,436897547735875598),(1147,2744607),(1148,8892389114799325806786),(1149,2941271),(1150,3247018808625449869326),(1151,15772434637),(1152,2398328957551734079502),(1153,96768768483467),(1154,1771099121151404851214),(1155,9150670557827942449320),(1158,3481969),(1159,73148756901833528474550418),(1160,1441187618644942865),(1161,34156139369243293977493518),(1162,1035929631336022183),(1165,12616884267),(1166,7651246166),(1168,15839469781),(1169,2089335797133173826439968242941962),(1171,8053899350),(1172,16710942806),(1173,53803508452914286905647118),(1174,16711041110),(1175,136355750281302),(1176,8053997654),(1177,7651115062),(1178,2398346971951317467150),(1181,1116998270905163831),(1182,1925293),(1183,1720479),(1184,13872496542762075086873),(1185,87421509361679),(1186,13208332681418425950255),(1187,16242229475),(1188,129207784136843),(1189,129207784259693),(1190,129207783759915),(1191,8892393616199057277072),(1192,129207784038539),(1194,11806461178466844139537),(1196,132506923581610),(1197,1999029),(1198,2039989),(1199,16376537323),(1201,16710811702),(1204,14430060691),(1205,1117027414004408500),(1207,2398346976349900914710),(1208,12617949363),(1209,1540213),(1210,1720467),(1211,1933493),(1212,103915594293390),(1213,96218677321870),(1214,36574175471422335386845231),(1216,15839232117),(1219,72846488431799447537066040),(1220,1103514963975757970),(1221,4169401058205087760431),(1222,1058442130840871051),(1224,1540205),(1225,892989),(1226,1597594),(1227,1855617744771940408),(1229,8264825944947636494359),(1230,1999041),(1231,16711852220),(1232,16711852225),(1235,15772303565),(1236,968374535870070918),(1237,133605092835482),(1239,8412728726839155589314),(1240,13872496542762007986201),(1241,130871901818182681642713110),(1242,133602072543379),(1243,16175161525),(1244,1657386792527863856),(1245,15772262554),(1246,1585320401323089945),(1248,2398328961401300058134),(1249,6715263390866586460175),(1250,6715398548333900587023),(1251,1657386792527601681),(1252,3247018815222519644182),(1254,508947441903681553),(1255,12617924767),(1256,14094409907),(1257,8412728726838417309849),(1259,436897544447148049),(1260,8412683687543608795336),(1261,16309305557),(1262,193521630584924),(1263,129207784300683),(1264,436897547735875654),(1266,1292563883072307222),(1267,4464503924087350042638),(1268,3579064711049407315990),(1269,1657386792527921249),(1270,3247018808627060531226),(1271,1094503914349478027),(1272,193522167455817),(1274,1585333595798167632),(1275,133056813514957),(1276,4464634540575601393744),(1277,1933505),(1278,1720347),(1279,136355684163789),(1280,12322934004627232448586),(1281,4169450606599229489222),(1283,15906521293),(1284,1089970077414260850),(1285,1540287703315832914),(1286,1288077325875011610),(1288,74962330121231250302075052),(1289,13208413754460270772294),(1291,4169432588351825379376),(1293,4169432588351825117201),(1294,360326455177199633),(1296,14094516363),(1297,2066283061724846432270),(1298,11437373169657520209951),(1301,16309387477),(1302,9039967512156099321912),(1304,16308994229),(1305,1544765462204956694),(1307,11806425149669825175577),(1308,1261651),(1311,4169450606598088638534),(1313,14295728282),(1314,4169450602748791193647),(1316,7158129430352400441490),(1318,1855549572836237368),(1319,1544801198547673144),(1321,7626953570371634206016490371997718),(1322,36573253062157757336453142),(1326,680011),(1327,136355684122836),(1329,1116992773347090489),(1330,648596970684858415),(1331,15839142061),(1333,136355684122841),(1334,132506923376816),(1336,4169256925423617753102),(1337,15839092891),(1340,1925259),(1341,12953403546),(1343,136355885252787),(1344,183632065593358),(1345,129204563075226),(1347,1581173),(1350,1103515515208163498),(1352,130307900194987),(1356,4169256925423617785887),(1357,11437828095892047314966),(1358,14094516383),(1359,103915996922010),(1360,12148097178),(1361,819754099772031030),(1363,1392797),(1364,1933469),(1365,792729753027223687),(1367,129205234163866),(1368,87421443268750),(1369,1761427),(1370,1654931),(1374,788223404620783751),(1379,1040428282691272873),(1380,12617859219),(1381,136355885244596),(1382,1103514961828012178),(1384,1855545175863590960),(1385,873796744135131270),(1386,8782530966338704686193726175043598),(1387,12322888965331752443921),(1388,7158124910807975280774),(1389,8929093426470473384082),(1391,11031603344631304355874),(1392,132504104665261),(1394,4169256927622641041422),(1395,116009148244110),(1396,963870386017198219),(1397,8486511180284925698087),(1398,8966144552701491953818),(1399,1058446529491320979),(1401,129207784546474),(1403,86871082655759),(1404,1504258906229702670),(1405,1657386792259026961),(1407,1080950778497736734),(1410,569507429804273955088338509838),(1412,3209985700644520189966),(1413,1504264404458881038),(1414,100954161410866409458188302),(1415,864777994169081871),(1416,129758144512155),(1417,8929021365024385925136),(1420,8412584591307564245127),(1421,73147133340642768407642226),(1422,564559297937638673671957897362),(1423,11946770591),(1425,873801693615481002),(1426,1035914781552861214),(1427,810742502202261534),(1428,864790096045736000),(1430,7084337941660231131200),(1432,864791740279365696),(1433,13557530771),(1434,74960522106096258035064984),(1435,1035945574924869696),(1436,133603548258368),(1437,12416622762),(1438,101716571013289),(1440,12013748371),(1442,52594139911488624389079174),(1443,15772434605),(1444,96218878525582),(1445,193521630584920),(1446,111225640025577860217970735),(1449,176476985573390),(1450,132506923630768),(1452,968370137823658119),(1453,14429667475),(1455,9187505475537685807239),(1457,968383331963191431),(1458,8929070910122409279634),(1459,480374841093338395980164317318),(1462,1035927975692394550),(1463,1080987619922960528),(1464,12148162730),(1465,183632065511438),(1466,129207784521903),(1467,8412728724089973784721),(1469,8892141388778314014750),(1470,12953518256),(1471,1657386790648520752),(1472,13578244852258764759088),(1473,16712040629),(1474,1121528809910419486),(1475,134156593750204),(1476,1067482318397333658),(1477,8892357587952599728322),(1479,8892357580805304238225),(1480,1720477),(1481,83568655515672),(1482,9150404799260976144438),(1483,74959009283906837427200087),(1485,1117015863091470423),(1486,6567734480320564944910),(1487,13208337187767973240879),(1488,131955691233424),(1489,188030850195478),(1490,1117015867252736089),(1495,15101263953),(1496,8855504605810728960144),(1498,127004197142558),(1499,1504255606821888014),(1501,7158183473546855112838),(1502,134705946468527),(1503,1080963972637270070),(1505,157233317142550),(1510,873798945037435014),(1511,1504313883556061198),(1512,12322934004627232448526),(1513,869281597085065246),(1514,9150675058121249792105),(1516,1116991675178483832),(1517,1053945678844510380),(1519,16175161537),(1521,1026921332368310440),(1522,1026919682631073959),(1523,1089950282312196177),(1525,9150548930945954291766),(1526,13872496542763753201720),(1527,1058452577677869231),(1529,1654941),(1530,1058442130840756359),(1532,133603280740522),(1533,235852828254296),(1535,122407429003676895716900930),(1538,873795096478564507),(1539,1022418831984132266),(1540,12148162714),(1542,8855473062466562695215),(1544,103365838479507),(1545,1026919682631098536),(1546,792729753094529159),(1547,98967590600851),(1549,963870386016215063),(1550,2951812344557387202574),(1551,9150620988537844391975),(1552,1504242962169978911),(1553,12322888959833321889823),(1554,11437373169657520111647),(1555,10588822941716789379103),(1558,1008893184392421391),(1560,1441214007528095791),(1561,2398346975798534291481),(1562,216198623187427350),(1566,15772016797),(1571,1950089428668399654),(1574,129758144340138),(1575,1657386792259166225),(1577,1072108970797933207916078424086),(1580,1085496718316142761),(1584,227051231723537),(1585,1292568831210217497),(1589,16712097980),(1590,914292848843767825),(1591,4464621029226963206169),(1593,436899743470403601),(1597,132506923434160),(1598,8892357570357997478059),(1600,1771099123350428106766),(1602,1654943),(1609,1360122824748253201),(1610,1441218405574606903),(1613,10588822942266880737311),(1614,16644423837),(1616,1771099121151404851217),(1619,15771983918),(1620,3288653839),(1622,26296165934664916056399886),(1623,7158129427602614665262),(1625,3209985700644520189978),(1628,131951059804241),(1629,3210026235790281293849),(1630,96218878451854),(1631,819741997224288271),(1632,1288077325338140697),(1634,8892357563211104788625),(1636,599233708111367034672929685676),(1637,64684246680382504472526987),(1639,1089950282311655439),(1640,292766964282376209),(1641,1974445),(1642,9150404794861318774800),(1644,15906463915),(1645,13577312604388260847663),(1649,1116998272919207993),(1650,1080969470195408960),(1653,436899746356011022),(1656,123314123386407213708361757),(1657,1441187618644992029),(1661,13023865240132715405329),(1662,1090001417723068528),(1663,74961887183172657987985472),(1664,11843201539279130247199),(1667,93698687540876768562208806),(1668,113643491624268673533354039),(1669,1026919682966642856),(1670,3800466176732373319754),(1672,2066283055127776673814),(1673,16174817453),(1674,1080963428250927248),(1676,237499880914958),(1677,1058457524204880006),(1678,7158160953350030549130),(1679,111225640025575111036100625),(1680,1080990361923018823),(1683,8486367031562886520896),(1685,1090003058870198353),(1686,3800425643783286415385),(1687,1089950282312065105),(1689,15237722252793272983594),(1690,11806425149670160793647),(1691,16443416730),(1692,129207784521867),(1693,4169432588351825109009),(1696,7158183477944901517446),(1697,11807033199947460124720),(1698,770200751653117983),(1701,8486322008206566809616),(1702,8966144543903720997018),(1703,1288059733152096281),(1704,873794546454118534),(1706,8855473083357954695207),(1707,72544035498842526474166311),(1708,4169256925422543880209),(1709,72542633375177580191539238),(1710,2066283060076048801817),(1711,3800281511003024515097),(1713,1121528814205796521),(1717,96768432914478),(1718,1292580927314640918),(1720,8486322025807343861928),(1722,157232243326993),(1725,4169256927621567135761),(1727,1089957978893049871),(1731,1771099123350428106769),(1734,136905438937190),(1736,129204361699470),(1737,129203958825006),(1740,133056410042422),(1745,7932964730244871307328),(1746,1089974476333301930),(1747,93469629595694),(1748,128654538801323),(1749,1508731716511252494),(1750,7084369463005371957271),(1751,129203757498414),(1755,16376537298),(1756,2398324453952576544793),(1759,12618117929806504124441),(1763,3735528645998027023593271840337698645522653198),(1766,1072086299601892661888882589727),(1771,4169256925423617695766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e2243c8951505 0x169a23cc4e309ca 0x304c43183451302 0x256429486230c56) (w 0x169a136cb4704da 0x1226431869f0aaa 0x1adc0f8894d13d5 0x115c0b284890c56)) (q (w 0x11e413687d91ab6 0xc0c3e980230872 0x165c3ed85910fba 0x1ec42cd87d50376) (w 0x368c472426d8b3e 0x91c0f8807f08af 0x149428f81ff042e 0x1f540dd83030a7a))) (q (q (w 0x8c2cf87b10b36 0x115c58741f18b2e 0x85c123845780fe 0x7c43ec895903fe) (w 0xc0c244862b0d6e 0x1f540dd85910fba 0xf7c2cf87b10b36 0x165c3ed802304da)) (q (w 0xecc22b8c1c83e3 0x7fc10b851d04b2 0x1f644ac852916aa 0x8c0f884e309ca) (w 0x1f542c887dd0606 0x9b41ef85970b36 0x85e1ef843883e3 0xf62136c53d13d6)))) (q (q (q (w 0x1ad44788b0b042e 0x14943ec84e504da 0x1f74181851f12b2 0x85e2cd87d50b22) (w 0x339431189771825 0x19c41ec83df0872 0x7fc66c82470c5e 0x6ec3e983b3042e)) (q (w 0x1f545878023127a 0x165c2cf87b10b36 0x139435a826c842f 0x14a412387d910d6) (w 0x148c28e81ff0a4a 0xc0c5878023042e 0x6ec2cb85910fba 0x167c3d8859b0faa))) (q (q (w 0x1c6423482e2842f 0x13946ad81f102ca 0x6ec2c887dd0fb2 0x167c3d8859b0faa) (w 0x5d405941f1842e 0x85c2cb85910272 0x2ce2cb802303e2 0x7c628e888d0a45)) (q (w 0x10ac5f28aab1129 0x32f412a80410046 0x2b5210bc903030e 0x8c2136c2650102) (w 0x230c0674231845a 0x10e622d844085c7 0x115e38380810ec9 0x342c5f1830705d5))))) (q (q (q (q (w 0x11e61338a16860f 0xc042308865111d 0x4840d480dc8913 0x82413b82508927) (w 0x6a443c449f839e 0x5041088a9e896f 0x26c0cb44b99776 0x2a0c577898d110e)) (q (w 0x13264408afa898b 0x2062265c4e5101d 0x13363dc872110b2 0x7860f08675082d) (w 0x27a20bcbdf0045 0x574007800902d6 0x1e1415781310192 0x27c19e866a813f))) (q (q (w 0x3c0648b44813f 0xca43c28b650012 0x32604f832302d6 0xa1c15286330045) (w 0x205c0b580c906c2 0x1eb404f832302de 0x30741d9849a813f 0x2f9c66782690193)) (q (w 0x1eb404f88390e12 0x7fc56d409f8272 0x5645b3809f0012 0x5ac3c280230272) (w 0x344464409f8fee 0x13ae0dd8d8c850f 0x9643c282271115 0x1f143d680e106c2)))) (q (q (q (w 0xb0c372809f0ece 0x13ce3c28287055e 0x15f444e80a50c5d 0x20e2052c08104d2) (w 0x222c0ff80a5082e 0x5e40b987090e92 0x5f440b87670f0a 0x27c3d684f30e5a)) (q (w 0x363441e4417850e 0xb7417082fb0376 0x38432986090bba 0x205a279c7850f8a) (w 0x1cb40be81790c66 0x1d9c14e87ad09e6 0x8c0918287013e 0xbec4f2409f882e))) (q (q (w 0xd8220bc0e10ca6 0x1b9415782c3013e 0x1c2204fc785050e 0x7fc40b80a502f2) (w 0x1eb404f86ab02fa 0x344c5ef8bda89e7 0x20e404f84f98686 0x5ce0b9874909e6)) (q (w 0x5ce0b981670ecd 0x97c13182b30005 0x241444882e105be 0x18242ee88250f1e) (w 0x10a40f0400382aa 0x20246df89b1017e 0x20f417d8a230b36 0xc0dd882f0b1e)))))) (q (q (q (q (q (w 0x182428488630cf6 0x1f1407081550046 0x2372001c72d0f0a 0xc3b3809f0272) (w 0xe41c87ad02e6 0x2fe29285770b69 0xc3d6816b199d 0x13e43d680031afe)) (q (w 0x262c3d64003813e 0x11a400187db0602 0x14a4516895e813f 0x11a404f88390046) (w 0xc3ed872d0602 0x8c2bb8b86813f 0x39c5194173866a 0x24fc20889310dea))) (q (q (w 0x1eb42758d5d0ece 0x20f400187db05ea 0x27c41e85930f8a 0xfe467e409f8e5a) (w 0x7fc1d985210a4a 0x23c4486824307b2 0x2444324864f10d6 0x1eb400187db04ca)) (q (w 0x1f142c9883c83c3 0x784131c2f50602 0x1cb438487ad199e 0x1cb20f0c0030fb6) (w 0xace00187db04c6 0x110c2d784290d51 0x2024230894101ce 0x20bc2c7859b107a)))) (q (q (q (w 0x20943fa81b50376 0x193443186490cf2 0x1eb400187db1222 0x2dcc29144298e12) (w 0x24cc369882f0716 0x7fc21487c50b3a 0xf941f58243048a 0x21ac4788be7199e)) (q (w 0x78415989110c92 0x1f6c3d6870904ca 0x261a0f0c72d0006 0x20f449984610a52) (w 0xc3ed82d50b26 0x205c0f084050e5a 0x353c31b42b3813e 0x192430282b30f8a))) (q (q (w 0x1cb400187db06b2 0x1eb40f0809f102e 0xacc12c8c7a8567 0x78404f8817080a) (w 0x2f0c2fc88088567 0x223c32486051982 0x1cb43d682b31072 0x78431b80030fb6)) (q (w 0x1cb4131809f102e 0x27e01180030fb6 0x257a0f0c0ff0045 0x2ad424b84191312) (w 0x2e2c1ef83d90766 0x2040f080230962 0x5a43b3826d0ce6 0x1f6c3c787f5104a))))) (q (q (q (q (w 0x1fdc0bd87090006 0x98e3d6809f104e 0x12c43b383df0789 0x98c41c826702d2) (w 0x78400187db0f5a 0x98e41387f7013e 0x98c40b83ed0789 0x1eb400187db04ce)) (q (w 0x25644bb8d0a8567 0x209c63d86230a52 0xacc41c8023128e 0xe2c22d8444878b) (w 0x96c05c85a887d7 0xd541ac8173056a 0x20e43c782f70976 0xf14267808d0566))) (q (q (w 0x27c4324860910c6 0x1eb45e186050d12 0xc3ed8263102e 0x24720b9c3c51b32) (w 0x5cc2ce87c501e2 0x19ba0b9c3c5099e 0xf7c5c7808d0f12 0x1eb43fb882702e6)) (q (w 0x5ce01182b31072 0x20943fa84a108fd 0x282215ac0230a12 0x31ec311828912ba) (w 0x1eb4046866f07be 0x20e40b9883d0046 0xe2c6c642898566 0x164c3e289310dce)))) (q (q (q (w 0xa242088173107a 0x2ffa0b9c7ad011a 0x12b431c8399085a 0x1a4c5db83db095e) (w 0x1fd43c7826d0ce6 0x1f6c1318817104a 0x5cc38480810006 0x8c28483df0f5a)) (q (w 0x129411080a48513 0xe8c21683c90a4e 0xfdc44980c307f2 0x120a052c08104ca) (w 0xace2948c7b14ce 0x1afc05288390512 0x14243c7826d0d26 0x205c0b987090046))) (q (q (w 0x1eb400187db04c6 0x27a052c7f5104a 0x5ce052876702ca 0x24c4499833905f1) (w 0x8428483570cb2 0x1fd43c78023017a 0x98c40b8117104a 0x5cc3848265013e)) (q (w 0x10f43d680030fb6 0x2e7424c80d1072a 0x98c66785e70272 0x1f6c0b9870904ca) (w 0x57c3a487ad0006 0x2f604f80a50ece 0x10b41d080210949 0x30c2a188930792))))))) (q (q (q (q (q (q (w 0xacc41c83f70e9a 0x194448688ad0046 0x1c2413283570c9e 0x1eb441287f502e6) (w 0x98c40b809f022e 0x8605e80030fb6 0x150c21682290861 0x1afc061889307f2)) (q (w 0x27e1fb82650d26 0x164c41783d10f89 0x169441e858f125a 0x27c42e891107ee) (w 0x142405e82b31072 0x98c3fa88170042 0x1c243d680030fb6 0xf2444240c382e6))) (q (q (w 0x1e3c06187a30452 0x7a415d8265104a 0x20e404f885d1222 0x8428480bd0566) (w 0x1f6c13187f5102e 0x5cc38487ad0006 0x8a42ed86588187 0x12b4346890d07f2)) (q (w 0x20943c781e90186 0x217448882bb07ee 0x2f41598839013e 0x98c3fa88170a12) (w 0x1c243d680030fb6 0x24ca061c02102e6 0x205c41e895508b6 0xc3ed870904c6)))) (q (q (q (w 0x1e2144c85d0f5a 0x171c2c985870272 0x27c0618d3b0512 0x1fd428482b31072) (w 0x2943b38263102e 0x1c240108335017a 0x1eb400187db02e6 0xe842d284f48007)) (q (w 0xc011402183d2 0x1e635a8b7e8007 0x2aba04fc4df128d 0x29619a80030272) (w 0x17415e801d0c69 0x283408d811d05ba 0x183c2ff86430596 0x1d9c3e280f10fea))) (q (q (w 0x27a40918aae803b 0xcd4001845b07da 0x1f6c17b8d5880bb 0x205c0bd870902fa) (w 0x163c41e80f100ba 0x2943b388391b32 0x2f62cd880880bb 0x25cc4d8405d80ba)) (q (w 0xbec230801d0db2 0xcd43c287c5123a 0x10bc27785d2803b 0x1b0c19b833910c6) (w 0xadc2df87490c9a 0x1f6c1808213154e 0x20f402e872d003a 0x20943c784cf0b1e))))) (q (q (q (q (w 0x29441c85090006 0x6cc1798c46803b 0x14fc5fa87c50d7e 0x76c273870917c6) (w 0xcdc19c85d3010e 0xe6c3a4829d0a4a 0x1f842df82590246 0x2fbc5578aa70656)) (q (w 0x209c412878f0426 0x82c19a85090fee 0x213c203405d8006 0x1f6c061c7850426) (w 0x1d9c41c833500ba 0x744a3882f014a 0x33642e4405d8006 0x36444248872814b))) (q (q (w 0x222c19a86830f0a 0x37c4138aaf1506 0x5ce0018211001e 0x84601d8035110d) (w 0x1a5c56980c71505 0x31e00182110fee 0x209c25c81730ecd 0x31c00182110fee)) (q (w 0x252404f888682e7 0xc063817300d6 0xbec16f409f8046 0x5ce2308822818f) (w 0x8a131c345086d 0x1e41ab42898426 0xa0c69540798c92 0xb2e14e8a82857b)))) (q (q (q (w 0xc13a827b1411 0x73c0e8806884eb 0xa400083b683a3 0x18432e8665071e) (w 0x118c25186770efa 0x22b425784ad13e2 0x193c32888f1121a 0x1a5a014c3ed0c92)) (q (w 0x94419980371682 0x61c10984b5180a 0x18600180230fee 0xaf600182bd1a5d) (w 0xbe6030834504e9 0x8d40d4833d0535 0x23c45e788ea866f 0x1fc3a680790a4a))) (q (q (w 0x282413c8d910fb6 0x8c001853b066e 0xbe411a833504b2 0x98a17cc061057a) (w 0xc17c883904fa 0x318403c42f980c2 0x1c2441c87db07de 0x209c13a82a91636)) (q (w 0xcac564806104b2 0x19ac3b38aaf0246 0xc011821305f2 0xf9c1e182b480f3) (w 0x1c2469783d918e6 0x6cc4438bf500fe 0x182c2ee88b105c2 0x1f140788a0d0c12)))))) (q (q (q (q (q (w 0xe6c09180790546 0x19ac3b3832b053a 0x2abc09787490426 0x1e6001802305f2) (w 0x275c25183990569 0x1d9c0918c73143a 0x4bc3a482130cd6 0xc01182f9155e)) (q (w 0x48215ac061057a 0x1abc396883d08fa 0x2fd40d980331b72 0x8c00187091626) (w 0xb1c3e2809f04b2 0x1c2413a82a31676 0x1d9c03c8809056a 0xcac335839b053a))) (q (q (w 0xc10982f9155e 0x2fd2030c0610046 0x2f9c5a9407983a6 0x9d403f82f706aa) (w 0xd0c5638d910fb6 0x741098263068a 0x163c41e859d0f8a 0xecc18888390006)) (q (w 0x27e2ce80030426 0x9d600182130621 0x1f6c15acbe70e99 0x9d4131834304f6) (w 0x137c29288e704b2 0x167404f8b7511d6 0x7641c8003003a 0x5a416e80e70e59)))) (q (q (q (w 0x32cc32487670c76 0xa743ed82f706b2 0xcac12c82810246 0x205c3fb8bef155e) (w 0x98c001821300c2 0x16742bf883d0f8a 0x2f400182130b1e 0x30a00ec023003a)) (q (w 0x9c415a409f8686 0x48c16540bd8e12 0xbd40708c3312de 0x5ec0b6872d0ece) (w 0x14943ed805d017a 0x251c00187e1013e 0x205c0118839003a 0xea45c5409f80c2))) (q (q (w 0x209c04f80bd86fa 0x8c03088170fee 0x2bc0558216813f 0x23fc2d083730816) (w 0x168c001801d128e 0x18440b88270fee 0x51c09c8766842f 0x101409183b30e12)) (q (w 0x12c424c849707be 0xe142d0846d0832 0x209c2d182170cb6 0x251c03088170fee) (w 0x27c01182d5003a 0x1c241848766828f 0xbd4396817b02d2 0x19cc42e860f0232))))) (q (q (q (q (w 0x12c41c583df07ae 0x24c457983b3090a 0x1fdc413821316ea 0xb5400e8947105e) (w 0x51c41e80030046 0x85e3ed8061102e 0x16443b689a10709 0x27c01187f7104e)) (q (w 0x27e10b8147107a 0x14a405e859301a5 0xc0518022817b 0x2932001c01d128e) (w 0x1cb41808461004a 0xe14205842702f6 0x1fdc41387f50f1e 0x1e143ed801d105e))) (q (q (w 0x164c41e893307be 0x18440b876d0006 0x27c3e2859f0046 0x14941d98a3e804b) (w 0x941be8a5f0dc6 0x24cc1c5859f07be 0xc41c8bd5105e 0x27c3e28593003a)) (q (w 0x17427287e68007 0x20f4229872d1072 0x164c25889d3017a 0x209c001802311fe) (w 0x20bc03088170fee 0x1e143ed801d128e 0x1fca001c09f0f8a 0x1c943d2401d8992)))) (q (q (q (w 0x11b423985970e3a 0x107c24c402588ea 0x1a12025c4750096 0xaac18b804b140e) (w 0x944d780410856 0x9401187250e3a 0x1c743928b8b004b 0x20c20c866e8097)) (q (w 0x101437683df0e1e 0x96012804b0962 0x940258419127d 0x12e21e8b92804b) (w 0x4d408a841f127d 0x2d64559871280bb 0x4e402582d500ba 0x6ec49d8a708097))) (q (q (w 0x1c5c2cd87270b22 0x4e40ae807f0b3e 0x1c5438c80250e56 0x222a02ec0fd0096) (w 0x1b42cf80619356 0x1b609a800f00de 0x371a030c00f00c1 0xf642f58c1d0a1e)) (q (w 0x1841d983f1010a 0x1c6413387230e22 0x18638680250e56 0x26a403080751909) (w 0x5b4376816300da 0x1c5402e8007026a 0x16c011404b8096 0x1b7202ec6050c92)))))))) (q (q (q (q (q (q (q (w 0xf7c42e85df1952 0x54c011837300b6 0x1c74392812300ba 0xc025870f0e32) (w 0x10f45c9893b0b2e 0x1c9c2c8872f09ca 0x12e012872b0b36 0x2acc24d890f14bd)) (q (w 0x165c2cf802302ea 0x8a025c04b0b22 0xf7c1b9405b8b2e 0x20413481bb0c62) (w 0x1c941a180c30e2a 0x12c3c287170e3a 0x166c39384e50b2e 0x16c012872b0e5e))) (q (q (w 0x1760bf804a804b 0x1bb4012816f0e1d 0x962c8804b00ba 0x14a41d489210921) (w 0x1762ca80028097 0xa030c58d0005 0x1ad40b8406d8b2e 0x2fbc1fa8b22813f)) (q (w 0x15a42e340bd8686 0x2f446e80c38686 0x7bc18a8058817b 0x134443185ac81fb) (w 0x53c4f68d110c12 0x56c3f585770eae 0x9542ca899d00fe 0x2e5c3fd82ed01fa)))) (q (q (q (w 0x5c2c6800d0026 0xd84453871d01ce 0x2f43da801f0686 0x1d5a009c1230f0a) (w 0x1fc14e8a23153a 0x3f4009825511ba 0xd8417688a70e3a 0x1e143da836f0686)) (q (w 0x1d5a009c0bd06e2 0x59c091829d1966 0x8241908d4d0656 0x1e143da82ed034e) (w 0xd8405e858d0026 0xd0c46f8785003e 0x9cc51880588027 0x4e1a1801304f2))) (q (q (w 0x267405ecbbd0781 0x369207ec27900b2 0x3f41b087850512 0x22aa07ec3430026) (w 0x1e1400980fd0412 0x22ac10780228027 0x2ec459a40fd8f0a 0xd0c3c289fb18d6)) (q (w 0x4c0bf8147834e 0xc84570414f81fa 0x1e140be814f06ba 0x183c4e28152829f) (w 0x334c43f86d91966 0x51422d88710b56 0xcac107804082b7 0xd0c00f815b053a))))) (q (q (q (q (w 0x5e40b3814f0026 0x27ea0a7c78505da 0x53c0918a7b0466 0x834612414f950e) (w 0x2040aa86090bba 0x1f1c3b4870b01e2 0x7c1768319029e 0x4c3c280e501fa)) (q (w 0x27ea0a7c17902ce 0x53e0a78b7d046e 0x2df45708285028d 0x51e07e814f0026) (w 0x69c0d6858d063d 0x1e1407e814f028e 0x51e28c86e281fb 0x16144fd801317b6))) (q (q (w 0x16343c28407133a 0x53e07e895d0686 0xca40078b890431 0x101c0a78acd0456) (w 0x16344ce89fb12ba 0x3f400983430f0a 0x369468a8b7c829f 0x56e1a18785080e)) (q (w 0x58e640891b0975 0x1c2c6a582050e05 0x5c622b80810dda 0x307c0dd82fb0e4d) (w 0x58e0b8890502c6 0x1d943b482250ec1 0x3092102c70f0ea2 0xd840dd85dd05da)))) (q (q (q (w 0x55412c8c0d0c12 0x1e14102817102c6 0x169c05f853e82c7 0x18243058863121a) (w 0x1efc0aa84e504d2 0x27143e386f70f86 0x1b2c1028163172a 0xd0c00f816f01ca)) (q (w 0x5c63c2814f0026 0x7c5ca89c51609 0x8363c28013029e 0x18240ff85dd1535) (w 0x83e0dd81551122 0x20fc5ed421795ee 0x20417d8a23053a 0x85c41887030e4e))) (q (q (w 0x53c07e8343041a 0x1b2c00980e502e2 0x1112106c78502de 0xb7c320867f164a) (w 0x1d841e584610376 0x83438787510916 0x7c0b780e50d96 0x1e140a780fd0026)) (q (w 0xcaa0b8c17f02e2 0x225c072832d1a8a 0x34540b580e5040a 0x7c1628b7d04b2) (w 0x4c0a787850686 0x205427284cc841b 0x85e40c8aeb1022 0x12ea112c5690b41)))))) (q (q (q (q (q (w 0xa2c1b082ed011a 0x58e3c2820502c6 0xa740b188770f85 0x83402c8ba50686) (w 0x1b2c0b8821701fa 0x53c00980e5040a 0x34820b1c785003e 0xcb409188c710ee)) (q (w 0xd0c365820502c6 0x4c0728217174a 0x1e1400f814f02e2 0x1cac07387c282c7) (w 0x1bb468f8726840b 0x347c37b420d8e5e 0x83407387c70f7e 0x2fc4dc4255840a))) (q (q (w 0x1efc4188c0d1282 0x235c690838b041a 0x1a2c486886304aa 0x5ac3db84af0d1a) (w 0x7c072821702c6 0x5c40a78ba50f0a 0x33ec25740bf8026 0x1b2c0b586ed02c7)) (q (w 0x53c5d280e50e4e 0x4c3c2801f02e2 0x1b2c0b586ed07de 0xfbc0b1420d8f0a) (w 0x83407387bf0dee 0x5c40a78ba501ca 0x1b2c0b58013003e 0x266c3dc41638f0a)))) (q (q (q (w 0x5c43c2801f02c6 0xb7c1bf864082c7 0x20443dc872105f6 0x2e94072881915d6) (w 0x1e1400f8171029e 0x12ea106c1630026 0x23417d8bdf0496 0x3941a187611062)) (q (w 0xb7c17d848a8497 0x1a0430786431a9e 0x92c0dd838b088a 0x2e9405f80e501fa) (w 0x1e1400f8171029e 0x1412125c1630026 0x190c45882df15ae 0xe2c22286810cfa))) (q (q (w 0x2e9407282558376 0x1e1400f8171029e 0x5ac10681630026 0x199c34942638496) (w 0xfbc5ef84af17b6 0x98c418870305f6 0x3f41a1824b02d6 0x5c40a78ba5017e)) (q (w 0x2fe10681630026 0x8340b1816b04a9 0x2e9407280bf0e4e 0x1e1400f8171029e) (w 0x234107424b8026 0x2fc393824b0e1e 0x58c00980e50686 0x3946968750817f))))) (q (q (q (q (w 0x5c4009801f174a 0x2fc3df8717029e 0xfbc46b420f8f0a 0x83c0b586f70716) (w 0x58c10680bf0f7e 0x53c00f8171174a 0x25c450840bf8f0a 0x12745db416397b6)) (q (w 0xfbc257868911e2 0x7c5ca816f0f72 0x1e143cb8085029e 0x8040cf416f8026) (w 0x197c093807700ce 0x16420981490562 0x1f0c2ca83f30006 0xf941f8817701b6))) (q (q (w 0x2edc1ec87b907be 0x17ec458804514ba 0x18243058389071a 0x35d447e89e70c0e) (w 0x3f40b786cb0ea2 0x1eec3d9876f017e 0x53c3e3801f172a 0x1e143cb80850e2e)) (q (w 0x1163c286f70026 0xf7c07b83f300b1 0x1a2414884af06c2 0x2f0c43b86050f86) (w 0x5ac3dc86cb0ea2 0x2e543cb804502fe 0x4c1a18785003e 0x11605f814f01fa)))) (q (q (q (w 0x19fc222838707d1 0x2f6c14e82dd0c82 0x15a4182406798b2 0x1da203bcbdb0b8e) (w 0x48c506870f0902 0x190c16e829d065a 0xe1c22286810c1e 0x36942e4851709c2)) (q (w 0x19c03b85950006 0xd8417681ef03f6 0x19e3c283430516 0x148a03bc2c500b1) (w 0x336442740db844e 0x213a06dc4db01b6 0x96406d41498a32 0xd0c0b1807716fa))) (q (q (w 0x19c0728059062a 0x5fc0b58ba50d96 0x3f40a780bf008a 0x27ec3c2801f0026) (w 0xfc0cc84e081b7 0x17742b082e10366 0x231c30483871392 0x48c09e813b02a2)) (q (w 0x1143c2801f0936 0x16418a8003174a 0x5be05f80fd029e 0x5ba0a4c14913f5) (w 0x2b4054811101b6 0x58c0a4807716fa 0x19c02c8343062a 0x2fc0228ba50d96))))))) (q (q (q (q (q (q (w 0x1e1400f8013029e 0x1de0bf816b01fa 0x21c425784030d11 0x1d6c17d8aff015b) (w 0xc03b870f0ed2 0x1b2c0338059062a 0x1140bf816b174a 0x7c009814f017e)) (q (w 0xd8203bc0fd0f0a 0x16403b829101ee 0x5ac5d286cb00ce 0x4c1a1801f02fe) (w 0x2fc3c2814f01fa 0x6a40674045808a 0x2f7c033cbdb11be 0x33241a1801301fa))) (q (q (w 0x1e142ca8bdf17b6 0x2fc07e80130686 0x56c194839680ef 0x11405f814f0b2a) (w 0x51a067c01300ee 0x171c4fd830b0b12 0x2f6c19585950686 0x3f40098343019e)) (q (w 0x1dc02280bf029e 0x146453f85c4819f 0x4e44e78c851486 0x56c64e818301b7) (w 0x3f4009834302c6 0x33c03b8045029e 0x1472022c0bf0b2a 0x8c03bc5290292)))) (q (q (q (w 0x75414a831509be 0x2df43c281ed00b2 0x4c07e88a702f2 0x1dc03340bf808a) (w 0x229c5be828d00b2 0x114009834301fa 0x16841b684e080b3 0x22740f8876480cf)) (q (w 0x148a03bc1ff0a32 0x2bdc03b8ac91a36 0x33e09180e50f6e 0x33c5ed82250b8d) (w 0x1da033c0670b2a 0x2b2403bc7b715ee 0xdec2128949008e 0x48c072806706ee))) (q (q (w 0x1c403b822c80cf 0x9640728067018a 0xa540fc8d150246 0x8b41ca8a9080cf) (w 0x34542c680c5133e 0x2df4009834302f2 0x1c607e8045114e 0x14644ce8acb092d)) (q (w 0x1c00480711a2a 0x5e40b380bf00ce 0x1643c28b7d02fa 0x4c1a180fd114e) (w 0x30c2034077808a 0x34543c280770656 0x5e45be801300b2 0x1141a180fd114e))))) (q (q (q (q (w 0x171c2b4816280ef 0x24038807717b6 0x2df43c28067000e 0x2fc0b3817902fa) (w 0x4c1a180fd114e 0x2b3202cc059008a 0x27ea033c0cd0ad2 0x145c0ad405980b2)) (q (w 0x159425e89fb0a52 0x114009817900b2 0x15f4435809e80b3 0x3c457b8c8080e3) (w 0x34cc04f40778dee 0x7fc37887650eb6 0x1c403b409f94f6 0x29ec0ff80e50f0a))) (q (q (w 0x1f0c22b8cac80e3 0x7fc072878500e2 0x3c46c3407194f6 0x27c03887b90e02) (w 0x7fc12c80e50f0a 0x2e1c6d4407194f6 0x23740388c7d0592 0x5e40b3805914f6)) (q (w 0x1144538b7d02fa 0xd0c46f801301fa 0x912022c785003e 0x17740da8c2503c6) (w 0x166305847b0c12 0x1f0c38380850701 0xd941b38c2080e3 0x9204fc8b100ef)))) (q (q (q (w 0xd0c5ed40bf81c2 0x33e16183608187 0x170a05fc0bf0b6d 0xfc41e840f7951a) (w 0x3c44d5880a81fb 0x1f7441d8d7b0223 0x1bc58e82a90e16 0x1fec12b82510122)) (q (w 0xcbc19a8333136a 0x20a455081410ed2 0x35d20a3c1a10f8e 0xccc14e8111117e) (w 0x20a455081410ed2 0x94c03781b30f8e 0x7640f689030e16 0x4460a381a1000e))) (q (q (w 0x50658c8c1511c1 0x2f620a3c25904a1 0x56e0e3814f868e 0x1fc45280f1125d) (w 0x2a840ad824f028e 0xcbc19a81a10f8e 0x154436892e82b7 0x2f643248abd0c0a)) (q (w 0x56c12c823506ae 0xcbc3e38769066a 0x5043ee81a11542 0x1561978aa11052) (w 0x2f620a0c09b12f1 0x15404d814112f6 0x2a841978111112a 0x8a02ac7fb0666)))))) (q (q (q (q (q (w 0x8a088c1cf110e 0x1c2c1f8874d1296 0x51c41d8111012a 0x1e140e787dd0e7a) (w 0x251c41483350dca 0x446197800900aa 0x4460888b410d75 0x251c08889df0045)) (q (w 0xcba02ac33300aa 0x21a088caa1029e 0x2f620a0c9cd0a1a 0x84c5508d911692) (w 0x53e613886c828f 0x1b92088c2130221 0x1ca0adc19d0b3a 0xccc3fd815b098a))) (q (q (w 0x16540a3832f1542 0x154563827b0392 0x35d2039c2130222 0x1afc397860f01c2) (w 0x20ec1d68afb0242 0xc0c022411189c6 0x2e1c25b811109c2 0x8443fd8bef04b2)) (q (w 0x6a43e38da50e16 0x84c2ca8407058e 0x1da42ca859d159a 0xaa45de8b868223) (w 0x1cc1928bef1052 0x52425b41478ff6 0x84c4a3840716ea 0x1a9c0434149864a)))) (q (q (q (w 0xa9c58e87dd139a 0x20a40a3883b0292 0xc945f780cd0246 0x1c2c3b487fb00e6) (w 0x20ec6368b74810f 0x21c5fc873d128e 0xbc3b4870b0222 0x93404d80950072)) (q (w 0xc940668bef0d76 0x1ac09187fb1052 0x1f72043c21300e6 0xcdc58c81118bca) (w 0x2740ce8a4904b2 0x1fec414807f0ed2 0xcd4039806b0246 0x51e10980870656))) (q (q (w 0x1aea0a4c09b0d29 0x1ac0a380950276 0x3012035c0730292 0x1cc10987fb0506) (w 0xa04088414780d6 0x51c0ce8a4904b2 0x48c3fd807f00d6 0x84c043832b066a)) (q (w 0x1ae03981490ed2 0x102039cb41139d 0x1ac0a480730646 0x1ce04c809b0d76) (w 0x1cc24c80d1163d 0x26404d86bb0292 0x10444a802280e7 0x1fec043c00f0012))))) (q (q (q (q (w 0x24435d411180d6 0x16c0224091812a 0x1ac011405b80d6 0xaa41948c04828f) (w 0x50441d80410856 0x20dc3fd88290246 0x1042b984988283 0x16c3ee81470282)) (q (w 0x1ac08880910e16 0x136202dc0730ed2 0x62c31e407390be 0x112048c18d031e) (w 0x166c02241118b22 0x51e20f80028283 0xa0a4c5990005 0x154c2c5415b854e))) (q (q (w 0x5be44a800282cf 0xa0b8c56f0005 0x15ac00141778ae2 0x60e2a982ae82fb) (w 0xe520c7c41b0005 0x108c001419f8aa6 0x71e2b98002836b 0x16820e4c56d0005)) (q (w 0x15a400141d98aa6 0x7ee2a9898883df 0x25aa100c553128d 0x27bc001420d8aa6) (w 0x8965158002841f 0x1b8a113c55314bd 0x154c3b6422d8aa6 0x9362a987a48497)))) (q (q (q (w 0x27fa127c55314d5 0x276c00142558aa6 0x98e576800284af 0x2d9208ac5530229) (w 0x2ce400142698aa6 0x9d62a9840684e7 0x27da13cc5530615 0x154c37242858aa6)) (q (w 0x6860d080028513 0xa145c5531599 0x13c4001411f823e 0x5662a98158851b) (w 0x222a02bc55300ad 0x154c01142918aa6 0x3fe2a980fe8047 0xa14ac5531155))) (q (q (w 0x36400142238446 0xa9e156800281b3 0x782155c4150005 0x121c00141e18aa6) (w 0x8ae2a9822a855b 0x58a157c553087d 0x3dc00141638aa6 0x3de66a86f88007)) (q (w 0x1f0a158c2211111 0x4e45ac42b590d2 0x51e0a38498857b 0x84c0e082910559) (w 0xb162cf87708587 0x5c0438aef0055 0xae09c82bd058a 0x2acc1618023028d))))))))) (q (q (q (q (q (q (q (q (w 0x4e415e802b05aa 0x23a404c83e28057 0xae09c802b06be 0x1c04c821508d5) (w 0x55e45f8156842b 0xaf62a088010a7d 0x832161c3ed13c1 0x8a05ec99d017a)) (q (w 0x1ef423882c583ce 0xa43dc42c78f6a 0xabc0d581190f86 0x1ecc3dd80230b7a) (w 0x1f1c21e87b50f7a 0x1ec41638a630e6e 0xb1423740bd817a 0x2f63da87bd017a))) (q (q (w 0x114c1a682550f85 0x16443e380bd01ca 0x11dc012859b0f7e 0x963da87bd135e) (w 0x1dec1a1825502c5 0x11b401287b1049a 0x1ed43de89af08e6 0x30a012c591017a)) (q (w 0xad2061c52f0a6e 0x2df45ed825911f2 0x149416680c3035a 0x27ec2bb820d0592) (w 0x1ed43de8343133a 0x8a061c7c708a6 0x1c5c1a687c311f2 0x114c3da87bd08e2)))) (q (q (q (w 0x1f0a0b1c7b10f8e 0x1ec40b182550206 0x1efc01287b90186 0x3942c887c70b36) (w 0x8a012c453017a 0x2f62538025091a 0x2f401185b911f1 0xf7c3da87bd0f86)) (q (w 0x114c5a58453095e 0xce42768526817b 0x30e1ab85430a82 0x176c2e5838919e1) (w 0x84c12982fd00fe 0x9bc13580e50232 0xfb4061825904ce 0x1eec3e3848d0f86))) (q (q (w 0x114c3da87b30ede 0x1ec425084a7003e 0x2be43df40c3808a 0x84c1298ac700fe) (w 0x40e12c826701ca 0x23e208cc3ed1702 0x2a8c08c87c30496 0x1ec4061895d127a)) (q (w 0x16f44868023008a 0x1a24346885d11e2 0x1ed43de80bd0d26 0x2f639b8025003e) (w 0x33aa061c0250089 0x59403f86f7093a 0x4dc09c80f502ba 0x1f207ac0bd0046))))) (q (q (q (q (w 0x9c463988e30286 0x23e43e18cb9100a 0x1bdc13680e503ce 0x1ef43d9876f0f76) (w 0x114c25586930f6a 0x4f403c819680fb 0xcac5578ac90f7e 0x238c2a1833509ca)) (q (w 0x12ac346890d0f6a 0x2a8a08cc21308a6 0x9640818bef068a 0x39410982950232) (w 0x1f0c3e383ed0c7e 0x1dbc3dd88f90e6a 0x23c43da87bd0f66 0x8c03e84ab0d12))) (q (q (w 0x1ec42298025003e 0x1f639b80bd0186 0x123c222858f16d9 0x129c0a5807d0d96) (w 0x92c25586890cf2 0x9400f80bd0046 0xecc54e407d88a6 0x1efc1a88a010822)) (q (w 0x1d4407a848f0b1e 0x19e447884a700fa 0x23e43e184ab0d12 0x7c05e80230496) (w 0x1ef43da8453004a 0x125c219822c80fb 0x34428c8b1e817b 0x24fc1278433033e)))) (q (q (q (w 0x78412586cb090a 0x2f43da87bd0046 0x30e012807d0f72 0x24fc09181510ea1) (w 0x6fc52a84110932 0x7c02287b119c6 0xa144e987170f8e 0x114c3da87bd049e)) (q (w 0x30c012807d0f72 0x121412580228187 0x1ef403e87b90186 0x2aa2012c0250f6a) (w 0x1ef423a8485050a 0xcc203ec0250f6a 0x1464521819f01a2 0x4bc5f981ab1722))) (q (q (w 0x1f4011824f0692 0x1dc203ec7b5004a 0x35c2061c08f0126 0x322068c1a70412) (w 0xaac09c829103fe 0x1e6429d83d300fe 0x24c37c83f1165a 0x1f541e687cc8193)) (q (w 0x164c2ce87dd0b3e 0x1be41e983f10192 0x1e6403f853b0126 0x12d43ba40c9965a) (w 0xaec19d40c98192 0x30c423c822903d2 0x21741f68cdb111e 0x2d2c346890d0d26)))))) (q (q (q (q (q (w 0x2674559828a81eb 0x3d43d880450682 0x23e461e87c30f2e 0x1dbc3dd84530046) (w 0x9409f87bd0f6a 0x26ea03ec07d0f72 0x1f40128023025e 0x1f609a8114804b)) (q (w 0x2a0a07ac09b0775 0x2c7a081c131050e 0x70407a8103032e 0x8c2ce807d0426) (w 0xac072407d81ca 0x3d611082068057 0xe12081c65b0045 0x230c23841159186))) (q (q (w 0x4d646189ae8233 0x121209fc8c313b1 0x230c4e941439186 0x2e461800a8297) (w 0x1cd20b1c8c30ed5 0x230c07d41a79186 0x7a6461826281f7 0x2e2a104c8c316ed)) (q (w 0x230c5af420d9186 0x8b64618be28453 0x3312126c8c31825 0x230c1fe42539186) (w 0x9ae4618b8e84c7 0x4ca008c8c30021 0x230c68541339186 0xa16461873c84e3)))) (q (q (q (w 0xaa207fc8c301fd 0x230c0f042a99186 0xad6461830683c3 0x31a157c8c3055d) (w 0x183451240c781ce 0x1f7c0788ba28577 0x1bec1418186858b 0xd94373807f0106)) (q (w 0x166c3ef418786d2 0x61e0e287ed030e 0x3254163c335107d 0x2e8c186867c8593) (w 0x166c165c7df01e2 0xd9c1b281870f36 0x1c6c0b487e2830f 0xbe6230845b059b))) (q (q (w 0x110433c899712bd 0x1143e482f705f2 0x163c3fc836906ca 0x61c3aa859b0fbe) (w 0x1bea0c3c1c50fda 0x20c1ef84e303d6 0x1a841ee83d709a6 0x3c45d1867d1162)) (q (w 0x1f7c1b5836706ca 0x22820e2c1870fd2 0xf5c26983df09c6 0x7ae33e88b10d42) (w 0xdac1b383651746 0x7aa17cc1870fd2 0x7ae1b5836706ca 0x1f8c22d80610ff1))))) (q (q (q (q (w 0xda40f5844102d2 0xbe4073871b06ca 0x1fa43ef81c50eaa 0x28a0f5c06d030e) (w 0x7ae0c381eb0402 0x1fc61088e50ea9 0xd9c1ee836706ca 0xb7c06f86a30ce2)) (q (w 0xdac26c86a50c86 0x7ac3cd81bb06ca 0x1f2217cc1870fd2 0x59438d82f502d6) (w 0x308404287550df6 0x1a8c338836707ba 0xdac3cd81bb09b2 0xc060c387e906ca))) (q (q (w 0x12620f5c1eb05f2 0xc0e09c82f9838e 0x8c03681c50eaa 0xb6a0e2c1eb0082) (w 0x190c020829d0602 0x1e6c0dd84d90d4a 0x61c3f481eb038a 0xbe20c3c36b06ca)) (q (w 0x7bc2e341c5864a 0x14240208023038a 0xdac1b28944838b 0x1f8c0bd871a83d7) (w 0x27c32741ef8df6 0x61c3f8826706b2 0x1d5406d866a813f 0x36e3fc82f7013e)))) (q (q (q (w 0x2e8a03bc8f100ed 0x7fc12082d90b36 0xa7403b8755163e 0x1fc41b4836b0ac6) (w 0x1b0433c886b030e 0x1de42581eb0fd2 0xd9409c835b02b9 0x27c3aa42d986ce)) (q (w 0x156416e80df05b2 0x192431d88f100ee 0xbdc06d833506a6 0x61c3f882670ff2) (w 0xd942c882ca80ef 0x27e3aa879b06ce 0x178c4d989430489 0x1fa40dd81eb0d4a))) (q (q (w 0x1dc04f81390b1e 0x61c3f887c904ce 0x1de3cd81c50fda 0xcd4683409f80c2) (w 0x178c3218d351112 0x6ec50986a510ba 0x1fc4133836b06ca 0x1fa206dc2f7030e)) (q (w 0x27c3fc80db00ba 0x1de03b879b0f92 0x2143f1817f0df5 0xd9c1b283dd108a) (w 0x19b434f81ea813f 0x1fc40a0809f0fd2 0x1de3cd8077030e 0x5cc22d82cd0ea9))))))) (q (q (q (q (q (q (w 0xda41b28441058a 0xd9421c409f8fbe 0x23ec04f40db86d2 0x1d5204fc7f91426) (w 0x28fa0e2c2c502da 0x12c43fc83df09ca 0x79c29281350b22 0x1b410080230fc2)) (q (w 0x1fc41b1836706ca 0x7ae03b87e9030e 0x1a7c50985910ff1 0x7ac3f188450cda) (w 0x1fa41b5836706ca 0x1020f5c1870fe2 0xdac1b2809f023e 0x1bea04fc1870fe2))) (q (q (w 0xf5c3f183f1038a 0xd94338867f108a 0x7ac0c387f106ce 0x191c09882ac823f) (w 0xb143aa82150136 0x1fc1ee866d0cf6 0xb541b18367110e 0x13640d981eb00ee)) (q (w 0xd941b5811f0d46 0x7ac3f4809f0fd2 0x9ec60b8646813f 0x25744e386fb17ea) (w 0x84c5a3852504a2 0x80401187e113be 0x6cc00987c9013e 0x1af450984d90ff2)))) (q (q (q (w 0x1fa40f5811f0d46 0x61c3f8836b06ca 0x21140f7409f80ee 0x1b9c45882f50106) (w 0x3c4340867d18a6 0x1f43e48755058a 0xd9c1b287df0026 0x8f40c387f106d2)) (q (w 0x27c2cd8077013e 0x4e03b80230426 0x21141eb8baf0fc5 0x17203bc36706ca) (w 0x1eca009c09f0026 0x832041c0130292 0x1fe204fc37d0752 0x4c622d811f8b26))) (q (q (w 0x61e009859f0f65 0x257c4db85931595 0x4e424c82c30fe2 0x1ecc1b383650046) (w 0x1ecc09880830026 0x167c3ef41318026 0x1f8c00987b30262 0x1f7c06d87f88263)) (q (w 0x4c3d9859f0b26 0x1fc434e811e81b7 0xd943f080a30a4a 0x4c3d9802306d6) (w 0x19ec06d411f8106 0x47c3cd8c210cda 0x4c43aa836706ca 0x20c3f482010fc6))))) (q (q (q (q (w 0x36e00987b30b3a 0x47e009859d0f65 0x19fc220845300ed 0xd9450986a30ce2) (w 0x61c3ef836906d6 0x47c3f485930ff2 0x1bea03bc0130f66 0x7fc202833519a2)) (q (w 0x27c4ac80d3107e 0x1f241b180230a52 0x20c2c9820101b6 0x1ecc3c2879b023e) (w 0x1de03b87f10026 0x9644738c0505cd 0x28c29287f1073e 0x1fe436987e90fc2))) (q (q (w 0x8c10985930b3a 0x4c3d9808300ee 0x4e1b2836306d6 0x70434c813b0325) (w 0x80403bc1cf13be 0x155c4fc4083899e 0x27e1f684e5073a 0xe2c1f880a90dfd)) (q (w 0x96403f83dd0bd6 0x1ac20786b511e2 0x1494443859f0b26 0x8045ba83b30fc2) (w 0x84c1288259099e 0x9ac2a740838106 0x36e26b832a81a7 0x353a08fc2f51181)))) (q (q (q (w 0x24c0ae413198c6 0x1a1a0c3c10b0127 0x2b6436a41c5811a 0xa420f5c07f0d0e) (w 0x89c2288cd9092a 0x7be559837d0722 0x280c51f8baf0eb5 0x1d843b2876909ca)) (q (w 0x2c442928529011a 0xe1c01e888701ca 0x7bc09f849908a2 0x167c1dc83b300fe) (w 0x7ac2cd82010b22 0x7d41b780231566 0x7b45be8184827f 0x7be01f891503aa))) (q (q (w 0x1341d7895b0015 0x1fc0728af703de 0xb161718b70809b 0x33640268d910022) (w 0x112c224824f1722 0x7ac09f81ab0232 0xdbc0fa807f1566 0x2d1c2c8859f0772)) (q (w 0x4fe011859b0402 0x2b645ba81d30401 0x132165c1c1110e 0x167c00681ab0232) (w 0x82409081ee809b 0x134228841901ba 0x60c060823b0162 0x24540ea81a903da)))))) (q (q (q (q (q (w 0x23fc28e8b470b3e 0x7d457b800d0402 0x4fc4b482cb01ca 0xcc01e802300fe) (w 0x113424b403d8b36 0x45420c8496809b 0x23fc026803f009e 0x3401e859b0402)) (q (w 0xb2c07281f515ee 0x8c03f813f12d2 0x25a416580e5038a 0x1fc01181f5027e) (w 0x64c44386d4807b 0x2acc01fc07f0d0e 0x2343ce404d8046 0x8c02687570382))) (q (q (w 0x13e0ca8290809b 0x4340838139132a 0x2a026c03d009a 0x166c28181fd058a) (w 0x10142008591063a 0x12c449e80af02fe 0x60a006c00d0356 0xa3c00540b1912e)) (q (w 0x1aac0c2410d936e 0x2bdc00680090162 0xec080821101ca 0xf4087810b0062) (w 0x360978023009a 0xee011852f1899 0xc9c2e4844f0a15 0x1262006c03d001a)))) (q (q (q (w 0x29e401e800d089e 0x2a84008400d8046 0xf61098d911692 0x2d12026c27b01c9) (w 0x4ac007800902c2 0xecc4794101820a 0x4ae66c8226821f 0x283403f81230079)) (q (w 0x38408f413f90da 0x96c15f80b881c3 0x47e12c89348173 0x170a0b0c1b512e9) (w 0xccc09d849b19b2 0xcb20c2c13b050e 0x20b20c9c13b050e 0x4c405b87c30b3a))) (q (q (w 0xecc02b872b01c6 0x201c125849b022a 0x2c3205bca8301ca 0x7fc1d98d551b56) (w 0x32142c7859300fe 0x10844038ae7163e 0x25d420e818502ce 0x5c0438a8301ca)) (q (w 0x64c0b083450276 0x4c405b87648263 0xd140b387d9002a 0x21c0c28343068e) (w 0xcd40b0813b002e 0x25d420e84210326 0x6ec0634015850e 0x3254426886c802f))))) (q (q (q (q (w 0x2de0098202810f 0xdd2063c0130bad 0x4c32f41318026 0x59e00985cc82c3) (w 0x149a0c2c0131245 0x4c67841938026 0x160098004832b 0xcfa0e0c01315a9)) (q (w 0x4c18941c58026 0x7b60098dcc83ab 0x9b2010c0130041 0x4c01441ef8026) (w 0xa600a86b28027 0x820fac7851661 0x117469640218982 0x3c46b68a0c83fb))) (q (q (w 0x82617b8a528407 0x2a11dcb6f033d 0x127c3c9828501b6 0x6bc00540db839e) (w 0xd406d84b7167a 0x84c12880950f0a 0x274413c400b839e 0xbac2c9859f0476)) (q (w 0x94406d84b70016 0xd404a82130292 0x221c0e780090f0a 0x28e4221400b839e) (w 0x174a04ac6490cf2 0xfb433740db82ce 0x6be4db8aa282cf 0x1b1a0e7c28301c9)))) (q (q (q (w 0x3541d283c70262 0x12ac4a085af01ae 0x1b3c08d811d095e 0x190431d85fd115a) (w 0x104011829d05ba 0x48206ac46905f6 0x9dc07240d78876 0x8fc05386888237)) (q (w 0xf7c4c340a7937a 0x4c609f80e4823b 0x110a01ec03d01c9 0x218c2ee867b0412) (w 0x20e04180e48413 0xada109c2b701c9 0x34209fc13f109a 0x31c13040d184ee))) (q (q (w 0x6340c58246847f 0x92e64d886c8317 0x14fa08fc335023d 0x1c62136c4c10986) (w 0x34dc4af427782e6 0x95612a8a6d022a 0x194400988ad13e9 0x130c4f5401387da)) (q (w 0x3b40aa42798982 0x14e40bd872a81db 0x48213dc0e504ce 0x3cc06c42838296) (w 0x170c1e7879481b3 0x72424c40f38392 0x29b40f442b78b8e 0x2efc4fa42bf9376)))))))) (q (q (q (q (q (w 0x1c9c0bd8702858b 0x143416142cb9022 0x2d2c41642c38dbe 0x832166c45b07d6) (w 0x5f447f42d9844a 0x7020bec9a709d2 0xd6216dc5e30316 0x3b2137c2f304de)) (q (w 0x264c489408b8116 0x31ea076c267126a 0x2322171c52904c6 0x12c16c41b5836a) (w 0x9e41bc404b8a52 0x11541f689dd0716 0x190c00b427988b2 0x10441a840178d02))) (q (q (w 0x74e0e980e485b3 0x39204dc09b01c9 0x9f4072425184a2 0xa0614080e484fb) (w 0xa4a10cc23d0431 0x2640724293847a 0xa5e11e82968133 0x1baa173c23d108d)) (q (w 0x23ac07242eb847a 0xc0656c80e485f7 0x392182cac701c9 0x2cf40724307957a) (w 0xc2e60880e48613 0x392186cc0701c9 0x2fd40724311980a 0xc5611e8d148627)))) (q (q (q (w 0x20aa18bc79301c9 0x8f41a54319847a 0xc7e4ef80e4863b 0x392190c23d0dd1) (w 0x82c07240118022 0x75e0eb80e48417 0x392193c7e101c9 0x15fc07240a38146)) (q (w 0x79e0f380e4866f 0x392021c04301c9 0xa1407242d385a6 0xaa615480e4850b) (w 0x392159c23d0565 0x8f411842ad855a 0x84610880e48463 0x39203cc07901c9))) (q (q (w 0x16c072405580aa 0x1ae03580e480b7 0x3920e8c1d101c9 0x344072433b9aa2) (w 0x85610a80e481a3 0x40203bc07701c9 0x2c0724101847a 0x39609f80e48017)) (q (w 0x1b5a09fc23d04f5 0x8f627285af17f6 0x47622d811d13e9 0x7a13bcb3704ed) (w 0x1154010427b80da 0xb24457811c8043 0xcfe0738208867b 0x188c1a0c9b71651))))) (q (q (q (q (w 0x99c29f434b99a6 0xd4629282bc869b 0x2ac2173c3df05cd 0x74378435394ca) (w 0x88c5c2401d95ee 0x1a603487808447 0x2c20b0c16104c1 0x33653d86ab019a)) (q (w 0x654307800d0389 0x1a3c23286bf166e 0x1dcc36f89eb1406 0x1ec439c8d270fa2) (w 0x1f643a987dd0f9e 0x149455383b3019a 0x329c10083270a46 0xd660368044832b))) (q (q (w 0x13544258ce515a1 0x35ac0c881b304b2 0xaac34884e51b4e 0x1f643ee87cf0faa) (w 0x329c28483590c2e 0x7d450d4195832a 0xc4c12886f904b2 0x1f5427280a103a2)) (q (w 0x1e140eb87dd0f9e 0x2c2a0cacca7032a 0xe2c478801f001a 0x13944f58a030d6a) (w 0x964006886083a3 0x3940918311003e 0x543b281dd0522 0x7d61a78ca70f86)))) (q (q (q (w 0xf645f6857903a9 0x18144788863038a 0x7c324864d001a 0x1cfc30680e50426) (w 0x1ee43ad880d0efe 0x4c20e2c34f03a2 0x3435f880b0c1e 0xfb412c81670a82)) (q (w 0x1da440c8311092a 0x7d40e287c700aa 0xc9c29285230766 0x6546538201154e) (w 0xbdc0098212838b 0x206c40881d18e86 0x7d40e287bf1062 0x6546538509154e))) (q (w 0x1a741c5827a838b 0x774072880683ab 0xd3c3e1806d0eca 0x7c22d8d0c83eb) (w 0x149417d83b300da 0x7a0eac1d507da 0x1d6c306806d01ca 0x72c34f0f72)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,129758144053362),(2,1254504712646430900230),(5,1058469619772219438),(6,14429347855),(8,810742502202130478),(9,97020761645104867702480925),(10,16107331696),(11,103669853607938883508887577),(12,5387097863744825712655),(14,391232577913118867024146456606),(15,14362787926),(16,33853797202363193859080249),(17,1917043),(18,119309226369078),(19,15704932439),(20,131950657454192),(21,14429708334),(22,12987516721077057945630),(29,13758709875),(30,129202952192046),(31,71031549950709078055501839),(32,1917106),(33,100615985356846),(34,1753281),(35,873791246241448070),(36,15839174826),(37,614091105937163539978153820274),(38,97318121644078),(39,58639617559786961476042867),(41,65289410679054060817121415),(42,9150620981943056924718),(43,9187428918740993122419),(44,86743637538542289527496718),(45,136349039394862),(46,1892466),(47,91284894117780385517895718),(48,2039922),(51,134702389682331),(52,69521499593425204844478585),(53,1117021909801697326),(54,1761394),(56,4868347812305910135883642096189487),(57,1292589724481404966),(59,1058470169528295470),(60,1058472915756965934),(61,1080943082922696719),(62,127004264259630),(65,8670793936604800802862),(67,36573216069578322816000014),(69,157233854013447),(72,247723820377620494),(73,716157013214765191),(74,1445740148687560726),(75,1917111),(76,87420772114478),(77,87420772081710),(79,36574249303442874983710807),(80,9150666050926625734753),(81,132506923581486),(82,13624639659),(83,2454456317570733481689763971014678),(86,2454456317570585903229726376779798),(88,100067571810419),(89,118210385412143),(90,12655011432797665943577),(91,264949393471234821048244518918),(92,19442231328228242143259605249863049250),(93,2040042),(94,119311374565491),(95,1013393482733314071),(96,1458333),(97,6715330995445109481526),(98,136901815599274),(99,1823976541990764550),(100,7084265876919166050368),(102,106115087286387),(103,869298094323687600),(104,1085493966248714286),(105,8892393609601316421777),(106,579392512081387005329606385686),(107,74054676404203765445607560),(108,74962293205220157346357362),(109,247603725516224686323537100806),(112,2398324453402820730905),(114,5030619481230639618761604697956398),(118,4169432570756887560206),(121,8855491113705490767986),(122,1342132619454013450),(123,9150449851753615007760),(125,98968060395688),(126,4169428079252425007121),(127,8670983143869679607923),(128,824246153520504879),(129,132506319429747),(134,8892389086758758916231),(135,914284056576393230),(136,2040001),(137,2029367053930492846102),(138,116561924391106),(140,977399330331181209),(141,132503030833198),(142,871582634144947686614732644408),(143,6973666432733537452046),(148,2398328957552807895062),(149,1117009269444927603),(150,11946680477),(152,10552596003906742763551),(153,918844288166781075),(154,1013429227600052418),(155,15771885707),(159,8855450501034159759384),(160,1892545),(161,1121520016837673154),(162,554652149554246349471216975898),(163,14429667442),(164,1499250),(165,1013429226861772953),(166,801702860441378847),(167,3209981194295308443662),(171,16624574865262352122691598),(172,8670789457197181001843),(173,12148170866),(176,2028448957264014182868043046445090),(177,1121526063279177922),(179,945818050664587278),(183,873796743262683250),(184,15235440754),(185,12618117929805699014681),(186,14430150810),(187,15235178610),(190,15772262514),(193,819754100241612915),(194,255045873156951779398740230154),(195,968361341395017863),(197,166029410197518),(199,14295916658),(200,194621209395299),(201,4021867640762111950892),(202,614090803705731159814138495022),(203,873796743799586950),(204,124804368777350),(206,86871284777103),(207,963886882650996851),(208,100616723710066),(209,873793445264703622),(210,873797843311214726),(211,1121515617918664857),(213,1058469622054576322),(215,8892389089507538174006),(216,9150449851754554531870),(218,12013690994),(222,62480652685583583982843168605641965590),(223,1292599619347816473),(224,1072086299564922611997169934350),(225,10847144912192706764806),(226,41210936229538608424691480004884586542),(227,14161436786),(228,134704335839346),(231,132503030603822),(232,2620650646527315851691223751722489127073407022),(233,127004801294382),(234,4766816903606654838002394965221422),(235,131953677172782),(236,1117019165787865203),(238,9150666030035837517881),(240,1013429226190348403),(242,614090803521236679886690058296),(243,15772262446),(244,918844288166740082),(245,7158048349614041513999),(246,130869909614858717284810783),(247,130869909614858166656557073),(248,581900130225930512271197724686),(249,1860030631267131423),(250,5030631863955578476504584993382446),(253,1103499570611110003),(254,3800466176179932749849),(256,15436898419),(257,3210102802481504575514),(258,8855256894083166822423),(259,1342130966025822218),(260,1042382087327481035551121268758),(261,129207784284206),(262,1085491219751665858),(263,1058446528081911922),(264,129202750808110),(266,8671005642624014049326),(267,5030631862445970836595770831593519),(268,1053936882281431087),(271,3033037474736217297269997036726999103628779534),(273,1121528808970534942),(274,15839436914),(275,136355281272947),(276,1121502422503882887),(277,950359589014364275),(278,100617327837352),(280,579418808837617502599097942063),(284,12323433926726932578318),(285,72543851175597248313688179),(286,4464621029226963468344),(287,2028401908288117789427740214116358),(288,11142342363015744405542),(292,9150666047630171045977),(293,3209985700643714883598),(294,98967590625448),(295,136355281313907),(296,96768433111086),(297,1085466478256726161),(298,74962293205203113708044403),(299,15168348274),(304,122105197422654854925770786),(305,9187564045973952413841),(308,6936809037711749038195),(309,1085484072456175761),(310,202317723639856),(311,1441214007528054825),(312,98967926169768),(313,105560767258688),(314,846776797584769139),(315,6937153601551558143637048504352823),(316,7464798344880947003146503763730519),(318,132503030800430),(319,15235260584),(320,132504104607790),(321,557134680053386916845965181064),(322,8892154900677513232430),(323,1466515),(324,851280397144834163),(325,1103481976277581939),(326,16442933362),(328,819748601005752435),(329,7084346956007787855919),(330,100067169353843),(331,1080969475564634159),(332,6789194545579405934697),(336,1080950779504091151),(339,134156190376050),(340,1085466478256726062),(341,105562713768000),(342,71031549932690281230909486),(343,9150670557277314367603),(344,91277921235013572783104045),(345,8892389103802531315759),(346,453139555692417297216544383126),(347,103366106759282),(348,4464404832802530803734),(349,51512615428902368443526764086327394335),(350,61146921975065661993044060364001869858),(351,8892389096104876261490),(352,2271889873847502041422045460684834),(353,4169446102999602233414),(354,106394327382964407104102454),(355,16175161405),(356,11807001703885046292535),(357,1035883995830878224),(358,871613159669957814145264574486),(360,12618036865013211652127),(361,873802243371130926),(363,4464508418342739394598),(364,103371644029684287965691991),(365,130869909614858717284786190),(369,9187564045423189819537),(370,8486322015906839584791),(371,911187042372313055878980624431),(372,15772000427),(373,7084382987553854324783),(380,12013748338),(384,7157994304219489812526),(385,12013789298),(386,1040428282355720238),(387,765704855117422638),(388,101716235460654),(389,103365704048686),(390,1022418831782789166),(391,129207783759947),(392,873795096142897198),(394,1080963428250681391),(395,1085468126920122414),(396,70729318477791022252343343),(397,92919940833326),(398,57128497300358411217584175),(399,129207784005678),(400,1053940179675463727),(403,129758144512046),(411,1085494515199189038),(413,873792345753042990),(414,4888645093207451722983338645323831),(415,1042382087327481035551121268761),(416,8892389095005096312896),(421,1085496716772769856),(422,13577312604388730609711),(424,61149295034321960945753504327458455586),(425,48060446695476384140148783),(428,1581170),(449,103371643899066700337438802),(457,8560329705973458714759),(472,8560262142083443318919),(478,15772303499),(479,128656552321162),(486,36574175471421786637598734),(489,1080969473349263407),(490,1916979),(499,53332153016342),(501,12618117938603604238358),(506,15704875163),(509,1499309),(511,9150296712869919252510),(513,1022573837773095336522956595222),(518,131956429430928),(519,13577348635934797389872),(523,4464359791307088150553),(533,1917109),(563,34154552733074675485499430),(573,3481903),(576,4464630027627306311705),(580,36574175475925385258328089),(581,1085462078800461854),(582,9150670557277784318166),(585,4381525416582241217224683948228744),(590,1302603),(596,15704678447),(601,129204562903086),(603,1080969475833340048),(605,2066283061724846407694),(607,15705358563),(611,124806650757288),(613,36574175471421784489861134),(622,2398346976348290105366),(635,1085497268072161425),(661,132506923409578),(662,132506923581613),(702,11142342353119804121105),(730,16376496321),(745,14315123789751604543522),(750,3449143),(751,4169432579004432842800),(752,3514655),(753,3547439),(755,123159598211216),(757,4169450593403546238990),(758,3481873),(768,1288077325875142687),(770,3383583),(774,9150593972441799458873),(775,3547423),(777,14794739135668052885538),(779,26576044138),(780,26844479594),(782,3186983),(785,132506923434153),(786,3186987),(788,2398346971951317467174),(790,2398328957002448101393),(810,107295856132375647535620130),(813,132506923581645),(820,2398324453952106733582),(821,12617859231),(823,115454089879566),(824,3514703),(828,3383639),(829,3449175),(835,711649014735487006),(840,3252579),(847,3449191),(853,12953469098),(855,4464404830053416173606),(856,6567549832735775514638),(857,1080944184179867760),(860,58034047809302028981575737),(861,1116972981198831736),(868,15705194700),(869,963870386419859479),(870,2040035),(872,16376537293),(873,1859767),(878,130568453148416927244681254),(883,3210102802481504575502),(894,1445717610041311280),(952,819735405792378934),(954,864771402066083904),(955,333304857412976654),(962,1581239),(979,1117022464121471155),(983,1035914782559297551),(987,131956428898385),(1055,16175161532),(1056,12618009843414642122777),(1057,34154552728568326877552662),(1061,3383655),(1065,9150621011627119288416),(1066,9150621011629736509529),(1067,69518842983037269615321177),(1069,12987624852550708895836),(1070,3547457),(1071,2941215),(1072,2398328957551734112270),(1073,3449209),(1077,3383599),(1078,1288077325875011598),(1080,4464634536726706651192),(1086,36573843430029008950460454),(1092,11142297321521979711530),(1095,1441214007528063023),(1096,1734183115005848895502),(1099,1482931),(1102,1771099123350428139534),(1105,132506923581642),(1106,2398346971950243561486),(1110,3514721),(1112,3481935),(1113,2744623),(1114,195),(1116,4464634531777360658488),(1117,2629943),(1120,2066283060076048801814),(1122,2810143),(1123,3247018808625449877526),(1128,116560246309013),(1130,9150593984536427307062),(1131,3579064714900986707990),(1134,12953469082),(1138,10671538318),(1143,2398346971951317434382),(1144,3383631),(1147,2744607),(1151,15772434637),(1152,2398328957551734079502),(1154,1771099121151404851214),(1155,9150670557827942449320),(1158,3481969),(1171,8053899350),(1172,16710942806),(1173,53803508452914286905647118),(1178,2398346971951317467150),(1181,1116998270905163831),(1182,1925293),(1183,1720479),(1184,13872496542762075086873),(1186,13208332681418425950255),(1191,8892393616199057277072),(1192,129207784038539),(1196,132506923581610),(1198,2039989),(1199,16376537323),(1201,16710811702),(1211,1933493),(1214,36574175471422335386845231),(1219,72846488431799447537066040),(1221,4169401058205087760431),(1224,1540205),(1243,16175161525),(1244,1657386792527863856),(1245,15772262554),(1248,2398328961401300058134),(1249,6715263390866586460175),(1251,1657386792527601681),(1254,508947441903681553),(1264,436897547735875654),(1274,1585333595798167632),(1278,1720347),(1280,12322934004627232448586),(1283,15906521293),(1285,1540287703315832914),(1286,1288077325875011610),(1296,14094516363),(1307,11806425149669825175577),(1313,14295728282),(1314,4169450602748791193647),(1319,1544801198547673144),(1326,680011),(1329,1116992773347090489),(1330,648596970684858415),(1334,132506923376816),(1336,4169256925423617753102),(1337,15839092891),(1340,1925259),(1341,12953403546),(1344,183632065593358),(1356,4169256925423617785887),(1360,12148097178),(1361,819754099772031030),(1363,1392797),(1368,87421443268750),(1369,1761427),(1381,136355885244596),(1385,873796744135131270),(1391,11031603344631304355874),(1394,4169256927622641041422),(1395,116009148244110),(1396,963870386017198219),(1397,8486511180284925698087),(1401,129207784546474),(1403,86871082655759),(1404,1504258906229702670),(1407,1080950778497736734),(1412,3209985700644520189966),(1415,864777994169081871),(1423,11946770591),(1426,1035914781552861214),(1427,810742502202261534),(1433,13557530771),(1435,1035945574924869696),(1445,193521630584920),(1446,111225640025577860217970735),(1450,132506923630768),(1453,14429667475),(1457,968383331963191431),(1469,8892141388778314014750),(1470,12953518256),(1473,16712040629),(1474,1121528809910419486),(1482,9150404799260976144438),(1485,1117015863091470423),(1487,13208337187767973240879),(1488,131955691233424),(1490,1117015867252736089),(1495,15101263953),(1498,127004197142558),(1503,1080963972637270070),(1505,157233317142550),(1510,873798945037435014),(1512,12322934004627232448526),(1513,869281597085065246),(1516,1116991675178483832),(1519,16175161537),(1525,9150548930945954291766),(1529,1654941),(1540,12148162714),(1542,8855473062466562695215),(1547,98967590600851),(1549,963870386016215063),(1550,2951812344557387202574),(1551,9150620988537844391975),(1552,1504242962169978911),(1553,12322888959833321889823),(1558,1008893184392421391),(1560,1441214007528095791),(1562,216198623187427350),(1575,1657386792259166225),(1580,1085496718316142761),(1591,4464621029226963206169),(1597,132506923434160),(1600,1771099123350428106766),(1609,1360122824748253201),(1610,1441218405574606903),(1616,1771099121151404851217),(1619,15771983918),(1623,7158129427602614665262),(1625,3209985700644520189978),(1629,3210026235790281293849),(1631,819741997224288271),(1632,1288077325338140697),(1637,64684246680382504472526987),(1641,1974445),(1644,15906463915),(1649,1116998272919207993),(1650,1080969470195408960),(1657,1441187618644992029),(1663,74961887183172657987985472),(1664,11843201539279130247199),(1668,113643491624268673533354039),(1672,2066283055127776673814),(1673,16174817453),(1676,237499880914958),(1677,1058457524204880006),(1678,7158160953350030549130),(1680,1080990361923018823),(1692,129207784521867),(1696,7158183477944901517446),(1697,11807033199947460124720),(1701,8486322008206566809616),(1706,8855473083357954695207),(1707,72544035498842526474166311),(1709,72542633375177580191539238),(1711,3800281511003024515097),(1713,1121528814205796521),(1717,96768432914478),(1737,129203958825006),(1747,93469629595694),(1750,7084369463005371957271),(1751,129203757498414),(1755,16376537298),(1771,4169256925423617695766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7c1c580730261 0x1ac6d3806d0366 0x329c0ea87c70ed2 0x206c0e8406b83ea) (w 0x39403587bf1062 0x185c348819103ea 0x6546538509154e 0x20c0eb406b838a)) (q (w 0x20441f685ea80e7 0xecc03f825900e6 0x148c2928daf04a2 0x329c100832700ee) (w 0x1ac0a4806b03ae 0x4c447b8a0080d7 0x1f643a987cf0faa 0xa1c05840738f62))) (q (q (w 0xfc18380108163 0xf5c1ee87b700fe 0xb940a84011994e 0x23c4008838b164a) (w 0x9641ab86490c0a 0xd1416981230276 0x2c41958333066a 0x3342c8801f00e6)) (q (w 0xc7c291820b0766 0x1840358ca70402 0x46035859300d6 0x30424c8cd90f4d) (w 0xfe097834917e6 0x1ae1a480a517e5 0xada039c0110045 0x1cc02083290646)))) (q (q (q (w 0x1cc03640c18022 0x280452e820281cb 0x1a2416688310716 0x18140ee867b1162) (w 0x283465986090c16 0xe2c161413181e2 0x1efc3e088d509ca 0x65600f87c30f8e)) (q (w 0x1da40d8845b0479 0x27820e2c7650ec2 0xae41d98ce5166e 0xcbc22d83350936) (w 0x4c4078812300aa 0x10414e8195038a 0x48c1974055803e 0x3c415c8145066a))) (q (q (w 0x1d6c40c87cf0c1a 0x10414e80550f72 0x3940228061003e 0x25c06080730022) (w 0xb4441840118022 0xe0c46a845b0ed2 0x329c0204055803e 0x306653802280e7)) (q (w 0x1ce039832905f2 0x39600882010145 0x1d4a098c27f12b1 0x183c1ab87b1141a) (w 0x9f4098414590ba 0x656195833305a6 0x346c1de81711a71 0x944657831b055a))))) (q (q (q (q (w 0x56c0da82a901f6 0x4406880e5032a 0x5c601180e580e6 0x11c03781c71441) (w 0x3ec1288d6b0636 0x1040ad81b50552 0x34403980e502e2 0x80403b40738022)) (q (w 0x329c25981a1050a 0x8b4098832a80ef 0xc5c03b83110236 0x4403bc097194e) (w 0x1a435d401180e6 0x1ce0fa87d880d3 0xf2072c2791695 0x5440aa812300fe))) (q (q (w 0x305c1a3830a8263 0x4401581d882a3 0xab404d803c8057 0xbe40204155842a) (w 0x4e40aa81718272 0x5ca015c0110056 0x83c1564195816a 0x28440880970106)) (q (w 0x10c09c807703ae 0x2f32015c02b0022 0xf4259809b0132 0x2a8411584988087) (w 0x4e465381550966 0xaa008c01100ef 0x2a9a008c0110176 0x34740ae408380d6)))) (q (q (q (w 0xac2c980108133 0xae5ad833a8023 0x7640158b5b0521 0x26e095849a8057) (w 0xac00480c10521 0x2860c784988057 0x104095c2f90965 0xac24c81c70056)) (q (w 0xa2406781828057 0x5560ad8c08819f 0x11420adc17b0de1 0xe9c6c98d1b006a) (w 0x12c4057840b0536 0x28c06681d90356 0x8dc57985230022 0xc4424a8201064e))) (q (q (w 0x8c09d82010a46 0x231a01ac0c10056 0x1b2c67184dd04e6 0xf7c25884530296) (w 0x7c0a286bf0a82 0xcac03385c68147 0x1d84207876880cf 0xcd40a280a30d7e)) (q (w 0x7c001852500ce 0xd64036817d00e6 0x96401a81230022 0xe0158ca70622) (w 0x19246d78d430555 0x4c468886050366 0x602039cce3017e 0xc9c2a384b10296)))))) (q (q (q (q (q (w 0x73c140852b025e 0x36ba051cca70622 0x1ec2019c02f0066 0x1ce671807309ba) (w 0x1da459281730e1d 0x1a0436580730ea2 0xcd401981450506 0x131c1958211059e)) (q (w 0x28c18681770332 0x14ac12c828104fa 0x48c09e813b0622 0x7c0688ca70056) (w 0xd4008800300da 0x72450386c88007 0x1ce19285c70b92 0xac01a80030082))) (q (q (w 0x12ca015c1110007 0x16ea058c0230162 0x102c1d5829b0612 0x19c25885c1015e) (w 0xc9c6578143046e 0x8c09d8ca715e6 0x80401580030022 0x28c011402b8162)) (q (w 0x80400880b10056 0x5c2001c00300c2 0xc09c80350256 0xd613b87dc8057) (w 0xaa001c0770005 0x2542001c0030176 0x12cc0d08bcd0402 0xc008800b007a)))) (q (q (q (w 0x1ae4430402b994e 0x9642c98bd902f6 0x11c3ba8301013a 0x1a1c0f581a3034a) (w 0x1e1409d813d0622 0x329c00180110016 0x89a005c02b0246 0xa008c499083a)) (q (w 0xcba005c00b012e 0x10c04b402b866a 0x2c09c800b0006 0x2e04580da8007) (w 0x1f0c3ec8c951075 0xc060805c8087 0x1de15d87b880cf 0x544182804d0339))) (q (q (w 0xa44550803d0006 0xc02e802300ce 0x1366808354807b 0xf2033c2f70495) (w 0x1dd2045cca707ea 0x50419a801f010e 0x1a1c0cb832b0b36 0xc35d81eb0ee2)) (q (w 0xf409e813b0116 0x1d6c04387ce813b 0x28e3db89f50f72 0x170c113843b0505) (w 0x8ec24b85150302 0x7c0a286930146 0x9d4270859b066a 0xa6c25b830903f2))))) (q (q (q (q (w 0x48c0a0829503ce 0xc4412c813b025e 0xcc1088079007a 0x369c01c805b00fe) (w 0x274001808b03a6 0x12426340338046 0xc4408d89590a52 0x22c0198337007a)) (q (w 0xc02e80230006 0xc2c780030b3a 0xc02e800300fa 0x86428c8b328007) (w 0xd0c00185c90466 0x29ec46e8183001e 0x2cc0068ae48067 0x15403b403983b2))) (q (q (w 0xf600f85dd0cf6 0x7fc19a80390005 0x7c00682468073 0x774324804d10d6) (w 0x1f0c6aa80430fb2 0xc19a80390eca 0x294599403983fe 0xcc01c832d0306)) (q (w 0x1d4c37387b08073 0x10e00f8b0f166e 0x1363e7817b0e31 0x99c12188890f5d) (w 0x1de115833280b7 0x189c16580f5138d 0x243440d80c70026 0x6e40748063000a)))) (q (q (q (w 0x2404430864f0376 0x63417b888f14e2 0x1600182670cd2 0x4e01c80770931) (w 0xe610e8adf00bd 0x3c402fc591003d 0x1ec203cc89100ef 0x1644021407780ee)) (q (w 0x18242ee82e10ac2 0x1ec40dd80771786 0xcc00187530faa 0x180400f40338026) (w 0x222431785e10b22 0x2a03bc00304ce 0xbbc19c8125024e 0x1d0c2f08935113a))) (q (q (w 0x1ac317808d1532 0x1dc3c1881b00b6 0x7fc174824d03b6 0xcc13380230026) (w 0xac477400b8006 0x99c046800300d7 0xcd406240778006 0x23449480f1114a)) (q (w 0x4c00580770376 0x2e001803304ce 0x2f4457c8baf0f71 0x32fc0f6867312c6) (w 0x1dbc3dd87bf004a 0xcc13380130016 0x15c24c400b8006 0x290c51b81150e1e))))))) (q (q (q (q (q (q (w 0x2c9c43583350c92 0x7fc17488890c52 0x99c01189bb0026 0x1d443b081bb0066) (w 0x1aa02bc0030016 0x1d6a035c00304ce 0x28dc072870f02f6 0x19c445686490d6a)) (q (w 0x99c444862f10d6 0x212c4a240778006 0x223c23386490abe 0x2b7c07a407d8376) (w 0xac522408b8442 0x1c3c0bd875b0116 0x1f417782f305ea 0x22400f8b2500ee))) (q (q (w 0x15c035800d15ee 0x1d743b087510376 0x16f4019800b0e96 0xa8403c400b8006) (w 0x1f0c3b2801303fe 0xa4400580031aaa 0x862005c00b002a 0x344c0c1883f001e)) (q (w 0x4e53d88dd0686 0x17240ec811f0165 0x2564294825503fe 0x8c015c2010006) (w 0x3072019c003011a 0xecc53683df04b2 0x58c0ff824d1ac6 0xc4ac85291146)))) (q (q (q (w 0x8c08180578a5a 0xc0098033011a 0x340ec40338402 0xcc0098b850056) (w 0x2c011852d0006 0x26445a6400b8402 0x1f0c1a2895d0f8e 0x4e3dd82db0d7e)) (q (w 0x225c4bb85190661 0x8c005849b068a 0x25040bf88548017 0x5e439384170ab2) (w 0x27341d981f08067 0xcc606870307e2 0x804001882d124e 0x54c3048863087a))) (q (q (w 0xce0228591001a 0x9640ff80cf0d55 0xca035c245048e 0x11ec5ef806b0376) (w 0x11400681530c16 0xce09d81230006 0x1de4ac852914e5 0xbbc19c83510a3d)) (q (w 0x30c413381ff000a 0x1f543a1805b111e 0x24342848003105a 0x1814324860b08f6) (w 0x111c1338d20800b 0x55c12285610086 0xc04880050376 0x80403b8033025e))))) (q (q (q (q (w 0x11ec304867b01e2 0x48c00f8a0d0c16 0x16e001808d0016 0x1cac06f811908a1) (w 0x1f640ee80e11a22 0x99c05940798006 0x1644610838700f2 0x7fc29183b3092a)) (q (w 0x140dd8245048e 0x182c23d88b10316 0x23fc02d800d02a6 0xcc09781230006) (w 0x16100800b00ee 0x2df412c8bd30a85 0xce27286dd05da 0x1ad401985910ed1))) (q (q (w 0x1ac3b2886b0bc6 0x114006813b00ee 0x1d840dd800b0402 0x30c2019c003000a) (w 0x99c13782410072 0x3f40ad875a8073 0x1c3c02f800317a2 0x18bc0d882f50ce2)) (q (w 0x99c0dd824514e2 0x1bf202dc0030ea6 0x99c12080390116 0x22b435a80e48073) (w 0xe4317886b0ce2 0x1c3c0bd875b15fe 0x1f417982f505de 0x2bdc044801f164a)))) (q (q (q (w 0x1dc3b2805b001a 0x1d840dd80330ea6 0xc002874b0eba 0x16284800b0402) (w 0x1f1a019c20100ed 0x8a438b87b918de 0x2df40bc817f05da 0x90c2be82590dee)) (q (w 0x11ec06681ff05d2 0x11400681530c16 0x4ec3b880030246 0x60c3584039827a) (w 0x1f0c13387bf0026 0xe43d88cbf0006 0x1d4401987c30276 0x2c00180050f7e))) (q (q (w 0x2a0424b40058046 0x257c258843507be 0x1d6408e875b041a 0x2e1429482af0b36) (w 0x1944456864911e2 0x1d4c669848b0592 0x2dec62c400b8282 0x2c57b89b7164e)) (q (w 0xc6698b850362 0x2e00280230282 0x4e229814b0059 0x89a016caff13e9) (w 0x2e844e380338a4a 0x4c0bd84b10de2 0x120442140138eca 0x4c01cc70f0d96)))))) (q (q (q (q (q (w 0x166c3ac802d0eb6 0x22b412181ff0076 0x193c328886b121a 0x6c43b4888f0c92) (w 0x1d4c005876504ce 0x163c00180050282 0x5ec01c4013800a 0x1944456802d0eb6)) (q (w 0x1d4c0d88769111e 0x504006875915ee 0x14001800b0eca 0x2e002858f0026) (w 0x316441f834517b1 0xb616383548027 0x7fc19a804904e9 0x4c12c8243114a))) (q (q (w 0x181423d86490592 0x7c078886d0c16 0x14a466980030b36 0x50462c83408027) (w 0xf641ef834a8073 0x90c0ff85210766 0x11ec458803904b2 0x166c00f886d0c16)) (q (w 0x140a080030026 0x8c2948cd30016 0x163c0058003011a 0x166c0024013800a) (w 0x16a422f82c08073 0x156414f883b0b56 0x3c45848901111e 0x1814324860910c6)))) (q (q (q (w 0x264415e403b90da 0x30c46408335043a 0x77417b82ef04ce 0x181448686490076) (w 0x3c443680910c16 0x5042678039003e 0xc009800b000a 0x120422d804c8077)) (q (w 0x218c0788b09037a 0x12643686090cf6 0x122026cce513e9 0xf4c12f817b1276) (w 0x1263ee87d90006 0x12c437c83df043d 0x16ac38c845302f6 0x2c242ac829f0902))) (q (q (w 0x17b430488630fa2 0x150202dc86d0c16 0x12c41f88ba10066 0x24ec0bd81e101ee) (w 0x124640890500b6 0x2434344804d0f9e 0x21b4305860500b2 0x1f7401c801f01e2)) (q (w 0x140a0803b0fb2 0x23400180130016 0x12005c0030016 0x2e00580138b1e) (w 0x18940e18001040d 0xbf410e85d30c3a 0x24044528c8103be 0x66c1034001986a))))) (q (q (q (q (w 0x31c31086270386 0x2a64538886100c6 0x2e84113403384ce 0x1bdc4e385250962) (w 0x306c16287b902f6 0x1afc2cd801f0002 0x1f0c13381c10d26 0x1dbc0128509099e)) (q (w 0x1f1c0a087b10f76 0x136c03b40398006 0x412c825516aa 0xee28484cf0006) (w 0x257a024cc59035d 0x48c24c801103f6 0x6ba008c52910c2 0x1364fa83df0c46))) (q (q (w 0x2a8c4af81f701ad 0x4417689b7041a 0x1343dc8259004a 0x1a4c3e3893d003e) (w 0x306c02482590382 0x24f42cd803b01be 0x1d440018cbf0072 0x5043d887bb0ede)) (q (w 0x4c3e380050046 0xfc55340058016 0x462ce80048017 0x12009c59f0009) (w 0x116c04f40258b26 0x1f743e787cd0073 0x17aa01dc7d50fb2 0x2b2c1d985c30a4a)))) (q (q (q (w 0x2341f6816703e2 0x3084187834c807f 0xb6c1c586730d7e 0x214c408880d0ffa) (w 0x2340a682a3007e 0xec00182670402 0x2974505403f8f0a 0x12633986811846)) (q (w 0x7b202cc2fd19e5 0x49c063805904c2 0x183c5e1815301d6 0xa400d804910ba) (w 0x201c124882d0e8e 0x20843c582a11076 0x2c53c803b007e 0x4400287850006))) (q (q (w 0x12c2014c0250026 0x2be41d983df017a 0xb9c258403b9846 0x330438c80ff02f6) (w 0x19cc478860f0d6a 0x2c3c3ee87cd0076 0x143c280030faa 0xf7c12784b0807f)) (q (w 0x1afc1a685430a4a 0x200c3ff84e505b6 0xa62024c2671016 0x5ec0288c4f052e) (w 0xcc39382cb05da 0x435f80eb01c6 0x1e0c40d883105b6 0xc0468267094e)))))))) (q (q (q (q (q (q (q (w 0x1ad413640018036 0xec33988f105b6 0x3ec0e580490002 0x2340a682a3179a) (w 0x99c1fd878505aa 0x44284803f0006 0x1453c80250026 0x330409f40018052)) (q (w 0xec339860f05b6 0xa843ec8807105a 0x143c280011042 0xa400980110006) (w 0x164c01c87688003 0x1d84002859f0eb2 0x4e00087650022 0x2c94387817b0039))) (q (q (w 0x167c27287590912 0x443b085930ed2 0x1e143a9876504ce 0x4c3ad8003000a) (w 0x90a000c0230002 0x1f3412c8c231166 0x167c1d981ff04aa 0xc451895900ee)) (q (w 0x1f5410080230f0a 0x143c28b0f0f0a 0x9400880030002 0x188c116832c8027) (w 0x307449a83df066a 0x9541d981ff04b2 0xc451895900ee 0x23141f5401b8a5a)))) (q (q (q (w 0x23400d401d9786 0x3022014c0030402 0xa40024033845a 0x4c00880250002) (w 0xcc5bd40138046 0x6c12a8af7051e 0x143c2875300ee 0x14b401280030026)) (q (w 0x8c00080110402 0x1e1467f87ce8003 0x462c9805e800b 0x4e0b2808f1995) (w 0x57200dc0030632 0x960018a6515a6 0x36b4672845d11ad 0x10f43e78b370e32))) (q (q (w 0xce065893e8053 0x24fa01cc92b163d 0xa9413380390456 0xcc0ae807f0072) (w 0x540b2802904ce 0x163c0088003009e 0x24fa014c00102b2 0x33640b1837d033e)) (q (w 0xa400482910936 0x4421e80011376 0x4600080230272 0x13c0968ab10311) (w 0xc000802514ca 0xec4280824c804b 0x69c5c1816302ba 0x126c0c48cd901f2))))) (q (q (q (q (w 0xa4417480831376 0x40ac80250012 0x4e4008840d0046 0x862008c5930002) (w 0xc841488183035a 0x13c083815c8053 0x40ac800314ca 0xee06487d88067)) (q (w 0x402781590045 0x338c2018870807f 0x1a2401281651b5a 0x33943ee89f508b6) (w 0x4400087cf0f62 0x338c4c54049801e 0x5941a940519736 0xcfc390405b801e))) (q (q (w 0x14432688190f72 0x1241338b9b1a86 0x402d80150022 0x2acc00f40498006) (w 0x2b2024c03f0092 0x3e400f8ba519c6 0x3240ae80df0216 0x1f3c3d88ce50fba)) (q (w 0x48202fc0090fb2 0x46414488d104d2 0x5d401c802f0312 0x340ae800b1376) (w 0x4001810b030e 0x3072006c0230012 0x3e43db815d00fe 0x17c133805102ca)))) (q (q (q (w 0x37c5cd820880a3 0x1fc380815d02ca 0x193443582431926 0x18343dc888f0c92) (w 0x126c1d980511032 0xc133800d003e 0xa440ff801100be 0x14600080490012)) (q (w 0xc0c383d30019 0x4008804900be 0x350c02c8160801b 0x29c04a84a30942) (w 0x2084102872b07ce 0x3072031c83b0f16 0x5941e987b700f6 0xecc005874700c6))) (q (q (w 0x3400f849b0492 0x7fc028881503ba 0x17c00480030522 0x4e400080110092) (w 0x1674002400d8002 0x262002c00d0022 0x2f3401c8b1f00fe 0x8c0008003026e)) (q (w 0x5453c86b28093 0xc011804904ce 0x19aa002c005001a 0x30c4121833503fe) (w 0x346400ac85d0bc6 0x57403f849b0766 0x24c3db83d30212 0x24084815d0076)))))) (q (q (q (q (q (w 0x924087849a8077 0x20543db807f0b3e 0x4240ae80930076 0x440008003000a) (w 0x16740344005801a 0x409c8004801b 0x30241478270800b 0x45698b1f05c6)) (q (w 0x2a41714011801e 0xc254801102ba 0x1400780250002 0x2e0c31182708023) (w 0xb8c294895904c6 0x46008803e8077 0x1260008159009d 0x2ac0548c7b0045))) (q (q (w 0x3c083815d14ca 0x26ec27b8132809f 0x1400080250a52 0x764011803f001e) (w 0xfc0088005009e 0x622007c0030002 0x1436680830076 0x1fc0d480568023)) (q (w 0x3e44a7815d0526 0x196c28c801102ca 0xa4417480030936 0x14366800f0012) (w 0x166c01540118002 0x42c000815d00fe 0x7341c940258002 0xacc14985490812)))) (q (q (q (w 0xc12a81d9021a 0x146c1dc82e9000a 0x9400482910936 0x8c0088005001e) (w 0x9340558622801f 0xc74117815d0312 0x414080805b163e 0xc0068bcd1a82)) (q (w 0x179c249400d8b26 0x1b4c28f82b505d6 0x24f412a82b30312 0xc0418529055e) (w 0xbc01b80050b26 0x24084809302ba 0x140008137001a 0x409c8023001e))) (q (q (w 0x40b58032800b 0x8c00280450f0a 0xd8418a8182801b 0x1e141a188dd04d2) (w 0x340018009030e 0x16d2007c0050002 0x1e1429488dd0516 0x1e140018029001e)) (q (w 0x340048007000a 0x409c8005008a 0x360b68a64800b 0xc024849915ce) (w 0x3e0008137000a 0xccc68e800d02b9 0xc09b800f179a 0x3601180050002))))) (q (q (q (q (w 0x4d422884190135 0x1c0148b631376 0x164400482910006 0x3400280010216) (w 0x3e11d8498800f 0x14a42e181fb0931 0x24003800f801e 0x4002800d02da)) (q (w 0x167c00740078046 0x34003816d0012 0x4e40118001000a 0x1603080018002) (w 0x1b2003c0010291 0x402e40098002 0x1f0c6aa824a801b 0x85c4c587650542))) (q (q (w 0x2e9402e8ce303ca 0x40018009003e 0x7f43ea400f800a 0x463a987cf0e32) (w 0x2f0c30286490059 0x1da405a88408047 0x1c3c3ad8751164a 0x1b2c00680110046)) (q (w 0xc0078009003e 0x3e0028ce30002 0x1d4c3d88d5f0fa9 0x355c48040118e32) (w 0xffc5ca808d1182 0x1f0c6aa80668047 0x966eb82a11076 0x1d943b0897d0ed1)))) (q (q (q (w 0x338c0088023004a 0x2400f86cb0096 0x4001800f001a 0x3e0008149000a) (w 0xd2008c06114c5 0x5e38c87d5002e 0x210a011c06119c5 0x8c25d402587aa)) (q (w 0x1ec45878027053a 0x7c00780010006 0x12ea011c0090d96 0xa7404680010022) (w 0x1f1a008c003004e 0x4438b81bf00c2 0x8c00080031786 0x24365801f001e))) (q (q (w 0x17459281948023 0x943b282230ed2 0x4004801f0d96 0x1d4c3a8870f0006) (w 0x3c04b800f0022 0x1f7402e8016801f 0x4004801f000a 0x51a008c7b10006)) (q (w 0x1c00840178272 0x64c15887c68023 0x215421683a110ae 0xfb44c589b90bbe) (w 0x1924435826710b6 0x1944456864f121a 0x65441d4023911e 0x8c3e1872b1a42))))))) (q (q (q (q (q (q (w 0x17400182170002 0x146718009003e 0x8e00880010a12 0x1c843dc80e70049) (w 0x3543a340259316 0x81441d88210016 0x943e188150e56 0x338c004801f174a)) (q (w 0x440018023000a 0x4146895e8047 0x9600781390046 0xcd433580750431) (w 0x4e40018cbb0936 0xb5a014c027053a 0xa439787270376 0x334c013829d0006))) (q (q (w 0x940068ba5003e 0x4401180050012 0xb646db4029801e 0x22e432485770cf2) (w 0xc4118402b86aa 0x4c00d826b11ca 0xcd433581890186 0x12fc00582570056)) (q (w 0x12a401487c700ba 0x8c00880010272 0x145d2801f19c6 0x3c00480250006) (w 0x352c04280388017 0xc16e82df053a 0x3f437640138272 0x6e10280e70e4e)))) (q (q (q (w 0x6c6a188bb0025 0x3c671801107a6 0x1b400f816d0006 0x2c002800d0002) (w 0x4036804b001e 0x1f0a009c0050016 0x1b45f5897d0096 0x1743df87c70006)) (q (w 0x1467180130002 0x9a008c00b0022 0x126c24c801f01e6 0x4e40088001002e) (w 0x1bc4724013801e 0x12441bd83bf15d2 0x28400b849b041a 0x1400980010272))) (q (q (w 0x1c008800b001e 0x1d6c19e8768800f 0xd62005c5290ea2 0x1e003800f8002) (w 0x30b440a82671209 0x463ad87cf15d6 0x20b4436885f1289 0x4e3b282a11a42)) (q (w 0x24140c882ef0ca9 0x10440b340178496 0x6e0018b0f0086 0x208400980f1002d) (w 0x1f64150878b1aaa 0x4e00180010eca 0x4a417b8c1f1869 0x4400d801784ce))))) (q (q (q (q (w 0x4600f800301e2 0x4c00881c50eb5 0x342848009003e 0xf3400f4011800a) (w 0x1efc65f8267177e 0x1ee403687c70f86 0x400180110f62 0x1f52008c005001a)) (q (w 0x16aa00dc7dd003a 0x21c68481290172 0xf9c41882f708b6 0x1824431808d0122) (w 0x1112011c0f11786 0xe2c5cf88c10042 0x19bc1f080230376 0x19ec34f80550822))) (q (q (w 0xc0468bc30c12 0xc00d801f01e2 0x2400f80f10a76 0x8600680050022) (w 0x843068aeb1181 0x2400f800301e2 0x2a010c00d000a 0x7c01087530362)) (q (w 0x2e00280110012 0x261c34483df03e5 0x34c37b4021823a 0x8e001825904ca) (w 0x1a4c309821b0099 0xbf401181ed0c32 0x14a4112802105fe 0x1dbc28480010006)))) (q (q (q (w 0x23543df838b0f76 0x1d443d887b90f8e 0x34004801f0016 0x40a48011000a) (w 0x99c5df83cc8017 0x1f1c3e187bf197e 0x184a008c7b10f72 0x78c12e861905e2)) (q (w 0x6ec0408ca10496 0x1f743ea86f901e2 0xc3b987d10f62 0xa4c48340218002) (w 0x4001852901b2 0x8e006800702f6 0x3c400180170025 0x1bdc26587c28027))) (q (q (w 0x2bdc00987c70f7e 0x340108023027e 0x5ec036801f127a 0x1c08b80010006) (w 0x4e002800b0a12 0x5e3ec84e51ab5 0x1d92010c2f7183d 0x7c49e80fd0046)) (q (w 0x5ec03686f1000a 0x1d843a880070006 0x4c0058001176a 0x12ea005c0010292) (w 0x4e04681130042 0x3c4001801b0f9d 0x10414e80128037 0x6c009c0f10006)))))) (q (q (q (q (q (w 0x340058009003e 0x293c02a401b800a 0x192402c81848043 0x1cdc302825b076a) (w 0x4bc0a988610eee 0x104424c87bb0246 0x23543e087b10042 0x74075838b197e)) (q (w 0x1efc00287c70f72 0x1b400f8003001a 0x8600580010036 0xf7412d80650309) (w 0x182433682db02a6 0xe2c02a803d0d02 0xed411f4023803e 0x10444fe8777113a))) (q (q (w 0x8417e80b70046 0x1ec43dd876f036e 0x3bc1c58cbf0f82 0x1f1c3dc801d01d6) (w 0xc00687bf000a 0x400d806d003e 0x860058041053a 0x138c129826b0aa1)) (q (w 0x1ec4316887d0dee 0x1efc1c588d50f8e 0x7c002801104ae 0x12fc001801b00da) (w 0x1042158001001a 0xf72008c0210016 0x1a7c33884d90a22 0x2dc123862b0c5e)))) (q (q (q (w 0x8400882ff05fa 0x2c3e087b10f76 0x3ac077838b197e 0x143e387b9003a) (w 0x7c001800d0f7e 0x46000801b00da 0x2400f845b05ad 0xa7400687610376)) (q (w 0x2c3a880030082 0x443ad87690ea6 0x2c04b4011800a 0x53c00f40118022) (w 0x1be40dd80810012 0xa7400187b10faa 0x34003817b0082 0x4c00dc00b0022))) (q (q (w 0x340058009003e 0x143c0764013800a 0x7600184e5169a 0x1b440e480730931) (w 0x743e1820d0296 0x1f1c3df81ef0d7e 0x1eec3e086f71386 0x95c00280130ede)) (q (w 0x5ec02080010006 0x4400684bf000e 0x1d82009c01b0016 0x1da435781bb00ba) (w 0x5ec378800504ca 0xa7400987530ea2 0x1c00080030082 0x2c04b80110016))))) (q (q (q (q (w 0x19cc24e82388017 0x2702008c267002a 0x239437b80f701be 0xa74008807f010a) (w 0x1a009c2670082 0x5a00ac00b02ca 0x1ec43ea87dd0376 0x640b78038802f)) (q (w 0x1c02d81390002 0x1fc00840198006 0x4dc00c80f911ca 0xf4c00580070006) (w 0x540018005002e 0x57c0034011801a 0x7c00880708033 0x541e987b70012))) (q (q (w 0x1c2008c00d0006 0x5c036801f0026 0x3400580010f6e 0x14008801507a6) (w 0x3e402940058006 0x8d414982eb008e 0x7a42e282a701ba 0xa3411282bf02aa)) (q (w 0xc09c89bb026e 0x2c00c80070002 0x184004848d0a52 0xe00280150002) (w 0x10400580010605 0x1c00581690006 0x22d400780010292 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h39 h55 h59 h61 h80 h93 h95 h109 h110 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574600 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4117,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1026,Z2055,Z3445⟩,⟨Z308,Z1217,Z2262,Z3724⟩,⟨Z547,Z1413,Z2693,Z3909⟩,⟨(R u80 Z824 80),(R u98 Z1739 98),(R u126 Z2997 126),Z4000⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4145,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1083 18),(R u109 Z2103 109),Z3505⟩,⟨(R Z352 u103 103),(R Z1260 u29 29),Z2342,Z3789⟩,⟨Z615,Z1445,(R (R Z2750 u119 119) u125 125),Z3931⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),(R u123 Z3068 123),Z4025⟩⟩,⟨⟨Z141,(R (R Z1151 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3578⟩,⟨(R u65 Z437 65),Z1311,(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z676,(R u93 Z1529 93),(R (R Z2883 u55 55) u64 64),Z3953⟩,⟨Z940,Z1905,(R u126 Z3221 126),Z4045⟩⟩,⟨⟨(R u1 Z207 1),Z1187,Z2233,Z3641⟩,⟨Z518,(R (R Z1367 u31 31) u59 59),(R Z2643 u119 119),Z3869⟩,⟨(R u80 Z805 80),(R (R Z1654 u95 95) u128 128),(R u61 Z2931 61),Z3975⟩,⟨(R u18 Z973 18),(R u39 Z2013 39),Z3337,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1051 93),(R Z2059 u103 103),Z3463⟩,⟨(R u39 Z316 39),Z1224,Z2268,Z3758⟩,⟨Z555,Z1425,Z2700,Z3915⟩,⟨(R u80 Z829 80),(R u39 Z1751 39),(R u126 Z3010 126),Z4008⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4150,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R u34 Z2125 34),Z3536⟩,⟨(R u80 Z387 80),(R u93 Z1273 93),(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨(R (R Z643 u29 29) u45 45),(R u93 Z1490 93),(R u126 Z2781 126),Z3935⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),Z4029⟩⟩,⟨⟨(R Z165 u2 2),Z1156,(R u123 Z2199 123),Z3614⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨(R Z692 u16 16),(R u126 (R u93 Z1536 93) 126),Z2904,Z3958⟩,⟨Z950,(R u34 Z1922 34),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4065⟩⟩,⟨⟨(R u65 Z227 65),Z1192,Z2242,Z3670⟩,⟨Z524,(R u123 Z1383 123),Z2655,Z3875⟩,⟨(R u80 Z810 80),(R u34 (R u1 Z1668 1) 34),(R u123 Z2942 123),Z3979⟩,⟨(R u18 Z985 18),(R u39 Z2017 39),Z3359,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4135,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1063 93),Z2064,Z3488⟩,⟨Z329,Z1228,Z2273,Z3763⟩,⟨Z561,Z1432,(R u61 Z2717 61),Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,(R u127 (R u123 Z3050 123) 127),Z4012⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1108 82),(R u34 Z2137 34),Z3543⟩,⟨Z402,Z1288,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3817⟩,⟨(R u93 Z656 93),(R (R u93 Z1498 93) u125 125),(R u126 Z2788 126),Z3940⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,(R u123 Z3099 123),Z4035⟩⟩,⟨⟨Z175,(R (R Z1177 u95 95) u119 119),(R Z2218 u111 111),Z3618⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),Z2604,Z3860⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1617,(R (R Z2910 u119 119) u128 128),Z3964⟩,⟨Z961,(R u98 Z1943 98),Z3319,Z4071⟩⟩,⟨⟨(R u65 Z237 65),Z1202,Z2253,Z3686⟩,⟨Z531,Z1398,Z2670,Z3897⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1694 65) 98),(R u123 Z2953 123),Z3984⟩,⟨(R u82 Z999 82),(R u39 Z2021 39),Z3399,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4139,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1072,(R u109 Z2091 109),Z3495⟩,⟨Z340,Z1233,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3773⟩,⟨Z574,Z1439,Z2736,Z3925⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1801 34),(R u127 (R u123 Z3057 123) 127),Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R u98 Z2157 98),Z3566⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2537,Z3829⟩,⟨(R u109 (R u93 Z660 93) 109),Z1514,Z2802,Z3946⟩,⟨Z934,(R u109 Z1886 109),Z3111,Z4041⟩⟩,⟨⟨Z194,Z1182,Z2228,Z3633⟩,⟨(R Z483 u2 2),Z1355,(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u80 Z751 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 Z2919 61),Z3970⟩,⟨Z967,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3327,Z4075⟩⟩,⟨⟨Z255,Z1213,Z2257,Z3716⟩,⟨Z543,Z1403,Z2680,Z3903⟩,⟨(R u80 Z820 80),(R u98 Z1731 98),Z2968,Z3992⟩,⟨(R u82 Z1009 82),Z2051,Z3430,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4118,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1027,Z2056,Z3452⟩,⟨(R u39 Z309 39),Z1218,Z2265,Z3726⟩,⟨Z548,Z1414,Z2694,Z3912⟩,⟨(R u80 Z825 80),(R u98 Z1740 98),(R u126 Z2998 126),Z4005⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1087 18),(R u109 Z2109 109),Z3506⟩,⟨Z353,(R u93 Z1262 93),Z2344,Z3791⟩,⟨Z618,(R u93 Z1478 93),(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨(R u82 Z902 82),(R u34 Z1814 34),Z3071,Z4026⟩⟩,⟨⟨Z146,(R (R Z1153 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3579⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3842⟩,⟨Z679,(R u126 (R u93 Z1530 93) 126),(R (R Z2884 u55 55) u64 64),Z3955⟩,⟨Z941,(R u34 Z1910 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4046⟩⟩,⟨⟨(R u1 Z211 1),Z1189,Z2235,Z3642⟩,⟨Z519,(R u123 Z1371 123),Z2647,Z3870⟩,⟨(R u80 Z807 80),Z1659,(R Z2936 u59 59),Z3976⟩,⟨(R u18 Z981 18),(R u39 Z2014 39),Z3339,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,(R Z2060 u103 103),Z3464⟩,⟨(R u39 Z318 39),Z1225,Z2269,Z3760⟩,⟨Z556,Z1426,(R u61 Z2705 61),Z3916⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1763 39),Z3015,Z4009⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1095 18),(R u34 Z2126 34),Z3539⟩,⟨(R u80 Z388 80),(R u93 Z1274 93),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3799⟩,⟨Z645,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2782,Z3936⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),Z4030⟩⟩,⟨⟨Z172,Z1158,(R u123 Z2204 123),Z3615⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨Z724,(R u126 Z1539 126),(R (R Z2906 u119 119) u128 128),Z3961⟩,⟨Z951,(R u34 Z1924 34),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4066⟩⟩,⟨⟨(R u65 Z231 65),Z1197,Z2247,Z3680⟩,⟨Z525,(R Z1388 u95 95),Z2656,Z3881⟩,⟨(R u80 Z811 80),(R u34 (R u1 Z1669 1) 34),Z2946,Z3981⟩,⟨(R u18 Z986 18),(R u39 Z2018 39),Z3363,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4136,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1064 93),Z2067,Z3489⟩,⟨Z331,Z1229,Z2274,Z3764⟩,⟨Z562,Z1433,(R u61 Z2720 61),Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),Z1782,(R u127 (R u123 Z3051 123) 127),Z4013⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),(R u98 Z2145 98),Z3559⟩,⟨Z406,(R u18 Z1290 18),Z2488,Z3823⟩,⟨(R u109 Z657 109),(R (R (R u93 Z1499 93) u95 95) u125 125),(R u126 Z2793 126),Z3941⟩,⟨Z917,Z1852,(R u123 Z3100 123),Z4036⟩⟩,⟨⟨Z176,(R (R Z1179 u95 95) u119 119),Z2223,Z3619⟩,⟨Z460,(R u82 Z1334 82),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2912,Z3966⟩,⟨Z962,(R u98 Z1950 98),Z3321,Z4072⟩⟩,⟨⟨(R u65 Z238 65),Z1210,Z2254,Z3688⟩,⟨Z533,Z1399,Z2671,Z3899⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1695 65) 98),(R u123 Z2954 123),Z3987⟩,⟨(R u82 Z1000 82),Z2025,Z3412,Z4096⟩⟩⟩,⟨⟨⟨⟨Z88,Z4141,Z88,Z88⟩,Z1076,(R u109 Z2096 109),Z3496⟩,⟨Z343,Z1234,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3774⟩,⟨(R Z588 u16 16),Z1440,Z2745,Z3926⟩,⟨(R u18 Z890 18),(R u34 Z1802 34),(R u127 (R u123 Z3061 123) 127),Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u98 Z2163 98),Z3572⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2538,Z3830⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1525 u29 29) u62 62),Z2859,Z3947⟩,⟨Z935,(R u109 Z1887 109),(R Z3123 u128 128),Z4042⟩⟩,⟨⟨(R u1 Z199 1),Z1184,Z2229,Z3635⟩,⟨(R Z484 u2 2),(R (R Z1363 u31 31) u59 59),(R u123 Z2622 123),Z3865⟩,⟨(R u80 Z752 80),(R (R Z1632 u16 16) u64 64),Z2922,Z3972⟩,⟨Z970,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3328,Z4076⟩⟩,⟨⟨Z262,Z1214,Z2258,Z3719⟩,⟨Z544,Z1404,Z2690,Z3904⟩,⟨(R u80 Z821 80),(R u98 Z1735 98),Z2969,Z3995⟩,⟨(R u82 Z1011 82),Z2052,Z3434,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4119,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,Z2057,Z3460⟩,⟨(R u39 Z310 39),Z1222,Z2266,Z3745⟩,⟨Z550,Z1421,Z2697,Z3913⟩,⟨(R u80 Z826 80),(R u98 (R Z1745 u66 66) 98),(R u126 Z3003 126),Z4006⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4147,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1089 18),Z2114,Z3517⟩,⟨(R Z377 u16 16),(R u93 Z1267 93),(R (R Z2354 u45 45) u62 62),Z3792⟩,⟨Z619,(R u93 Z1479 93),Z2753,Z3933⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),Z3091,Z4027⟩⟩,⟨⟨Z158,(R (R Z1154 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3602⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z3843⟩,⟨Z680,(R u126 (R u93 Z1533 93) 126),Z2897,Z3956⟩,⟨Z948,(R u34 Z1911 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4047⟩⟩,⟨⟨(R u1 Z212 1),Z1190,Z2240,Z3661⟩,⟨Z521,Z1381,Z2652,Z3871⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1663 1) 34),(R u123 Z2940 123),Z3977⟩,⟨(R u18 Z983 18),(R u39 Z2015 39),Z3351,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4133,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1057 93),(R Z2061 u103 103),Z3465⟩,⟨(R u39 Z320 39),Z1226,Z2270,Z3761⟩,⟨Z557,Z1428,(R u61 Z2708 61),Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1764 39),(R u127 (R u123 Z3045 123) 127),Z4010⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R u34 Z2128 34),Z3540⟩,⟨(R u80 Z396 80),(R u93 Z1280 93),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3800⟩,⟨(R u93 Z647 93),(R (R (R u93 Z1496 93) u95 95) u125 125),Z2783,Z3937⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),(R Z3095 u59 59),Z4031⟩⟩,⟨⟨Z173,Z1161,(R u123 Z2210 123),Z3616⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R (R Z745 u16 16) u31 31),(R u126 Z1541 126),(R (R Z2907 u119 119) u128 128),Z3962⟩,⟨Z953,(R u98 Z1932 98),Z3317,Z4068⟩⟩,⟨⟨(R u65 Z232 65),Z1199,Z2250,Z3683⟩,⟨Z529,Z1394,Z2664,Z3895⟩,⟨(R u80 Z812 80),(R u98 (R u65 Z1689 65) 98),Z2948,Z3982⟩,⟨(R u82 Z997 82),(R u39 Z2019 39),Z3395,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4137,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,Z2080,Z3491⟩,⟨Z332,Z1231,(R u109 Z2320 109),Z3765⟩,⟨Z563,Z1437,Z2732,Z3922⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1794 u103 103),(R u127 (R u123 Z3055 123) 127),Z4014⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),(R u98 Z2151 98),Z3560⟩,⟨(R u1 Z414 1),(R u18 Z1293 18),Z2499,Z3826⟩,⟨(R u93 Z658 93),Z1500,(R u126 Z2794 126),Z3943⟩,⟨Z922,(R u39 Z1868 39),(R u123 Z3101 123),Z4037⟩⟩,⟨⟨Z184,(R (R Z1180 u95 95) u119 119),Z2224,Z3620⟩,⟨Z471,Z1341,(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u61 Z2917 61),Z3967⟩,⟨Z965,(R u39 Z1965 39),Z3324,Z4073⟩⟩,⟨⟨(R u65 Z239 65),Z1211,Z2255,Z3704⟩,⟨Z539,Z1400,Z2673,Z3900⟩,⟨(R u80 Z816 80),(R u34 (R Z1729 u2 2) 34),(R Z2963 u125 125),Z3988⟩,⟨(R u82 Z1007 82),Z2026,Z3417,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4143,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1081 18),(R u109 Z2097 109),Z3498⟩,⟨(R Z348 u103 103),Z1235,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3784⟩,⟨(R Z590 u16 16),Z1443,(R (R Z2747 u119 119) u125 125),Z3927⟩,⟨(R u18 Z891 18),(R u34 Z1803 34),(R u127 (R u123 Z3062 123) 127),Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2170,Z3575⟩,⟨(R u1 Z423 1),(R u18 Z1305 18),Z2539,Z3831⟩,⟨(R u109 (R u93 Z664 93) 109),(R u93 Z1527 93),(R (R Z2880 u55 55) u64 64),Z3950⟩,⟨Z936,(R u109 Z1898 109),(R u63 (R u61 Z3135 61) 63),Z4043⟩⟩,⟨⟨(R u1 Z205 1),Z1185,Z2230,Z3637⟩,⟨(R Z510 u66 66),(R (R Z1364 u31 31) u59 59),Z2624,Z3866⟩,⟨(R (R Z776 u95 95) u111 111),Z1643,(R u61 Z2929 61),Z3973⟩,⟨(R u18 Z971 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3333,Z4077⟩⟩,⟨⟨(R Z298 u66 66),Z1215,Z2259,Z3721⟩,⟨Z545,Z1407,Z2691,Z3905⟩,⟨(R u80 Z822 80),(R u98 Z1736 98),(R Z2990 u62 62),Z3996⟩,⟨Z1021,Z2053,Z3437,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1048 u29 29),(R Z2058 u103 103),Z3462⟩,⟨(R u39 Z315 39),Z1223,Z2267,Z3756⟩,⟨Z551,Z1423,Z2699,Z3914⟩,⟨(R u80 Z827 80),Z1746,(R u126 Z3004 126),Z4007⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1093 18),Z2117,Z3524⟩,⟨(R Z378 u16 16),(R u93 Z1268 93),Z2435,Z3793⟩,⟨Z620,(R u93 Z1481 93),(R Z2778 u62 62),Z3934⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R (R Z3092 u59 59) u64 64),Z4028⟩⟩,⟨⟨Z159,(R (R Z1155 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3613⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨Z691,(R u126 (R u93 Z1535 93) 126),Z2901,Z3957⟩,⟨Z949,(R u34 Z1916 34),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4048⟩⟩,⟨⟨Z218,Z1191,Z2241,Z3668⟩,⟨Z522,(R u123 Z1382 123),Z2654,Z3872⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1666 1) 34),(R u123 Z2941 123),Z3978⟩,⟨(R u18 Z984 18),(R u39 Z2016 39),Z3357,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1058 93),(R Z2062 u103 103),Z3467⟩,⟨Z328,Z1227,Z2272,Z3762⟩,⟨Z558,Z1429,(R u61 Z2709 61),Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),Z1770,(R u127 (R u123 Z3049 123) 127),Z4011⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4155,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),(R u34 Z2131 34),Z3542⟩,⟨(R u80 Z399 80),Z1285,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3813⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R u93 Z1497 93) u95 95) u125 125),(R u126 Z2787 126),Z3938⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64),Z4032⟩⟩,⟨⟨Z174,(R Z1176 u95 95),(R u123 Z2212 123),Z3617⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),Z2594,Z3858⟩,⟨(R (R Z746 u16 16) u47 47),Z1606,(R (R Z2909 u119 119) u128 128),Z3963⟩,⟨Z960,(R u98 Z1937 98),Z3318,Z4070⟩⟩,⟨⟨(R u65 Z233 65),Z1200,Z2252,Z3684⟩,⟨Z530,Z1395,Z2665,Z3896⟩,⟨(R u80 Z813 80),(R u98 (R u65 Z1692 65) 98),(R u123 Z2952 123),Z3983⟩,⟨(R u82 Z998 82),(R u39 Z2020 39),Z3397,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1069 93),(R Z2089 u45 45),Z3493⟩,⟨Z334,Z1232,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3769⟩,⟨Z565,Z1438,Z2733,Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,(R u127 (R u123 Z3056 123) 127),Z4017⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),(R u98 Z2152 98),Z3561⟩,⟨(R u1 Z417 1),(R u18 Z1296 18),Z2513,Z3828⟩,⟨(R u109 Z659 109),Z1512,(R u126 Z2799 126),Z3944⟩,⟨Z924,(R Z1877 u45 45),(R u123 Z3106 123),Z4039⟩⟩,⟨⟨Z187,(R (R Z1181 u95 95) u119 119),Z2226,Z3632⟩,⟨Z472,Z1349,(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 Z2918 61),Z3968⟩,⟨Z966,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3325,Z4074⟩⟩,⟨⟨Z249,Z1212,Z2256,Z3706⟩,⟨Z541,Z1401,Z2679,Z3901⟩,⟨(R u80 Z819 80),(R u98 Z1730 98),Z2965,Z3991⟩,⟨(R u82 Z1008 82),Z2031,Z3420,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4144,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1082 18),(R u109 Z2102 109),Z3500⟩,⟨(R Z349 u103 103),Z1239,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3787⟩,⟨(R u80 Z597 80),Z1444,(R (R Z2748 u119 119) u125 125),Z3929⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R u127 (R u123 Z3063 123) 127),Z4023⟩⟩,⟨⟨Z139,Z1135,Z2179,Z3577⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z671,(R u93 Z1528 93),(R (R Z2881 u55 55) u64 64),Z3952⟩,⟨Z938,(R Z1901 u103 103),(R (R u61 (R (R Z3149 u29 29) u45 45) 61) u62 62),Z4044⟩⟩,⟨⟨(R u1 Z206 1),Z1186,Z2231,Z3639⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),(R u123 Z2635 123),Z3868⟩,⟨(R u80 Z804 80),(R u80 Z1649 80),(R u61 Z2930 61),Z3974⟩,⟨(R u18 Z972 18),Z2011,Z3335,Z4081⟩⟩,⟨⟨Z300,Z1216,Z2261,Z3722⟩,⟨Z546,Z1412,Z2692,Z3907⟩,⟨(R u80 Z823 80),(R u98 Z1737 98),(R u126 Z2992 126),Z3999⟩,⟨Z1023,Z2054,Z3439,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
