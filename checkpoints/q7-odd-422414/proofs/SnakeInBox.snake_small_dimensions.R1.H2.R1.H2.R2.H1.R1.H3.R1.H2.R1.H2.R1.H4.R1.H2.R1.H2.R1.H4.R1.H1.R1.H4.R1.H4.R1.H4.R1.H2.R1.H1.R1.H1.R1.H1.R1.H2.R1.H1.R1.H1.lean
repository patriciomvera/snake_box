import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133055269191766) (lf 90119) (lf 90119)) (lf 4094009387) (lf 120410953392339) (lf 66528306077753)) (node (lf 113809185431691) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3408175)) (node (lf 963870385950048390) (lf 499757) (lf 6376054863) (lf 3457383)) (node (lf 160532187676712) (lf 50033081278475) (lf 1630362445917274154) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 131957099724906) (lf 11208351879) (lf 11208351879)) (lf 11142112670088899674150) (lf 7852466261) (lf 1990843)) (node (lf 792721505079378056) (lf 1499191) (lf 136903761928345) (lf 3506491)) (node (lf 32437539397643) (lf 4094042145) (lf 63229100089443) (lf 3441009)) (node (lf 96218610196615) (lf 1679437) (lf 13429734148749316948012) (lf 133051376877596))) (node (node (lf 2885804043) (lf 3288719377) (lf 52232775721031) (lf 3227907)) (node (lf 14161240211) (lf 3825655849) (lf 990912328639266970) (lf 3162439)) (node (lf 85837127663781805736280084) (lf 12027664488512367419398) (lf 127558852821158) (lf 3187075)) (node (lf 7046897705) (lf 5302181903) (lf 16175136944) (lf 123156980039726))) (node (node (lf 86321394720907) (lf 1466419) (lf 118761685827734) (lf 3277083)) (node (lf 47832447000599) (lf 11584834533905444192282) (lf 123709890978005) (lf 3391835)) (node (lf 6509830173) (lf 5973286983) (lf 132506789404873) (lf 85771570872336)) (node (lf 10994520702001000833034) (lf 7583948817) (lf 1099011914909499570) (lf 128655343566906)))) (node (node (node (node (lf 1204359) (lf 128657491050586) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 133604958691475) (lf 1693419988130267192)) (node (lf 113811198697611) (lf 1482805) (lf 123709622509769) (lf 3162419)) (node (lf 119307817394327) (lf 103916332548268) (lf 53332555800609) (lf 3309929)) (node (lf 12081004712) (lf 12175328513094859710474) (lf 15906726059) (lf 133051108442136))) (node (node (node (lf 13356032135) (lf 136355548954736) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 16443416787) (lf 133056612221114)) (node (lf 5570224147) (lf 11437260579666835947542) (lf 1794139) (lf 3408193)) (node (lf 10404224881745549475850) (lf 1441185969645944864) (lf 133606435250403) (lf 3391859)) (node (lf 100617059360903) (lf 761933) (lf 131957302050988) (lf 1523770))) (node (node (lf 5033517067) (lf 3288670225) (lf 12617996333166656897094) (lf 3416479)) (node (lf 86321931657363) (lf 66524279136281) (lf 6510321755) (lf 3457359)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 1908841) (lf 3416479)) (node (lf 11879653513) (lf 113813078204559) (lf 64329148424243) (lf 113261912113206))) (node (node (lf 112710479093899) (lf 32439284424723) (lf 66526426882133) (lf 3178789)) (node (lf 10256777027746147745798) (lf 12550824107) (lf 121510733389981) (lf 3375457)) (node (lf 10625756950164750401552) (lf 7047159881) (lf 136905372803273) (lf 102264245534736)) (node (lf 96218878664843) (lf 6510157841) (lf 7852679253) (lf 117661569302606)))) (node (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 133605361344659) (lf 136905574121688)) (node (lf 1187857) (lf 7852204085) (lf 119311441666201) (lf 3359031)) (node (lf 720660063086346376) (lf 516143) (lf 123709890961569) (lf 3441003)) (node (lf 56628540153895) (lf 120410282221707) (lf 15772246187) (lf 102265050841116))) (node (node (lf 110511187370119) (lf 792729753094504590) (lf 14564368533) (lf 208914994790460)) (node (lf 10134659219) (lf 100617260679318) (lf 12765570287955625001034) (lf 3522881)) (node (lf 102814874558603) (lf 1745097) (lf 1892455) (lf 3342709)) (node (lf 819750800968704134) (lf 15906480331) (lf 7584194609) (lf 1835104))) (node (node (lf 13624254603) (lf 132503030849709) (lf 12617996332616565440534) (lf 3547567)) (node (lf 117108525670547) (lf 8120639513) (lf 6241869853) (lf 3359063)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 66527500755017) (lf 3359103)) (node (lf 1400875) (lf 13893189774) (lf 1666395090623021106) (lf 128655075131446))) (node (node (lf 774704907479523466) (lf 11289668611578937106450) (lf 66526426882121) (lf 3326245)) (node (lf 118207768879239) (lf 1548349) (lf 1008927827197329564) (lf 3514795)) (node (lf 123705863905425) (lf 15638143177) (lf 1080992019110232232) (lf 128652524994576)) (node (lf 129205167055019) (lf 63227757764691) (lf 13724918087124272185396) (lf 128656685744206)))) (node (node (node (node (lf 4764917767) (lf 128658296356966) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 1089990970819895442) (lf 16712007896)) (node (lf 6493974569610265067656) (lf 12685058197) (lf 136903762026649) (lf 3211577)) (node (lf 972865490711134344) (lf 4228358201) (lf 15101296800) (lf 3309933)) (node (lf 56628540137479) (lf 129206509461643) (lf 7315742797) (lf 123155772080156))) (node (node (lf 900812294115631238) (lf 96218677297294) (lf 9003002018649834406036) (lf 25636356158)) (node (lf 10403111059) (lf 12282282134) (lf 14832853203) (lf 3227973)) (node (lf 981886983818403986) (lf 56630687948871) (lf 1612345298024710182) (lf 3424633)) (node (lf 3825541159) (lf 15906480269) (lf 16175169768) (lf 1982578))) (node (node (lf 11476885643) (lf 132503030833297) (lf 118211661586583) (lf 3277079)) (node (lf 954862087250813074) (lf 32439015923739) (lf 53332555702301) (lf 3490135)) (node (lf 2214830105) (lf 1035941177416278150) (lf 13282160193960348811304) (lf 3473791)) (node (lf 32438747488267) (lf 6510207049) (lf 134706483585203) (lf 117660227125306))) (node (node (lf 43433863536651) (lf 133602945179827) (lf 66526963769417) (lf 3162411)) (node (lf 819738705199775878) (lf 499771) (lf 6510338135) (lf 3342691)) (node (lf 123156108083344) (lf 1663051) (lf 59930565173323) (lf 100065759117336)) (node (lf 1053937981860438154) (lf 63227757748243) (lf 136355885498580) (lf 119861129461846))))) (node (node (node (node (node (lf 155659) (lf 136353804124246) (lf 155659) (lf 155659)) (lf 7315234859) (lf 133605092925651) (lf 66528305946681)) (node (lf 96216999387271) (lf 133602945163411) (lf 123709622509781) (lf 3440943)) (node (lf 1253401) (lf 499741) (lf 1843297) (lf 3506535)) (node (lf 1417385) (lf 58829174300683) (lf 1630361895557480490) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 133056611369066) (lf 13355835527) (lf 13355835527)) (lf 11142112670088899674126) (lf 7852499029) (lf 1925339)) (node (lf 792721505079361672) (lf 31339772796967) (lf 9150593986187843240136) (lf 3522875)) (node (lf 50031738724379) (lf 3825606689) (lf 194620672491619) (lf 3457393)) (node (lf 127005338443943) (lf 630859) (lf 132507057873101) (lf 136349911810076))) (node (node (lf 5033287691) (lf 7583703087) (lf 52232775720983) (lf 3260675)) (node (lf 14161436819) (lf 3825655833) (lf 1810525) (lf 3211591)) (node (lf 121508719730843) (lf 12027736546106405347334) (lf 1044962122311188646) (lf 3219847)) (node (lf 11879653543) (lf 52232104534087) (lf 1990771) (lf 131953073193006))) (node (node (lf 95117487743115) (lf 32439284441139) (lf 118211594469526) (lf 3293467)) (node (lf 47832446984211) (lf 12685107379) (lf 123709890977997) (lf 3490139)) (node (lf 2214797329) (lf 7047028807) (lf 132506789404841) (lf 1179664)) (node (lf 10994736874783114616842) (lf 7584096333) (lf 2007157) (lf 131953878499386)))) (node (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 133605361377491) (lf 1693419988130136120)) (node (lf 113811198697607) (lf 3825639475) (lf 136904298930391) (lf 3277107)) (node (lf 119307280507017) (lf 103915929829532) (lf 6510321697) (lf 3342697)) (node (lf 1368103) (lf 120410416455883) (lf 130307900137643) (lf 136349643374616))) (node (node (node (lf 7305658333200028598407) (lf 136355683172466) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 14295916693) (lf 7852630109)) (node (lf 3422773267) (lf 11437260579666835849238) (lf 52233044189211) (lf 3440961)) (node (lf 10404368996933625331722) (lf 1441185969377509408) (lf 15705358563) (lf 3424627)) (node (lf 127005875364007) (lf 893005) (lf 130307833036972) (lf 1687630))) (node (node (lf 9597722763) (lf 7583703081) (lf 12617996333166656897046) (lf 3449251)) (node (lf 99516071190675) (lf 3825639449) (lf 53332555816989) (lf 3490127)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 66528037642343) (lf 3441021)) (node (lf 15637815465) (lf 13893189830) (lf 1666395641519816786) (lf 119858981978166))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 53332287348809) (lf 3195173)) (node (lf 100615582834835) (lf 12550824091) (lf 123709890928797) (lf 3408225)) (node (lf 88521223381137) (lf 14564270279) (lf 136905372803241) (lf 113259361976336)) (node (lf 129204361732267) (lf 7584096273) (lf 7852679221) (lf 119860592590926)))) (node (node (node (node (lf 2617368583) (lf 128657893703776) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 1089990970954121427) (lf 16712106216)) (node (lf 3288473615) (lf 12685058227) (lf 136903762043033) (lf 3408183)) (node (lf 7969714099905612644488) (lf 4228341815) (lf 15101296856) (lf 3457387)) (node (lf 30239724199943) (lf 129206375243915) (lf 1062978719843958954) (lf 113260167282716))) (node (node (lf 92919001391241) (lf 96768768688294) (lf 16443482325) (lf 208914994659388)) (node (lf 10403094675) (lf 12282380454) (lf 12765570287955625000986) (lf 3547567)) (node (lf 120407060603019) (lf 1745101) (lf 1612345848116297798) (lf 3252619)) (node (lf 1035923583082487942) (lf 13758980237) (lf 7584161841) (lf 1884262))) (node (node (lf 10403045515) (lf 97318524493969) (lf 119311441748167) (lf 3383707)) (node (lf 99516339658901) (lf 94300641405253634983526424) (lf 6510321749) (lf 3408215)) (node (lf 8117414157133615890572) (lf 127007486173319) (lf 66527500754985) (lf 3383707)) (node (lf 32438747504683) (lf 13893157006) (lf 16443662563) (lf 131953610063926))) (node (node (lf 918828891648401546) (lf 11289920813158069854226) (lf 66526426882073) (lf 3162407)) (node (lf 118209782161559) (lf 4094124085) (lf 1008927827197264028) (lf 3539297)) (node (lf 88521156264080) (lf 14564270217) (lf 1117020816129196200) (lf 131951059927056)) (node (lf 129204361715851) (lf 63228026200147) (lf 136905641320661) (lf 131955220676686)))) (node (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 1089990970954113170) (lf 136905574121688)) (node (lf 720655664502898824) (lf 16443220149) (lf 136904298930377) (lf 3359035)) (node (lf 972865490711117960) (lf 4228325425) (lf 15101264032) (lf 3285391)) (node (lf 10847144907794660253702) (lf 1053955576194228362) (lf 7315742765) (lf 126454307012636))) (node (node (lf 900812294652502150) (lf 1450033) (lf 1761367) (lf 3162371)) (node (lf 12013723795) (lf 100617260679318) (lf 14832853195) (lf 3260741)) (node (lf 981886983818403978) (lf 47834057990151) (lf 128108608643239) (lf 3449251)) (node (lf 7046766631) (lf 1062970472097464460) (lf 132506990739632) (lf 2031736))) (node (node (lf 13624369291) (lf 132503030800529) (lf 118761685926086) (lf 3293463)) (node (lf 954862087519248530) (lf 11584834534455804051498) (lf 6510321693) (lf 3539287)) (node (lf 53328528777241) (lf 1035945575462789254) (lf 13282196222757367775272) (lf 3506559)) (node (lf 58827831894059) (lf 7583948873) (lf 16309313747) (lf 119859250413626))) (node (node (lf 43433863536647) (lf 102816485367955) (lf 53332287234073) (lf 3244331)) (node (lf 963853893275631750) (lf 4094124085) (lf 6510338127) (lf 3359079)) (node (lf 368681) (lf 50033081294923) (lf 59930564976683) (lf 102264782405656)) (node (lf 1053944578930204810) (lf 63228026183699) (lf 134706416484532) (lf 126458199326806))))) (node (node (node (node (node (lf 141838208024582) (lf 123159932829786) (lf 141838208024582) (lf 141838208024582)) (lf 4094042157) (lf 118211795902611) (lf 66527500640313)) (node (lf 113809185431687) (lf 1089971177462849682) (lf 136903762043093) (lf 3457327)) (node (lf 84122774184073) (lf 103916399665309) (lf 6510338137) (lf 3539303)) (node (lf 1482921) (lf 58829979607051) (lf 15906726115) (lf 128653061865496))) (node (node (node (lf 11208417415) (lf 136355146301546) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899641358) (lf 14564368595) (lf 1925307)) (node (lf 1204243) (lf 30239992635415) (lf 8265118743802991411352) (lf 3350935)) (node (lf 50031738707987) (lf 1441185969646010416) (lf 194621209362531) (lf 3482023)) (node (lf 100616656707719) (lf 6241755211) (lf 132507057873069) (lf 1425454))) (node (node (lf 2885902347) (lf 3288702993) (lf 52232641470535) (lf 3293443)) (node (lf 7748434236364146507923) (lf 8120639543) (lf 53332555817045) (lf 3162443)) (node (lf 121506572181645) (lf 118211393167559) (lf 127558852591782) (lf 3375485)) (node (lf 11342766217) (lf 43435743043599) (lf 64329148555347) (lf 136351119769646))) (node (node (lf 112709673787531) (lf 63225610018867) (lf 1777753) (lf 3522845)) (node (lf 47832446984199) (lf 12685107371) (lf 123709890977949) (lf 3539291)) (node (lf 6509830169) (lf 729161) (lf 136904835915977) (lf 95667175669776)) (node (lf 10994736881380184383498) (lf 6510190609) (lf 8121131123) (lf 133053390143546)))) (node (node (node (node (lf 9799024774) (lf 133055537627226) (lf 9799024774) (lf 9799024774)) (lf 15906218155) (lf 120410953375891) (lf 1693419987324829752)) (node (lf 783705509597364358) (lf 7852171315) (lf 123709622509721) (lf 3309875)) (node (lf 119307817394325) (lf 516155) (lf 6510288929) (lf 3359083)) (node (lf 30239724216359) (lf 129206509478091) (lf 15772442795) (lf 1277980))) (node (node (lf 84122371432583) (lf 97318524477583) (lf 14832836821) (lf 7852499005)) (node (lf 5570256915) (lf 11437260579116744491030) (lf 51133398278219) (lf 3473729)) (node (lf 102814874558611) (lf 178126521466952) (lf 16242229475) (lf 3473779)) (node (lf 127005338427527) (lf 7315628109) (lf 1974385) (lf 1753174))) (node (node (lf 10403029131) (lf 7583703057) (lf 12617969311018801217558) (lf 3482023)) (node (lf 117108257235091) (lf 8120639541) (lf 6241869909) (lf 3162451)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 62129454243913) (lf 3473789)) (node (lf 15637749897) (lf 113813011087502) (lf 1666395641519816754) (lf 123157516910646))) (node (node (lf 112710479126669) (lf 63225610002451) (lf 66526963769431) (lf 3227941)) (node (lf 118207768879251) (lf 12550758555) (lf 123709890863261) (lf 3440993)) (node (lf 123705863938201) (lf 15638012103) (lf 132506789159081) (lf 119856431841296)) (node (lf 102815948431499) (lf 1728595) (lf 8121131093) (lf 123159127523406)))) (node (node (node (node (lf 4764852231) (lf 131956428636256) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 981902380739747986) (lf 16712106200)) (node (lf 97317584773263) (lf 12148170901) (lf 136904298930389) (lf 3424567)) (node (lf 972865490711134356) (lf 4228341807) (lf 123709823844512) (lf 3539307)) (node (lf 56628540203047) (lf 129207314800843) (lf 1941613) (lf 117658213859356))) (node (node (lf 110511187435657) (lf 96768768688270) (lf 14832803989) (lf 208914457788476)) (node (lf 12013707411) (lf 12282380438) (lf 12765570287955624935450) (lf 3178821)) (node (lf 120409073868947) (lf 14228750536) (lf 1612345848116297766) (lf 3375481)) (node (lf 1035927981128999046) (lf 15906611405) (lf 1657386792527921200) (lf 1917034))) (node (node (lf 11476787339) (lf 132503030849705) (lf 119311441748119) (lf 3211535)) (node (lf 117108525703317) (lf 1531963) (lf 53332555767837) (lf 3424599)) (node (lf 1318945) (lf 127008023044231) (lf 66528037642313) (lf 3408255)) (node (lf 58827026571307) (lf 113813011087502) (lf 16443662515) (lf 136351656640566))) (node (node (lf 1171471) (lf 102816619602099) (lf 66526963769429) (lf 3211559)) (node (lf 118209782145171) (lf 4094124077) (lf 995415378645057692) (lf 3162467)) (node (lf 123156108116120) (lf 15638012041) (lf 1117024664621220008) (lf 136349106503696)) (node (lf 837765199746654346) (lf 63228026216531) (lf 136905641320629) (lf 133054732320846)))) (node (node (node (node (lf 13355786375) (lf 133056342933606) (lf 13355786375) (lf 13355786375)) (lf 26941189349415) (lf 6241820755) (lf 1990891)) (node (lf 792713258540826760) (lf 16443154581) (lf 123709622395033) (lf 3391803)) (node (lf 1269787) (lf 4094107697) (lf 123709823844512) (lf 3375473)) (node (lf 10847144912192706764806) (lf 1053962173263995018) (lf 7584194637) (lf 128653330300956))) (node (node (lf 1138699) (lf 3288719405) (lf 52232775721043) (lf 3187075)) (node (lf 14161207443) (lf 3825655861) (lf 14698569931) (lf 3293509)) (node (lf 981886983751221386) (lf 56630151012359) (lf 128108608413863) (lf 3473785)) (node (lf 3825606697) (lf 1695823) (lf 132506990739632) (lf 102266258800686))) (node (node (lf 13624500363) (lf 797232803100295312) (lf 972895731106496662) (lf 3162395)) (node (lf 1237015) (lf 11584834534455804051482) (lf 6241820701) (lf 3211609)) (node (lf 2214830097) (lf 1646665) (lf 13282196226605859799080) (lf 3539327)) (node (lf 58827026554891) (lf 7584096335) (lf 16309182643) (lf 123157785346106))) (node (node (lf 9961593089371192508422) (lf 133602810945683) (lf 66526963769369) (lf 3309867)) (node (lf 963870386017198226) (lf 4094124061) (lf 6376087639) (lf 3408231)) (node (lf 434217) (lf 58829174317131) (lf 1630362445917470794) (lf 113259898847256)) (node (lf 1417261) (lf 12470512451469814947858) (lf 2039929) (lf 128657222615126))))) (node (node (node (node (node (lf 1138823) (lf 126458467762266) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 120410819158163) (lf 1693419988130267224)) (node (lf 113811198713999) (lf 1089973376486105234) (lf 119311441764505) (lf 3522863)) (node (lf 119307280507029) (lf 103916399599773) (lf 6510321753) (lf 3211625)) (node (lf 1482925) (lf 12175256455500821782538) (lf 15906726091) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 133057014022256) (lf 13355901063) (lf 13355901063)) (lf 11142112669538808283150) (lf 14832804051) (lf 1794235)) (node (lf 1812127763) (lf 11437260579666835947558) (lf 9150562459341049888920) (lf 3375425)) (node (lf 50031738707979) (lf 1441185969646010400) (lf 194621209395299) (lf 3359091)) (node (lf 127005875314855) (lf 7315497035) (lf 132507057627309) (lf 1490998))) (node (node (lf 5033385995) (lf 7583703085) (lf 52232641470487) (lf 3350935)) (node (lf 46732801187861) (lf 66524279136297) (lf 53332555817037) (lf 3244363)) (node (lf 121508719730837) (lf 127007486189767) (lf 127008761233574) (lf 3391869)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 64329148555315) (lf 102266795671606))) (node (node (lf 95118293049483) (lf 63225878454323) (lf 53332287348821) (lf 3293473)) (node (lf 10256632912558071889926) (lf 12685107355) (lf 121510733455517) (lf 3318163)) (node (lf 6509830161) (lf 860233) (lf 136904835915945) (lf 100065222246416)) (node (lf 102816082665643) (lf 7584096329) (lf 66528306159669) (lf 136351925076026)))) (node (node (node (node (lf 1105927) (lf 136354072559706) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 133605092909203) (lf 136905641238745)) (node (lf 927820697673220230) (lf 4094107701) (lf 136903762043081) (lf 3326259)) (node (lf 119307280490633) (lf 516151) (lf 12986944728738600517664) (lf 3391851)) (node (lf 56628003282983) (lf 113813212455051) (lf 129207851638955) (lf 100066027552796))) (node (node (lf 92919001325703) (lf 96218744414351) (lf 16443449557) (lf 208914994790492)) (node (lf 5570453523) (lf 100617327796375) (lf 51133398278171) (lf 3506497)) (node (lf 120407060603027) (lf 1679561) (lf 16242262243) (lf 3309941)) (node (lf 127005875298439) (lf 14832738507) (lf 62129722695729) (lf 1785946))) (node (node (lf 11476770955) (lf 97318524526737) (lf 12617996333166656798742) (lf 3514795)) (node (lf 99516339626131) (lf 8120639529) (lf 6241869901) (lf 3293523)) (node (lf 8117414157133615939724) (lf 127008023109831) (lf 62129454243881) (lf 3539325)) (node (lf 1044931881915957384) (lf 113813011087502) (lf 1666395641519685682) (lf 126456051843126))) (node (node (lf 112711552966797) (lf 63225878437907) (lf 53332287348761) (lf 3309861)) (node (lf 100615582834823) (lf 846779546229620890) (lf 1008927827197329612) (lf 3490145)) (node (lf 123705863938193) (lf 13490512009) (lf 136904835670185) (lf 123154966773776)) (node (lf 102816082649227) (lf 50033618231379) (lf 8121131061) (lf 126457662455886)))) (node (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 1089988771796639890) (lf 136905574121688)) (node (lf 97316510998665) (lf 16443154611) (lf 123709622493337) (lf 3522871)) (node (lf 972861642219094152) (lf 4228309039) (lf 123709823844512) (lf 3244397)) (node (lf 56628003266567) (lf 120410416439435) (lf 7584194667) (lf 119857237147676))) (node (node (lf 110512261177481) (lf 96768768655502) (lf 16443416725) (lf 778303)) (node (lf 14161191059) (lf 100617260679318) (lf 12765570287405265141786) (lf 3195205)) (node (lf 120409073868939) (lf 1630279) (lf 1612345848116068390) (lf 3408249)) (node (lf 3288670247) (lf 14832738445) (lf 132507057856689) (lf 1966192))) (node (node (lf 13624270987) (lf 132503030849681) (lf 119311441649815) (lf 3211543)) (node (lf 954848893111279762) (lf 33539064487979) (lf 6510321741) (lf 3473751)) (node (lf 18143888220177) (lf 963883583378350214) (lf 66528037642281) (lf 3441023)) (node (lf 58827831877675) (lf 6510207053) (lf 134706483716275) (lf 113262180548666))) (node (node (lf 43433863553039) (lf 100617462112403) (lf 53332287332377) (lf 3309863)) (node (lf 118209782145159) (lf 4094124061) (lf 6510338139) (lf 3309923)) (node (lf 123156108116112) (lf 1044953874296258696) (lf 1925227) (lf 1245208)) (node (lf 1053944579064430763) (lf 50033618214931) (lf 136905641074869) (lf 136353267253326)))) (node (node (node (node (lf 10134610055) (lf 136354877866086) (lf 10134610055) (lf 10134610055)) (lf 26941189349391) (lf 6241853525) (lf 1990875)) (node (lf 792721505079378060) (lf 1098981675319574676) (lf 136904298930329) (lf 3473723)) (node (lf 32437539397651) (lf 4094107681) (lf 1859683) (lf 3408241)) (node (lf 100617059377319) (lf 1053962173398212746) (lf 7584194605) (lf 131951865233436))) (node (node (lf 1812062219) (lf 3288719401) (lf 48934106587159) (lf 3195139)) (node (lf 12013756563) (lf 66524279136309) (lf 14698569883) (lf 3342661)) (node (lf 1286173) (lf 56630687883271) (lf 127558852821190) (lf 3539321)) (node (lf 7046832169) (lf 5302214727) (lf 16175169712) (lf 117659421818926))) (node (node (lf 7453250302387237781643) (lf 1080961228892078224) (lf 118761685926038) (lf 3244315)) (node (lf 47830433718279) (lf 11584834534455803985946) (lf 6241755165) (lf 3359067)) (node (lf 53328528777233) (lf 598087) (lf 136905372803303) (lf 83572547584016)) (node (lf 58827831861259) (lf 6510206993) (lf 133605898215603) (lf 126456320278586))) (node (node (lf 96216999387275) (lf 102816619585683) (lf 66526426767385) (lf 3359023)) (node (lf 963870386017198214) (lf 499765) (lf 6376087631) (lf 3424615)) (node (lf 434221) (lf 58829979639883) (lf 1630362445917470762) (lf 119856968712216)) (node (lf 3288703019) (lf 12470512453668838203410) (lf 66528306077785) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9612682430ec9 0x1a0a37dc7530df5 0x20b637f86838e76 0x20be408854b102d) (w 0x1a9a418c47d0f05 0x11f43c348338ea6 0xf4241ac829102a 0x193439e4837810e)) (q (w 0x1ac239ec7010c12 0x20c440846b18ca2 0x1cec39c481f903e 0x1c8241cc6ab1063) (w 0xf4a390c7390e76 0x934195483b803e 0x20fe2488334907b 0x1bb2420c7530cfd))) (q (q (w 0x1ce639c88438e76 0x18e2422c54b0c0d 0x1cd2423c6530ea2 0x1d4c3a848498ea6) (w 0x213631c86e91097 0x211429986fb0e69 0x1d4c34d484f8a96 0x1edc1f587628d37)) (q (w 0x1af4373866e90a3 0x1c02429c32d0302 0x215629c87018c9a 0x18e4425c84b0e69) (w 0x182242cc84510af 0x20cc33f485b8e6a 0x212642486908cff 0xf2a39ec73d0a69)))) (q (q (q (w 0xcdc1e5485d88b2 0x21861a783ca90bf 0x1dc2431c1c70ae9 0x1d4c38e477187d6) (w 0x219e02b83d290cb 0x3ac434c2830569 0x21b602983d090d7 0xf4a437c38d07a1)) (q (w 0x7c411c4871810a 0x21d60ca822090e7 0x3bc43bc1a90571 0x21ee01083d290f3) (w 0x118243ec75b0c71 0xc3c3e3487f81e2 0x13dc3d74881861a 0x76c11148838f62))) (q (q (w 0x221e3d287a9110b 0x1ef6188830d0f79 0x19a4344c7410d11 0xa9a444c18104e6) (w 0x14f42b9488b858a 0xe3c1e5488d86da 0x224617c8324911f 0x152c30687210b69)) (q (w 0x1a6c35347218b2e 0x22560d585409127 0x146a44bc4930c31 0x1d243754899893a) (w 0x127c28d489b8e8e 0x227e3298744913b 0x1bba450c30d0651 0x1abe35786ef8de2))))) (q (q (q (q (w 0x1b2a364c7250d91 0x192c34a46cb8de2 0x1d1c3a486a88c97 0x229627e87ae9147) (w 0x229e09781330019 0x1ba436fc7530dbd 0x193e32786a09153 0x1b8a34ec7490d39)) (q (w 0x229c3ed464f8c9e 0x4b4098800c8d43 0x1d12350c6a11157 0x1d5c31c48ad8dbe) (w 0x20fe243883e8eaf 0x4e2457c64d0d09 0x1eb209cc13b0016 0x1a4209dc7ab0a02))) (q (q (w 0x20e430546918ea6 0x22ce34886a69163 0x1b4245ac73b0da9 0x1c943ac46d18ea6) (w 0x894342c6390d0a 0x1a1e3288686916f 0x185245cc7490e8d 0xb1440b48bb8926)) (q (w 0x1ad419648bd8f9a 0x6043238670917f 0x7bc04482388c8f 0x230618787a68ce3) (w 0xca2461c4f90f61 0x103422f48c58d5e 0x1b863a486e0918f 0xd3c1e948c98da6)))) (q (q (q (w 0x23361fa87ae9197 0x1c0436b48cf8f72 0x234604483d28daf 0x36a341c6830d29) (w 0x51e14c8435028e 0xf4c1e580570119 0xf2c1d783348533 0xa4c15946958a32)) (q (w 0x138c09c805e91a7 0x22943d648d5875e 0x235e1c783d0914b 0x17446cc1ab0471) (w 0x2241e983d106b6 0xca4419875091b7 0x20ce18187518c72 0x19c63d486710019))) (q (q (w 0x233e3138621119d 0x1e9246ec3030f39 0x83411948df8622 0x14da470c2510b7e) (w 0x230c3d648e38a96 0x239629087b49187 0x148440948e78f72 0x36e14a80da91d3)) (q (w 0x8d2475c4e90295 0x117a476c08903de 0x23c624388ef880a 0x175614b85d5050d) (w 0xad23adc6f10eb5 0x1702479c0eb04fe 0x193439148f586e2 0x1efc23687c491ef)))))) (q (q (q (q (q (w 0x1e6426888048f7f 0x1f163a9870c8f33 0xd4c1e948f98e6a 0x23f62a485c091f7) (w 0x23fe17e81db05bd 0x1caa480c2410655 0x2194386472b8e76 0x1d4c393470d8b6a)) (q (w 0x21962ca85be8ea7 0xf4a481c5950b75 0xfac3b6490586a2 0x18cc4518326920f) (w 0x242e3e287449213 0x1d4c38e490d8afa 0x227e44f8726921f 0x9ac17e85cd0c66))) (q (q (w 0x244e39a860c9223 0x1cda48ac02707a5 0x245e304862f1172 0x76c1138683054d) (w 0x18ea341c63704d6 0x1433489198e82 0x7540ee891b8302 0x247e2f287ba923b)) (q (w 0x1cd2490c7490e51 0x24962e689238ea6 0x1a4c30584430551 0x1ca432986490e6a) (w 0x182a221c6370e4e 0x111c21e82a91092 0x110e31b84430b9e 0x89a223c23b0b7d)))) (q (q (q (w 0x62c29c464983b6 0x1ca43a486fc8d27 0x212616288248e53 0x19fe111867f0651) (w 0x12493c2610561 0xf4231dc63d0c76 0x22e438f463d872e 0x24a601483d28e3f)) (q (w 0x7ea495c5e50b9d 0x1d24340492d840e 0xb0c162878a8d03 0x194632886a28f17) (w 0x18ca351c5e50c65 0x14e2497c4db05fa 0x1a6c3a24931832a 0x24d61ca83d49267))) (q (q (w 0x110e13585e50885 0x244a3f9c3eb0fe5 0x152c30649138a96 0x193632686ac926f) (w 0x13ee3d884fb0f55 0x1c8a49cc883072a 0x1eda326c32b0c9a 0xd141e5472387d6)) (q (w 0xc9c45982a89277 0x20fc076845c9167 0x1c4e392871288bb 0x83c11a47258d3e) (w 0x70c11a42098412 0x24fe13582dc927b 0x25062c0872505bd 0x15fa4a1c7490e1d))))) (q (q (q (q (w 0xb6a392c2df0e4a 0x1a0438749458ca2 0x1c3e11d85c08d03 0x1b3635a87410d99) (w 0x1b124a3c5490a65 0x18dc41e46c58e82 0x1f0c1208772907b 0x252610d82430f87)) (q (w 0x18d23b2c7650f85 0x120c19a47c38b2e 0x252e231845f068a 0x2536244834508c1) (w 0xf5237fc73b0dfd 0x138c289473b869e 0x138c19a494f866a 0x94014846292a3))) (q (q (w 0x2556216833492a7 0x15ca12fc18704bd 0x255e2dc85bf0396 0x256624184890669) (w 0xcd24adc35108c5 0x248c305495d8936 0x25862ca844692bf 0x148432987270b95)) (q (w 0x1c9e21383348ca7 0x1c924b1c4e112a1 0x243431a47258c6e 0x25963898580921b) (w 0x146a4b3c01f0799 0x246435a49698916 0x246a35ac32d000a 0x1c9248cc26304d2)))) (q (q (q (w 0x129c28d496b83b6 0xcd24b6c32f0666 0xdac1ab4037806e 0x2316462850e92df) (w 0x13c6278833309e5 0xf2a279c83f10fd 0xedc04e487f872a 0x25ce13b82b492e3)) (q (w 0x182a4bac1ab0565 0x1794425c6391096 0x25e6426850e92ef 0x12c44bdc6e10ea9) (w 0x13dc264897d8c72 0xdec1c086b492ff 0xe06245845e86f7 0xc9a4c0c303064d))) (q (q (w 0xed42d548b19162 0x160c16c85d09307 0x116422b843885b3 0x261e2cb857c930b) (w 0x7600e836f0075 0x1ad24c4c55f0b81 0xcd21fbc3f707de 0x23f224bc49d092e)) (q (w 0xcac306898b8476 0x12544ae498d85a2 0x16e4109898292bb 0x187420c498f8b82) (w 0xd3c23149918c46 0x265626484b49327 0xa6249ec93d0471 0x21b214cc3d30042))))))) (q (q (q (q (q (q (w 0x22a4287486d80b6 0x210c28749978966 0x1d41e746d58daa 0x69c2b18540879f) (w 0x26660e181b29087 0x1d6e31c875b0db1 0x25e23aac7550c71 0x1d243aa499b89b6)) (q (w 0x1d2631787478e8e 0x25e24cec1a50571 0x1afc196499f8992 0x268601681108d7f) (w 0x1b624d1c08107a1 0x5c428d46d98de2 0x269e328875c934b 0x1a5a4d4c63905c2))) (q (q (w 0xaa43ae86978d66 0x9c22f49ab8c72 0x8c1e549ad88b6 0xd444b349af87a2) (w 0xbf416e496792b6 0x26ce01383d49363 0x144a4dac1550a31 0xd6422d49b788ca)) (q (w 0x119422d49b9935a 0xd6a4dec3371377 0x18524dfc3cb135e 0x122c28949c18916) (w 0xad401281b29387 0xed428949c58566 0x27262a58532938f 0x1bb637688b50895)))) (q (q (q (w 0xcb24e5c0bd0569 0xa41ab46b98d72 0x151a4e6c53f0a82 0x218c2a349cf86a6) (w 0x157c30848638a7e 0x274e1c689be93a3 0x71c2b849d5866a 0x276607782b493af)) (q (w 0x18e235ec6bd0659 0x1b3419647598eb2 0x276e24c86148d9b 0x277629985490b71) (w 0x18e2371c6f10dc5 0x12ca378c2dd134e 0x146a4bdc63912f6 0x116a4d3c519085a))) (q (q (w 0x157c2dc49df869e 0x36e05a80da93c3 0x2672478c0ed11e1 0x13dc4ca499d81de) (w 0x22461868890932b 0x144a445c30f1115 0x1ef444349e389d6 0x235627688d4910f)) (q (w 0x265a4f2c4f7133d 0xcbc34a499789ee 0x191632280048d2b 0x1231fc63f0009) (w 0x190c00246418c82 0x190e3348180800b 0x602334c66b0301 0x19bc0c0466b8cda))))) (q (q (q (q (w 0x19b635b832c8303 0x18e2196c6bb0659 0x1acc33246398eba 0x19be3a086f48ccb) (w 0x1972359c7410d81 0x1d04339465d8e82 0x19e63a086788ce7 0x19a231fc7430c7d)) (q (w 0x1d0c33646698e86 0x190639986408cdb 0x1ae2335c7330cd5 0x1c6c00246b78e66) (w 0xcb638d832c800b 0x198a32dc6e70cb5 0x1b9c33346638dce 0x1ae637386ce8ccf))) (q (q (w 0x1af2322c6e70c89 0x1a9434746bb8dce 0x1a960e3888c8d1f 0x235218ac31511fd) (w 0x1c46d46bd876e 0x11c423486ba8d83 0x60c2b985c08d9f 0x255c373c5ab0426)) (q (w 0x1c6e09189b08deb 0x1822399c59512ad 0x1cd42da8631063a 0x1d5442388f71172) (w 0x130c28c47418eb2 0x1d7617b83268e87 0x25f2446c6e10ea9 0xed42df48d586fe)))) (q (q (q (w 0x23fe1b2885291b7 0x25f62a8855310a5 0x26fa4d8c8470d4d 0x15c1ce49e78716) (w 0x27ae1e983cb13d3 0x16e42e082130b55 0x27be180864693db 0x12d24f8c37907a1)) (q (w 0x13440918635115a 0x17cc4e849f385fa 0x27de05e841493eb 0x27e6276816f0a31) (w 0xcaa38fc71f0c61 0x20e430649fb9362 0x8ec2a489fd8656 0x15124ffc5bf0b72))) (q (q (w 0x214a500c5490316 0x157c4c74a0383ae 0x3d407b800c940b 0x28262078462940f) (w 0x18ca505c35508c5 0x22e437e4a0d9172 0x28463588326941f 0x1c0a456c8ad0965)) (q (w 0xce429984b10dc6 0x26c4193470386fe 0x8ec43286349427 0x48c4568632942b) (w 0x28343aa4a1785fa 0x172c2bc862e941b 0xf4a50cc8b90962 0x15c0038a1b86b6)))))) (q (q (q (q (q (w 0x12ca50fc39d143b 0x1726319871b0b92 0x32510c0e10895 0x1aec3844a238042) (w 0x289649085ca8e13 0x1c662d086bb0e31 0x289e33487070ab1 0x261a514c0570019)) (q (w 0x1794290884511f2 0x285e2688a1691f3 0x28ae2cf859d10a5 0x28b616882f91161) (w 0x1852517c3ed08bd 0x48c2e44a318bc6 0xce429945c989a2 0x272e06189ca9467))) (q (q (w 0xc9a51ac02308c5 0x165c3174a3782ca 0x116c05e84189473 0x1c5c2d04a3b88c2) (w 0x1c5e2b0853e8b43 0xdb42dc4a3d8696 0xff435c86f6947f 0x441e343fd8a4a)) (q (w 0x118219dc33b089e 0x2a41ff4a4181e6 0xe6a1ffc449089e 0xecc04d439b8762) (w 0x282e07b8a0a9487 0xe961d683a50af9 0x143a522c6470e15 0x29263198a479136)))) (q (q (q (w 0x292e19386af0a1d 0x73a51cc5e51471 0x36c08b41cf8066 0x151c1b68540949b) (w 0x1bb6376850e949f 0xcaa528c34d0669 0x3b40064a538d4e 0x3240624a5581e2)) (q (w 0x296605f82b494af 0x224252dc37113d9 0x228252ec24b059e 0x11224d8c2f91362) (w 0x180c3194a5f8672 0xb3c125832494c3 0x18cc2f785ed1456 0x123428a4a638c6a))) (q (q (w 0xcc41a58a3a94cb 0x240e2a4890294cf 0x27b2534c4890a25 0x28ba535c32f0ac2) (w 0xa041594a6d81ba 0x13a4273833494df 0x19ac33d81e294e3 0x226e44d863494e7)) (q (w 0x150429f80290361 0x29de232861494eb 0xcd253cc5a30b71 0x121419a4a7b8ad2) (w 0x159429f4a7d891e 0x14fc1b589cc94ff 0x128424c83349503 0x2a162af86189507))))) (q (q (q (q (w 0xc9a543c5690c31 0x14f415c4a8985f2 0xbe44504a8b88c2 0x190c33c81e0951b) (w 0x1d5c39585ca951f 0xaea549c5211523 0x152429b4a9584fe 0x2a6614d85fa952f)) (q (w 0x144a54dc0330231 0xebc4e14a9d8986 0x15c40c285fa953f 0x2a8e17c88c49543) (w 0x2a9628788a90969 0x1d6c52fc3f514bd 0x2a9e2fa86148eb7 0x190a554c0dd08c5))) (q (q (w 0xf2a293c5270cde 0xde442f466f871a 0x172617e85c890bf 0x1b7c224885f0961) (w 0x72c2b846d18da2 0x2ab61a7853e9557 0x2abe1e5836b137d 0x1182558c5f70c29)) (q (w 0xe2241dc3511076 0x6ca1c4c8bf0d8a 0xf2a362c56b0abe 0x11bc5104ab3872e) (w 0x20ec51483d29443 0x2ad61a788611453 0x2ade2f582650b99 0x112c22480190685)))) (q (q (q (w 0x2ad405e84608687 0x28ea55ac9df069e 0x31255cc331068a 0x1ce42874abb819a) (w 0x6c36183408e73 0x191a00dc5350cda 0x14d2361c2470496 0x1b420c8c5530322)) (q (w 0xa2c444455387ea 0x2af619b85328da3 0x1cbe35d872f0be1 0x183255fc3af12a9) (w 0xdb41e54a019402 0x2b0e1cc83d09583 0x2184562c3b10b71 0x15a44f64ac78abe))) (q (q (w 0xcbc4e94ac9866a 0x21844f483d293a7 0x280415549e9869e 0xcbc19984a29403) (w 0xcbc1a289ea9597 0x1b9e1d886e6959b 0x255a562cac513d9 0xdb44f646e78dce)) (q (w 0xcbc30f861d13d6 0x1c9e1d78726959f 0x27b242bc8570c19 0xe2c2998ad18a92) (w 0x2b4e1e983d1066e 0x160a56ac3670a65 0x6bc4e74ad783be 0x6bc1a9854495b3)))))))) (q (q (q (q (q (q (q (w 0x2b76212841895b7 0xd3c23080bd13bd 0x30405c899295bf 0x14fc1b8886295c3) (w 0x2b962b3861895c7 0x6c253fc34714fd 0x16cc1954ae78386 0x211c41886a70c1a)) (q (w 0xd241e945b38eae 0x2bae1fa844a95d3 0x22c2576c3f50891 0x103c22d48b18bca) (w 0x211c4894aef868a 0x12c446484509227 0x193e32782de9193 0x2bc61a384bb0795))) (q (q (w 0x1afa579c36b13d5 0x1b4a57ac2710d1e 0x194416f46d3944a 0x2bde34b82aa944b) (w 0x2be619a83b50b71 0xa661a782990a8d 0x2a6257dc55f0a7d 0x226c2874afd8866)) (q (w 0x10bc2fd489b89b6 0x184a580c61315ff 0x136c5244b038536 0x17bc2f68a2a9493) (w 0x2c1e1d98072960b 0x1822584c3e30d7d 0x2f40064b0b917a 0xd442304b0d804a)))) (q (q (q (w 0x190c33c81e4961f 0x19e62648aa283cb 0x2a8e18184db1189 0xf42588c2d10fa9) (w 0xb445254b138112 0xbfc1934a4b88fa 0xa443194b15859a 0x190a58bc2ff064e)) (q (w 0xcd258cc23d047e 0x144c275c4ed09d6 0xbcc16583269637 0x8f411f8180963b) (w 0x2c861c68836963f 0x2b9e010822d15cd 0x27aa591c379079d 0x8da592c3330c3e))) (q (q (w 0x94411a4b278106 0x24f40da82389653 0x254621689509657 0x2cb611b892d0471) (w 0x257213ec27d0bc1 0x68c2a04a7994f2 0xb4417c88b0965f 0x27de21289f69663)) (q (w 0x22a628788a90961 0x532599c9f9092d 0x27f259ac0cf025a 0x54a4fec2430a96) (w 0x6d259bc14f0166 0x2040064b39838e 0x8ca59ec0851677 0x8540394b3f8346))))) (q (q (q (q (w 0xc525a0c14b029a 0xd1c19a4b438246 0x22f42498780968b 0x24b411b47818586) (w 0x2d2611c87a4968f 0x2d2e27d88611185 0x13045a6c0b90019 0x247c282884e969f)) (q (w 0x1ee2282c7bb0a42 0xbf43c64b518c3e 0x76c0068725025e 0x21b43d488e70b2e) (w 0x187c3da811d135e 0x220c31184c10c4e 0x230c27d88610f66 0x1f0c485857e96a7))) (q (q (w 0x239c17e859703b6 0x188c30f87a90f6a 0x25aa485c8830c4e 0x24cc3e1496b85fa) (w 0x1e325aac2fd062a 0x2d4c2618a711216 0x1ecc44188370f4a 0x230c27d87b710c2)) (q (w 0x242e27d88c31276 0xf325a9c9a309f5 0x15fa5abc351010a 0x1a1c4a1822312c2) (w 0x76c29987050dfa 0x1ea43da88e70a92 0x13043138623131e 0x21843d986370c3e)))) (q (q (q (w 0xf2c1e88075066e 0x258644188c309f6 0x1a7c2ca870113b9 0x1ed4473831512d6) (w 0x1e3444186230c3e 0x47409a812f0f52 0xcdc04387a512c2 0x103448583cb07a2)) (q (w 0x13ec43087b31106 0x2d4c00643159186 0x13ec4618b57062a 0x1a7e1a88870862b) (w 0x2ce40e881db1691 0x117c4a180f50b06 0x2b4c3d484850dfa 0x239c31386e713da))) (q (q (w 0xd143d983350c3e 0xe2c1bc83d3069e 0x3420689390f6a 0x13ec18a83970d3e) (w 0x151a438c8c31106 0x1ea437386830316 0x2c943dc852f0c4e 0x1ed452d838b066a)) (q (w 0x21c3d280751272 0x116c53e87bb0592 0x1e9c1c5845d0eee 0x21c41e4846301ea) (w 0x230c34f800d081a 0x13ec4418315072e 0x1a0e50388c288bb 0x2caa438c3030f19)))))) (q (q (q (q (q (w 0x6543d28627168e 0x1a0c29c87a70316 0x1214388845f0dfe 0x1ee44738505130e) (w 0x3419a840d0c3e 0xd441a283c90f66 0x1ec44618337069e 0x220c1cb838b06f2)) (q (w 0x1ed422e87b709f6 0x2d42242c3151272 0x119453e87bb11f2 0x32282c40d08b6) (w 0xde446185050d3e 0x13ec44183970716 0x1edc18a89390f6a 0x14ba282c48508ba))) (q (q (w 0x2b7c53e8ae30c3e 0x13ec461869f001a 0x14143d9469f9106 0xe5c22e84850d3e) (w 0x13ec18a89390716 0x296c37343159106 0x230c22d8a7d08bb 0x2d3a242c4fb0796)) (q (w 0x220c27d88c312ce 0xfac24287b68a0b 0x14c418a87630f62 0x12141c583ca890b) (w 0x1c2242c88309f6 0x1c62df83bb0422 0x1adc06381bb0cd5 0x1b1c0a085390a66)))) (q (q (q (w 0x1d141c386650df6 0x18d40ef81d70e9e 0x1c42ca890d0e4a 0x1edc1de83a107d2) (w 0xbf40af84db07d6 0x1a4a038c7630f1a 0x1e9c3a282bb0df6 0x29f448f8911125e)) (q (w 0x239c3c684db00e2 0x2fc09787a90f72 0x1304313861f023a 0xc543d888830952) (w 0xd4400683370f6a 0x230c242845709f6 0x31e3588a8c80e3 0x152411d85330e0a))) (q (q (w 0xfac3db85b90b7e 0x187c47386270f52 0xcd43c683b502be 0x220c038842d14e2) (w 0xcdc18a87630f62 0x13ec4618485068a 0x178c30a891e80e3 0x239c31387a91222)) (q (w 0x29c430f878d0f72 0x1a0c28287a70986 0xd14441807108be 0x1c646184fb090a) (w 0x2243db89610f49 0x13ec03883d107d6 0x21b418a87630f62 0x2612038c07109f6))))) (q (q (q (q (w 0x21b426041418bc6 0x2c40a0892e82bf 0x29f437e845f1172 0x165c3db86e715a6) (w 0x14c426d82fd121a 0xe2c19a83c906f2 0x9ac2e64141868a 0x1a0c2f187a703bf)) (q (w 0x1bf422f84391242 0x230c3738ad314fa 0xe2c19a83970a62 0x344391888309f6) (w 0x1ee447381410f1a 0x189c30f84bb0f52 0xe5c1e48335001a 0xd441a280710716))) (q (q (w 0x220c27d88c3090a 0x1ed418a87630f62 0x1864550861480e3 0x1d8c39187b08283) (w 0x14ca18ac315070f 0x1a1c37f88871316 0x15fa21cc7150e22 0xeec0ed84390b2a)) (q (w 0x34044804b0f4a 0xf444d7833700ea 0xc5449d83350796 0x189c25c84bd0f52) (w 0x100420687b509f6 0x220c038840b11ce 0x1ca42e5404b9186 0x185a18ac53900e3)))) (q (q (q (w 0x188c02544398bc6 0xa5c142404b9106 0xcd451e8ae2890b 0x24e41c5852f14fa) (w 0x13ec02587b3069e 0x220c46184010816 0x116c5868460897b 0x1cfc1648af68a0b)) (q (w 0x37434186070f4e 0x264c3dd891f0eee 0x119425e8a7d107e 0x151c2a4818b0a0a) (w 0x18dc3dc852f0a7e 0x230c02587b3069e 0x220c1cb838b1272 0x2d2c441861f09f6))) (q (q (w 0x16fa025c04b0f66 0x1ca42e644bd84a2 0x211449185ca89f7 0x18dc16188b28c2f) (w 0x2b74230466585ee 0x1a4e05d800c8d07 0x118c22f836b06b1 0x1dba363c40d0d3f)) (q (w 0x80448d472387c2 0x1ca60d582b88e4b 0xf441a7805d1655 0x71c0d8488387a6) (w 0x452459c53f0a8e 0x1e043e648c38192 0x256c21284608f03 0x147c2c147cd86a2))))))) (q (q (q (q (q (q (w 0x1a0634085809217 0x44a486c34f0a8d 0xa1c15a491186de 0x248e15c81b3030a) (w 0x246a497c68308c5 0x172a0c7c197031e 0xa5c30949398a42 0x259e13585ce92c3)) (q (w 0x16d24b5c3450281 0x18542a485e30e3e 0x24842e7471f8c32 0x28f6343822093bb) (w 0xf4a52dc26b054d 0xdb42304aa188a6 0x28c43194ad386e2 0x2bde1af85369463))) (q (q (w 0x2c9601080230a8d 0xca25a3c5e50c11 0xf4a5a5c24105f2 0x15025a7c9ed06da) (w 0xbec16d4b538abe 0x1992131c31304c6 0x62c493431384d6 0x18464a386108ccb)) (q (w 0xd6a493c36d06b5 0x14842e64b5986d6 0x2d762b485b896b7 0x1de3d580770ec5) (w 0x2d7e025848b0275 0x22da342c685044d 0x1b405148b7832a 0x1eac1ee87b096c3)))) (q (q (q (w 0x2d9626d850e96c7 0x1eaa5b3cb630f6d 0x18e25b4c7b707ba 0x2dae17c8945928a) (w 0x2db60f086450cf9 0x8d411980531445 0xbbc31082849447 0x2dc61f087aa96df)) (q (w 0x1ee4473891f0e79 0x1cf63dd86250c42 0x239c48f89250c11 0x1eec13082810f72) (w 0x2dce1f08762924b 0xc525bac2511445 0x182a18ac33907ea 0x293c1ab4b778e72))) (q (q (w 0x2de6294854686af 0x44a5bdc3370a8d 0x118420a40318062 0x8e40f58b2c882b) (w 0x1fce1ef87f296fb 0x1f8c3b483eb0fb9 0x27ce1bf89f296ff 0x2e06407847d0efd)) (q (w 0x1492569cad30ae5 0x146a5c1c6470df2 0x103c34f4b8592b2 0x1dce1ee8772970f) (w 0x1db25c4c1a90575 0x1e5a5c5c7eb07be 0x1faa5c6c4c909b6 0x17943fa4b8f87be))))) (q (q (q (q (w 0x2e4e2f288229723 0x24ba5cac63716ed 0x2ec5b7492f8c42 0x1b545754b9785de) (w 0x2e6629087ce8dab 0x8e2376c6370dd9 0xedc0394b9b85da 0x1fb4391881480e7)) (q (w 0x1fcc3b9876a876f 0xcc427a43b7876e 0x2e343cc4723865e 0x1dce39185188ed7) (w 0x1ed23ccc6250f69 0x6b411b47f38b2e 0x6845934b9d964a 0x79c0f7800d0312))) (q (q (w 0x20c03f800c8343 0x6860d08235164f 0x15025cfc253030a 0x2e8631286210a5e) (w 0x2e8e00f8025046d 0x9545d2c2510311 0x164c30e852c974f 0x18541b889d69753)) (q (w 0x275c30c4bab8c26 0x2eac2fd842f0662 0xa3c1d488fe93af 0x18c43178205037a) (w 0x55428d48ff8b6a 0x2ebe11482b2975b 0x90c5d8c54b0b69 0x96412d81889767)))) (q (q (q (w 0x2ede01a8112976b 0x16ea5dcc6b30c85 0xf7c3b14bbb8abe 0x15ac2e04bbd8f56) (w 0x2f0612a85c0977f 0x12d25e1c37f0f5d 0x1c42994bc586fe 0x28ec004835880e3)) (q (w 0x12c33c4bc78832 0x5f413946798a06 0x191433b868d033a 0xb6c16f80130156) (w 0x210434d82210446 0x5f60ed83250d4e 0x1a6c111803f05bd 0xc940be86a71082))) (q (q (w 0x76c2bf417d83b6 0x2f2626487ae8d1b 0x4f25e5c5670a81 0x279c4ae4bcd80b6) (w 0x18643dd4bcf8936 0x1ed25e8c46508da 0xebc4f54bd38c46 0x1d625eac9bf06b6)) (q (w 0x232242ac52110aa 0x1efc3e048c987ea 0x1ddc23987ba8f7f 0x2f5e10b85be8f83) (w 0xa1a5ecc47d0eed 0x176614b85d90186 0x1eda5edc2970565 0x3d40064bdd96e2)))))) (q (q (q (q (q (w 0x6a407b82b897bf 0x138c1c884c097c3 0x116c1b689b897c7 0x2f9e380853497cb) (w 0x283c29a4be98e5a 0x16fc10b8188941f 0x2fb602a823297d7 0xa1a5f7c3dd0f6d)) (q (w 0x2fc615c82b30176 0x1eb25f9c3791625 0x11b43d64bf588c2 0x11b422f87ac97ef) (w 0x2fee07987ac97f3 0x8da441c0891105 0x125c28d4bed97da 0x2ffe30e87b897fb))) (q (q (w 0x62c57586d70a69 0x152415a82b301ba 0xa942254c0188ca 0x1c0436c85d10a6a) (w 0x1d543ac887d1242 0x1ddc4e98a82854b 0x1e9c15280e111ce 0x1eac22580dd056a)) (q (w 0x119443e875b0db2 0x170c1fa843b0a92 0x189447342a58a62 0xc3446087a91802) (w 0x8da152c5c3054a 0xf4a600c1cb038e 0xcbc5a74c03924e 0xcbc1ce83d0969f)))) (q (q (q (w 0x116c1b68618980b 0x14e436b8450980f 0x1b5e31b852107ea 0x59e3b181670f61) (w 0x2ff2604c4e50a31 0x34c08d4c0b89da 0x303e2448950981b 0x2c1a4fbc45513ed)) (q (w 0xc1459a4b0780a2 0x2bae27e8aea966b 0x2e22608c1eb1651 0x13fc52f4b8981ee) (w 0x2c761868b1c94bf 0x1a52603c48f180d 0x13fc3ad46958666 0x220e00388828eb7))) (q (q (w 0xc4a5a5c3111695 0x584551431382b2 0xcee280833a9547 0x19fa4f3c32f13cd) (w 0xc344d8467f8622 0x2dae1868b6a9363 0x1c0a4fec31113f9 0x2407f45018a02)) (q (w 0x13e451040fd81fa 0x13e627e8aec81ff 0x24ba381c48f1571 0x13fc46a492f8c4e) (w 0x28860b28a4a91ab 0x154a464c4fd1191 0x7c51a44fd89fa 0x28d629085348aa7))))) (q (q (q (q (w 0x2ce2525c39507a1 0x226a576c0290a7a 0xf7c3c9489b8c6e 0x8340fd4c138ec2) (w 0x305e2c5805d182b 0x30561198bed1829 0xf2a60cc61f0f5d 0xcbc2d54c1b924e)) (q (w 0x307e1ac8460983b 0x15ca610c01f0571 0x18dc5244c1d983a 0x308e0d58baa9493) (w 0xf42612cc0506b5 0x1fc5b94c2780ba 0x30ae61182b89853 0x15d22c6c58d0a5d))) (q (q (w 0x1d8a2bac541149e 0x2afc28c4bdd97ba 0x306660c87b8985b 0x2a922adca450ab5) (w 0x2240064aa58996 0xad2618c08b185f 0x1a8a619c613052e 0x152c4154c3585fa)) (q (w 0x152c412482b903a 0xd5c2a34c379032 0x30e62f2880086af 0x2a9261dc37f0b05) (w 0x1fc5de4aa58c6e 0x30f618687a911da 0x144a39cc7390c19 0x31061e58c3f8976)))) (q (q (q (w 0xad2621c6250a5d 0x2fec3bb4c4581e6 0x311e47a851297f7 0x18c2568cad10c11) (w 0x283e2cb8521141e 0x3126289845f17a9 0x622625c1ab0ae9 0x17944134c4d84ea)) (q (w 0x173448785b4989f 0x2a3a487c5210a96 0x35c14f4c518402 0x314e4ae851281af) (w 0x1eb25b8cb710ec5 0x14844e44c55919e 0x3166219814098af 0x239c5194c5b9386))) (q (q (w 0x15c2519c7ad0f66 0x8ac1e84ac19582 0x317e2a5860898bb 0x1982630c5970f31) (w 0x18844734661800a 0x319618187c298c7 0x622633c6eb1172 0x9d40cf81a1049e)) (q (w 0x1eb2634c2b50572 0x16d4079854917a2 0x3bc00688ed0476 0x1f0c3a688f718d2) (w 0x143c47988df0606 0x1d8c1ee87ab02c2 0x18dc2cb8c6707d6 0x319e18687a91182))))))))) (q (q (q (q (q (q (q (q (w 0x195e31f865701cd 0xc343d48c670f31 0x28ca633c7770f62 0x1eac2a484930c4a) (w 0x23b42dd86150356 0x1ee45d3891f0466 0x237c0f7828104ea 0x23042f1830d0f52)) (q (w 0x37446786ec9467 0x28cc62282b50f5a 0x292437485950df6 0x230431b850f1136) (w 0xc343d4830302c2 0xce436087aa8ddb 0x18cc3a286fb0a6e 0x15242b486150bc6))) (q (q (w 0x11b45e887b30f76 0xacc3d6818b0356 0x230423288df188a 0xe419880da9137) (w 0x67c0bb8119022a 0x2e9c11981a1055e 0x1bb4232889b04ea 0x2304003800b03de)) (q (w 0x1ec409f830d0f52 0x32376c8df0606 0x1bb444dc8f310f2 0x230463387b711be) (w 0x1bb63bb830d0f52 0x1ea40f78c3d0469 0x95c11a4a33861a 0x62418282ee9493)))) (q (q (q (w 0x8d411c824f055e 0x2c03f8b9f18d2 0xbba5cfc1ef0262 0x28ca5e8c30504ea) (w 0x2f443d88387174e 0x1ea409888df03de 0x237c5cf88c1061a 0x1e3418687a91182)) (q (w 0x226c46046ed8dda 0x1bb43bb830d0f52 0xf9c58246ed91be 0x2e7e63087b69137) (w 0xad261ec6210f71 0x9fc1778c618172 0x31ae01382b898cf 0xa0453780250569))) (q (q (w 0x69462682b498db 0x18943d44c6f804a 0x782639c30d18e3 0x1b0c35f4c758cf6) (w 0x31e662682b298ef 0xbba63dc55f0c25 0x9fc54a8c7d8172 0x8cc11c820f1862)) (q (w 0x2e9c46f4a9583ce 0x1eac1278b7298ff 0x2a5618687a9152a 0x7c05c80530019) (w 0x79c54a82329903 0x1edc18687a911be 0x320e31087a8952b 0x2552642c3df0f61))))) (q (q (q (q (w 0x321e22f846306d6 0x2baa644c5130f61 0x2e245ef4c8b88e6 0x30860108c20991b) (w 0x323e245849f01f5 0xad4619828115fd 0x122c24f861301f6 0xa0413a85fa9923)) (q (w 0x1ea43108afe9927 0xf4c3d54c95861a 0x3ec1bf8457192f 0x1bb40b08103154a) (w 0x4c402984c90f1a 0xbbc3da87af023a 0x325414d86250c4e 0x184c2178c93056a))) (q (q (w 0x32443d8800d08ca 0x1bb618687a91182 0xaca552c1a90471 0x2bfc649818718de) (w 0x1bb46368613085e 0x1bb6460830d0f52 0x2aaa636c1a911bd 0x237c46c823118fe)) (q (w 0x308463682b304ea 0xdc4460830d0f52 0x2e9c1194aab8dda 0x72c614823098db) (w 0x30a63db83710ae2 0x2a5461485670311 0x1bb433887ab18da 0xacc13a8aab001a)))) (q (q (q (w 0x237c18687a91182 0x25742d385be8ce3 0x2e9c47687ab190a 0x31a413a8c4d0ec6) (w 0x230418687a9056a 0x23b40d08bbc952b 0x2ef618687a9174e 0x2f42519ca330f61)) (q (w 0x18946314bd18262 0x143c37486fb0a6a 0x59c5e8878d09b6 0x1ec45de8a3304ae) (w 0x119418687a90c6e 0x183c61181ab0f66 0x2aac006818b11be 0x19c446086ed0a92))) (q (q (w 0x237c6118a95191e 0x2aac0068671038e 0x136e46086ed0c1e 0x1ebc26185010f55) (w 0x239c28986c10f6a 0x17d43128627119e 0x152430a830d0f52 0x18642af87b30ad2)) (q (w 0x14063d688c109b6 0xc343d48beb05dd 0x19c41578c6c8ce3 0x23040c48ba716ea) (w 0x28ec43683588ce3 0x17d4280862705de 0x1ea413a829b0bee 0x157c2b48615061a)))))) (q (q (q (q (q (w 0x3446084db0c32 0x239c27d85348a03 0xad413082810f72 0x31b43388c730316) (w 0x152418687a90a02 0x157c3d986150bc6 0x140646084db0c32 0x13c402d804d0775)) (q (w 0x189c17783350b6e 0xa6c2fb8a3317a2 0x14043d88bbd04ea 0x15a418687a9001a) (w 0x230426d86190c2a 0x14066108aa489e3 0x2302278c8c109e2 0x1fc5b845018a02))) (q (q (w 0xcc42b888d91862 0xc343d486210bf6 0x13c4280800d0f6e 0x136c30c88c1030e) (w 0x1eaa338c4db0c2a 0x301c1e587ad062a 0x18643d7805b06da 0x1ee40a088e70832)) (q (w 0x17d4312862705de 0x18542f1829b0bee 0x31340c581ab0f66 0x34338818918f2) (w 0xc343d484f10a02 0x2dc218ac4db1182 0x8e41198c3104a6 0x23040cf8c6d0f6e)))) (q (q (q (w 0xc5646f8315030a 0x18dc30a82a50c25 0xc343d486270f5e 0xacc46f81ab0f66) (w 0x15245f342a59182 0x2bfc2e586190e5a 0x239c15285e30536 0x1ee446f81ab0f66)) (q (w 0x188417788cf0c4a 0x62c07a80b90f5a 0xc5413f82b3056a 0xc56460830d0f52) (w 0x239c46786d31915 0x3d448f87b30f5a 0x1ebc3bb81ab01ba 0x23cc15982b50f72))) (q (q (w 0x1eec31286210c4e 0xc343d488c104fe 0x134445686a289b7 0xc5426d44f18c6e) (w 0x3cc3bb450191be 0x17942a58a0e8ce3 0x311462a85ca8da7 0xb4437e87771242)) (q (w 0xacc0c5873d0a6a 0x1eec3dc85e51182 0x1ea4312862111ce 0x31d42c146ed861a) (w 0xe94256859b0d6e 0x250c45c86a30c62 0x12b61f985e5061a 0x1bf430589bd0a71))))) (q (q (q (q (w 0x1ddc16884ad0e6e 0xfb446787ad188a 0x62c31387af0f6a 0x1ee42f288c10566) (w 0x189431088e70622 0x31fa256c30d0f52 0x16543c685bf060a 0x1d14351863109a2)) (q (w 0x154425685cb0ea6 0x239c36987b70dda 0xf446f81ab0f66 0x62c01285e5001a) (w 0xad43da87b90f5e 0x188431382e30566 0xc343d482f10c4a 0x140418a87bb1182))) (q (q (w 0x9d400f82b08da7 0x1ea40d48c6d0472 0xac646f88c1061a 0x47418184f10f5d) (w 0x2f44177878d0c4e 0x1ee418a87bb04ea 0x1ea446086d30c42 0x1404158800d061a)) (q (w 0xcdc49787ac89e3 0xbbc29c8339055e 0x23b4511818b0f56 0xc343d48ba718da) (w 0x3446f86d31182 0x12b2396c5010562 0x2f443c684f10606 0x230418687a904ea)))) (q (q (q (w 0xac4006803d0aa2 0xc543dd854b0f6e 0x98427d42b18a02 0x189447382ef0e5a) (w 0xac4256cba71446 0x1eec2a587b711be 0x18843dc8501062a 0xac618687a90da6)) (q (w 0x18843dc85010959 0x237c18687a90da6 0x12b413a86ec895b 0xc54460830d0f52) (w 0xc5437644ad8562 0x165c18d890e89e3 0x1eec31287b5124a 0x230431087b9062a))) (q (q (w 0x13c4130830d0f52 0xac615884ad0f6e 0x225411981cb0ae9 0xc542d688df0356) (w 0x188429782b10f66 0xc6e18687a91182 0x6ac63682750565 0x230418687a911be)) (q (w 0x1edc312831a895b 0x1ea415887b3095a 0x18843dc891f061a 0xac618687a9062a) (w 0x30841598c011899 0x2fa42e543158352 0xa9446788e70bc6 0x6ac26d87ad0f66))))))) (q (q (q (q (q (q (w 0xacc15a8c8d0316 0x152418a800d04fe 0x7c40f781e71182 0xac418687a911be) (w 0xce464b42a58f72 0x1eb43d786d7066e 0x62c11780dd0c4e 0x9fc15982b5191a)) (q (w 0x7c43da81ef1182 0xc56158830d0f52 0x340d482e90565 0xa9444a87b3062a) (w 0x14bc3dc81ef1182 0xc343d488df03e2 0x8a42e042a58562 0xc5660e85c08563))) (q (q (w 0xa9218dc0f50569 0xa9618687a90c42 0x1a8a256c055184d 0x1d1c35144db913e) (w 0x13ee580861889e3 0x288a280c5630b81 0xce43d546d3826a 0x1bb630e87b48daf)) (q (w 0x9ac154472d8f72 0x2f451483ca8e7b 0x1b2c1e340bd88b6 0x20b4112474790fa) (w 0x22b613b82b2905b 0xc340ed86811109 0x23062af8a748d03 0x243e18681db1281)))) (q (q (q (w 0x201a384c7090ab9 0xdfc40249258a42 0x11f44bc49418fda 0x26f602587dd0ef6) (w 0x1e32507c30d14b5 0x13fc3d54a298246 0x28f651e86389467 0x1d6252dc3a90d69)) (q (w 0x1043924a75861a 0x1bc2392c2250442 0x19345d946f1861a 0x90c194464d8486) (w 0x2aae13482ac952b 0xb6c16e804503c5 0xa440c041e3861a 0x10bc2fc4b018372))) (q (q (w 0x52403684ee96e3 0xfd44b34b75829a 0x17c4347873092cf 0x29da139c28d04e6) (w 0x165c3464a778bc6 0x27ee16289fa977b 0x27a327c64f0969 0x53a10cc2190426)) (q (w 0x134c35d4be78986 0x28de1688a3697d3 0x27ba5f5c5090c65 0x82c0fd49ef85fe) (w 0x300636187308417 0x307612782530311 0x308e26b84d30d7d 0x30061488c010be1))))) (q (q (q (q (w 0x2fa2613c9ef0c61 0x3bc15c4be989ae 0x31562e18bf09853 0x2e0e2f285ef1705) (w 0x1afa4e7c1ad139d 0x7042ad4c638aaa 0x88c009819c8ab7 0x5c0cd419d8442)) (q (w 0x31b6096800c98d3 0x31be2da86010c61 0x672639c0610291 0x268a63ac6430ce6) (w 0x21447d4c79872e 0x322e0f9823498ff 0x15fa584c6c31611 0x22411a4c8f8e26))) (q (q (w 0x1d1453089789923 0xf643238c23108e 0x211c3538b15064e 0x2c361cb8b0c94c3) (w 0x185264ac30d108d 0x68c5e54c97893e 0x168633585a09797 0x18c2335ca250c71)) (q (w 0xe5445249039206 0x2ccc28d4a258276 0x18d42bd84b49667 0x326e3a187c29933) (w 0x2ce264ec5610b81 0x19cc3214c9f8042 0x32862b485c08ce7 0x24fa218c43102a5)))) (q (q (q (w 0x9ac378493f861a 0x186e2b7861a9947 0x1572652c2431361 0x329e29a853906c6) (w 0xcd2654c5a313c1 0x23d62df88f5076a 0x18ca655c95d0a35 0x76c4a24cad8992)) (q (w 0x138c6554945861a 0x13b46554caf8a32 0x74c1104cb18a32 0x32d621688f49967) (w 0x2c7a65bc4c909e1 0x95c2df4cb997d2 0x19b436e84809977 0x63c11f82208903))) (q (q (w 0x169c53d466d9112 0xb6a36ec5bf0b82 0x5fc146871903b6 0x18cc1d584210e5e) (w 0xd9434d88b90c6a 0x228433c86a70d52 0x5fe26482f9061a 0xb7c16d80ab0da1)) (q (w 0x1ac04f4421861a 0x2fb45d186928da3 0x2e8e0d587290566 0x275e5d5829713ad) (w 0x8ca65ec5210ba1 0x3265fcbed03f6 0x11944614cc181d6 0x159425086189987)))))) (q (q (q (q (q (w 0x1d544a185828943 0x1c2c6534cc58a42 0x23d428d4cc78c8e 0x32c247ac519134e) (w 0x67c5f84cc982de 0x314e4f38c529997 0x145a3a1c1710e85 0x5c428c451792ba)) (q (w 0x1e3e162878e999b 0x622667c3f51255 0x1eba668c305060e 0x21944144cd393ca) (w 0x1aec1d5863499ab 0x1e9266bc2bd163e 0x90433f4cd9846e 0x3376181879299b7))) (q (q (w 0x2efa66fc3391261 0x95c4c44ce184b6 0x85c1078bba99c7 0x339e045823899cb) (w 0xa7a1bac3750071 0x159c2a24ce9821a 0x33b62198c9299d7 0x240642386a71201)) (q (w 0x2e3e28784c9171d 0x184c21683710949 0x13245064cef8c2a 0x33ce127823499e3) (w 0x2c443bc4cf583ce 0x3843bb4b118f16 0x94c0cf823699ef 0x33ee121875099f3)))) (q (q (q (w 0xe6a67ec33709f1 0x1db21cdc05d0b16 0x10dc06d458b8992 0x136426a86be99ff) (w 0x1eec1628a1289ab 0xb3c4f744d98f4e 0x340618184f09427 0x20b60ca882d0a6d)) (q (w 0x1e4a169c69905a5 0x2fc234cc7eb0246 0xd7c1ff4d03834e 0x341e0c582b89a0b) (w 0x9846224d09844a 0x1b4612c86d09a17 0x26a686c06b0135 0x26a687c0610102))) (q (q (w 0x27bc6114d1180aa 0x33fe67f811a9a27 0x345600380090279 0x2f3268bc06d0295) (w 0x52a68cc3bb166e 0x442273c4e701aa 0x9e46224d1b81a6 0x347e1ec8c229a3b)) (q (w 0x27ea397c3670e5d 0x324c30a4d218486 0x346668c814e9a47 0x4a6320865f0251) (w 0x1832320c0ef1981 0x186232fc2c508da 0x1e3c3d14947928e 0x330606a81148f1f))))) (q (q (q (q (w 0xfd42e844998932 0x1d404f4d2584d6 0x13244044d278476 0xc2410a814a9a53) (w 0x2a0c0328098842b 0x17d463d40998216 0x49409386449a57 0x23541eb83f69a5b)) (q (w 0x62c5bd43f787b2 0x1124054865696f7 0x111c1124657889e 0x34be2328cfc888f) (w 0xcec2c181dd07ed 0x22d4236837f0992 0x1b243aa89430eae 0x65451a41dd8eb2))) (q (q (w 0xfde4cd8c128677 0x208204bc0970775 0x3112698c7e303b6 0x1dda526c0f3149a) (w 0x11f43fb4d3382ca 0x11f43f34d358efa 0x1dd423e875e9a6f 0xf7e2878d3507be)) (q (w 0x34d6281876b12f1 0xf7a69bcd370ef5 0x16fc5b44d398992 0x1df40ad87929a77) (w 0x1e1c0ad879e9a7b 0x18ca3cfcd3d07ba 0x362401c8031872 0x10d60a4814f086a)))) (q (q (q (w 0x213628782a51099 0x34e42c58b81171d 0xebc02f43df87be 0x34f629e86189a73) (w 0x27a443083b10b7d 0x350657184609a7f 0x18626a1c061013d 0x2b1e2af8ac714fa)) (q (w 0x35026a2c977104d 0x2c344304d41869e 0x2b8c43189df14ce 0x340a4efc575069e) (w 0x35144144b0d830a 0xa943118cd29a07 0x35165e4897899a7 0x25be013845712dd))) (q (q (w 0x117a4b9c0eb12e5 0x351e0798c450bba 0x117c08a842b01b5 0x6ca06dc0f3188a) (w 0x313c5ad442b8052 0x2e4a6a4c8271042 0x2a2c44b4b938b2e 0x165c3a44a8b81e6)) (q (w 0x69c0e585409a97 0x353e1cb800c9a9b 0x35463c3846f0ffd 0x354e3bd846f0fb1) (w 0x25e26aac2190b51 0x179442c479f8f3e 0x356618689e49aaf 0xb7a16ec30d05b9)))))))) (q (q (q (q (q (q (q (w 0xc3417042df861a 0xb6e18682da85c3 0x221238dc30d0e35 0xc3433c4885861a) (w 0x193e186864e8cf3 0x22da599c16b1665 0xc5c69048b7862e 0x26a618689a89a43)) (q (w 0x19aa187c30f13f5 0x13dc36a466b861a 0x172618685c88dab 0x13623a3c4ff0e8d) (w 0xc440be44d9854a 0x1cf6186873c82fb 0x193227fc4ff1789 0x96436e464d8622))) (q (q (w 0x13de27b8cf093f7 0x206a04cc1090131 0x27aa5e2c8291a92 0x8c3414cf18666) (w 0x8340c446838aa6 0x356e10182da9a93 0x286637089211431 0x166c1f8826712f9)) (q (w 0x1a3454885cd0b32 0x1d6438985e50a42 0x1eca346c7570e56 0x33b428946d78dae) (w 0x357e2af870e9abb 0x129a53cca791509 0x2ff26b0c51b134e 0x201a5fecccd09c6)))) (q (q (q (w 0x358e2278aeb0672 0x25b428d8af31ac1 0x2bce0918b5492db 0x185a5aac27f0019) (w 0x11b43ee46178a42 0x25dc41547d98fb2 0x17943dc4d6590ae 0x1e926b3c7b310b2)) (q (w 0x2e8c3d24d699896 0xc5618a85be9ad7 0x340a6b6c0891585 0x266c3c84d039aca) (w 0x2f5c18a47918fba 0xc540e38cbe97af 0x1ce43ee4d658b82 0x31745d447398fce))) (q (q (w 0x332e0c28cca98bb 0x277a6b7ca2b11fd 0x2ab44868d41038e 0x1ebc2688af2838f) (w 0x277e3d487b50f1a 0x30d2517c465145d 0x221c3da4af389a2 0x1e340ab8762986b)) (q (w 0x11b440a41578eee 0x1f9a3ffc8290ffe 0x199429c47d98fb2 0x11841f683370ba2) (w 0x28a43d7466588be 0xf4402e82349053 0x35c60cf8bec9a83 0x322a6b9c2830635))))) (q (q (q (q (w 0x152c5a34c8b80fe 0x207c41a87350f12 0x340e681884708fa 0x231a6bac06b0145) (w 0x1840ba48c781ea 0x6ca0bac0a1013a 0x355c3c44d77838a 0x355e16887870f06)) (q (w 0x1f6a0b2c1650ef5 0x1ce42648d798c3e 0x1f7c3bd82d10a96 0x1ce6281830d0fc6) (w 0xf4a6bdc2f9146d 0x35ec3c34c25984a 0x355c68147878fc6 0x9fc18d4d578a06))) (q (q (w 0x1e142cb88fe9af7 0x180c23e8475106a 0x355c38e87450c0a 0x23fe28188471a06) (w 0x340e31082a50c4a 0x1e2417c85e509ed 0x355c23e8d371702 0x23fe15288ff0c46)) (q (w 0xc3469b81650e71 0x1dfc16889128e73 0x1e1c30f84c9100e 0x34cc42389790d4e) (w 0x1e1e68188ff0e72 0x14244d88b150d85 0x1d141f18a630d7e 0x20d417c88470d4e)))) (q (q (q (w 0x1e1c23a84791a6e 0x140c68188ff0e72 0x1edc1528d668e73 0x27bc58f87508f0f) (w 0x20d64bc8c2317d2 0x2ec247fc0cb022d 0x2e4c1f1881d18ee 0x2e0623c84750bca)) (q (w 0x152c3a0c5970e81 0x208a5c9c7fb0ffa 0x173a3a0c82b0e82 0xfb43a0882b9a16) (w 0x2e045c980f308be 0x1a9c2368465162a 0x1d5449088470e3a 0x2a4a3a0c50d0c4a))) (q (q (w 0x3cc22f882107da 0x313c41387ff0c4a 0x1e1c23287411036 0x188439c8503054a) (w 0x13245238cac8e83 0xc9c17c87e48fff 0x1f92523c6030bca 0x135c429482b9056)) (q (w 0x297417c82470c66 0x2c54523882b1362 0x117c1f6847908ea 0x11b43d680f308ca) (w 0x248442387450d4e 0x17945f5482b8eaa 0x1f7c40e882b05f2 0x1d5c3a286ff11c6)))))) (q (q (q (q (q (w 0x62c2308337108e 0x1eb407984650572 0x1e1c39c82a508da 0x13dc405481d8e82) (w 0xbe442a88210c46 0x206c3f18c4f104e 0xcdc15c818b103a 0x11b43d680f308c2)) (q (w 0x1ce4152878708ca 0x226c5d847878e82 0xb3c423871d10b2 0x204561481d9226) (w 0x20ae4f28d78904f 0x92c1238b1510a5 0x1a9c26b84d307ce 0x20ac42389791362))) (q (q (w 0x244c191881c9057 0x1e1c152882b0f66 0x1fc6a1481d8e82 0x1eda44dc16b1057) (w 0x341c471481d903a 0xbe426487c29527 0x2a4c3ef88071032 0x211c3ab87450dfe)) (q (w 0x3cc2328461066e 0xaea561c46d0f5a 0x18745614b818bba 0xa94079845f0816) (w 0x2074232846d0f5a 0x2b0e39c87410f0e 0x17fc31a85790a65 0x1d5c27b87450dfe)))) (q (q (q (w 0x1874410897f108e 0x1f8c40582f90992 0xcdc1528ac31036 0x117c23083ed0816) (w 0x119423687ad01e6 0x1ce43a08787103a 0x17fe16887768af3 0x5ac088473993fa)) (q (w 0x11945fc47418192 0x26646bb809c8f0f 0x20760b581489017 0x31cc0b0c1610f19) (w 0xa1c149829502aa 0x27f663681609333 0x2c7442b82f512f9 0x211c35382d1146e))) (q (q (w 0x2e4e01a809a9587 0x12ca2bcc5790f75 0x21f43718979145e 0x10de21b8150945f) (w 0x3512480c3111201 0x2fae15287ad08da 0x10641988425183d 0x11f4338866497f3)) (q (w 0x25e437f872b08ca 0x1ee415288e70eae 0x2f24332c7b30c4a 0x2bd25f5c62117d6) (w 0x1d242e683fb0756 0x200c61c82ff1432 0x1d143ab872b0eaa 0x2922401c801108e))))) (q (q (q (q (w 0x1dac6804af580fe 0x14844014c1f8f2e 0x11e43fd87fd1007 0x1dac4bc846d08ea) (w 0x35ec0064c398a06 0x1ff42648802989f 0x32f23fec7fb1002 0x11e43fe480387ea)) (q (w 0x1ff64f2846d08ea 0x181c16785511069 0x20c42f28977162a 0x31b642386a70eae) (w 0x279252fca5f0f55 0x31ce15287ad08da 0x1d5c418898d17f5 0x248c21d88470d4e))) (q (q (w 0x248a63bc00b0af2 0x31dc65ec47d0ce2 0x2fac152800b18e6 0x2fe65fc869e98ef) (w 0x32f60058cbd13c9 0x215452f833711a1 0x8e2468c7b50f72 0x297c0c58089095a)) (q (w 0x21f436c87b911a2 0x23463d6846d0f66 0x1ecc3d48ac30eed 0x25e426384c501e6) (w 0x1e8442a879a94bf 0xa1c14a81510f3a 0x8ec3a882f1056a 0xf4c11a8051066e)))) (q (q (q (w 0x224256818b07a2 0x132c52f8bf90572 0x234400589790986 0xcac11d8d408f43) (w 0x1d5c37f85370c0a 0x1ecc04488470d4e 0x2fe415c83370316 0x119423e867108c2)) (q (w 0xa94468800b0f42 0x5323d0cc7717d6 0x11b44cf48d182f2 0xbe465b4a5f8f5a) (w 0x279469b847d0f12 0x297c6b68bf901e6 0x2fac1528c770f42 0x1ef44f247a18016))) (q (q (w 0x2b0e3d6846d14bf 0x1ed263bcbeb14bd 0xad265bc7ab11aa 0x19c43c385dd8bba) (w 0x2fac3d08ac308fa 0x2c4c3eb4ac398ee 0xfb44bf88d506f2 0x11943ec80f308be)) (q (w 0x132415289e5137a 0x35623ecc5030fc2 0x2fcc65b49bd88da 0x19c43c383ed12fe) (w 0x3564264847d061a 0x2b0c3ec89bd0f5a 0x1e863d0861d17d6 0x323ecc2551ae1))))))) (q (q (q (q (q (q (w 0xc645ca49bd9ae6 0x1f942f284c90ffe 0x1ffe4f28319861a 0xf2c19783b112ad) (w 0x2fac3ff4ac393d6 0x1e1c061831a8fff 0x31cc00680f50ffe 0xa944f247ff8f42)) (q (w 0x1ffc4de8c729627 0x67c11947a18f42 0x1e843d747ff84aa 0x13c423c8cb88f43) (w 0xbe463689b1162a 0x26f618688470d4e 0x20343ed88070f4a 0x20d435c8d04972b))) (q (q (w 0x134c58a823f163e 0x1a9c23689791362 0xc3443e86d9108e 0x214a35cc5c30fb6) (w 0x1db2429c97d15ee 0x62c42982451136 0x323b6c23b17da 0xb3c3bf876d10d6)) (q (w 0x134c58a8327146e 0x1a9c37f876b09ae 0x211c3ab89791362 0x1e9417c830d0a06) (w 0x201c3d6846d0d72 0x87442946b98fb6 0xc9c11e823f0842 0xbe44d88b1509a6)))) (q (q (q (w 0x1d5c37f88470d4e 0x25e41d486390ca2 0x201c2e182a1061a 0x180c5f486328edb) (w 0x26c458a8327163e 0x211c3a286a705f2 0x1db4301c479061a 0x20023b6c7db0f4a)) (q (w 0x1fee22587fb18da 0x181a429ca611721 0x189c3d0486b9206 0x28dc316884a9137) (w 0x211c353897905a2 0x1e264de87889207 0x3cc481877b0f06 0x2a3458a8cb88f07))) (q (q (w 0x24e43f049038fbe 0x18cc17c87df0fca 0x26f43f04a37948e 0x1f924dec5cb0a42) (w 0x26f448146038c06 0x11e45238a370c06 0x1cac42387450d4e 0x1e0c3fd44798eae)) (q (w 0xfb44e5892301ba 0x21f436c87a50982 0x20d2301c9790986 0x215c37382cf06ba) (w 0x180c58a8ac50a92 0x188c42386a70af2 0x226c3de87a50f42 0x34dc3c4881e8c07))))) (q (q (q (q (w 0x1eb4463892301e6 0x180c232846d08fa 0x226c3d085030f4a 0x308c2ca8c268c07) (w 0xb3c2a483670b72 0x1d142f289770c0e 0x214a3c1c8470e6a 0x7f460a86a50796)) (q (w 0x35942df85c110d6 0x26c4193823b059e 0x1a9c3c187e505f2 0x211c39a89790e8a) (w 0x16040eb86468d4b 0xd743f288231846 0x1b9c167862b0bca 0x2b142a488570c0e))) (q (q (w 0x250c58a86a506f2 0x1d544bc86a70e6a 0x180c1528623108e 0xd762bc87a11136) (w 0xbe43c380f31a6d 0x1eb451b863307da 0x188c2838a4708da 0x1cac42387450d4e)) (q (w 0x226c1ae82a50eae 0x272c491435d8f42 0xdac1b781168a0f 0x1e8430f835c8c07) (w 0x15b401b837686bb 0x1eb45fd845e806f 0xdde232846d08fa 0x4c446f8b8d12f2)))) (q (q (q (w 0x4b446f8d348adb 0xc4461c4633801a 0x1efc45587f91002 0xa84627863308da) (w 0x18ce16a835d0a06 0x15b45c686650835 0xd74319800b0262 0x201c636880c8adb)) (q (w 0x19c4283463393ca 0x11b423e83770f5a 0x15b43de87a50c66 0xf4415283f686ef) (w 0x14c02c813115ea 0x15e41bb835d00b6 0x20343508c1e8a0f 0xb5428182a50ffa))) (q (q (w 0x4b45c6884c8adb 0x141e1ae8507001a 0x11b43ca82a51065 0x288c5c6823b0cca) (w 0xd7400580590262 0x117a1bbc50706ee 0xa841bb856d169a 0xdde283846506ba)) (q (w 0x340988b8d0cc9 0xd741bb80c10836 0xc3418c87da86ef 0x106e3388bf88633) (w 0x321bbc3770c51 0x1e72283c135026e 0xbe433581db1336 0xfda2b6c5030f22)))))) (q (q (q (q (q (w 0x15b43d28af510da 0x47402c8133054a 0x22242f2886a87ef 0xa2c11d81bd03fe) (w 0x1bc43a8866b064e 0x1a9c39a874505f2 0x4bc28188470f22 0xfdc152800d014a)) (q (w 0xa2e283811d0542 0x1e9457a817701b5 0x1e1c1f68bd908f2 0x1eb423e846517f6) (w 0xa9402c850308da 0x1eb4463800d0266 0x141c145846508da 0x36e1ae857906ee))) (q (q (w 0xc646a2428b8c4a 0x32f45ca43198516 0xc6423687ad054a 0x35b420d428b8516) (w 0x11b423e87ad0516 0xa2e06d800b0632 0x2d343c380c10019 0x188c1ae828b0632)) (q (w 0x180c1ad40db81b6 0xc6631080da8517 0x1eb423682a5133d 0xdde18c80db0d72) (w 0x36c18c8a5f0ed9 0x106e2648a2e87ef 0xddc1ae811d0ce2 0xc6406d876d0f7a)))) (q (q (q (w 0x2e3a1fbc3f708fa 0x25e4374858b10da 0x26c43ed4479908e 0x11e423e86710836) (w 0x2bd411a823b054a 0x474006805300b2 0x15e41fb837706ba 0x2fc18d43198632)) (q (w 0x187c1ae83770632 0x7743d540db81b6 0x1ebc3d988e70f6a 0x1ed427f87aa83bb) (w 0x7760ee87ac8633 0x26c02f80351439 0x1840ee84ad0102 0x140c699816702c2))) (q (q (w 0x3446f87a502aa 0x1d6c3d541dd81b6 0xd763d787b30f72 0x2b0c1ad836b1221) (w 0x3ac064846d06ba 0x34cc0b088df0f5a 0x36c0aa857903ba 0x247c17c84f683bb)) (q (w 0xd763d787b90f52 0x77646f81dd0c4a 0xdde2818bb502cd 0xddc5e88999056d) (w 0x12b4040809f1016 0x5540068bf900c2 0x3cc0b0850302ce 0x35ec1ae43f79a66))))) (q (q (q (q (w 0x15e446f81dd07ee 0x4c44fe41dd81b6 0x237c1ae83f782c2 0x215a0eec0db03ba) (w 0x2ac4be8889059e 0x76c4a2859b0cd6 0x8f4659441b85f2 0xf6432b8719032e)) (q (w 0x1ed441387ab0672 0x17bc2f683ab0836 0x2f2417c84f70c6a 0x1d5c45a88470e8a) (w 0x11b401e86390d0e 0xa843d687a90f5e 0x140c0b385c30b5a 0x106e3d98d330206))) (q (q (w 0xde41f689a30d3d 0x11e626489950966 0x76c4a2859b0cd9 0x4942f786ed05f2) (w 0xbe423c84f70c6a 0x211c3a285c31792 0x1d5437086390d0e 0x3cc3d487af007a)) (q (w 0x15e4150800d0836 0x1ecc28181671a66 0x12da23cc0db0837 0xf2c0028379024e) (w 0x1ea407387ab0cb2 0xcdc19f83390f5e 0x1eb423684490896 0x32406283ed081e)))) (q (q (q (w 0x11e4052828301d6 0x1d5c3aa88b50dc2 0x5843d981030c42 0xa8446f87a51a66) (w 0x106a19fc1dd01b6 0x44220dc0db07ee 0x2e405982b71aee 0x237c3d2841b017e)) (q (w 0x5540ee833f1a66 0x2acc3d540b381b6 0x182a0eec3370672 0x89429c83230b8a) (w 0x112432b8011032e 0xf423681dd089e 0x65c62287ac832f 0x1cd445a86ff0d0e))) (q (q (w 0x1ea464a87570c72 0x3431389990f72 0x40c28181670542 0x237c3d287b31a66) (w 0x2f4a0cbc0db0166 0x1cd448f86070d1a 0x11b43d487a5192a 0x1a7c1c584c083bb)) (q (w 0x1034463883f0986 0x77417c87ad09e2 0x3ac31387b90f52 0x237c3d98d33032e) (w 0x2cc30f80db0166 0x36c0598161114e 0x65e2908c3a8167 0x95c0b081551055)))))))))) (q (q (q (q (w 0x320eec50302ce 0xd7219fcd3311e6 0x2cc0ee833f054a 0x3ac434857901b6) (w 0x36c69981dd001a 0x31820eec5790166 0x95c41540bf817e 0x59c0b0833f06bb)) (q (w 0x36c0aa80b30a06 0xbe4435433f8af2 0x1d1439a8257123e 0x59c3d487b9192a) (w 0xcfc2bc80b30a06 0x231c5fb433f81b6 0xd74006833f08ca 0x554281816702c2))) (q (q (w 0x36c05981dd0af2 0x104414180c4867f 0x3407580c9067e 0x2cc0aa857906ba) (w 0x58428181671a66 0x58445380db03ba 0x1eec059c0db03ba 0x776232845e81b7)) (q (w 0x188c15c801f1659 0x14ba19fc0070c4e 0x6a419f441b90fe 0x112e1c5895c867f) (w 0x11e65de85970e19 0x279c4ae8c3f135d 0x14bc56c804b0276 0x11f609d861f0c46)))) (q (q (q (w 0x1184200834d129d 0x11f407b848b08be 0x12ce452847d8096 0xd44283ca330f5d) (w 0x12cc07b848b08c2 0x1b9a23ec04b08fa 0x11e2259c9af15d2 0x12cc3db82430a96)) (q (w 0x1eec09d87b30a42 0x2b643da87b908fa 0x1ea430f86230a5e 0xcfc61087a50276) (w 0x10f4220807088f3 0x11063138478887b 0x11e60d4808b1659 0x26b4230840114a1))) (q (w 0x1eda200c04b12b2 0x123423289b50e72 0x1eec02585130096 0x21dc3d287b308fa) (w 0x3dc025840109c6 0x4b38882 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(13,59485062437019035034756677438475403335),(14,109412682498185),(24,65289410570967669760229511),(27,596752388752150814567853006993),(37,1835103),(56,35063091988392191936053318),(57,995390085313699978),(59,113259361722383),(75,71334740848004539675189385),(76,616559730283776518244101374091),(89,74961887142613322434355294),(94,972895730905170071),(95,12282192019),(99,238048227229728),(107,604178819176496170611382616210),(109,9150620989088540139614),(126,117659959230615),(127,12618009843415447429145),(148,2139948428184489377798),(156,119859250954395),(157,14362984543),(160,75264561576132710451806408),(163,121508719665298),(171,85772108693537),(175,8117553796213210955915),(176,10469777441),(178,837753100084658209),(179,15033565217),(186,67706339836960047029641352),(190,2312459644814519774913872125100079),(191,2434171436620659544996268604776480),(192,222104838832168),(199,31131758528153741401669642),(200,13208413748962376736809),(203,109412029908202684592807978),(206,6126015639875800311292665824362536),(208,6899893028269067485329),(227,74962330121229603585056975),(231,8560081976655523029137),(238,118211594076249),(239,13651113095330338922551),(241,777516413555760094553181634604),(242,32038674276311596202786826),(260,103915594293390),(261,1053944578862850186),(266,544750745893543643508466991252),(268,1067448230181216398),(303,1080963428250878096),(305,1414162722278776874),(313,36272091640008663909163026),(318,9003105606938620502163),(325,69521130730605173787492486),(332,8523413693780991525008),(338,63),(344,1085495065290563751),(361,118479157797546218477649944),(364,7505387856700126030729720984199195),(365,1414163272303001642),(366,1414163272303001626),(367,1414163272302936090),(368,1414162721943142426),(391,544987235649716256),(393,34760122461037210118594582),(394,74962293200719305290121384),(396,12766200854575686836250),(397,118209782366355),(406,220457719136328),(413,108203104088588605979025455),(415,120408805597319),(417,6937391252185562137352696987500616),(427,8523413693231168536710),(430,8892118861434261217419),(442,1049431081818857606),(443,1085466478121852961),(445,27506161805062804009533446),(448,1121520016703504534),(451,16107962512),(452,32039633624114613744893962),(461,130305953980587),(466,1630361895557636173),(475,131956429406352),(487,113813011087375),(495,7140022264638931450027755482890272),(507,842258351462817825),(510,34458149440711615975153682),(511,6937420966373282454330931436748870),(512,8080642290364921733215),(522,65894427117316265315844242),(525,1089995919091949766),(528,6368958884011645846577117779017768),(533,1035937327380496551),(536,66498926925102680015872140),(538,465519862336850895076083253388),(539,74054823978158554413744268),(540,136904768684149),(542,287236849568908836341021352023),(544,986405978420338783),(545,36574249222369283047620663),(547,91282791774431630768521230),(549,9187491979034602627275),(558,74962293200719308041846987),(572,70729798237272470224715911),(574,136901479686239),(576,36271058496239748084465688),(578,1103514961828012178),(587,123709622419609),(588,9187437903399454187670),(592,136904701452441),(598,13892935819),(601,8855473103703685259359),(606,132506990272685),(618,1837521980522823709),(620,1116992769454735392),(621,1670901989926207548),(627,66196547657538609962229900),(629,123709890822301),(632,4464630031478080127036),(633,968386083359498375),(635,522470889196339260),(636,12618090910408166268998),(637,136905439903924),(638,124829228345221518832894039),(639,12765628834750780792858),(640,132506654736553),(642,972895730300936330),(643,14631419999),(651,1121520017038999712),(659,4206335084795594637352),(681,118211594018951),(685,36271648864101102483046444),(698,9150666051479267508390),(700,9150666050926625431646),(710,16242204843),(720,33853944816841031007174696),(729,36574175430889938539184160),(740,940939013525358918276846411805),(746,134702658117778),(748,134704335896755),(750,133604824244374),(767,10201538617),(776,108208048433055081740124230),(779,299616552599090953313529299026),(781,1121530462131003561),(796,28991799358),(797,213856219643910),(798,120410415939723),(799,216055242899462),(800,100615582834826),(801,213308745809960),(802,222652312666118),(803,224853617901608),(804,91277847263391892178780174),(805,3449143),(806,36574175493948579256852512),(807,232760536037143348928926007322),(808,3547451),(809,15237533085669964701778),(813,3318039),(814,3186971),(815,13872496536165609562167),(816,155582103371782),(817,3318043),(819,3318049),(820,216057524879400),(821,423371354281426970),(823,129206509478086),(824,118209782145048),(825,162181455118376),(828,3579078226248215167008),(831,2213825487468602064910),(832,32644945066125572801159182),(833,73148055835457595490033799),(834,3468267134875634810894),(835,3547439),(836,3186995),(839,3350835),(840,3383607),(841,98416425255046),(842,1013423729370775712),(843,3547447),(844,8043708243427744768027),(845,3383611),(846,3416379),(847,8486470663288824971398),(849,1711434386572542012),(855,2892097),(856,3547457),(857,3187015),(858,3099395317538511470598),(859,218258695880776),(861,222656742391880),(862,68010231737543660301041803),(863,224306009833544),(864,7896138818633998917771),(865,224857711607857),(866,9187564044322335940742),(867,69521315270132641979064454),(868,3481935),(869,3514703),(870,186372858675272),(871,1824024375511933004),(872,8892109854235006476430),(873,8080516174183870578843),(874,284755528881373903497283764246),(875,126457662332999),(876,3514711),(878,1121528812594921645),(879,3383643),(880,3416411),(881,3514715),(883,9150670556728431042760),(886,1990762),(887,3514721),(888,423371354281492506),(890,9150670556728431050952),(893,3383655),(895,3449191),(896,3481959),(897,9187568539678377894089),(900,36271907132035531643879464),(903,16175136817),(905,3481963),(907,1085494518957547718),(908,33853944816845430664527916),(909,1414180314733232157),(911,9187451388356523950128),(912,36574175489444981777039408),(913,121510666248348),(914,50179614501320403205255507223513284614),(915,121510196502728),(916,127005875363990),(917,3449203),(918,933994),(919,36272091640020210794725428),(921,1117025214175707245),(925,1040449725315760270),(926,11437499272096421175318),(928,5792966772361025167496),(929,123705326968925),(931,3357663246472329019406),(932,522476936711864382),(936,423372453860212768),(937,3383667),(938,27918057534),(939,28186492990),(940,28454928446),(941,34760417753075723381891134),(942,11806195462790361382941),(946,131953073455153),(949,123159933321309),(952,1053921485226066017),(953,1013429776415981724),(960,8265118744350733107257),(965,136349642858551),(967,1116992773615460380),(972,1532010),(975,4868288383326301690490391341236286),(992,136349643120727),(993,1711429987989159996),(994,3383659),(998,968391031765778567),(1004,1085468127255666827),(1017,15704399981),(1023,1085468127255675049),(1025,111829881547431942942285874),(1038,56825306493165181198278796),(1043,129206508986507),(1044,119857236893723),(1046,257522660594037597616292093966),(1047,9150621011627119288416),(1048,3449209),(1049,423372453054775325),(1051,113813010899089),(1052,3088705),(1053,118761685901447),(1054,11806425166162566578193),(1055,119311441690777),(1056,3383599),(1057,1085494518957400233),(1058,13872496542763753201752),(1059,27716730942),(1060,1117021357562339383),(1061,4464634535077439062072),(1063,36574286196931022469922886),(1064,16107307105),(1066,34760565381074805980643366),(1067,4464580491881910616120),(1068,36574286196931022201487422),(1069,1855549574715605048),(1070,968389932254576791),(1071,13892149319),(1072,127008023109834),(1073,9150666051479267770566),(1074,16174678125),(1075,113813078196363),(1078,13892804747),(1079,129206509478030),(1080,1278013),(1081,1058448728514674830),(1082,91277699689437103546294314),(1083,100617059221639),(1084,100617059246215),(1085,113812742398087),(1086,28723363902),(1088,12483739711),(1089,968387731553378443),(1090,11142315338119512449038),(1091,11142671185715952746510),(1092,34456378341592113233592338),(1093,1396182408629731366),(1094,23287545918),(1095,113813212414091),(1096,175925820325936),(1097,2629947),(1098,1044962122311065775),(1099,136904768675993),(1100,123708548317337),(1102,136904298463385),(1103,3121523),(1104,1441184870067208224),(1105,3121473),(1106,14631485535),(1107,120407060603014),(1108,240188780772735502628699062304),(1109,102814874558598),(1110,100617462005907),(1111,3481903),(1112,36574249190830341827788832),(1113,8523413684433464967302),(1114,3449175),(1115,3800452647788931833870),(1116,3416445),(1117,136905573982361),(1118,1117015865104793657),(1119,213310893555784),(1120,75264524642109965081100456),(1121,7969714102104837243027),(1122,240188780772721977534689181728),(1124,34760011924705551143452694),(1125,127008023109774),(1126,119854485659731),(1127,12550070355),(1128,554663635456612089288302166160),(1129,103916131229862),(1130,3948017612972844769342),(1131,113813211955339),(1132,1040432130981970062),(1133,132505983885488),(1134,128653330300989),(1136,132502896615590),(1137,13208413754460270542886),(1138,128650578813027),(1139,133056611278947),(1140,8634085096041432768608),(1141,66196252509633430609363084),(1142,932347939015483531),(1143,972895731307430035),(1144,118211795427475),(1146,132506252083360),(1147,3481969),(1148,36574249303445074409619530),(1149,127007485706375),(1150,16174678121),(1151,7969808675497787416712),(1152,423369154452783121),(1154,118211392684167),(1155,981863891188064346),(1156,4280058990355221512224),(1157,1630427866859126826),(1158,1040455773166624934),(1159,32644945066126123295170586),(1161,36574175471425635465281592),(1162,113809588076679),(1163,4464634542775094444088),(1164,17833685210871661313736710),(1165,1918659564040838266886),(1166,32340684347767820887670790),(1167,16643956851),(1168,3416435),(1169,599232499111764944048062873734),(1170,8486484121854260568154),(1171,1049465171377447046),(1172,113810661818503),(1173,1666398390298755122),(1174,1053944579265749130),(1175,968382784086392978),(1176,13208332681418425950255),(1177,3121467),(1178,1058466322848465038),(1179,13872496541113814548536),(1180,13651113095330943262802),(1181,118211393175753),(1182,96218677321870),(1183,11585073225236054728730),(1184,8265123242997524987979),(1185,3416427),(1186,3948026603128125538351),(1187,13208990271837423026246),(1188,131951059410991),(1189,8302003222551797006486),(1190,1013428127551529110),(1192,1013431426891849928),(1193,118211594215559),(1194,121510599164104),(1195,1117025214578606280),(1196,123709622509772),(1197,968389382498336903),(1198,136904298930380),(1199,1670901989993283640),(1200,136904768397491),(1201,123709890977992),(1202,1914089222441615402),(1203,111829918476942290041921591),(1204,136904298913952),(1205,5050919226832315711663304863244487),(1206,614088989948012807706387939480),(1207,119310837670039),(1208,8154384215269987958920),(1209,100617461899411),(1210,127005875388591),(1211,4464630031477811691576),(1212,3579091739248066805792),(1213,3468402267056396288026),(1214,36573880323514957748928556),(1215,436899197137535038),(1216,1441185969377378333),(1217,130307833176236),(1218,73752592532275843088703636),(1219,1630365194696540234),(1220,136905372786864),(1221,16174096433),(1222,931027632500050764523706253337),(1223,132506856521949),(1224,129206845071506),(1225,1040449725517127830),(1227,29319845736440270149648410),(1229,3579091737047298474013),(1230,100616656593031),(1232,5903647236803349586055),(1234,123709554892945),(1235,15101239456),(1236,423370803921633306),(1237,3468267139824309649430),(1239,13893189767),(1240,51681006321696),(1241,932356183674699911),(1242,15101296673),(1243,15101296729),(1244,8486475169637500305608),(1245,118211594469465),(1247,1035945575932575944),(1248,136905574064343),(1249,136904298954967),(1250,1035928531555958952),(1251,130307229155533),(1252,13208413754460270772294),(1253,14161469587),(1254,8560329705974331457736),(1255,1040455772629491847),(1256,1121530463808970968),(1257,1058472370632253645),(1258,8671005660219757420744),(1259,9187568551774012203175),(1260,100617260572807),(1261,136905573965977),(1262,1878064824006098994),(1263,8634058113479888216111),(1264,136905372827879),(1265,123709555384477),(1267,1035948325181448397),(1268,8634116677871190270156),(1269,1053962173465329862),(1270,132506856521932),(1271,27448025128),(1272,13892698187),(1273,32644945156215159615086621),(1274,9187573055923462799573),(1275,119861331779735),(1276,123708816728209),(1277,1121528812594897041),(1279,72846488039968136269070368),(1280,62480003920856322486735383322157309974),(1281,264944558653512676857186967592),(1282,1121528814071767261),(1283,118209782145162),(1284,1094492920239800467),(1285,1040449725516931207),(1286,522469239996006460),(1287,11437499272096421175334),(1288,1950092727538876448),(1289,224858248552505),(1290,1711500355726442545),(1291,4280068013498871275549),(1292,1032477055856009047308482863186),(1293,8486466158039527440518),(1295,579425459663930110101102878920),(1296,36573585135081778856820761),(1297,792729753094414482),(1298,129206979223647),(1299,33853797224871843798024232),(1300,85768014356507),(1301,4169455099202062680104),(1302,36574286084318489179586585),(1304,1711504762094714940),(1306,13208386729564038815782),(1308,14020070494803673833564),(1309,8929206035155875692742),(1310,3468267135425726201894),(1311,132506990485703),(1312,972895730301067417),(1313,7564079388915934544008),(1314,198465338834984),(1316,1085463728873414798),(1317,129207314800782),(1318,65289927314005407328051336),(1319,127008761258150),(1321,1855517135095595040),(1322,118207768879242),(1323,63475173277808086433841299),(1324,100615717044371),(1325,3431472739662302363654),(1326,1441218408795824169),(1329,940931148387079202435282485308),(1330,1013430876867133593),(1331,8929264583050610270409),(1332,123709823836361),(1333,132506856513737),(1334,118761684885527),(1335,133603213631654),(1336,121510733349021),(1337,32038452888361113923944458),(1338,28454928443),(1339,16711065689),(1340,9187564045425740407009),(1341,1121528814004502732),(1342,136903762043084),(1343,1121523315976560841),(1344,8560329705974532849870),(1345,136903761952921),(1346,136905372786904),(1347,136905372664009),(1348,1441185969578901536),(1349,9187518998982964994201),(1350,175925820260384),(1351,17531343052985563827470346),(1352,4280162592940142247998),(1353,108205613039446760975294534),(1354,11806425148020893278240),(1355,1612416766616059942),(1356,134706416484541),(1357,7969754636150751019153),(1358,15101263965),(1359,1121520016703463627),(1360,977399330801049742),(1361,3579091737047298605085),(1362,824254950485901447),(1363,136905506881717),(1364,118211594469399),(1365,93694038682141518159069203),(1366,1044962122311327951),(1367,1035947225669820618),(1368,136903694917813),(1370,127008090284239),(1371,1666395090622799925),(1372,8929206035155875651785),(1373,64383048328715367900954771),(1374,1612398074985767010),(1375,121510599155912),(1376,8855486620551492485288),(1377,74962293200719308108980422),(1378,132506856521931),(1379,1121528813870309583),(1380,1121528814071611596),(1381,1117015867454570701),(1382,1053962174002225353),(1383,133606837706953),(1384,113647919428373141538111544),(1385,9150634525731381903510),(1386,1612345298024734790),(1387,13355924648406880313355),(1388,1040455772629557383),(1389,1044962121035997319),(1390,1089990971155439762),(1391,1040450275608486035),(1392,1040449725315375251),(1393,9150666051479267909830),(1394,136904701575337),(1395,100067437764751),(1396,113812943519879),(1397,12618090910408166268950),(1398,128106460790951),(1399,8966090515553747280019),(1400,1040453024655990985),(1401,14020070494802197045277),(1404,1085495068377907400),(1405,1121528813870399686),(1406,134706416558269),(1407,134706416525492),(1408,1819518574713471015),(1409,136904768463029),(1410,4464639049123836264488),(1411,111611974123661),(1412,4169401056006534234161),(1413,931005871208383140415272714336),(1414,1089998115900416169),(1415,972895730904776839),(1416,136351656902713),(1417,53332421574688),(1418,1441218405373222944),(1419,14020966698481713848352),(1420,213308745850927),(1421,123709555277981),(1422,1441184319908610073),(1423,222104838873135),(1424,1058459725644292241),(1425,113812741644303),(1426,127008760782983),(1427,96217066512527),(1428,1085463729074946190),(1429,8486322025257252274310),(1430,8633913992245169733770),(1431,1044962122311000233),(1432,36574249190830341760483353),(1433,123705595469969),(1434,8117409665079062012051),(1435,8117414157133615882380),(1436,1049465169229701254),(1437,932325396946477190),(1438,113809252556943),(1439,1040428282691272873),(1440,544755278406032920444406988938),(1441,11585037213481465929757),(1442,1040448076048335047),(1443,1693419988063158328),(1444,93469629595694),(1445,1441184319505956881),(1447,1085496166949920910),(1448,1794162),(1449,1121528813870399654),(1450,842273747645841542),(1451,968387732895309959),(1452,1035947225669755014),(1453,13651113095330943262770),(1454,136905372827849),(1455,136903761969247),(1456,7563957791726800871560),(1457,15034073201),(1458,12986944728738331623453),(1459,16107962574),(1460,16107815009),(1461,51681006338090),(1462,17531121683048928624328710),(1463,56826413423925238221193362),(1464,136355885498585),(1465,9664602191),(1466,4543799557155107736773363735101585),(1467,299616551934922590019721297952),(1468,1094503917571063974),(1469,127008760193063),(1470,6862977020473640075402),(1471,1080987068354658362),(1472,1094490720210043030),(1473,4464639043075850993704),(1474,123709488201888),(1475,73450730012249808406995078),(1476,968374537145409671),(1477,981897978128900186),(1481,7416311777693990502540),(1483,56826413423925238221193367),(1484,8486321992267675230262),(1485,842269348727054478),(1486,1040455770549117063),(1487,16107659373),(1488,127558852501670),(1489,127005875372207),(1490,1085466478122492072),(1491,132503232192687),(1492,1062978720112394410),(1493,1121530463741853863),(1494,15101263905),(1495,824256600223375531),(1496,13577348635934797389872),(1497,13577348635934797389871),(1499,65289410570967669760229521),(1500,179773641162792),(1501,1121528814205984944),(1503,136905372336297),(1504,132506721837225),(1505,119853948723275),(1506,916150591401302634678472015922),(1507,4908912642396202648349303235002568),(1508,14630527069),(1509,1121523315976298665),(1510,981896331680506002),(1511,75264118786714899765182671),(1514,579425459774628592790361669766),(1515,74962293200719306162569384),(1517,134702456807590),(1518,16107815056),(1519,968374535333167238),(1520,118209782341767),(1521,8302021236950171861131),(1522,8597218685024632193230),(1523,6936696433977169379421),(1524,222657614946376),(1526,96768768655499),(1527,16106922063),(1528,1089973376687440038),(1530,118760544583766),(1531,117655865139289),(1532,599232500292500697545736077446),(1534,1013430323420274833),(1535,1925234),(1536,36272091640024608841080881),(1537,8597218683924583137414),(1538,8634058125027780444298),(1539,136903627784393),(1540,123709756276893),(1541,1013431422931935385),(1542,7969808679346547925128),(1543,1013431426891849943),(1544,1085496714558021774),(1545,927827294809759772),(1546,8744810635517526139046),(1547,130305752514731),(1548,933978),(1549,8597218683924583628934),(1550,98967926202513),(1552,12282093703),(1553,224306882388040),(1554,579425459663930110096941596806),(1556,100616455266439),(1557,9187577558970112794774),(1558,1013429226794713248),(1559,932341339932188806),(1560,113811198722191),(1561,1121523862846480534),(1562,11142887365099632590862),(1563,9150639029324163661929),(1565,13355924648408021327914),(1566,1532018),(1567,123709756735691),(1568,1013430327178813638),(1569,16242204859),(1570,118209782366361),(1571,1085491220020011184),(1572,38884584388056541272163294952773828742),(1573,74962256293718160435437736),(1574,842273747646120104),(1576,18438258805648117498970122),(1577,75264118786715449655214287),(1578,837770148085809267),(1579,108203325485551235583762502),(1580,616568195199875894981376540872),(1581,5050926655077383331689635646202056),(1582,71335294362919492103053487),(1583,13872496542763753201720),(1585,15053088161831360036940),(1586,1711429987989159965),(1587,846779546565165203),(1588,10847144907794660253719),(1589,109413689245831),(1591,940945655496914586780666634288),(1592,1925178),(1594,50180425800181033961131493015947657256),(1596,120410415964299),(1597,136905574195431),(1598,6936818042713054306451),(1599,127007485730951),(1600,10403111055),(1601,1990714),(1602,15033032721),(1603,995413729243398294),(1604,14765719648),(1605,1058442681200550027),(1606,7932924208295196156042),(1607,1914089222441812010),(1608,932341891634380939),(1609,1103498469489172659),(1610,27716730939),(1611,136905574064281),(1612,7708172336237054321208571025776666),(1613,14020538893903931990076),(1614,132506654941360),(1615,1049465169229701263),(1616,136905372541104),(1617,4243174508307478405146),(1618,508958438899179552),(1619,891425031574052344718489354278),(1620,1121528814138876109),(1621,136904298823840),(1622,1711431636585504828),(1623,136904298946720),(1624,136904298463389),(1625,91276187042908412123127846),(1626,132505983983792),(1627,8634004018602950934590),(1628,3579087224650907131951),(1629,132506990272657),(1631,8633913992795529773222),(1632,7969952794534623781014),(1633,5903665252851260743769),(1634,34760565381074806249078826),(1635,7261399777570449922909246547361830),(1636,136904298438801),(1637,1089973376687399081),(1638,123709823328401),(1639,13651135613328006242354),(1640,103916399558813),(1641,129199126544416),(1642,1116989472665108589),(1643,7707543455744962084371681186816047),(1644,96768164479022),(1645,2213820981119524413454),(1646,113260167282749),(1647,108202661326189092844003375),(1648,136905372278929),(1649,1121528813869981841),(1650,1121528813870096557),(1651,932341341542989959),(1652,73752481730196617297141913),(1653,1121523314097201318),(1654,1103503417291497651),(1655,9187577550176570228888),(1656,1053962173868007622),(1657,788225053955334286),(1658,842269349196734606),(1659,83568722632727),(1660,824254950418817166),(1661,4169387533112218869792),(1662,12618469225971206258775),(1663,74054676251068184176828552),(1667,12282150951),(1668,91280651564809512573853710),(1670,6383294111765278867592),(1671,7637672708777528352904),(1672,6309507128873035325576),(1673,436900295977967656),(1674,119859250946183),(1675,66498483964537087903039633),(1676,4787193425973100968219013121548428),(1677,6678442016945168629896),(1678,1094492919233421465),(1679,224306882388047),(1680,4464621024276342235168),(1681,9187451442787652133043),(1682,111829881506892948957519927),(1683,720655664367935503),(1684,1053962166686457949),(1685,1121529914053157045),(1686,1824007880823758854),(1687,12618550336945597931607),(1688,8855491099955487432747),(1689,10201341985),(1692,66800715464475091397607563),(1693,129756197945441),(1694,1121523315305406631),(1695,72846414748459278966317232),(1699,1094493471136735385),(1700,130304208887976),(1701,4280153590688689913918),(1702,1040455771018895529),(1703,986402131471908998),(1704,8855401009271242760281),(1705,7896044216647773003834),(1706,8855504637145870639246),(1709,11585046203638290464813),(1710,9039918024793645310131),(1711,136905372786737),(1712,9150598488137263218840),(1713,6937153602757642903437406078885910),(1714,614091105900292554434501009580),(1716,74962256293718160435380270),(1717,127005875372078),(1718,129206509232267),(1719,517290344560671890502310452308502714417192),(1721,133605092679827),(1722,6494033124652764766344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed43d289490e41 0x247c5ad456d8f6e 0x25f22c5c7b90f6a 0x18343d485ed03a6) (w 0x210441882210c16 0xb4419586a70d56 0x8ec2d381890512 0x69456985c112ae)) (q (w 0x1eec31b82b90316 0x11941d0832f0f66 0x1ddc23e851902aa 0x10042718513091a) (w 0x1e94220804b01ee 0xc0c45844018966 0x100223ec7b90f1a 0x151a19fc33f0c4e))) (q (q (w 0xd5420584018a5e 0x110419f81af1416 0x102e452833f8c46 0x102c07b8b8112b5) (w 0x11040108aa08883 0x3dc1a8846112b6 0x244ad84190816 0x3dc19f85070f9a)) (q (w 0x10644ad433f8816 0x1a0a205c0090f9a 0x177c15b44418012 0x115c1e544b3921a) (w 0x1164433885c8b8b 0x115c447895888b3 0x141c04081728bbf 0x8e44ef87a48c07)))) (q (q (q (w 0x13d421985e1055e 0xd1458d86030d7a 0x177c22d85130a36 0x1884079804b095a) (w 0x3d400684590c3a 0x18742958507067e 0x116630f88a50f6e 0x22404082d10ad9)) (q (w 0xe3c3dd877707a2 0x252c232848b091a 0x35cc00685dd08be 0x116419f87b30c3a) (w 0x141c30f88a50096 0x23e43db44598c3e 0x17763d987b90adb 0x194a2efc5970c99))) (q (q (w 0x21144278735088a 0x1ee4473891f087a 0x10f63da87bb0a96 0x181c19b83ed1375) (w 0x1d4c41889c91272 0x14843a2874b0df6 0x180e51c84458a96 0x122c3dd85e50c2d)) (q (w 0x180a30bc04b08ca 0x227c49c46038bca 0x23dc5d946338c5e 0x2ae2326c62f0e9a) (w 0x316c4e046538912 0x10f43d646578916 0x188c22c87b30f6e 0x14c52c800c887b))))) (q (q (q (q (w 0x17141e584530982 0x25641c5866587a2 0x213a336c33f0096 0x2544336468390be) (w 0x19b621e804b0912 0x12e422d83450669 0x12c346c4e309c2 0x10f4336804b0a26)) (q (w 0x229c17e87928cdb 0xf0c1bc84c10fae 0x185c42788f907da 0x144c2f2852108ca) (w 0x165c22284c30c62 0x1ee43dd85e50c06 0x19b43d987b70f6a 0x116419f804b087a))) (q (q (w 0x12a1e1c6230c4e 0x12c4e183c318a6 0x306c30c443d8786 0x116a222c04b12ba) (w 0x12ec222848b12d6 0x10f427184e10972 0xf0c22c833f0096 0x111625c8be4887b)) (q (w 0x4ec5af86190a26 0xf0e02583c3087a 0xcfc4478bdf08c5 0x1ed221ec507114a) (w 0xfb422989390cde 0x2a4a30bc507114a 0x185c21e833708ae 0x181c39a86fb0ea6)))) (q (q (q (w 0x12c23289590bca 0x1ecc2a587b9114a 0x1edc22c804b0a26 0x1bec549443d8786) (w 0x1a542e28735066e 0x14444ac8abf0c0e 0x17942a5804b08ca 0x109c4e589908a23)) (q (w 0x1e942ca864c8c2f 0x12b41cc8d6d1752 0x185c22f80f5001a 0x180c3da85110bca) (w 0x194c19f843d0986 0x141c3db87b90096 0x11641e188a50f66 0x10f432b87ba887b))) (q (q (w 0xf0c45285070ca6 0x11721e1c4590096 0x279c4ae8aaf144a 0x249c62088a50096) (w 0x22944f3862313da 0x10f61e1804b067e 0xd144ab83b50de9 0x138c33244599586)) (q (w 0x122c24486f50dce 0x10f41e1804b067e 0x24ec19a445d8c46 0x144c27184e10976) (w 0x117621e804b08ba 0x21b4040815102e5 0x9e4006830901b2 0x146419f86210506)))))) (q (q (q (q (q (w 0x257c5ad45118096 0x98428887b90bca 0x171415a877705a2 0xec41dc87b507a2) (w 0x255c2d185a7076a 0x120c24489590f76 0x12c232848b091a 0x120e3d9843d0786)) (q (w 0x13d4288c4330c29 0x144c4c785691636 0x29340b944f58096 0xf442df80950072) (w 0x13d41998a9f138e 0x263c2b585691636 0x117419f843d08b2 0xf0c24185130a36))) (q (q (w 0x209c0b944f58096 0x117c07a80f3001a 0x18743298b1b0c2e 0x120c28d851309ea) (w 0x12c19f843d08ba 0x1b1a22ec13b087b 0x8b402f448381ea 0x248c15c8d650452)) (q (w 0x11561c88be308aa 0x4cc31b82d108f9 0x11943dd83c308aa 0xcfc241800d12b2) (w 0x12c246877702aa 0x117421e85070c3e 0x168c2d383b90c4e 0x1464244895912ae)))) (q (q (q (w 0x12c1e189c30a26 0x115621e845d0a0e 0x188c25c8be5131d 0x141c22a84e312b2) (w 0x117421e804b0786 0x10f61b683588787 0x1ea43dc8b310eed 0x119408484558c6e)) (q (w 0x105a084c7bb02aa 0x1096212845d9396 0x11520afc39702bd 0x4ec025838b092e) (w 0x1eec0aa8465114a 0x12c0b88454872f 0xe5c1e8445582aa 0x1eec22a813b011a))) (q (q (w 0x10940af872908ca 0x189c19f861f0212 0x144c452813b0786 0x1ea2046c04b0a32) (w 0x187c22e410985f2 0x2fc0064397914a 0xcfc1cb815f0982 0x144c4ae838b092a)) (q (w 0x23409d88a50096 0x13845788334811b 0x2294025808d09c6 0x32046c3c30276) (w 0x281c50440bf95be 0xa621cbc52f001a 0x24340d58d3f012a 0x19bc1cb88630a32))))) (q (q (q (q (w 0x12244ac8abf0716 0xf4c02b80bf0916 0xcfc0258861069e 0x22c214cc08d0786) (w 0x187c31387b90212 0x11943dd863705a2 0x12343bb851902aa 0xcfe046804b0a26)) (q (w 0xcd41a584b908b5 0xcfc27184e112b2 0xcfe04683c30096 0x138419a85650c31) (w 0xcfc24589c309c6 0x141c04683c30096 0x18dc516408d8532 0xcfe04687a68533))) (q (q (w 0x5542f282990eed 0x14643dd8465091a 0x4ec02589c30a26 0xe5e3dc86270f52) (w 0xf0e2a4818b0a85 0x2562212c2c5067d 0xa643bc44558716 0x162a22ec5e5011a)) (q (w 0x1e2c30587350ea6 0x179422e826b0f66 0x1ee43dd81550c46 0x12c28c86270f52) (w 0x11941cb845510c2 0x1156025848d0916 0x2343d382c50885 0x4bc189878c8887)))) (q (q (q (w 0x1e9c0af84c1001a 0x1cf20afc9af011a 0x113436d86970586 0xf2c19b815f07da) (w 0x112c24f8cf70eee 0x1e9c3dc84430f76 0x12c22a87ad0f52 0x11943138397011a)) (q (w 0x1ee20afc04b0a26 0xc4e3d687a90886 0x27a41d88ae70b7d 0xe5e430890d1196) (w 0x15f4024819518a1 0x9ac13285390c62 0xcdc2ca81910afe 0x2b0c4ab852116b6))) (q (q (w 0x1d4c45c83970f66 0x1cd439b86fb0f8a 0x12243bb82c90c16 0x12c2898465091a) (w 0xcfc28388a5011a 0x1ed43dc87bb0bca 0x17721cbc52f02be 0x1edc2f285070d06)) (q (w 0x26dc3dc87b30a42 0x22940258397038e 0x57c3da87bb0a0e 0xe344ac43978a5e) (w 0x255c2d189588887 0x144c244844310c2 0x110c41d80be889b 0x12c22ac8610732))))))) (q (q (q (q (q (q (w 0xa6441e876888bb 0x211439f86b10c4a 0x2c84025851902aa 0x256447181950f4a) (w 0x1cd416483370df6 0x110c42287770796 0x22940258465091a 0x1ecc2898507067e)) (q (w 0x12c22687b708ba 0x1eec2f28507114a 0x270c0af83970f72 0x57e0af88a50096) (w 0x33dc3d643978c3e 0x21841d889fe8887 0x256423285070c6e 0x1eec24687770592))) (q (q (w 0xe5c19f88a51386 0x1136025851902aa 0xb7431a84ab0f5d 0x1aa4130869b1172) (w 0x178c19385e10d4e 0x114c2ca829905f2 0x11342958ac312ae 0x122423285070c6e)) (q (w 0x1eec24687770592 0x55419f88a51386 0x18843d4804b0a32 0x280214cc39702be) (w 0x1c4406e86971062 0x176c4c389930e2a 0xd3c57183790a3e 0x1136232863710c2)))) (q (q (q (w 0x3054119820b0775 0x62c0ca87a51106 0x2341e5833711c6 0x103c55482aa8417) (w 0x8cc1e4800d0316 0x76c3d282350116 0xde41c7858103a2 0x1a5c37d87c50416)) (q (w 0x1c8439f87350476 0x165c22687b3126e 0x18843d482990f6e 0x1ed40af85070c6e) (w 0x1ddc164895908ca 0x12c4e187bb091a 0x82e1cb833f114a 0x21844f4838f017d))) (q (q (w 0x12c10585128533 0x82c30e815e8417 0x21841cc80be82bf 0x18cc3d940bf9076) (w 0xfb42f185650b2e 0x301c30a86190f6e 0x130c21287bb150e 0x1822105c7b902be)) (q (w 0x1a5c41882ab0786 0x28e406e874f0e96 0x29ac1a587b708c2 0xcfc0af84c30c6e) (w 0x27b21cbc5e50f6a 0x57c271895917ca 0x1cd456843c38096 0xf0c1f689390ea6))))) (q (q (q (q (w 0x138c26186030f6e 0x1ecc0af804b0bca 0x138419a83970f6a 0x12c0af84e312b2) (w 0x18642b28444872f 0x14bc3dc83970f76 0x138419a87b50416 0x57c02584e312b2)) (q (w 0x303c0af420b8c46 0x57c105868d0096 0xc4a105c61f0096 0x2b02189c20b0c4e) (w 0x1594543856f0976 0xc4c3dd895d0c32 0x57c27084e3066a 0x187c105804b0276))) (q (q (w 0x21841d789e88277 0x141c452815f08b2 0x180c3d9420b8276 0x14bc10587b7038e) (w 0x1ee43dd84c30f6a 0x4ec0af88a50a0e 0xed443089568627 0x1cf46384397875e)) (q (w 0x18bc3a783c38d2e 0x10944ab80dd0b2a 0x256421380bf190e 0x22942618397066a) (w 0x12c0af85e5067e 0xe5e09d85070f76 0x1cfc328882905c1 0xb8609d8465108a)))) (q (q (q (w 0x1d4c1548a6d1255 0x182439f87350d2e 0x74413582e1084a 0x13b43128ba90f52) (w 0x229431b83af076a 0x12c0af85e5067e 0x4ec3db87b30a96 0x18241e1873e85c3)) (q (w 0x321c06e833f084a 0x152c1708335084e 0x57c2f2845d0f66 0xc4c1cb87b70f76) (w 0x12c45285070ca6 0x1f0a170c13b0f72 0x188445c87a905f2 0xb243d989370e6e))) (q (q (w 0x123455f877710c2 0xcfc28384c308ca 0x1ed445282e10f76 0x12c0af820b0f6e) (w 0x177c3d242c98276 0xc4e21281550f6a 0x103c62486930bc1 0x2341898883001a)) (q (w 0x109448b85e30a56 0xb8414c87b30a96 0x1ed42cb88a50a0e 0x1eec025820b0f6e) (w 0x20ec0af84c30276 0x4ec45285070592 0x2b3402582c90a36 0x82e09d8507114a)))))) (q (q (q (q (q (w 0x82e105861d05c1 0x2241158c7d0019 0xa8c3d482250f4a 0x248422f8b5b04d6) (w 0xfb403a823b0d0e 0xf442df87050dfa 0xed414b853300e2 0xcd42fd8337075e)) (q (w 0x178c57e84331476 0x20ec19f86370c2a 0x15243dc85210a0e 0x2294105848b0c32) (w 0x1c6025815f0276 0xcd403a83b5088d 0x117c393842707a2 0x1a1c34b82ab01ba))) (q (q (w 0x18dc0ca85350e0a 0x122c19f850702be 0x4ec452804b0416 0x5cc07688fe8593) (w 0x16fc0c482570072 0x23844418983001a 0x2c6c0af851b011a 0x82c24585071076)) (q (w 0x1e9409d88a50096 0x15ac03882c905c3 0x1ed43d987b90a42 0xa6430c8b390a92) (w 0x82c025848b1076 0x23409d88a50a0e 0xb2662c861480e3 0x20ec14c815f00e2)))) (q (q (q (w 0x141c105804b0916 0x20b2038c13b114a 0x1d411d82e10c6e 0xf2c1e885bf066e) (w 0x1ecc19f83af076a 0x263c59c85490ad6 0x122c41d829902be 0x2294283820b0096)) (q (w 0x57a170c08d0276 0x12c105848b0a22 0x892189c13b114a 0xcfc31b81950486) (w 0x3b40b9433f8f6e 0x224006840f08be 0x1a1c19f87a5106e 0x165c2f1862f0e9e))) (q (q (w 0xf443db861500ea 0xc4c19a83af05c2 0x20ec14c87b300e2 0x2c6c28d85070986) (w 0x57c452820b0916 0x1c609d87b50096 0x18942c984ad03e9 0xcd40c383af076a)) (q (w 0x14b430a84330bf6 0x122c2838071017e 0x57c09d88a50416 0x31742df41f58096) (w 0xcd214cc3af076a 0x57c0fa82990a22 0x122c2838071017e 0x4ec452804b0416))))) (q (q (q (q (w 0x5020fac0710c3a 0x7d430a84330c3a 0x141c0af8071017e 0x82c09d88a50916) (w 0x5b439140718096 0x2fc41d80f8817f 0x1c455c8aef129a 0x141c0af808d0a36)) (q (w 0x2294025820b0916 0x157c540404b8276 0x2360e18bbe80e3 0x2fe460855f0a82) (w 0x211a09dc1ef1655 0x223427f415f8096 0x1a6c353832683eb 0x12c26c420b85be))) (q (q (w 0x8c00f84608533 0x1edc2cb89f28047 0x1ebc3d587b50f1a 0xbe414c42e18096) (w 0x1ed451481f48533 0xc3430e87af0f56 0x18843d484c30096 0xcfe5b987b68627)) (q (w 0x1eba1cbc16f17b9 0xf261f683c3996e 0x263c275836d08b6 0xc4c1cb830d0986) (w 0x18843d4851b0c3a 0xe5e17c8a208627 0x1a9c3a28a151121 0x8ec4d8442585f2)))) (q (q (q (w 0x109c27783b50b7e 0x263c14c8a0517ca 0x1dda222c04b02ce 0xc343d887bb072e) (w 0x111e6a383978096 0x1e943d7817f0f61 0x109c36e82510476 0x15ac5538be50312)) (q (w 0x111422385fd140a 0x16b42e184c302ce 0x5fe30e8313131e 0x1eec42382c50849) (w 0x1096025830d0f4e 0x109450283c917c9 0xc3430e84c3131e 0x62421389fa8793))) (q (q (w 0x28142b58aa717ca 0x263c6a384c3072e 0xf240bf83130c3a 0xe5e1868a8882ff) (w 0x1ea4189817f16cd 0x22e464c417f8c42 0xe5c35386a90dbe 0x13ac16886990416)) (q (w 0x122417c87f70efa 0x1fc43f5848b091a 0x12c18684c30fda 0xc4e02589b08417) (w 0x1b94358823b1519 0x1ebc3da8a2909fe 0x130c2448cb509d6 0x18740bf820b0f62)))))))) (q (q (q (q (q (q (q (w 0x122427582e08417 0x1ec40bf861d05c3 0x5643c9420b8416 0x123424484eb0efa) (w 0x28a432743c98fda 0xbe43d7804b06fe 0x95c3d287b503b6 0x122465a84eb02ae)) (q (w 0xf243d884c3091a 0x55c17087b082af 0x55e0bf861d0416 0x12c28780c70de5) (w 0xddc68e8424818f 0x8ec0638d330926 0x5fc2618cb508ca 0x31e0ab8b6902ae))) (q (q (w 0x1ea20abc3dd0fb9 0xc4a063c621018e 0x1a120bfc5bf0476 0x204a105c04b032a) (w 0x7d602587ed03ea 0x1eda170c04b1929 0x1d1465643778fe6 0xd361a684f28793)) (q (w 0x8da212c1610f61 0x95c64e444584ae 0x3240768112888f 0x11364e487b28227) (w 0x1d42229cb110655 0xc0c3d144598096 0x1ddc0ac878c88bb 0x120e246851a88fb)))) (q (q (q (w 0x2832244c3111529 0x55c3f144ab8096 0x68c67541578fae 0xd540d6854689b3) (w 0x13860f7800c86ab 0x109e213842d1371 0x138e40d81950fa5 0xc3a27ac04b0ead)) (q (w 0x5743b1430f8096 0x12c4bd415d8f1a 0x14465e187b48a0f 0x2f1a2a1c9f70569) (w 0x162e06389b9084e 0x171657989330e35 0xaea2edc04b16ed 0x12c22445dd991a))) (q (q (w 0x143e025850e8893 0x12c225ac04b0969 0x12c22744b18096 0x11460258450889f) (w 0xf1a25bc04b096d 0x12c41943c78096 0x180e02589788bbf 0x25da30bc04b1189)) (q (w 0x12c4d546338096 0x19360258a168c6f 0x18e2327c04b1095 0x12c3aa46398096) (w 0x195e025887c8ca7 0x26a2332c04b0eb1 0x12c1ff466d8096 0x172602585c887ff))))) (q (q (q (q (w 0x2daa1a1c04b0685 0x12c55146838096 0x1a3602588548d0b 0x216234cc04b1521) (w 0x12c3a446a18096 0x13c602584f08d4b 0x29d2355c04b0de1 0x12c64c46b98096)) (q (w 0x1b1e02589448d7b 0x331236dc04b1949 0x12c51e46df8096 0x1bc602588b68dcb) (w 0x3482335c04b0cd5 0x12c67d46f38096 0x1bf60258ca28df7 0x352a382c04b1225))) (q (q (w 0x12c6b1470d8096 0x1c560258b648e23 0x215a1efc04b07bd 0x12c4cd471b8096) (w 0x1c9e025879e8e43 0x2ca39cc04b1431 0x12c48040b38096 0x15e602585788e7f)) (q (w 0x22a22d9c04b0b65 0x12c06d47498096 0x36e00f8aa48097 0x16fc4df83b1143d) (w 0x162e4b1858a8e9b 0x1e9a3a8c6d9089d 0x122c5e744438886 0x150e2a185e08ea7)))) (q (q (q (w 0x1d5603a83d300ed 0x1a023abc02918d5 0x258c289468186fe 0x8601081b48eb3) (w 0x1db63a98a870eb1 0x8d23acc7530eb1 0x2a123bcc233193e 0x62c65347838916)) (q (w 0x110600f84408f0f 0x1afa3c4c0610295 0x2e8223bc47708f6 0x35aa046c55f011a) (w 0xca4244847b8476 0x1e465ed86148f17 0x81c06d8c4306ad 0x6ac3948ba317e2))) (q (q (w 0xd4c312840081b7 0x9dc18d4207835e 0x3d607a88ee84ef 0x186218dc0f7161d) (w 0x2f6c63d440188ae 0x1c00580fa8f27 0x107405686b48f2b 0x1e860dc82208f3f)) (q (w 0x73e0d38563039d 0x1e8e4f082131311 0x31d22d2c5a51775 0x1a1c68447a18f42) (w 0x199e33381808f7b 0x18d43dfc15f0e89 0x1f3660585188f8b 0x57c358874514c5)))))) (q (q (q (q (q (w 0x1f9618682f90c72 0x28a3f6c15f0d4d 0x1fce036814b021e 0xea37dc3110df5) (w 0x76c33647f986e6 0x122618184888cdb 0xf4a3fdcce7185d 0x6ac2a347fd845e)) (q (w 0x202e1fa85069003 0x622406c3f5096d 0x27844e9481f9822 0x13fa411cb5d066a) (w 0x2f1c209482b8dc6 0x20ce2af89cc905b 0x294a41ac7a30311 0xfd4228483b82be))) (q (q (w 0x7ae0f58cf2907b 0x1e2a420c7bf0c61 0x90c41d48478fda 0x21364ee86529097) (w 0x282427ca110c71 0x1992429c083005a 0x3bc088485592ca 0x1324287402f805e)) (q (w 0x21665c9833490af 0x210242ec7130cc9 0x84119485f8b2e 0xe2c5a24021846a) (w 0xa12431c3d107a6 0x12744d248678186 0x21ae0d68ce690d3 0xf4243ec1bf144d)))) (q (q (q (w 0x1f3243fcac515ce 0x57c42d47cd82da 0x31ec57f8a8490b7 0x21561bf88549107) (w 0x1ee41fa837f096d 0x22363d587af0f6a 0x1afa447c3af0795 0x2632235c46708d6)) (q (w 0x193244dc6a70e6a 0x1d4432b464d8bca 0x1f1244fc3390ea3 0x179435248a585f2) (w 0xf4c1b58abe9153 0x122c2c5436b87a2 0xa94278458b9386 0x1bfc2328946916f))) (q (q (w 0xce429084f5113e 0x231615286529183 0x21c463c36b0a35 0x13443ce48df8a32) (w 0x217642e85828f3b 0x1f9a470c4f90f5d 0xa9441d48ef858a 0x146c24e8c2c9077)) (q (w 0x1b6447087b891e7 0x1eb423282a50cae 0x19bc19b848d0c3a 0x187628d849717fa) (w 0x23e6152887108b1 0x12c43dd857b1151 0x1ebc3dc87ad07ea 0x194c34386e10446))))) (q (q (q (q (w 0xa9426187b50c72 0x62c53787a68af7 0xc941128887058a 0xc0c31c86b10d0e) (w 0x1e943dd878d0f6a 0x18742bd849f054a 0x12345998bfd0476 0x1d4666851b093e)) (q (w 0x23cc1e888df0f4a 0x173449088c48af7 0x88612182208c3b 0x15c246fc255167d) (w 0x21c46548f386e2 0x208e2d1882291ff 0x229431884230be1 0x17c60af874505f2))) (q (q (w 0x2552480c16b176d 0xdce088811506e6 0x3ea481c12d0291 0x2fb2488c48b192e) (w 0x9d414084fb0396 0x1ffc5b34913855e 0xeda48bc08903de 0xede03f80891106)) (q (w 0x15c419883711a45 0xdc613a828109f6 0xdc42b8cba50465 0x9d41408917076e) (w 0x15c21dbc1ef055e 0x18522b8c2750ffe 0xdc406d848b1aba 0x15c413a82810312)))) (q (q (q (w 0xedc48982af03de 0x23043da40db8112 0xa943dc87ad0f66 0x1fbc40187e8876f) (w 0x1fa63f587f50fe2 0x20423facd330f61 0x228c65648c191d2 0xf4c3f448a38652)) (q (w 0x151c1db84f50e56 0x98415286250a5e 0x3dc61082af01ba 0x145a1dbc627004e) (w 0x145e27589f902de 0x1fa63db83770b69 0x23a60aa8cb108f9 0x2d52489c3391079))) (q (q (w 0x63a1dbc281076e 0x174429a85eb07f6 0x189c47387af0b9a 0x248438087b90c4a) (w 0x15c43d288c50cca 0x1ecc0c481fd03da 0x13ec44185490ad6 0xf4157827504c2)) (q (w 0x220e14082a5076e 0x245e53e8a8301f5 0x19c67684371925 0xc4432b4067860e) (w 0x248e6a88814886f 0x2d9a388c7110fd5 0x10a420c47eb9106 0x8c40e583708853))))))) (q (q (q (q (q (q (w 0xa0427d80db11b2 0x7bc44182af04ea 0x8c63d280db876e 0x53c03489170a39) (w 0x24ce003813109d6 0x11f464b849f19fd 0x5542b781cd1266 0x127c676851c926f)) (q (w 0x1594499847d192e 0xa0427d893706e2 0x220c1db827504fe 0x23342e7493382aa) (w 0x231430a89210bc6 0x1ee43138149020e 0x3cc09887ad00c2 0x24cc3fa842502ce))) (q (q (w 0xedc140826102aa 0x173e57f8910820f 0xc0c1218b9f0e3d 0x220c11887b70f1a) (w 0xedc00387eb0b9e 0x278c140827f04ea 0xa042e786151926 0xedc003827504fe)) (q (w 0x10a430a42318fd6 0x1bec3db471f95ba 0x23365e487b08fd7 0x1ec43d782431145) (w 0x1e3418182a50f6e 0x59c09887889147 0x41a488c155084a 0xe64297410785c6)))) (q (q (q (w 0x1872171c90d0e76 0xe663dc87b311ce 0x18760af871d0fd1 0xedc040873b9292) (w 0x1e9413a84fb0a92 0x8c43128281054a 0xb22473c88301b6 0x5d2499c971122e)) (q (w 0x5d22e7c0070b9e 0x5d607985cf0a26 0x26430a85e30731 0x1c499817501f6) (w 0x72c2b781cd0e76 0xedc13f826106e2 0x1e9413a84fb0a92 0x36c3128281054a))) (q (q (w 0x187204cc8e71106 0xdc64a48175854a 0x178c0338ccd1145 0x245c19a86150866) (w 0xdc4031805f071e 0x62407d82e905d6 0x159c2b282e30c4e 0x9fc31288e70132)) (q (w 0x220c1db8007055e 0x13ec2a481070462 0x36c3d282750502 0x19e1b3855a80c7) (w 0x9e42fa8543154d 0x36e57685c08133 0x32fa07dc45716b1 0xf4a083c189033e))))) (q (q (q (q (w 0xa0630982318a7a 0xb8e0d9842b10f5 0x18e15980630571 0x1d7c3b0846f0d09) (w 0x15ac5e042eb8ede 0xede12a850086e3 0x143a215cc470669 0x1234289454388da)) (q (w 0x159e1218d308ab7 0x73a2b5c1a505c5 0xc5c43a41cf84b6 0xd36197834c8adf) (w 0x1d722bdc1710af5 0xc4411045cf861a 0x109e19884268443 0x2292061c0c308bd))) (q (q (w 0xcc401b461d861a 0xf0e15283c2806f 0x264a39dc16b0fe5 0x5ac1ae44b38966) (w 0x1d7618887bc86bb 0x3ea3afc31d19ad 0x17f40594027804e 0x3ee18b820a8167)) (q (w 0x176a061c0bb0185 0x1e9a105c7b108da 0x8f443e4317858a 0x1d8659487a48bb7) (w 0x1edc3d986d711c5 0x1eea3b7c7ad0f76 0x2f9a3dec7af199e 0x1fce25b84b1023a)))) (q (q (q (w 0x151a0cfc19f0f49 0x5943ee48758b1a 0x21ee0e1850082cb 0x4f409c804d02a5) (w 0x4e610a814c809b 0x2cfa0d8c87b0361 0xae20e5cb2f0396 0x14c09e41c38386)) (q (w 0x24005808e80a7 0x5540a78424811f 0x205c4178b0a842b 0xc5c3dd4815902a) (w 0x21ee47787c6905f 0x21f63d98c5f0f75 0xe5a441ca290cd5 0x9343b148a3858a))) (q (q (w 0x3b43a0424d8f6e 0x44e41f8112914b 0x532473c0ed0189 0xce4224404d809a) (w 0x1fee3fd82388893 0x1fea477c08b1209 0x6ac075869303e6 0x72349c72912ea)) (q (w 0x7604f809d02d6 0x29e248bca6912ad 0x10b457c49338abe 0x1d963b28458926f) (w 0x29ca287cd1f0a1d 0xb7416d804503fe 0x1ddc16887ba83ff 0x39a4a2cc451277)))))) (q (q (q (q (q (w 0x32000c0030002 0x318c38d400390a6 0xc9426b85090d86 0x17b445c86a70f86) (w 0x217c462815f0bde 0x20bc3db82a50f6a 0x1ecc26c85010f76 0x25bc3d68465113e)) (q (w 0x229408d80dd0c82 0x1ec401982a50e82 0x55421280c90016 0xcc05080870f56) (w 0x2c9c050450982aa 0xcc17886250a12 0x1ec2284c155183a 0x5344c180871a76))) (q (q (w 0x1fc1fb800d0192 0x10943d881830106 0x1424050862502aa 0x2860aa8c1d0066) (w 0x130c278889d0f75 0x188415287b9199a 0x284599878d0606 0xb4431940a182aa)) (q (w 0x332428d87bb08ca 0x18843dc87f5054a 0x5221fbc77702aa 0x7bc03082ef052a) (w 0xfdc23e45098262 0x251e3df87c287ef 0x146c6668869157d 0xa944a34949906e)))) (q (q (q (w 0x16fc2ca87c49297 0xc0c268894b0f6e 0x18943d787b5054a 0x2823e2c78d0c4e) (w 0x252a050c3f7030a 0x2ff43d7494f89a2 0xc0c3db87b5129e 0x10943e282570c4a)) (q (w 0x1f160aa83f70f1a 0x127c3e1850b0f61 0x374154882f063e 0x22e43258c0d0222) (w 0x3432984f5005a 0x98413a827b0f4e 0x253e06982a502aa 0x1ac481c0c91205))) (q (q (w 0x334460e81890342 0x2dd4219829e8343 0x2ccc0968b3504f6 0x142400180d30c4e) (w 0xa7c2f1870c8007 0xc12b87b7129e 0x23340d080d30a12 0x18943da86271666)) (q (w 0x33440aa83f7054a 0x2e12001c0a10f8a 0x31140b940a193f2 0x59c0ed8cda8343) (w 0x30c459e87a50ec6 0x13ac28a43f780ea 0x1ddc338848d129a 0x19fc0aa815d02c6))))) (q (q (q (q (w 0x1d8c0ed824107ee 0x1d46188b3d0f4a 0x1426126845887ef 0x35cc3d4810907ed) (w 0x23121fbc7b50c42 0x130c3db8c651172 0x186228ac4eb0f1a 0x211a33fc55f126e)) (q (w 0xc0c152849f08fa 0x19fc3db84eb0f1a 0x231445c8a308f8b 0x130c3e2878d0606) (w 0xc0c45b47c589d6 0x253e3dd878d108f 0x2e8c4ba8279174d 0x1a745a18c8292a3))) (q (q (w 0x1ebc4a887a5118a 0x1ee437685150f1a 0x258c27587c5129e 0x1b8435e45158986) (w 0x57c32988830e8a 0x18843d482fd1452 0x258c3d784c3054a 0x1bb637684eb0f1a)) (q (w 0x1ed40af874518c9 0x13ac3c684c3054a 0x227423e47c58f6e 0x17124a7c1551107) (w 0x172463845c584d6 0x1d143dc86530dc2 0x19444b187af02be 0x1e3437682a50c72)))) (q (q (q (w 0x216a3e2c7c509d6 0x20bc312898f0a92 0x1eec48f85c50f52 0x1bb43dc87c50cfe) (w 0x1ebc15285150f4e 0x1456275878d12c6 0x1e3426188470f71 0x12aa2e2c7bb09d6)) (q (w 0xc0c26182a50bc6 0x1eaa255c4eb0f1a 0x2afc3d6875b155e 0x1ebc15284650916) (w 0x1ee428a87b312c6 0x171425586150b8a 0x315a28ac6ed0957 0x127c54245c58672))) (q (q (w 0x1f16239889a8ddb 0x1dfa423c1db0cd5 0x15c1dd49558586 0x1ee436b883c92b3) (w 0xa94284483d8f5e 0x1eec36b844c8a13 0x6c299444d8f6e 0x257e0048b868037)) (q (w 0x180c60984cb1715 0x2c6465986428997 0x2aaa4b2c2bd0582 0xeac2be496b81c6) (w 0x6e429a43a38746 0x14640b341b98382 0xccc41143ab82aa 0x1a9c15188909047))))))))) (q (q (q (q (q (q (q (q (w 0x76c0af86c70dca 0x14843ef42a385f2 0x2e643e849718fc2 0x25e60ed856e92ef) (w 0x258a365c6cb078d 0xcf435a496390d2 0xfec1f98c3b008a 0x13fc1e383a306be)) (q (w 0x1b241bf88d50a42 0x195c37186650e26 0x7360e68374878f 0x2af21bac5e512cd) (w 0x1b9c1e844ff8a92 0x1b26181879a8d6b 0x21f2103c621040d 0x55465846e7923e))) (q (q (w 0x1ebc40187b48f37 0x194c49087ad0f66 0x1ee43138207054a 0x9415942078c42) (w 0x18941038261056a 0x81e00f8914804b 0x622329c6211885 0x6a4003802516fa)) (q (w 0x185c3d8487d8116 0x248a30bc76b0212 0xbac30b87b107d6 0x2c1c1e642eb8f5a) (w 0xc2468a82eb086a 0x33e43ab8179126a 0x24152887d04aa 0x1c0128b2d16fa)))) (q (q (q (w 0x22c0d482370476 0x258415942eb8fea 0x23ca21ac1a905d6 0xf342c7879115b2) (w 0x1d5c0c2808b19ce 0x33bc468458f8352 0xa5c469858f088a 0x24d468a82b3052a)) (q (w 0x22c0d48b2d0eae 0xbae012800705d6 0x185c3d8846f0eed 0x1eb4152843505d6) (w 0x24d43fa82370476 0x6a40128b2d0eae 0x6a4614808b000e 0x10d61d789ae85d7))) (q (q (w 0xb8a2c7c3130f51 0x30a40d281af05d6 0x1d5e2af8ada8c2f 0x106a43ec0250f51) (w 0x106e56c83530c3e 0x1c50384b30815 0x33c4252440b835e 0x2b6c2b283530c2e)) (q (w 0x1d92252c41b0816 0x9e406c815105e2 0x34541528c2b056e 0x125420d840b004a) (w 0x1a540b98155086a 0x183c64b80090eae 0x25744d783b318fe 0xd4c0d78b79094a))))) (q (q (q (q (w 0x36647d801f15b6 0x6bc15985d70c29 0x21f206cc0d915b2 0x90c31c86b1151a) (w 0x185c3fa82eb0f4a 0x1edc152841b0816 0x325c0b9440b8eae 0x144c58d841b8866)) (q (w 0x31fc19a895d134e 0x364297840b0cde 0xd4c56d8ad90aca 0x325c2ea89d881b3) (w 0x16444d943538012 0x6a46738877165a 0x1872205c0070116 0x27542ca8495153a))) (q (q (w 0x8ec650874d0b7e 0x1ac417c8a8d0fd6 0x1e9406c82a50c72 0xd4c47487a90816) (w 0x102e245831a86a7 0x12ec4d7435386a6 0x314c205802506a6 0x102c01280d906a6)) (q (w 0x81c2b582b886a7 0x3661a982eb01b2 0xe2c33783f715b9 0x256c48289af14fa) (w 0x36418d80f706a2 0xa9431c40d98012 0x13cc5218b5681ef 0x554016808506a2)))) (q (q (q (w 0x3541a484a2840f 0x6940178a9b0056 0x109468d8d0d0312 0x59c042802d040e) (w 0xae07780d902aa 0x1fd2017c00708f1 0x22409d402b8056 0x944119413b800e)) (q (w 0x2eb20d2c1a903ce 0x109423e8207891a 0xc6e5d6842485d7 0xe3c03284ad00bd) (w 0x187202fc08110da 0x97a032c3130b62 0x16bc318425f830a 0x18146b74349864a))) (q (q (w 0xe5a1a8c2cd059e 0x103c13e43538d5e 0x21d4635835684fb 0x247c39c438f8b1a) (w 0x18843da88cf0f72 0x24341a787fc87ef 0x171c39885f08817 0x98c2bf86830d86)) (q (w 0x194435c87130b2e 0xc3417c885f0c72 0x171c39785b48867 0x98c2bf86830866) (w 0x194435c871311ee 0xbe442f84230c72 0x165c30e83a9061a 0x10cc1b38a028867)))))) (q (q (q (q (q (w 0x22442da82c10752 0x18e435886b911ee 0xc3417c885f0846 0x282186c5970c3a) (w 0x8cc3d240a182de 0x13341f788d482df 0x11b438a4233854a 0xa5c031828686cf)) (q (w 0x271430a81b30186 0x15ec65a40c3950a 0x5c60b88ccd0a36 0x7041b486050e11) (w 0xfbe04588fa8383 0x10ce2af82b116a5 0x36e11b80db07a5 0xd6c1e8805d1809))) (q (q (w 0x217c148884e80bb 0x213a148c6c313de 0x2ca1adc9ef058a 0x213a23cc1a90356) (w 0xa9435044958c02 0x129617e84f08947 0x28c2259c5e510bd 0x12542da44bb85f2)) (q (w 0x1efc356863111ee 0x142c25a44958652 0x131426388be89e3 0x283c10e82da898b) (w 0x165430e44c784d6 0x15ae135868289e7 0xfd43bf8473101d 0x117a228c44f08a2)))) (q (q (q (w 0x283c3d444738bb2 0x15cc1b68ac28af7 0x16be48c82da8ae7 0x1a622d8c5150a25) (w 0x1c4c2be88d50c56 0x17561bf82a50cca 0x19ec19e8ad50d6d 0xdfc42e81e116da)) (q (w 0x33520f0c4f50dfe 0x2094407885507c2 0x175e4af87b8867b 0x33c0a480731669) (w 0x5740c3812d060a 0x93441d407382aa 0xa7a2f8c82f0bb3 0x5545fe460596e2))) (q (q (w 0x1092307c47d02ba 0x145466646178a36 0xc6c24e815d0c3f 0x188623e84250637) (w 0xb341678a2b18dd 0x1afc361862b864a 0x1a8644c861e8cf7 0x3072356c31b08f9)) (q (w 0x1abe4ba8ba304f2 0x1dda35bc8910f51 0x20820b1c76302c6 0x179434c4709986e) (w 0x1674352471587ea 0xaf40ff459d899e 0xa1a0ffc1bd04d6 0x9e43dc42878b86))))) (q (q (q (q (w 0x17d62fa87b884f3 0x1ee22f0c5e10f71 0x170c2fc45298a52 0x17ee2e185fa8bf3) (w 0x1ee2297c5c30a5d 0x170c14245d38ba6 0x10662e18418850b 0x1ee2201c4030f71)) (q (w 0x170c20944098812 0x105e2e184168827 0x1ee2208c4110f71 0x170c314440f881e) (w 0x17ce2f987b88c53 0x14b2141c2830f71 0x170c51d452d8b86 0x1cbe4fa87b88d4b))) (q (q (w 0x1c0a398c5c314cd 0x2b3c3dc47038b86 0x5062e181408eaf 0x2bf23b2c5c31531) (w 0x170c2c6477f8b86 0x1efe2e189d68b1b 0x2f120e3c5c3038d 0x170c66547eb8b86)) (q (w 0x11062e184408ffb 0x2c3243ac5c317f1 0x31c3dc487d8b86 0xb262e182c8818f) (w 0x1ee2416c5c31059 0x170c2424899954e 0x22362e1888c890b 0x13ea45fcd2b0f71)))) (q (q (q (w 0x170c38f44fb8b86 0x23462e18adc8e3f 0x10a21ccc5c30731 0x2643dc44298b86) (w 0x12ae2e184aa8133 0x20f2474cd730f71 0x9f43dc483d8b86 0x30e2e180c284fb)) (q (w 0xe3a433c5c310cd 0x25443dc438f8b86 0x170e2e1860491e7 0x3332302c6af0f71) (w 0x5ac47546af92c6 0x3cc24984728f73 0x195a239c8bb188a 0x20ae15284d11056))) (q (q (w 0xb7a475c2c3109d 0x48c26882fd0d7a 0x1a9c348873c8247 0xbf6135863685bf) (w 0xe3a35ec8550f91 0x1484647438f8356 0x1fbc3f887c98cca 0x24942bf47ef854a)) (q (w 0x1fc6332871310aa 0x23ee402846d101d 0x7442ca82a50fe1 0xbe42e386308fe3) (w 0x1c4c2bf89710d06 0xa940af86650e8a 0x7442ca87f10c4e 0x7442c487ef0b12))))))) (q (q (q (q (q (q (w 0xccc20b45c78b2a 0x16244c185ab0982 0x105e02c800b041a 0x171c3f7c5890f69) (w 0x16dc3c88c4a8b8f 0x8dc15c84571a92 0x6ac44a880110fa 0x8340fb80550a5e)) (q (w 0x17741c744578b12 0x33c0a8438f8356 0x1f9c2b587d48f23 0x21ec17c88408ad7) (w 0xac42a047e79102 0x17943f3885a8563 0xac42a488810ad6 0x16a420b84570866))) (q (q (w 0xe6c0e885950c52 0x8340fb85c70a5e 0xa9442a439b8b12 0x30542db8540882f) (w 0x1f5c42a87da88af 0x22a422e86348ad7 0x11763b5815f0e8a 0x17e422e855b01ad)) (q (w 0x1fdc19e877481af 0x250428984650e36 0x740aa8b1107be 0x35c0a7815101a6) (w 0x160432b86ef0c4e 0xa946a486650e26 0xd5c2a485630b6e 0x2fc0d888b30a82)))) (q (q (q (w 0x171c29781d10b2a 0x16400580070fde 0xba41728055009e 0x16ac199898303de) (w 0x8342c4839b0b52 0x2e840c586e4803b 0x1e9404e823b0b6e 0x13c0e882a502e6)) (q (w 0x1fe428c81ef00aa 0x7442189830a26 0x1c2d485c70a5e 0x35e2c4820d0736) (w 0x35c376810d0b85 0xba417285130a32 0x744218d491306 0xe6c2d485c70a5e))) (q (q (w 0x117206bc20d0b12 0x4363138595054a 0x20cc061896f1865 0x30e421855f15f6) (w 0x352406180d70219 0x16ac197801d1086 0xe6c0f7820d0b52 0x162429785c7000e)) (q (w 0x89c29e87548187 0x8ec34385c1013a 0xc440c586e50c72 0x34c01d82b30f4a) (w 0x210c6a480c302a2 0x16ac2d4832f003a 0xb9417481ef1306 0x16402780550736))))) (q (q (q (q (w 0x14bc10681d1000e 0x250200ec5c70b12 0x2741ef81730a32 0xd5c0ee860c809f) (w 0x13a02ac22f0f76 0x2c402a809d0756 0xec588829f016e 0x1e445ce82e90c4e)) (q (w 0x144a01dc2ed05ca 0xec065845d0b86 0x1bbc41887130b02 0x165432b84f50cca) (w 0xcbc31387ef03a2 0xe3c21983330bf2 0x343c8854905d2 0x158c6a485b7173a))) (q (q (w 0x171c29781f90562 0x260c2d583b90b52 0x740fd82ed05ca 0x203a00ec20d0b12) (w 0xa9400e403b90aa 0x13e2b587e0803b 0x352418a8279175d 0x7dc0fd87d911e6)) (q (w 0x8342c485a9187a 0x27611d8d6480ab 0x2fd2058c7db1122 0xaac367846501ba) (w 0x62c57686f70c1a 0xac422b85250a92 0x15fc28f80b10a62 0x1a9c39a86970e26)))) (q (q (q (w 0x1f2c0af86390cca 0x7dc0e885951012 0x8342d583a10b52 0x30f45a882a50b12) (w 0x1f42058c01d00aa 0x10542f040b78d7a 0xa9c155826101ba 0x1a5c2f18465016e)) (q (w 0xa9431c86090c1a 0x2bb429d800b16a2 0x15242db8bed0316 0x16a40fb81d10b2a) (w 0x16ac1998c3d03f6 0x7402a8589041a 0x13a058c7350162 0x8ec027c2a51122))) (q (q (w 0x165435380b10b82 0x16a461e8b5103a2 0x57c00e820d0b12 0x27402740b1854a) (w 0x165405886390d62 0x16242d481f703a2 0x30f45a882a5041a 0xb1405b404f803a)) (q (w 0xa942c481d10b2a 0x27600e804f00aa 0x15404e82c50f95 0x13e00e8b51009e) (w 0x13c3fb803b1049 0xa942c481d10b2a 0x26201dc01d16a2 0x15645f804f8a56)))))) (q (q (q (q (q (w 0x7dc1b888bf1a91 0x30f410685a90076 0x184a04ec589003a 0x2740da8c150b6e) (w 0x1542fa81fb000e 0x30f40fb83711a92 0x2d4410685a90076 0x14ca00ec589003a)) (q (w 0x199438087b311ca 0x17042a48337054a 0x30f40fc83d10456 0xec41e584ad03f6) (w 0x162400e820d0b56 0xd9c2328c888077 0xfdc39b86eb0c0e 0x247c3c687ad09a2))) (q (q (w 0x1e4403987af187a 0x10cc28087bb1a92 0x14bc2a4803b0816 0x189c61e82e50b82) (w 0x21c115800d05da 0xf444d781fb03f2 0x16ac1d883b9095a 0x7410685891306)) (q (w 0x762c4820d0b52 0xee59b813d029d 0x16d204ec54b1469 0xa9432b406780ce) (w 0x1a6205bc6d90163 0xcec3e340c3854a 0x2c2206bc7e10fbe 0x9ac336410d87ce)))) (q (q (q (w 0x56e0ad8720827b 0x5ce57588b509e9 0x22120d8c10f0135 0x83c18441b58476) (w 0x1aa445c863083bb 0x16ac1d883cc83ef 0x8dc2e085bf15da 0x28fc35241f9810e)) (q (w 0x83651f871683f7 0x331a0f4c1e91921 0x79c0104279847e 0x31a415341838306) (w 0x9646ba42a98552 0x1acc1fa834284b3 0x136c1ba42b1898a 0xc46162832685d3))) (q (q (w 0x2a1a19ec7ed0649 0x1f22038c83300e2 0x119430343438b2e 0xdd601780b286cf) (w 0x1e321c7cb3b02cd 0x146c0b3439b8f9a 0xee628d87f48757 0x52a1efc84b0fc5)) (q (w 0x1e22028c05100b6 0x144212405b82d6 0x9ac495405182aa 0x2ffc29585e087ef) (w 0x105620c80c68817 0x115e0348d39029d 0x105619984e90829 0x169c2df85a30629))))) (q (q (q (q (w 0x34c0a443158b7e 0x11642118c0088bb 0x131642f8947109e 0x59a26dc24d1141) (w 0xc0ae45018006 0x14f653e8ab48a77 0x156e538812f0299 0xbe41cb81ff1519)) (q (w 0x79610081e483ff 0xcd2100c4650975 0xd142eb45638bee 0x2aea231c40f08c6) (w 0x5642e74405880a 0x1ec03c863a82b3 0x14cc1b086068ad7 0xfc52d43618aa2))) (q (q (w 0xdec3a384b1096e 0xa941fa847108d2 0x15464568c5486f7 0x71a2c4c2a512fd) (w 0x4522d3cab50926 0x5b6064848d02da 0x228419381bd0841 0x6f615286b10ca2)) (q (w 0x15620afc2a502bd 0xa9431b44218e16 0x16de036881c8ab3 0x20822e1c2a511d5) (w 0xb7c2e745c78a42 0x1786152860285bf 0x14622fac2a51015 0x3445a04603918e)))) (q (q (q (w 0x183619b869481a3 0x88a112c2a50449 0xa941134223854a 0xcae152832a844f) (w 0xc92194c2a50651 0xa941554325854a 0xc9e15283268557 0xab2153c2a5054d)) (q (w 0xa942ef42ad854a 0x18de15289808bbf 0x193a319c2a50c65 0xa9427a4639854a) (w 0x193e152866489eb 0x27fa32bc2a511a9 0xa944844665854a 0x1a56152875a8cdb))) (q (q (w 0x2c5234cc2a5162d 0xa9445846a9854a 0x1a1615286848d67 0x672346c2a50d19) (w 0xa94392419d854a 0x1bae15287468d7b 0x1b7a22cc2a508b1 0xa9437246df854a)) (q (w 0x13de15284f68dcb 0x31d2376c2a50e09 0xa9438646f7854a 0x1c2e152871a8e0b) (w 0x1c9a386c2a50e41 0xa942d94717854a 0x114e15284528b67 0x1e82283c2a50a0d)))))))) (q (q (q (q (q (q (q (w 0xa943c5471b854a 0x1c96152889a8e43 0x227a393c2a51151 0xa9442f4737854a) (w 0x1d56152885c8e8f 0x21323a8c2a50ea1 0xa94265475b854a 0x1dd6152884e8997)) (q (w 0x25923c4c2a512d5 0xa940fa478b854a 0x1e86152884a83eb 0xd221e3c2a5078d) (w 0xa941514349854a 0x1676152859c8547 0xa420f0c2a503c1 0xa9433d4291854a))) (q (q (w 0x18ae152862a8cf7 0x125238ac2a50e29 0xa942594495854a 0x1f1615287c48967) (w 0xc421adc2a506b5 0xa941a14311854a 0x129615284a48687 0xbf20adc2a502b5)) (q (w 0xa940b942fd854a 0x1f2615287c882e7 0xcf2324c2a50c91 0xa94154433d854a) (w 0xf7e15283de8553 0x1e92152c2a50989 0x2c03944c591de 0x2ad4468899280e7)))) (q (q (q (w 0x1ea412083128fcf 0x90461a47ed8ec6 0x1a1c3f7c7a50ec6 0x31e403a808901ee) (w 0x18f631186270c7a 0x30ca3f8c4b30f75 0x252423e44018802 0x1fde0aa842502ba)) (q (w 0x312244c4890f19 0x2cb43d247f984c2 0x1e4e0d587929003 0x202e51a87010c9d) (w 0x203e0d580870889 0x224240ec24d0d6d 0x1f0449d870b1316 0x20ce0af86a70f76))) (q (q (w 0x20ec18082cf0c85 0x57c35386a908b2 0x20f641e87ac9083 0x21da041c0830889) (w 0x8ec2c7401f803e 0x6a400f8873046e 0x1a9c49d86b6888b 0x55423e8cb102be)) (q (w 0x3bc11b823b088a 0x6a400f887310ee 0xe0e1c18ad6803f 0xb7616d804505b9) (w 0x3208dca830235 0x55404f885300c2 0x59c59381611a66 0xc7c16d41618a06))))) (q (q (q (q (w 0x3dc32586510e7a 0x1b52222c26b09ea 0x62c346458f8992 0xce436580b09097) (w 0x2136079893a8d97 0x1dda427c7290f49 0x224c1884853912e 0x93c0b34855927e)) (q (w 0x216e0168118849f 0x58242ec8b70f75 0x1dac38b416184ae 0x3dc34b82ac8e2f) (w 0x21ce07889a090bf 0xc243bc18b0559 0x602018c49101e2 0x23f4385487b97d2))) (q (q (w 0x1432c80e89103 0x10941a68a7081d3 0x303c28d434d8fea 0x26d41a6c155069a) (w 0x26c25f85529127 0x554212883f00da 0x224c0b387f5005a 0x34c31381dc897f)) (q (w 0x28c25f87b9029e 0xd340aa883f00da 0x1fd40b3802d084a 0x8c04d434d9126) (w 0xb41a681188047 0x224c3fa816701e2 0xb4011434d82aa 0xee40aa83ab02aa)))) (q (q (q (w 0x5541dc402382aa 0x13ac0a280308757 0x216c0b340318a3a 0x8c1d580f10062) (w 0x8e0aa861702aa 0x96c0c480d310e5 0x55401680a304b2 0x59c212883f00da)) (q (w 0x16a2018c023091a 0x2ffc1cf83bb0426 0x154c22084150062 0x28c1a68009000e) (w 0x554016809b010a 0x59c212883f00da 0x58a011c023091a 0x1fd423e80318142))) (q (q (w 0x1eda011c02301e3 0xbc425941458dce 0x188c09987b5029e 0x59c212815500c2) (w 0x103409784c0869b 0xd3445d87ba8757 0xc2410b85bf0f6e 0x53c069876503ba)) (q (w 0x184099805b09ce 0x5545a883ab001a 0x59c21287f50046 0x15841a585448267) (w 0x8ec57386f10f66 0x26c05187a500ea 0x34030815502c2 0x1fd401a84250046)))))) (q (q (q (q (q (w 0x1ec45f782a102ce 0x12e464341618f56 0x13a40b087a701e6 0x4cc31e87f514e2) (w 0x5862128023001a 0x324538883f1201 0x4cc274816101da 0x4ce0b384250fea)) (q (w 0x16c0a780d303b9 0x139c42c416180c2 0x55403080570722 0xc260b384250fea) (w 0x13a453880350225 0x53414981388723 0x32420688e70722 0x8c0aa8309001a))) (q (q (w 0x229c0b384250fea 0x4ce01184250266 0x4cc272815514c9 0x4cc30781330062) (w 0x4ce2328ab48063 0xbf209cc8290df9 0x116a149c6fd063e 0x17cc20542fd8806)) (q (w 0x25341a280bc8613 0x58c2418166817b 0x311445e434582aa 0xeae04387a48723) (w 0x21c4ab8c171491 0x12b42c8892c8773 0x21c1e882370472 0x1edc471818b068a)))) (q (q (q (w 0xf441e983370772 0xd1427a86ff010e 0x230a11cc7b30f76 0x5541c783b981da) (w 0x117a201c4250046 0x5541dc440b881e 0x103e05987b0881b 0x1ed411d89790f4e)) (q (w 0x340308827013e 0x8e43d28403081a 0x8c0aa80f70d0e 0x1eec3d48425068a) (w 0x3211ccbad0f66 0xcbc01a8d0f0226 0x5545d684250472 0x103a11cc3450046))) (q (q (w 0x8e424687bb0046 0x15242e087b68807 0x1bc447185370476 0x21bc3378075066e) (w 0x10560ca84f50dfe 0x1ed44bc8d270c91 0x100c3d38195082a 0x5543d280f70d0e)) (q (w 0xcd403687b30f52 0x10941a28491090e 0x100e11c848d0f76 0x62414d856d04f9) (w 0xcc12b824f0076 0xdac3da852b06f2 0x2c8441b809b013e 0x17c0068403010e))))) (q (q (q (q (w 0x1194018802302aa 0xcd403687bb0f66 0x10941a28491090e 0x11f201dc239091a) (w 0xd1401d87f50142 0x81e10380f08077 0x8e62f282f90c61 0x7ee4ab833103f5)) (q (w 0x3034143850d0721 0x55419780350226 0x1e9a13ec167084a 0x26e452083ed07ee) (w 0x128c62f827d06b2 0x3c401181fb0f6e 0x179446289210e6a 0x57c3a282390b2a))) (q (q (w 0xc43dd803b0f66 0x1eda0fdc2070f52 0x119424884a312ae 0x179411c859503f6) (w 0x1d143dd87a901e2 0x175a0fdc7b302be 0xc8c5d8427d81da 0x16542d187b70dda)) (q (w 0x57c38e83930776 0x8ec19e432f8f76 0x474059873b105e 0x1fcc25b87b105e2) (w 0x20fc19787b506fe 0x1b8c011815508ca 0x1843dd87b30162 0x14c0b0432f82ce)))) (q (q (q (w 0xdbc1a2c0a30136 0xcbc1acc46106b2 0x31c0aa869f07da 0x1843d580310f5e) (w 0xec078827d001a 0x59c0fd86210046 0x1d437887a4865f 0x28c04d823b183a)) (q (w 0xdae03080d3020a 0x1ebc1f688cd0a0d 0xdbc08589b886df 0x474029809b006a) (w 0x3cc3d3836b0296 0x1ecc0068061065e 0x1884011815502ce 0x7ec13e8031018e))) (q (q (w 0x31c532803b01e2 0x55401d80f103f6 0x178c382403b8062 0x62436886150f6e) (w 0x209c68787b50066 0x10943fa81550102 0x102a040c4c302ce 0x2264040800d01da)) (q (w 0x1fd42498023018e 0xee2085c15512d2 0x17dc45d41fb8926 0x209c040805f1592) (w 0x1c0c16481fb001a 0x124c0b384250046 0x42c0aa89690fea 0x1a9421e86188103))))))) (q (q (q (q (w 0x8c0858081084e 0x5544b487f50926 0x1c7c5f288968103 0x2404416410b8926) (w 0x3b406488f10d3e 0x59c21280230216 0x345a085c7f50926 0x23c422f83350182)) (q (w 0x18420fdc0ed0192 0x117c2308429066e 0x13414d81dc84fb 0x1bfc13e81051176) (w 0x27c3da852109ea 0xe3c03088271a1e 0x42c38181fb001a 0x1ecc0b384250046))) (q (q (w 0x25a404087f50926 0x42e018803b02aa 0x84c06a80970669 0x5840c48153179a) (w 0x27c019803503ba 0x341c780611a1e 0x59c21287f502aa 0x3b423181fa812f)) (q (w 0x774029809e84fb 0xcbe030804d00b6 0x554079836b0f4d 0x25c030832f06b2) (w 0x42c44c827d001a 0x109401880230102 0x1fd424987b302ce 0xee01d815512d2)))) (q (q (w 0x22da040c0610689 0x124c3dd809785f2 0xebc43080c7081a 0x23c401883350f52) (w 0x2402085c4c30076 0x10741fe427d8922 0x250c25a84b70afa 0x165405888c50dc6)) (w 0x1ed41cf837f0776 0x294005853117fe 0xcbe3d587af023a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,102816082436129),(2,220453289410566),(13,7261360160768925175141195976376392),(14,1941675),(15,1058469619772547207),(16,8486322025807343861928),(17,14429511713),(18,963884132261617799),(19,126458401448087),(21,1008920128266493985),(23,8634008573885799587975),(24,120410953170977),(27,72845750544066088493457553),(29,126458267123745),(37,1117019163707097185),(38,544759510679549847462585991314),(39,75264266383184935540662386),(40,8265132248550264102945),(41,981886983751221391),(42,75264524655616365983866994),(45,66496713050082214595928203),(46,4746653365566915461945483857084550),(47,113813211979915),(49,136901748514982),(50,62128581468192),(51,7464223873909382567510261274902572),(56,9187564043226314358990),(57,842272645986779169),(59,113259361722383),(64,36558191909940840008919932249819930760),(65,1085463728604979335),(70,1121528813870080169),(71,113259563843727),(75,66528171753531),(76,9187496482082192269426),(78,108203325485551235583762470),(80,123709487816849),(88,428),(89,1035928528602734689),(91,343),(94,1013428677844263113),(95,9187564043226314096814),(97,63779392733266),(99,995415378846400626),(104,4462657536921223530864991035064458),(107,7261682063565781206096727329161263),(108,136903090692231),(109,8892262988718240293006),(116,3172948079714691530758),(120,14429650977),(122,972895731307700371),(123,432),(125,463901001343385614),(126,117659959230615),(127,12618009843415447429145),(131,70729023460508926341406892),(132,1523773),(133,547234484506477753159996563489),(134,508960089844383793),(137,64987289796530653948436616),(141,9187397371002539376776),(145,114860719424477891580616733),(148,2139948428184489377798),(153,127008023109721),(156,8043483040905179914295),(157,8486434621845811880075),(158,4243233054552609906714),(160,75264487744112722489966707),(162,13873068568094002012216),(163,121508719665298),(171,1080987069697179706),(172,1441184320109912089),(173,53332219764761),(174,10470162465),(175,413),(176,4462590679998852837931399955751051),(177,10201727009),(178,1008908581313396769),(179,15033565217),(182,8302003193411114549395),(183,96768433111086),(184,1085491219147202705),(185,517963990832963606),(186,131957099659312),(190,2312459644814519774913872125100079),(191,132506989322272),(192,222104838832168),(193,8486344547104082747565),(199,31131758528153741401669642),(200,13208413748962376736809),(203,109412029908202684592807978),(206,747804643539490373091471999016),(207,100616656707630),(208,7932924208294256672912),(210,8892172917275381571719),(216,65590129361329886120231052),(218,11142630616482445647886),(220,1612345298024603689),(222,1072090530620873365907048841248),(224,4132543599405718667321),(225,100617193595030),(227,74962256293718162583183475),(229,1040455770481967273),(230,128102769434758),(231,8892371075658583056529),(238,103916332548273),(239,13651113095330338922551),(240,1193230080741448620356065272052773300587347978),(241,777516413555760094553181634604),(242,32038784983802034270830602),(244,932341891634405515),(245,1058442131310518414),(250,70730425516595134570651674),(251,176479401771068),(252,596757828733772546724802691217),(253,4462664967887481000125215976611985),(255,792376530062711675278636466208),(256,1711504753773191227),(259,15101255713),(260,103915594293390),(261,67704310532953211643822112),(262,1085497268072366281),(266,8265132240304329556001),(268,1067448230181216398),(272,1360149213027319846),(273,1360113478899417102),(274,1360113478899384334),(275,1360112928808026126),(280,1049465720663236750),(281,481935193746874447),(284,1711434386572673083),(294,16107307057),(295,1008903635055517729),(300,8892109854235006476424),(303,131953543487632),(305,1414162722278776874),(313,36272091640008663909163026),(315,118209782390931),(316,59485386977857125768472550465236992038),(318,64987179102553213584441489),(320,9187577554023921016974),(321,100617327632498),(322,819754100241612915),(323,837768498751094899),(325,69521130730605173787492486),(328,15089945617879466836000),(329,4243016879569996300310),(332,136351656140832),(337,481917599413043247),(338,4427732050177400733728),(339,1396146674501828646),(340,767611684168065468537604784168),(341,1396146674501730326),(342,1396146124410372118),(344,56826829549478661405584010258208637000),(356,75264487744115471537471603),(361,118479157797546218477649944),(364,7505387856700126030729720984199195),(365,1414163272303001642),(366,1414163272303001611),(367,34758794281953104350126102),(368,3383355),(369,1035941725427007655),(372,299616249518986732075791900727),(373,14429683745),(382,972895731307823218),(388,9187514493733734596722),(390,36271944034517133012926512),(391,66524144861216),(392,1441218405239021600),(393,3959816224),(394,9150670554527729844392),(395,12214804537),(396,12766200854575686836250),(397,123705528360993),(402,175925887434800),(403,175925887434784),(404,175925887369248),(405,175925618933792),(406,220457719136328),(407,38385921048206373569589859506052808790),(413,108203104088588605979025455),(414,4026990640),(415,16107307087),(417,517976086736068650),(420,114859759302076631938990136),(422,554663636600229138920576524321),(424,7708226809830834997905606192988217),(425,194067762184224),(426,1040455773166362759),(427,8523413693231168536710),(429,1842038771739328544),(430,8892118859784725340299),(432,113652235457531251960594505),(435,1693472765024043112),(437,3245574296003587065323773148061751),(440,136905372328105),(441,8154379702874804502676),(442,579425459257975626493840007265),(443,16108044397),(445,57491565274013368737156950738342133766),(448,1121520016703504534),(449,13355924648407215857675),(451,16107962512),(452,32039633624114613744893962),(455,8265073670418691309601),(459,175925820325920),(460,1053968764427460658),(461,15100747804),(465,199018786078797),(466,1630361895557636173),(469,113809185431598),(475,132506654728361),(481,1053962173397303378),(483,34760565381073707878440974),(484,1855546824661360700),(487,113813011087375),(495,8855274856800871374880),(503,127007485976711),(511,846853145309220565352855535686),(512,9187523502031762809013),(514,64987621918987124745617555),(516,117112149532786),(519,1035951071879544953),(520,120410684416114),(521,981902380739747955),(523,486447589735653418),(524,981901281160478835),(525,75263934301256461866729616),(528,15053047625036465766440),(530,15033663521),(533,8892344074404670046384),(536,66498926925102680015872140),(537,9187564043226314039467),(538,121509928083591),(539,3506223),(540,136904768684149),(544,981902925864427635),(545,117659959230487),(546,4243016879570600337430),(547,1085494517279613073),(548,12618036865563303231567),(549,9187491979034602627275),(550,108208011521560239305146455),(551,1540279456911376406),(552,846825948315481241548315213846),(553,11807033199947459985440),(554,1058472921126330575),(555,507612241893141447603477659787),(556,4026925088),(558,56826191963904516446953612),(565,1837521980254511180),(569,1121514517198987417),(571,1837521980254421017),(572,824254950284402785),(573,127005874331694),(576,36271058496239748084465688),(578,1103481976277581939),(580,1441237650249211936),(586,4464621031973259182112),(587,123709622419609),(588,9187437903399454187670),(592,136904701452441),(594,544998783004925981),(597,123709890822259),(598,13892935819),(600,1558296054712647754),(601,544998784414605372),(605,1711504762094714939),(606,132506990272685),(610,118211392626734),(611,6369444173129812637842476311650351),(613,65894057930196371574030368),(618,1837521980522823709),(620,1121523314097250473),(621,11806997150253546168352),(624,842269349062525062),(625,8855473083357954695207),(629,123709890822301),(632,12765583798203610046490),(633,15905554491),(634,420),(635,63778184716348),(636,12618090910408166268998),(637,136904768389235),(638,124829228345221518832894039),(639,1612416773058781282),(640,123157853102113),(642,972895730300936330),(644,131951059501088),(647,15054128484548048707616),(648,128657490829387),(650,15101305032),(651,1121520015696437393),(659,4206335084795594637352),(660,129208120270962),(662,15436898419),(663,15705333875),(669,102816082526241),(670,1121523315238363340),(673,12987052816778924843040),(680,837770147146129523),(684,30790016974870),(685,66196068168295132548989075),(689,1121531011081502901),(691,8855491099951259574315),(693,1751943688910684175),(695,11142297321521979711530),(696,72844680538322124993282214),(697,614091105900306089425457766568),(698,9150666051479267508390),(700,1117024664419754081),(701,11437819058456290058278),(708,53332421525578),(709,9187514500331140137160),(710,15235113075),(711,34760196392146838866886678),(718,63779258458189),(720,33853944816841031007174696),(722,9187564045425672847533),(723,72544072590571531473723507),(727,6368825186185023938097789209231366),(728,15101264072),(729,544997683224838176),(731,61964384938171274156474513),(737,32989040082969),(738,886401642377635721902182555727),(739,8855491060922825105507),(740,114860719424482289627127837),(743,1441184320109936669),(745,16443531378),(746,4243233075995502854223),(748,131951059468320),(749,33853797224871843798065199),(750,7932924208295196278922),(751,3221487645),(752,53332488683552),(760,1117024661198209056),(761,136905641074802),(762,517964540790104090),(764,136355885252723),(765,134704402956403),(767,10201538617),(769,123708950970510),(770,1040432130981765234),(774,1013423729370464327),(781,1121530462131003561),(782,7248511035),(783,123708481151121),(784,1277985),(788,128657491705971),(789,7708226869975078991171395145662512),(793,66528171720760),(795,175925618802717),(796,66528238829624),(797,213856219643910),(798,14698537099),(799,216055242899462),(800,100615582834826),(801,213308745809960),(802,222652312666118),(803,224853617901608),(804,11142315338119445266446),(805,3449143),(806,4464630029828141572125),(807,424),(808,3547451),(809,1859771),(811,481935743771099215),(813,3318039),(814,3186971),(815,13872496536165609562167),(816,155582103371782),(817,3318043),(818,8892393559566422835232),(819,158882920235048),(820,216057524879400),(821,32989308600346),(822,522468138336845856),(823,129206509478086),(824,118209782145048),(825,162181455118376),(828,3579078226248215167008),(829,63145794518835847095676071233095958580),(831,1121528813870358728),(832,267427390608980068933149515790),(833,3959832618),(834,53332219920413),(835,3547439),(836,3186995),(838,517972787932479526),(839,3350835),(840,3383607),(841,71032915230467257751773318),(842,4243215057748501389391),(843,3547447),(844,1711543786435682336),(845,3383611),(846,3416379),(847,8486470663288824971398),(848,123705796796561),(849,1711434386572542012),(850,8043753311868605218931),(852,175929981050912),(853,32989308665882),(854,15100772385),(855,123709756219537),(856,3547457),(857,4464630028177397710880),(858,74962293200719307370725518),(859,175934343151664),(860,3473467),(861,222656742391880),(862,6125438744705404038538038238920710),(863,224306009833544),(864,7896138818633998917771),(865,224857711607857),(866,9187564044322335940742),(867,481918149437308975),(868,126454307012669),(869,463918595677175822),(870,186372858675272),(871,1824024375511933004),(872,8892109854235006476430),(873,8080516174183870578843),(874,284755528881373903497283764246),(875,126457662332999),(876,3514711),(877,62126366777376),(878,1121528812594921645),(879,517972787932512298),(880,3416411),(881,3514715),(882,26391433527334),(883,13873068562588726337592),(885,409871001766641678),(886,544997684231733304),(887,3514721),(888,463901001410535438),(889,544997681010171936),(890,9150670556728431050952),(891,6125540256393235927987932551790632),(893,62126433886240),(894,517946946456313882),(895,3449191),(896,3481959),(897,9187460451637516640371),(900,9150666053128802877545),(901,66527433523256),(902,53332219789341),(903,16175136817),(904,6937153602761000305435512970862614),(905,3481963),(906,544998783407841367),(907,594278926746589194618074308696),(908,33853944816845430664527916),(909,6125540257300004097690147737665578),(912,11806956639300933353504),(913,121510666248348),(914,15201202550773226143769),(915,66528171884636),(916,127005875363990),(917,3449203),(918,933994),(919,9187564043225643262066),(920,8523377665534265466995),(921,1117025214175707245),(923,463919145969901590),(924,126034796857422979273547858),(925,544759209075239204665674637457),(926,11437499272096421175318),(927,30789479956497),(928,5792966772361025167496),(929,123705326968925),(931,63779258589244),(932,29319845736440270149992480),(934,596757829582484924594896044208),(936,48384350666774),(937,9187514500331408662735),(938,58830449360938),(939,132505044328562),(940,9187514500331408580808),(941,63779392602162),(942,15975704609030874193934),(943,940862238250117440290500780079),(944,1085462629361762350),(949,123159933321309),(950,9187564042676491477199),(951,108208011521560239842902054),(952,1053921485226066017),(953,1013429776415981724),(954,4026990624),(956,8597218666330316988586),(959,134705007009907),(960,8265118744350733107257),(961,1121528813870391511),(963,891425033308082321392344514600),(964,11437373171306787553299),(965,117276946601783268303298598),(967,1116992773615460380),(968,66497856869814173953056908),(969,9187564043223428407471),(970,117657945956491),(972,1532010),(973,136904298438689),(974,1053928081825964123),(975,28110587807869520008265734),(976,62126165450784),(977,136905372786861),(990,13651707627107141738546),(991,9187559539073776672883),(992,136349643120727),(993,1711429987989159996),(994,15201202550773159034905),(996,517973337956999210),(998,15100780697),(1004,1085468127255666827),(1010,544997683493404731),(1011,69823509831548701609443443),(1012,1657456619972001840),(1013,916150591327488634579128811570),(1014,102264245444640),(1015,11142887365099633377294),(1016,1116955937090658364),(1018,15033630753),(1019,113811198804001),(1020,7748326147773932134451),(1021,932341341542989970),(1022,837770147750289523),(1023,1085468127255675049),(1024,8633913987295756763182),(1025,111829881547431942942285874),(1029,517972787999858726),(1030,12765664862997775466522),(1031,8892371088853662294161),(1034,931005871798895180185370263648),(1038,1441283834637320248),(1039,8892389088408227872910),(1041,9187564045424532250829),(1043,129206508986507),(1045,481935193209544730),(1047,16644489273),(1048,3449209),(1049,1117025208940290107),(1050,1121528813870022824),(1051,113813010899089),(1052,3088705),(1053,3758489632),(1054,103371644061227081167429654),(1055,119311441690777),(1056,213313376354336),(1057,1085494518957400233),(1058,13872496542763753201752),(1059,481918149437284378),(1060,1117021357562339383),(1061,752164366870962246),(1062,1117010917370028089),(1063,127005875159086),(1064,16107307105),(1065,136904768675864),(1066,36574249064727902658232346),(1067,1585320401255989280),(1070,136347160117308),(1071,30239925518358),(1072,127008023109834),(1073,1040451924674601102),(1074,16174678125),(1075,950359589014364275),(1076,123708548259985),(1077,1040445325121503367),(1078,13892804747),(1080,1278013),(1082,569518312461471699435135221875),(1083,1396207697397170198),(1084,100617059246215),(1085,3579087224650907090984),(1086,1040433780786274419),(1087,72846414752956829064896679),(1088,1085464275340427320),(1089,1121520013012074529),(1090,11142315338119512449038),(1091,11142671185715952746510),(1092,34456378341592113233592338),(1093,1396182408629731366),(1094,104580717454789895864901658),(1095,121509928083654),(1096,175925820325936),(1102,136904298463385),(1105,1441218405171912736),(1106,7932807100959110078600),(1109,102814874558598),(1111,3481903),(1114,3449175),(1115,66528171753532),(1116,3416445),(1117,136905573982361),(1119,1121528813870030962),(1120,8634112177563386011744),(1122,416),(1124,34760011924705551143452694),(1125,127008023109774),(1126,15034171485),(1127,12550070355),(1128,981904029939548275),(1129,103916131229862),(1131,113813211955339),(1132,1040432130981970062),(1133,132505983885488),(1134,128653330300989),(1135,1085494515534741673),(1136,12618554794363924963398),(1138,128650578813027),(1140,118209782112370),(1142,932347939015483531),(1144,118211795427475),(1145,1085494516071653490),(1146,132506252083360),(1147,3481969),(1148,10469376032),(1149,9150593986729276547159),(1150,16174678121),(1151,1040449725315539089),(1152,65289410557456870878118033),(1153,56826413324833400894414988),(1154,118211392684167),(1155,981863891188064346),(1157,1630427866859126826),(1158,1040455773166624934),(1159,32644945066126123295170586),(1160,8265132239754171080737),(1161,103367400792108542871592982),(1163,74962293209726507833589975),(1165,1918659564040838266886),(1166,32340684347767820887670790),(1167,16643956851),(1168,3416435),(1171,1049465171377447046),(1172,113810661818503),(1173,1666398390298755122),(1175,968382784086392978),(1176,13208332681418425950255),(1177,1121528814138876129),(1179,1085495068377948360),(1180,13651113095330943262802),(1181,16644243513),(1182,96218677321870),(1185,3416427),(1186,1117010917370249273),(1189,62129588371516),(1191,136904298430497),(1193,118211594215559),(1194,981868287690743863),(1196,8707854107418469433483),(1198,136904298930380),(1204,136904298913952),(1206,614088989948012807706387939480),(1208,8634112156672665083962),(1209,100617461899411),(1210,127005875388591),(1211,8634112154473641828406),(1212,91277847448039477437923375),(1218,73752592532275843088703636),(1219,1630365194696540234),(1220,136905372786864),(1221,16174096433),(1223,132506856521949),(1225,1040449725517127830),(1227,29319845736440270149648410),(1230,100616656593031),(1239,13893189767),(1243,15101296729),(1247,1035945575932575944),(1248,136905574064343),(1249,136904298954967),(1252,13208413754460270772294),(1253,14161469587),(1254,8560329705974331457736),(1255,1040455772629491847),(1256,1121530463808970968),(1257,1058472370632253645),(1261,136905573965977),(1264,136905372827879),(1267,1035948325181448397),(1269,1053962173465329862),(1271,27448025128),(1272,13892698187),(1277,1121528812594897041),(1282,1121528814071767261),(1287,11437499272096421175334),(1289,224858248552505),(1293,8486466158039527440518),(1297,792729753094414482),(1308,14020070494803673833564),(1314,198465338834984),(1317,129207314800782),(1319,127008761258150),(1322,118207768879242),(1323,63475173277808086433841299),(1326,1441218408795824169),(1333,132506856513737),(1336,121510733349021),(1339,16711065689),(1340,9187564045425740407009),(1341,1121528814004502732),(1342,136903762043084),(1343,1121523315976560841),(1345,136903761952921),(1346,136905372786904),(1347,136905372664009),(1349,9187518998982964994201),(1350,175925820260384),(1351,17531343052985563827470346),(1355,1612416766616059942),(1357,7969754636150751019153),(1366,1044962122311327951),(1367,1035947225669820618),(1368,136903694917813),(1370,127008090284239),(1371,1666395090622799925),(1375,121510599155912),(1377,74962293200719308108980422),(1378,132506856521931),(1379,1121528813870309583),(1380,1121528814071611596),(1381,1117015867454570701),(1392,1040449725315375251),(1394,136904701575337),(1396,113812943519879),(1405,1121528813870399686),(1408,1819518574713471015),(1409,136904768463029),(1410,4464639049123836264488),(1416,136351656902713),(1417,53332421574688),(1420,213308745850927),(1421,123709555277981),(1422,1441184319908610073),(1423,222104838873135),(1424,1058459725644292241),(1425,113812741644303),(1426,127008760782983),(1429,8486322025257252274310),(1430,8633913992245169733770),(1433,123705595469969),(1434,8117409665079062012051),(1439,1040428282691272873),(1443,1693419988063158328),(1444,93469629595694),(1445,1441184319505956881),(1447,1085496166949920910),(1448,1794162),(1449,1121528813870399654),(1450,842273747645841542),(1454,136905372827849),(1456,7563957791726800871560),(1457,15034073201),(1459,16107962574),(1460,16107815009),(1462,17531121683048928624328710),(1463,56826413423925238221193362),(1465,9664602191),(1466,4543799557155107736773363735101585),(1469,127008760193063),(1471,1080987068354658362),(1473,4464639043075850993704),(1476,968374537145409671),(1483,56826413423925238221193367),(1485,842269348727054478),(1488,127558852501670),(1489,127005875372207),(1491,132503232192687),(1493,1121530463741853863),(1494,15101263905),(1500,179773641162792),(1503,136905372336297),(1508,14630527069),(1509,1121523315976298665),(1514,579425459774628592790361669766),(1515,74962293200719306162569384),(1520,118209782341767),(1526,96768768655499),(1531,117655865139289),(1535,1925234),(1537,8597218683924583137414),(1540,123709756276893),(1546,8744810635517526139046),(1548,933978),(1550,98967926202513),(1553,224306882388040),(1554,579425459663930110096941596806),(1560,113811198722191),(1566,1532018),(1567,123709756735691),(1570,118209782366361),(1573,74962256293718160435437736),(1574,842273747646120104),(1576,18438258805648117498970122),(1582,71335294362919492103053487),(1587,846779546565165203),(1591,940945655496914586780666634288),(1597,136905574195431),(1599,127007485730951),(1600,10403111055),(1602,15033032721),(1605,1058442681200550027),(1611,136905574064281),(1613,14020538893903931990076),(1616,136905372541104),(1620,1121528814138876109),(1621,136904298823840),(1622,1711431636585504828),(1623,136904298946720),(1624,136904298463389),(1628,3579087224650907131951),(1629,132506990272657),(1632,7969952794534623781014),(1633,5903665252851260743769),(1635,7261399777570449922909246547361830),(1636,136904298438801),(1638,123709823328401),(1640,103916399558813),(1641,129199126544416),(1644,96768164479022),(1646,113260167282749),(1647,108202661326189092844003375),(1648,136905372278929),(1649,1121528813869981841),(1650,1121528813870096557),(1651,932341341542989959),(1652,73752481730196617297141913),(1658,842269349196734606),(1660,824254950418817166),(1662,12618469225971206258775),(1667,12282150951),(1672,6309507128873035325576),(1673,436900295977967656),(1676,4787193425973100968219013121548428),(1677,6678442016945168629896),(1682,111829881506892948957519927),(1684,1053962166686457949),(1686,1824007880823758854),(1687,12618550336945597931607),(1694,1121523315305406631),(1702,1040455771018895529),(1703,986402131471908998),(1705,7896044216647773003834),(1706,8855504637145870639246),(1709,11585046203638290464813),(1711,136905372786737),(1712,9150598488137263218840),(1716,74962256293718160435380270),(1717,127005875372078),(1718,129206509232267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165446288b90471 0x1b8c27887b08473 0x8e41dd83790162 0x1ea43d787bb065e) (w 0x1234249811d15c2 0x42c03681fb0296 0x55421d827d066a 0xec47880ed0062)) (q (w 0x5b40b3410b8192 0x42e17580ed0216 0x22dc3dd867f16d1 0x130c3d482f90f62) (w 0xc455a80c70e62 0x10620b6cbad0076 0x3740a9845f01aa 0x55437e829305e2))) (q (q (w 0x204082845e83f7 0x47402d80d50832 0x55454587a703f6 0x3403087a90062) (w 0x59c21280230216 0x9f601d8bad02da 0x1cf4092801701d1 0x9ac16281fb1116)) (q (w 0x1ea4081843b0f4e 0x42c0068061007a 0x5b40b384250046 0xc43d780f70d2e) (w 0x330420c40e9975a 0xc40aa80f308be 0x4960858bad084a 0x49413e80e90f75)))) (q (q (q (w 0x4964c282fc81d3 0x243c0fdc2570f49 0xeec2ca8d5504fb 0xa6c08a8125066a) (w 0x83c3da818906fe 0x27c5ff8033006a 0x47402982f10136 0x5540a58051009a)) (q (w 0x1eac01887af0f52 0x34030803b156a 0x59c21280230216 0x136074816d175a) (w 0xc40aa81050101 0x59c011810b001a 0x2eb4212804d02da 0x85c4ac809e8103))) (q (q (w 0xcd454d818903ba 0x55404084610696 0x42c00680610076 0x34c0b681670046) (w 0x2eb4212804d01aa 0xcd41098d188103 0x27c01980350312 0x20410a80530136)) (q (w 0x5b402680d301aa 0x10940b3800d00c2 0xc40118155175a 0x14c0d8404d8216) (w 0x10940aa821502a6 0x25c063408182ce 0x2042618abf10c2 0xc43d484910076))))) (q (q (q (q (w 0x3403084930f76 0x59c21280230216 0x1a8a040c04d091a 0x58439d40978986) (w 0x55446288b9012e 0x1a0204bc167084a 0x1cec3da85950476 0x25c0638bff0776)) (q (w 0x1fc02987ab0f4a 0x1ea403a838f00ae 0x124419a80310f5e 0x18424987bb090e) (w 0x1094011810b001a 0xbc4026848d02ce 0x9f42d440538102 0x4741dd837f0b2a))) (q (q (w 0x2ffc02d80510f6a 0x109403087af018e 0xeea02bc7ab02ce 0x59c212806100a2) (w 0x1440a1809680a3 0x43c10780570472 0x14c465809b013e 0x1eec030808105e2)) (q (w 0x59c3d4800d066a 0x121c2488493084a 0x554085804d091a 0x3c401d80310046) (w 0x2a6a01dcc3d0063 0x522026c7b306d6 0x1baa028c0d3060a 0xcdc3d5807506fe)))) (q (q (q (w 0x24bc3da805f08ae 0x3cc31287af09de 0x52406a8b6f0c4e 0x3409881ed029e) (w 0x61c03583071206 0x1fd4018802302aa 0x28a029c167084a 0x1445b780f30386)) (q (w 0x15e01981550062 0x1e6202dc25b16c1 0x16c3db80818966 0x554249883f0f76) (w 0x14c0c480330076 0xc417881670fea 0x18543dd4097884a 0x16c3db803b0102))) (q (q (w 0x14c0c487f50066 0xc40aa842502ce 0x2060798a9a80b7 0xec19985fb00b5) (w 0x17ec06a891080b7 0x26e21287f50efe 0x244408d84c310b9 0x59c3fa803302aa)) (q (w 0x1e9c1a5804c8147 0x20405180d5066a 0x15c178809700b6 0xec00580530312) (w 0x1094098805102ce 0x1360aa80310fea 0x1ebc39884c91029 0x17f42f2834d116e)))))) (q (q (q (q (q (w 0x1eea074c7b70076 0x57c39a80e90c36 0x51c19a804d006e 0x16c04d80a301aa) (w 0x15c17880970102 0x624005803b02ce 0x1fd4212813100a2 0x344402981550062)) (q (w 0x4c402881890066 0x10943fa803102aa 0x229201bc05302ce 0x4b402881890066) (w 0x8c0aa8037001a 0x59c21287f50062 0x9ec202403780a6 0x240401983350312))) (q (q (w 0x44c09680ed0192 0x184036800d107e 0x10940b38053006e 0xc401181550fea) (w 0xc61a486088047 0x18d2011c2070045 0x16d40c0850b040a 0x17b41f18b050d76)) (q (w 0xb1c15f860707ce 0x1c2c45c871d0e6a 0xce23688c502be 0x16fa01bc3e70711) (w 0xd7c227403b803a 0x13626b8c2308d6 0x1a32029cc150f49 0x1d52009c013002a)))) (q (q (q (w 0x201202bc045008e 0x1e9202dc7970d0a 0x79c3d2408184a2 0x26e0d287a4812f) (w 0x1e92051c3b70f49 0xbe42e140d589b2 0x3b617c86b281d3 0x215a078c2f50e35)) (q (w 0x18b43ba410586a6 0x42e16885e10c72 0xac2087c58f0fb5 0x178436c84f906be) (w 0x1a543d741138162 0x4563d687b30f56 0x134c1ec86cd07fd 0x13d42f088b50752))) (q (q (w 0x1cbc21684308237 0x1ae03589fb19ca 0x1f72092c1730e21 0xdc43d2410f821e) (w 0x50e43e8c4a8263 0x1eec41785b30f6d 0x5264668064828f 0x21020a7c2510305)) (q (w 0xfd42ea41619632 0x1eb447287af0f6a 0x57c35381fe82db 0x1b6c0c1c8c50d3a) (w 0x69617c82a4830f 0x252a019c54b0065 0x1f4a0d8c8cd05f2 0x70e3e387d1034a))))) (q (q (q (q (w 0xa0c075812f14ad 0x19cc15441dd8822 0x6f611e81bc83cf 0xbe418981db01ee) (w 0x7fe11a87a483db 0x81611385670449 0x1afa0acc2d102b1 0x2843d6420788ea)) (q (w 0x85612b8ba28427 0xf2a099c1330f59 0x223c4f5421799fa 0xec42328664844f) (w 0x89c1e589eb0a26 0x62c03a8648844f 0x181a11ac54707a6 0x8ec2a48a8d1072))) (q (q (w 0x8e62f285bf0b72 0x20c4546898b0c0d 0x18c43a7874b0d62 0x179417c82390b2a) (w 0x144c26188b68473 0xc4a128c23908ca 0x1dd20dec0f7037a 0x1f344b6425b85f2)) (q (w 0x95c36881f884fb 0x2ad43d641f9810e 0x16cc12bc46508da 0x1e54469845c8527) (w 0x1ca460e805900c2 0x6ac11b8b2d11b2 0x11dc2874059810e 0x8de1eb82cb0c8e)))) (q (q (q (w 0x1a8a0a1c1430f49 0x143a152c4c305f2 0xf5c1ec86bf08ea 0x6ac2a8800c8563) (w 0x1b1c20387f8858f 0xd1c178806d066a 0xa9411a814d0296 0x57c07b87450d0e)) (q (w 0x14bc02c80eb0f4a 0x1ed43d4802302aa 0x3409787f50192 0x109431e816718fe) (w 0xa9647987a48297 0x1eea0eec1dd0019 0x119439242eb858a 0xcbe48280b285fb))) (q (q (w 0x2f8434f89cb10e9 0x63e137818e868b 0x15fa1a0cbb90681 0x1e920ebc1d70b36) (w 0xf9c611434786ea 0x14841b042918522 0x202c10e87c88693 0x17042df85490b2a)) (q (w 0x7dc193434b8476 0xd364db823883ef 0x9421a9c54906cd 0xbc3d2425185f2) (w 0xd665a786b4805f 0xd7e059808b065d 0xc616685ef0061 0x92e160824b0655))))))) (q (q (q (q (q (q (w 0xdc41b3c9fb0311 0x7ac67c818886d7 0xdbe2478a8683d7 0xb4a1b8cd5f0625) (w 0x276a169c66908ee 0x22143da43758be6 0x8c01987ac8713 0x21e04380da8067)) (q (w 0x36e13382fb0d8d 0x1f7c3ed89130fad 0x1f431f865484cf 0x150c09940118022) (w 0x1f605886ef0bc2 0xf2a099c58513c1 0x24c42a48337158a 0x35e4b880d70fbe))) (q (q (w 0x174208dcb130235 0x48c60c42fb8a46 0x122c05e85b0871f 0x1dec0708266817b) (w 0x239448f81de84cf 0x1cac0efc7a90f66 0x8ec47a439189ea 0x32bc3b985148727)) (q (w 0x32aa1cfccb10a32 0x15a44c743b19046 0xede3a987590a26 0x1e921dcc21b110d) (w 0x7c43d241f383e6 0x6a60d487a483e3 0x1e92045c08b0f49 0x9543d241ad835a)))) (q (q (q (w 0x97610d825c84ab 0x1e920f7c1ef0f49 0x8bc3d241ab8356 0x8b611687a4845f) (w 0x1e92044c0890f49 0x1fc3d2422b8456 0x68e0d187a480ff 0x1e92129c2530f49)) (q (w 0x23b43d242298452 0x6ce10d81b28777 0x1e921e5c6c10f49 0x24f43d242098412) (w 0xff659087a487ef 0x1e921ffcb2b0f49 0x2cfc3d24403897a 0x102e5cd87a4880f))) (q (q (w 0x1e92206cba70f49 0x2e243d244159446 0x107641b87a48833 0x1e92213cbed0f49) (w 0x86c36244299862 0x10c646c87a4885b 0x1e9221ec6d30f49 0x33e43d2444f99ce)) (q (w 0x116e67a87a488af 0x1e9222ecc5d0f49 0x35b43d244638ffe 0x11f63ec87a488ef) (w 0x1e921aec35d0f49 0x86c05f44839916 0x121e5e587a4817f 0x1e921aac3550f49))))) (q (q (q (q (w 0x17743d24447888e 0x124640f87a4891f 0x1e92251c7790f49 0x237c3d240218042) (w 0x12de43587a4896b 0x1e92083c1070f49 0x15c43d244b992ea 0xb8e10d82e2897b)) (q (w 0x1e92001c0030f49 0x1fec3d244bf8d26 0x72e0e587a48983 0x1e921f7c3ef0f49) (w 0x4ec3d244d390f2 0x135e30287a48277 0x1e9223cc4790f49 0x273c3d244d989c2))) (q (q (w 0x53e0a787a489c3 0x1e92272cce30f49 0x10cc3d241e983d2 0x139e28087a48867) (w 0x1e92274c53b0f49 0x86c3f744ef8fee 0x13c640787a48437 0x1e92280c7930f49)) (q (w 0x20c3d2424f849e 0x7e00f87a48107 0x1e92043c0870f49 0xdac3d241eb83d6) (w 0x141e3fe87a486d7 0x1e921a2c3450f49 0xb1c3d2450f91fe 0x85610a87a4858f)))) (q (q (q (w 0x1e921afc35f0f49 0x32ec3d241f983f2 0x16602c87a48a3b 0x18ca291c0230f59) (w 0x3494294453b88da 0x34b40c045298a3e 0xbe401987748a8b 0xba429140338f52)) (q (w 0xbe43d788cd0cda 0x142c27985bc85d3 0x148c11d865f0a92 0x57c3ba833d0e6a) (w 0x20bc17c80330f6e 0x1ea43d887bb0f66 0x104452b40338542 0xa8414c87a88823))) (q (q (w 0xc41d4867a8533 0x22e435387350fca 0x57c234847111ee 0x1ecc37686b9118a) (w 0xe4c19e43a985f2 0xea43db82f902aa 0xa6429182a1105e 0xce3dd87a90066)) (q (w 0xab43c480e50d79 0x79216bc2d7032a 0x1f7c378856f0082 0x1e24072863a8083) (w 0x92c15e804083cb 0x1f8c1ef82430df6 0x3dc343815f0d4e 0x1d6c2a484388083)))))) (q (q (q (q (q (w 0x117c19b83ed0a6e 0x1a5c15680dd08c2 0xcf627a86ff01ee 0x1ea41c9c5770305) (w 0xfb636d87b687bf 0x1062bb83df0082 0x164a19ec4930679 0x18740e883790b2a)) (q (w 0x1ec446686830b12 0x9ac29187af07ea 0x14b43d486230873 0xbea234c04108c3) (w 0x190c31d86f907f2 0xb244e142fb8c8e 0x4e2164c48b0e06 0x4e2249c2f90f36))) (q (q (w 0x1ea431182f91962 0x11a60aa803308d2 0x1e2407282dd0c75 0x102279c78b055a) (w 0x1d7a020cbff08d2 0x2c4c27b83650bd2 0x197409587b11792 0xab432180a7027e)) (q (w 0xaf437e813905ba 0xbe40ca823d047e 0x188c3d98313072e 0x1a9c3d4826b0726) (w 0x194434b815f0e8a 0x80458940a781ee 0x8060af87450992 0xb5a053c0a717fd)))) (q (q (q (w 0x20ec2b7828f0582 0x3dc34b868708b2 0xe3422e85be85af 0x8ac2e043658b46) (w 0x1c6434d8d5a88bb 0x354c070810e88d3 0x3863ee87ad0ef6 0x2a0c1ba8a7b0c31)) (q (w 0x21e0fd8086821f 0x29e5ff8461014d 0x25742898a870a29 0xcc02080a706ca) (w 0x328428b876288c3 0xbe411d82410272 0x10405387a90626 0x118623086230066))) (q (q (w 0xec60aa80230761 0xcc02080a708c2 0x8043d7446197fe 0x394330812a8a17) (w 0x156435582dd01c6 0xab2296c0f70ca2 0x1f5a0f2c78b03ca 0x162a2a3c7df19be)) (q (w 0x8740f2455386de 0xc4c341839705ba 0x9ac2a987ad05f2 0x1a1c34b86510f52) (w 0xf7c0af80f70d4e 0x29c23080410066 0x7963e687768083 0x99a020c04117fd))))) (q (q (q (q (w 0x11840198caf113a 0x1042918155014e 0x99c084813884cf 0x32c431180b10db2) (w 0xcc053804102aa 0x11b40a3404197fe 0x44a053c7bb0f62 0x61c3d4411388da)) (q (w 0x79a0a3c5770f6e 0x283c17a82f3036e 0x3dc34b87751076 0xbd416e418784d6) (w 0x66c33a863f0cd2 0x38c2ab85e70af6 0x18e434e869701ca 0x231407b85590e16))) (q (q (w 0x247c174419b84d6 0x10fc49541b78f76 0x23142ac819b1242 0x9ac15083170a46) (w 0x14c43dd87b70f52 0x6da0cdc1470082 0xa843dd83170c46 0x11fc1d68468836f)) (q (w 0x7dc33686a7083e 0x247c45182f901da 0x16b42bb87cd0eee 0x78a0f3c26b0f76) (w 0x19dc33e82a902f6 0x1a6c44580170c8a 0x1a9c090811f0d22 0xbdc2e782df10aa)))) (q (q (q (w 0x14c42bb81e70f1a 0x358208fc26b0f76 0x8c0aa8163088e 0x1f34350815c8243) (w 0x47c0aa817b8242 0x1eec18b87a9036e 0x47e0cd80410542 0x1a5c32884c71121)) (q (w 0xab20cdc2f90d62 0xbea0dbc0e50326 0x66c07b41d383a6 0x47c150882f03c7) (w 0x2b9208fcbff0f52 0x158a0f3c0d51a5e 0x14a43d741f78aca 0x1041c982678872))) (q (q (w 0x1852154c4f50e56 0x79c0c4861903ee 0xfd407f877b1506 0x1f743ed853d0f5a) (w 0x1b643118041023e 0x1eb431180b10552 0x3fe020811f0a7a 0x3fc0abc39302ad)) (q (w 0x1cac133852281ff 0x188c0f3c04109ea 0x2dfa07fc0ff0f52 0x59c07f83fd0726) (w 0x1ea207fc0ff07fa 0x3fc0ab81e783ce 0xfb43d440ff8c46 0xb6c16e81d282af)))))))) (q (q (q (q (q (q (q (w 0x78c18f82bd0582 0x1a5c328872b036e 0x9ac29180f709ea 0x7de0f3815683a7) (w 0x2a1207fc62301fe 0x188c07082679506 0x47c07f8ac71046 0x13940b383930082)) (q (w 0x38608f80ff0082 0x1f6c58984651509 0x3fc31182a98fba 0xb6e1c98041023e) (w 0xb6c011813300e1 0x47c02080ff01c2 0x1041b882a881c3 0x4ce07f8623023e))) (q (q (w 0x5960b28ca904cd 0x594298857703a5 0x10407f80e10266 0x188c0fb40e1823e) (w 0x10408f87a307be 0x38631181e701c2 0x10207fc79b09dd 0x3840a3811f1266)) (q (w 0x1ea431184928083 0x2ffc020811f01c2 0xde420e87688083 0x21ea070c98707d6) (w 0x1942f581d707ce 0x1ecc3d888e50732 0x250c0af86a70496 0x1edc0c1826b118a)))) (q (q (q (w 0x27c208fc0410f52 0x51e4c381338756 0xbe418683230a59 0x34942f285eb0f6e) (w 0x13d439585210b9a 0x109409f852304d6 0x47c3da87b30f52 0xbfc628411f8082)) (q (w 0xaf41238a8e82cb 0x1240b2877508b2 0x1f8c1258343130e 0x1a9c3ef89710fc2) (w 0x104462894302be 0x74e2e3881a8093 0x14220f3c0e90eed 0x79c35781098212))) (q (q (w 0x136a024c049023e 0x27043d641e785f2 0x1ebc2e688030bc6 0x1ecc29085cd123e) (w 0x9ac0c184f50e56 0x1263d4811f0092 0x57c35383110f75 0x10407f81de83ef)) (q (w 0x6642a6879e8553 0x14cc37e87c306fa 0xe0c17c89870d1a 0x14842e887ab0dae) (w 0x250c37f815f0e8a 0x1cac1358523118a 0x1ed43d987b709ea 0x13d4395811f0552))))) (q (q (q (q (w 0x12602080490f52 0x6544bc831d141d 0x1f5a08fc26b0d8e 0xde41e28075079a) (w 0x24c44c38205066e 0x25c43f087e3032a 0x1bfc07b86870fbe 0x104462894309ea)) (q (w 0x1b6c41041998092 0x8160cc80490082 0xaa613581db0d05 0xbe40ca84f30a45) (w 0xaa440c82050336 0x1944024819904d6 0x10407b86870d2e 0x14c417581868093))) (q (q (w 0x218c2f189da8333 0xeac0328bc90c62 0x1ddc3db82f90b2e 0x1a9c5b381e70f62) (w 0xb0c0c1815f0e8a 0x1ea40cc8531030e 0x1abc09c41838092 0x79c3bb82f91666)) (q (w 0x1ea40c382c30306 0x57c35380490a62 0x1ed43f887b68093 0x4e63d482f90082) (w 0xc8c29684a90361 0x148c3a385eb061a 0x9ac17c8425027e 0x1ed409c85fd0f6e)))) (q (q (q (w 0x4e602487a90082 0x1ed43db82f91935 0x1240aa87a90272 0x126020815f0e8a) (w 0xc04033413982ae 0x63448d41838b2e 0x88417982f501c6 0x4f4363803f088a)) (q (w 0x1a1c3da838903b6 0x3dc34b826b036e 0x1edc12185230082 0x12609c80490f52) (w 0xaf4180871d00cd 0x90c3d086fb02be 0x2d440d840e38de6 0x10402487a90f6a))) (q (q (w 0x64c15541398f6e 0x61e175825a827b 0x6363db81a50f69 0x1243d482990bfa) (w 0x155438540498082 0x2e0c1d286cf0d7e 0x1d1c36181810846 0xc43e18531048e)) (q (w 0xea435b8a5d05f2 0x20bc3dd87b70f6a 0x22e44a187a90542 0x57c39a86a7118a) (w 0x1e6c02080490a46 0x12602481390c42 0x4f209cc7cd02c5 0x29142ae413d81ca)))))) (q (q (q (q (q (w 0x75411e856e8303 0x6666af883a8327 0xb5c31d831d05b9 0xcf43d680e50f12) (w 0x47c15687850f16 0x194434b8687032a 0x47e161826b01ee 0x1f220d2c0410721)) (q (w 0x2efc01081d110ca 0x82102c83b0476 0x1a0c11d81d1177e 0x1ea413582a10626) (w 0x9e216bc049034a 0x1a9c193883b05fe 0x9e627a86ff02be 0xaf416dc2c1198d))) (q (q (w 0x1f7c0ca819304f2 0x1242d687e112e2 0x13d437f80f70d0e 0x47c0cd42df8082) (w 0xb5c16f82a91032 0x10407b81a50bfa 0x2c04331812a823f 0xbe4296868d0dfa)) (q (w 0x1eac1fc83830672 0x7e40eb85cd0ba2 0x59c2908803027e 0x12415087b3084a) (w 0x47c3da852302aa 0x23144a184f50e56 0xaa43d4826b0082 0x69602087b50f52)))) (q (q (q (w 0x6941cf804103bd 0xb5c0aa84f50e56 0x25c406b8546834b 0x13d437f80490542) (w 0x47c29181a50082 0xb743c4863a81af 0x66c17c81950f16 0x9ac0db82a91032)) (q (w 0x69408f852301ae 0x3dc34386970ca2 0x20436e40d78082 0x4c401d8020823f) (w 0xcdc54b8ac48043 0x30620cdc3d307a2 0x61c3d881a58402 0x144a0dbc7a901ae))) (q (q (w 0x8ec24f810f11b6 0x61c07483130eee 0x1243d480d7036e 0x43e4f38ac881d3) (w 0x86404f806d0b55 0xdfc36585bf00ea 0x7ec3d58b510f5e 0x18840b387b303f2)) (q (w 0xa843da852302aa 0x3a402080d70092 0xaac2b58010813f 0xc8c1348b19007e) (w 0x98c0ca80fb108e 0x24417c82a30d06 0x194434b81670f66 0x1ea404f81db01ee))))) (q (q (q (q (w 0x4607480410f6a 0x5543108cb10065 0x23d2008c01101d2 0x23f432f403383f6) (w 0x8ec291815f0e6a 0x27e3e6815c807f 0x5ec3d840d78242 0x20bc3dd86b7007e)) (q (w 0x57c35380110542 0xfe14c81550092 0x16ba074c9ef0841 0x1be42928057027a) (w 0x8f411f88470c8e 0x78c15182f904c6 0x14c416287a903b6 0x3dc32886970022))) (q (q (w 0x1043da803f0a46 0x59a01fc7bb0532 0x664024405789ca 0x344a090c03f0022) (w 0x178422c876907d2 0x2624232823b03f6 0x1f7409082c1150a 0x486008803f0092)) (q (w 0x48209ec38b07a1 0xfc008804906e2 0x12401f801100ae 0x14bc2e98c7a80af) (w 0x440248057017e 0x15e020803f0542 0x127c16183130ef5 0x262411d8a851076)))) (q (q (q (w 0x1240088057007e 0x55450285188243 0x10401f80570242 0x2622008c0490022) (w 0x1c201fc55f10fe 0x1ea2020c52f0f06 0x188c024c7b70292 0x1eec1a387b080af)) (q (w 0x15c090c0110f4e 0x213c07784be8293 0x1ec4149817b9276 0x443d387b70f76) (w 0x50c3d341878292 0x52400881870a5e 0x1ec426b8850830f 0x440a481870f4e))) (q (q (w 0x10c425688008293 0x66600887a6830f 0xc4c03281b90521 0x1b8c16c880c80cb) (w 0x250c27a872b0162 0x3820dbc3f5118a 0x1f843f187dd12e2 0x96a070c8c51286)) (q (w 0x1ec43da88e500ca 0x1bfc07087b70f66 0x41a02bc05709ea 0x2d44024406583d2) (w 0xeac1c3404980ae 0x10c40f982c680af 0x66406c805701c3 0x61a083c1490092))))))) (q (q (q (q (q (q (w 0x41c02b81df8356 0x70a083c0490332 0x5240838bff0bfa 0x2ffc0c341498022) (w 0x41c02481490356 0x15e43d8404980ae 0x7aa02bc0110f4e 0x1fd400683ab12e6)) (q (w 0x41e23b802b02ce 0x52600880490f4e 0x7fc4b9824f0311 0x1b7c3d781d11a9e) (w 0x14841e88379036e 0x59c3fa87b30756 0xf4a0c3c5230056 0x62412781ff00ba))) (q (q (w 0x115c0c38b510132 0x15c29581670756 0x1ea401181490f6a 0x4402487a70056) (w 0xac25f87f480af 0x59c02c842480bb 0x1e9c02e802302aa 0x12402b80998022)) (q (w 0x7ac4b9893a8093 0x11dc0f386e7001a 0x3dc35887b7003e 0x1ea4024815f0e6a) (w 0xeac0f340578332 0x1ea407b86b100ae 0x1c0c07a814080af 0x300c30c41418916)))) (q (q (q (w 0x5041e8838d12ba 0x11dc311801f001a 0x15e0cc80570092 0x15c084c3ab0211) (w 0x11c41a8405797fe 0x247c3738845099a 0xe543d783f50962 0x1c743dd852306f2)) (q (w 0x1ecc17087450e6a 0x5720a4c0b10dc6 0x1edc0a4841d0272 0x12402b87a901fe) (w 0xe6c49d405797fe 0xeac28485d905ee 0x1bfc299833707a6 0x1edc27a854b0a42))) (q (q (w 0x1eec3d487b50f66 0x30fa09cc0570092 0x15c31483d10896 0x42609c81090092) (w 0x252c49d87430a11 0x1ed43db825b05f2 0x4e602480570f52 0x1ea20dbc8e90019)) (q (w 0x70e2fe818d831a 0x42608480570272 0x1edc2a5824d0fd1 0x4e41d586028273) (w 0x1eec3d9815f0e3a 0x4240f1c15501fe 0xb1a02bc04900ae 0x2ffc07081098112))))) (q (q (q (q (w 0x15c0cc8049003e 0x7a6297814281c3 0x8ec12683ab19b1 0x1edc1bb82f9092a) (w 0x6640d587bb0f52 0x77a0f5c0e100ae 0x664070802f0212 0x7ac2fe818d00ae)) (q (w 0x934637410981c2 0x16440e837705f2 0x1884358871d0e8a 0x1eec07b815f0f6e) (w 0x55402487a901fe 0x4408487a70046 0x1eba024c0e100ae 0x22c2368b131496))) (q (q (w 0x6641af80b30f5a 0x1f3439140578f76 0x1454336893b0c46 0x247c17c834d0986) (w 0x1eec3d480570f62 0x2ac419a40578092 0x1d2202cc36f14fa 0x341bc89731aa6)) (q (w 0x1eb423b83d107ea 0xd9406c849100b2 0x188c3ed84c90a0e 0xcd2045c1990092) (w 0x3861b78a7d01ea 0x100c6a989730311 0x13241bc85870e92 0x26fa07ac6230fb6)))) (q (q (q (w 0xfd407a8aaf150e 0x22400680e10f5a 0x3643ee87db0116 0x15c311850706ca) (w 0xcd2045c1990092 0x2d743098619085e 0x1641e885871806 0x3d61b280d90922)) (q (w 0x66402480e10851 0x73406681168213 0x25cc07584fb0bf6 0x1512066ca830c2a) (w 0x92412280df0596 0x19e436a8105132e 0xfd4066877708de 0x1ebc46687630852))) (q (q (w 0xd9406c81090f5a 0x141c07a83ab0c46 0x22c024819900ae 0x106c19a408b8f62) (w 0x32ac54385131636 0x3d41d5808b12ba 0x12402b83650a0e 0x9443d440578332)) (q (w 0x15c02487bb0242 0x2d3c0708a1a8117 0x22c314863d001a 0x66402b802f0092) (w 0x37e02b8629027a 0xcc40978a7101a1 0x1e34237815a81a3 0x1eb406887b10eee)))))) (q (q (q (q (q (w 0x2b2406680e102f2 0x9dc0c440cd8c7a 0x334199810f023e 0xbc06f83ab0852) (w 0x22c02b86290a0e 0x18a41db81990092 0x15e02480570116 0x1d5c5a888e90e99)) (q (w 0x11641ac823b0852 0x15c3d482f917fe 0x192045c1990092 0x12423e81890102) (w 0x3360db8c2480cb 0x622068c4090611 0xa0c068811f0262 0x3465ff8b5100aa))) (q (q (w 0x15403280cd0852 0x22c06c8bff16a2 0x15e0cc804900ae 0x119426185131199) (w 0x5ec17c80ed0cda 0x1eec3d4891f0c46 0xb1a045c19900ae 0x15c0cc808b005e)) (q (w 0x14bc4868a4f0796 0x66402b81ab0116 0x14bc04085a4805f 0x141c045cb530312) (w 0x6ac024802f0a02 0x15c152819900ae 0x103a017c0490332 0x125c0b140578056)))) (q (q (q (w 0x15c019851b13a6 0x33601181550f76 0x14640b1849d0a29 0x48406fc0330a36) (w 0x1e9c0aa8049019a 0x172066c011005e 0x146202ec4f101ae 0x293c04c80d78a2a)) (q (w 0x3340d5805d0a5e 0xbc3d381550092 0xec4083405d8022 0x3fc0c387b481db) (w 0x141c02480ed0f52 0x4401787a700ba 0x6ac280808a81db 0x12402e850701da))) (q (q (w 0x35a02ec0110f4e 0x55404c808b94d6 0xbc066805d17fe 0x34400640cd8092) (w 0x15403280ff0132 0x33406c8bff16a2 0x12401787a700ba 0x1260ab802f8022)) (q (w 0x5540a48aaf0a35 0x15c5ff87a90046 0x66402487b70f76 0x90c2a587e880bb) (w 0x1c743db87bb0f66 0x176017805d02be 0x1cfc3e282130ec5 0x1eec3e6893b0eee))))) (q (q (q (q (w 0x5c43b1406582be 0x56419487770482 0xbc032878d05ee 0x57c35387a90f76) (w 0x150c3118bc880cb 0x1bbc3dd832f0f5a 0x1ec400887a70162 0x1d8a04cc05d00ca)) (q (w 0x1ea404c80851696 0x1ec4059815f0d4e 0x1eec02e802f00ca 0x160204cc0110f4e) (w 0x2ba44d783790e66 0x1ec405988c51286 0x1e9c3dd805d00ca 0x2643da81db0022))) (q (q (w 0x86a066c7a9005e 0x2640668075010a 0x1a1c03287b10166 0x443d387bb01ee) (w 0x20ca042c05d005e 0x15c28d89d3092e 0x55402e87bb0f52 0x2143d380230a46)) (q (w 0x1d40da40998022 0x1ed402b860311ea 0x55402e87bb0f52 0xbc04c80f70d0e) (w 0x17600880850f4e 0x1eec3d8825719a5 0xe6c3e0408580ba 0x1ebc1fa82390c9a)))) (q (q (q (w 0x1edc22a86230f5a 0x1eec3d48bff0db6 0x216042802f00ba 0x1e8434382f301e1) (w 0x1edc12180f70df6 0x2663da81db0a62 0x218411a83791215 0x4aa066c1db069e)) (q (w 0x196c331804d0002 0x8fc58f80ab0c8e 0x1c343548847047a 0xc4c085868310ae) (w 0x250c06687ad05f2 0x1b6437786a70d0e 0x57c07b88c500fa 0x2143da81db0162))) (q (q (w 0x95c008802f0f52 0x1ec2000c7bb00ba 0x21404c800100ca 0x1ea4008805d005e) (w 0xbe427e83c88003 0x95c3d78bc9123e 0x1ea43dd87b10c46 0x1745ff80010a46)) (q (w 0x13f43a286a2809b 0x11943d784c305f2 0x13428d86230a32 0x5543d487bb17fe) (w 0x1d1a026c0010a46 0x1fa435b82f90c02 0x1ea43dd87b70486 0x1ed40af871d0d4e))))))))) (q (q (q (q (q (q (q (q (w 0x8d2032c02f009a 0x1ebc29784f9066e 0x1b6429187a90296 0x1ed407b86870162) (w 0x443d3802f009a 0x1743d882570002 0x1904208407d8f76 0x1ada042c63d001a)) (q (w 0x166c44482cf047e 0x2f2427b861d051a 0x2ac03e80850f5e 0x1a0c4238261023a) (w 0x109401587b105f2 0x1ea40ed87bb0fea 0x1343da815f0d4e 0x443d38001005e))) (q (q (w 0x55402680650116 0xcd2000c05d0002 0x126401a828b0cde 0x3407587410192) (w 0x8c0aa80d9104e 0xae3fa8167084a 0x17a41d38127006d 0x13dc2c4861d0bea)) (q (w 0xbe43db87b11792 0x148c2bb83bd07ea 0x12431187af0f52 0x1e6c4a7403597fe) (w 0x40248035006f 0x1361478182806b 0x1ed40ed83430f6d 0x17601780350f52)))) (q (q (q (w 0x1963fa863d03b9 0x1fa202ec05d0f65 0x62c02e85410a92 0x14bc0af86e50e3a) (w 0x1ed40ed87b70486 0x1763d4802f006a 0x1943da81b10f6d 0x66402e80d9084a)) (q (w 0x1ea401a80490002 0xd60008049006e 0x142a024cac507a1 0x1ec43d480010c46) (w 0x1f242ca817e80bb 0x1ed40ed87b3006a 0x6943d4802f00ba 0xdc43d887a90002))) (q (q (w 0x17601a80010f52 0x35341e8809504b9 0x24cc4c48ac50a5e 0x32bc3b6855f0f46) (w 0x1e34650851680fb 0x1b842e4823b0ec6 0x23143288a8d1696 0x3dc3d786a70e8a)) (q (w 0x6f203ec07d05c2 0x7b43da408585f2 0xbc008807d17fe 0x66402e80350f52) (w 0x2d744df405d8002 0x1f2436f859506f2 0xdd402a836680fb 0x1ed40ed807d00ca))))) (q (q (q (q (w 0x8c06c87b30056 0x59c67087f5084a 0x1b458181528057 0x24dc1338189053a) (w 0x1e8c2508a8518f6 0x1ea4670802b0abe 0x6643fa842502ce 0x5540008035005e)) (q (w 0x402e803700ba 0xae0c586e48003 0x202a017c00116cd 0x152c31187b51a0e) (w 0x6643db87b30f76 0xdec13787bc806b 0x1dbc08a80170672 0x1ebc1a2883d0f5a))) (q (q (w 0x231449086e1006a 0x2c436c864f0e02 0x1ecc3d587bb0332 0x51200bc0010f52) (w 0x17143d6867105a2 0x1eac3dd86230f6a 0x1ecc17087350f6e 0x66432787010f52)) (q (w 0x1e3201ac0170002 0x20f433881590142 0x1d8c00b80dd006a 0x2c435386d907c2) (w 0x1ea43d587b705c2 0x664000802f0f76 0x270c26184ba802f 0x1ea40af87450916)))) (q (q (q (w 0x1ed201ac017005e 0x43d540378d1a 0x1cdc232861880ab 0x62c2a482b901ba) (w 0x15419c868d0a66 0x193c38087b50a42 0xd43d681990c46 0x1e3201ac7b3002e)) (q (w 0xbc3d78cc90b92 0x57c3a280f70ca2 0xd400b80b10dc6 0x3dc35887a903ce) (w 0x1dda01acb51002f 0x284666878d02b2 0x1ac43d48001018e 0x1f04376405581ee))) (q (q (w 0x187a02ec7bb1276 0x17602e806590d2 0xf843b180550f5a 0xbc3dd87ab0f6e) (w 0xd601a80170002 0x5c01a8bff0385 0x1943b140178f66 0xd63d083e11276)) (q (w 0xbc00087ab0f6e 0x332419f4055802e 0x1edc37d82f70f1a 0xbc02a87a90f56) (w 0x1c8200bc0170002 0x1ea417086a705f2 0x5c00887a70f6e 0x1ecc02e8522802f)))))) (q (q (q (q (q (w 0x1eac19f802f002e 0x16340b740558002 0x443d381ab0476 0xbe41f8862a80bb) (w 0x147c02e891f0b96 0x443d385230286 0x1a9c3d587bb07b6 0x1ea417087450e3a)) (q (w 0x1545ff84f50e56 0x199a02ec0170002 0x31bc26e81690b3e 0x2974018862b05a2) (w 0x90c35b82f90fca 0x1c7439a874500ba 0x1eec17083db0d4e 0x43d587a9002e))) (q (q (w 0xbe01785030122 0x443d381e909ad 0xddc17c8c6e8063 0x1a9c01882430d6e) (w 0x23140af88f71172 0x1ea43dd802f0c9e 0x43d58b7300aa 0x45b1402f8f6e)) (q (w 0x15665888828063 0x5c01781550062 0x59c658815c802f 0x5c3db402f82aa) (w 0xadc68d8286802f 0x240d780ef005a 0xc600887a702aa 0x1a8a02ec4790105)))) (q (q (q (w 0xc4c35482f91972 0x9644ce818880fb 0x2cc01680ef1a36 0x1eec00b87cd0f62) (w 0x1e9a016c0110f4e 0x20e00b8011042a 0x1a9c3a283d900f9 0x1ea43dd808305c2)) (q (w 0x1f343d880010f56 0x44042407d805a 0x1cb415281db0f52 0x1e9c01687a900fa) (w 0x1ea2016c0170022 0xb6016893b04b6 0xb40b5893b04b5 0x1f34642402d8f52))) (q (q (w 0xb43b180010f56 0xb449d8396805b 0xb63d4815f0d4e 0x1ec202ec05d0165) (w 0x1afa02ec05d00ca 0x137c26e85a10692 0x16b448f84a50c62 0x1c0446288b90f66)) (q (w 0x191c27a88310c9e 0x24ec02e8763048a 0x116400b80110f4e 0xbdc3ba82cf059a) (w 0x1ed203ec7bb0f52 0x22e403e8bff071e 0x1ea4462869d0dc2 0xbdc23d845880fb))))) (q (q (q (q (w 0xb43c6807d0f52 0x81a03ec0110f4e 0xf6426a85e107ae 0x1d8c32380650f62) (w 0xb341678241047a 0xbdc3dd877508b2 0x24ec00087ab0f52 0xb43c682f70eea)) (q (w 0x59a016c07d0f52 0x5c02e807d813e 0xb400887a70f76 0x1fd4019816280bb) (w 0x5a019c155002e 0xcc02e807d042a 0x17601680110f4e 0x1b2c19080470cd5))) (q (q (w 0x140ec80790446 0x112405480e70cb2 0x3dc39b86d90d0e 0x3c2918011086e) (w 0x1eec3d880b308da 0x1eac3d480110f4e 0x17401685230002 0xc6a002c1030f66)) (q (w 0xb4002800f8f9a 0x148c3d480171066 0x262c1924005805a 0x57c35380170e16) (w 0xd5a023c7bb08da 0x1ed429781db0056 0x2332015c0230002 0xc401588b70c46)))) (q (q (q (w 0x1ea43dd80470646 0x59c3d884250a46 0xac18f853a8057 0xae3dd85230f62) (w 0x2ac11e823f1111 0x1b1c423817d051a 0x1bdc0dd86e48063 0xc417a82f30642)) (q (w 0x3dc34386390e16 0x2ac322403183b6 0x211c03c807b0cee 0xb3c1dc819d0d8e) (w 0x76c0188323063e 0x1ec4236802b0e5a 0x148c3d487bb0022 0x1eac07b86870a62))) (q (q (w 0x174016800f0002 0xb42918833000a 0x8da002c0170f52 0x23941cb81d70372) (w 0x1ba435386230f6a 0x142c327870102be 0x1ea44628943034a 0x1ddc3d980010f56)) (q (w 0x1400887a708e6 0x1ec42a98016801f 0x3e0028001001e 0x62c2a480530b75) (w 0x1ed4472868d0a66 0xc4c3d7823b0c46 0x193c38087a90402 0xae3d481a5002e))))))) (q (q (q (q (q (q (w 0x1a34016c383031d 0x239406d80318d8e 0x1ebc11e86230f6a 0x1ea410082f90626) (w 0x1b5c01588c51286 0x1ecc00087ab000a 0x14da023c00f0f5a 0xf5c10e84670382)) (q (w 0xc4c042811b072e 0x16b4008802b008e 0x1ecc3d587a9002e 0x57c35387ad0dae) (w 0x14007864f0e02 0x109c006402b8002 0x23940c5801f0aa2 0x17042a485330a6e))) (q (q (w 0x1ecc3d483130476 0x193c38087ad0dae 0xac3d88001001e 0x7e00b80110f4e) (w 0x24c3c68cc90ec5 0x1ebc09186cb0626 0x2ffc5a887b50a22 0x1ecc3d587a9003e)) (q (w 0x19440af87450f5a 0x3c46286e101ee 0xac3d880050002 0x1ed44728030803f) (w 0x172458e87af0c46 0x3324032878d0eee 0xc4c5a5823d0ec6 0x1ecc3d587a905f2)))) (q (q (q (w 0x1d1435387ad0dae 0x1b8407b865102be 0x400788c51286 0x7c01587b1000a) (w 0x2c7429385388063 0x8f411f81db043a 0x19418980850eee 0x1ec400f80310fda)) (q (w 0x193c35387010056 0x3c3d686d702be 0x400887a90f66 0x3c1b88016801f) (w 0x452007c7a9000a 0x188c00686411986 0x8c0aa80010906 0x7ec00887a709a6))) (q (q (w 0x190415c401f802e 0x1ed4346835d0316 0xe7c2128167003e 0x1e9c0aa80170066) (w 0x1b5c3d980050022 0x7e000800f0a46 0x1ebc08a8a771959 0x40af87450046)) (q (w 0xae3d482f90f62 0x36c0eb802d0d8d 0x188c3da88e50d1a 0x1eac3d482f90056) (w 0x23144a186d70f66 0x1400785230002 0x5540028055003e 0x1b40a9401f801e))))) (q (q (q (q (w 0x19fc5418b0301a6 0x10942508a8509f6 0x157c00781550fea 0x29e40028017003e) (w 0x8c00080710a5e 0x7c002855f001e 0x13c1b5401f802e 0x622015cbff16a2)) (q (w 0xb645f806b039e 0x14017801f17fd 0x8cc1394031801e 0x2ac5a887af195a) (w 0xc43da88470d8e 0x1ec40af82f90e8a 0x1ea41ba802d0056 0x188465887ab0fea))) (q (q (w 0x148c3d3802f003e 0x142fe800f02aa 0x600b80010022 0x1605886d90249) (w 0x2007c2d50001 0x21245a340118c4a 0x1cd43e888250e12 0x189c000401782be)) (q (w 0xae13a8000803f 0x2016c27b0001 0x7c4000402f860a 0xce09b80008063) (w 0x2023c1350001 0xbb4000404f85ce 0x156096800080a7 0x9c202ec2ef0001)))) (q (q (q (w 0x30f4000406b801e 0x1e6172800080db 0x203dc0970001 0x9fc000407d83de) (w 0x21618380008107 0x2045c3bb0001 0x2cd40004091919e 0x2560078b6c8127)) (q (w 0x204bc40b0001 0x2dbc0004099972e 0x2865d08000813f 0x2a3a054cc4d0001) (w 0x319c00040ab801e 0x3263298000818f 0x2066c43d0001 0x3c09440d188b6))) (q (q (w 0x35e455800081a7 0x206dccd10001 0x18c000408d811a 0x39e25e800080c7) (w 0x2001c0030001 0x9400040ed8276 0x26e04d8000804b 0x2077c00f03c1)) (q (w 0x1364000407380e6 0x3d60a7800081e3 0x2081c4e70001 0x2d54000410589d2) (w 0x60288000820f 0x622007c00f02c9 0x1314012405187ee 0x4260cf8062804b)))))) (q (q (q (q (q (w 0x254a085c9390f69 0x3364014850511a2 0x1f4a004c0090882 0x1f3a014c4b30622) (w 0x1e9a04ec09d1116 0x4cc2be410f861e 0x1ed41bb885111ca 0x4432787130f66)) (q (w 0x45e3d88b6900da 0x1afa08dc4a30b81 0x6441b0847506b6 0x239442b862f0b32) (w 0x1ed43d78bc9123e 0x1d1438087b30f76 0x57c32786e90e6a 0x1b43d3801f0022))) (q (q (w 0xf4c27f80488243 0xfd41f984808093 0xe742c483a10247 0x15402e412586f2) (w 0x8ac016878d05e2 0xf4400685df08b2 0x4940c4823b135e 0xfa416181310042)) (q (w 0x2f243b182050bc2 0x3b43d787b30f6a 0x4842fe801f010e 0x3d608b80f50022) (w 0x116418089ef05a5 0x6e434c80210476 0x81458984c907ca 0x1f443e589770ece)))) (q (q (q (w 0x1d1438080f50f9e 0x3dc0af864f0d62 0x4842fe801f010e 0x1ec403681170022) (w 0x8608b808702ce 0x48a07ac1210f61 0x17841eb83d90586 0x2f243d582050786)) (q (w 0x1e9c3d987b50f5e 0x3d43d8806d0bfa 0x440108117003e 0x9402540218206) (w 0x3d619b884a8097 0xcb426785990e4d 0xfcc1fd806b0d16 0x1aa406185cd06c2))) (q (q (w 0x3dc35882a10bca 0x193c380815f0e6a 0x201440884f50e56 0x148a08bc8c11026) (w 0x205c46081170e2a 0x7c008804b100a 0x954054404b8042 0x26c00384190012)) (q (w 0x1c5fb8114800f 0x7c5b487bb0166 0x1b43d8804b0042 0xf5407a8b48800f) (w 0xd0c1d5837903a2 0x20242908907130e 0x27bc22c4009900e 0x14dc35f810d0a9e))))) (q (q (q (q (w 0x18c2c4818b07e6 0xf441e98379066e 0x1a641d583e307ce 0x1ac440c8d290ee2) (w 0x24380874501ee 0x1edc0af864f0e26 0x300c58140098022 0x2a403e886d00ba)) (q (w 0xeac0688189184a 0x342025c0d90212 0x51c428409b8756 0x2438987b311ca) (w 0x2600887b70c9e 0x2ce011804b02cd 0xeac28e801d03fd 0xccc08f40d183f6))) (q (q (w 0x62446b805881eb 0x16604481090ec2 0x8bc031410d81e2 0x47e00887b4822f) (w 0x43606c810d0019 0x9dc07080f50311 0x122070c109021a 0x38400440498a42)) (q (w 0x11ac347806a81c3 0x1eb42f086991006 0x22400680a51792 0x14843d783a30092) (w 0x2406c80110542 0x57c3a280f70d62 0x1cac32787130e02 0x47c3d980e109ea)))) (q (q (q (w 0x8400380110166 0x3ba003c7b1003e 0x80c056804507e6 0xf5c2be83190cae) (w 0x23942888bc9032e 0x1ecc3da87af0f56 0x193c38980b10dc6 0x1ec4003801f0022)) (q (w 0xc5c0a2400780da 0x1ecc1a187b48013 0x1260e880218f6e 0x110c22840ad8022) (w 0x8ac01d40b38f5a 0xee00880ad06b2 0xb414f84050bf1 0x62452a80cb05e2))) (q (q (w 0x8ec12a845308b2 0x57c353807d00f6 0x1eac0cb87ae8197 0x1c4c070c7b30f6a) (w 0x440e8803b0c9e 0x24a4227403b803e 0x1f342ef878e81df 0x5bc11d84530656)) (q (w 0x9843f5809d0316 0x5c01482f100ba 0x57c35387bb000e 0x193c38080f70d2e) (w 0x4401d84f50e56 0x12345888632802f 0x2b142898465155e 0x43a014c573131e)))))))) (q (q (q (q (q (q (w 0x5c08d809d8476 0x1eea00bc03b0f76 0xddc20b403b821e 0x3d63da87ab0f5e) (w 0x14c00bc01700d9 0x1f4425987d2821b 0x243dd410f8faa 0x3be07783fe8013)) (q (w 0xd8438a84cd0035 0x23942a58a390b3a 0x1ed448f87b70f5e 0x1cd43a287010f66) (w 0x1eec1de815f0c9e 0x46c12a80288037 0x1c3dd80110036 0x2200dc01f021a))) (q (q (w 0x5b2004c15f0e6a 0x15f42618595122e 0x1ebc288831911ca 0x243d987b50f56) (w 0x2c432786e30e26 0x1c00f801b0022 0x5ba00bc017023a 0x1b200dc1c9038a)) (q (w 0x18dc3c64017802e 0x42a014c7bb062e 0x1cac3d9891f0122 0x5c008852309ea) (w 0x8c0aa827c802f 0x5e00b806c8217 0x4e206fc15501bd 0x4363d987bb0006)))) (q (q (q (w 0x46e3d9816d0f55 0x261a08fc8710a11 0x2394125800f070a 0x1ebc01087b70a12) (w 0xeac3d987a70f6a 0x23144a180ad01de 0x7c00880f70d62 0x18641b686a4801f)) (q (w 0x46c245858b0662 0x5c003800f0043 0x1a007c01f0022 0xe72056c017017a) (w 0x144c5ea89bf086a 0x5cc3d740bd950e 0x2f4232849f0886 0x1c00b80ed003e))) (q (q (w 0x4405687ad001e 0x154c008811a815b 0x1c00b801f001e 0x253a007c06d015a) (w 0x3a056c1551812 0x1d42076c007175a 0x257422180050c1a 0x3b40568465093e)) (q (w 0x148c0aa8007002e 0x16036800f0046 0x3e66e85c30ef9 0x17d4406837f0f39) (w 0x1e5c4aa8636802f 0x2c4371800f002e 0xaca007c0f70d62 0x624045819f020e))))) (q (q (q (q (w 0xbc04284590476 0x1b2056c02505e2 0xcaa024c0110092 0x41c045823b0bfe) (w 0x1f3402487bb00ba 0x1ac40128007015a 0x1dda056c00501ee 0xbc43ba82d1188a)) (q (w 0x3ac49d40ed80ba 0x8ec15a808b001a 0x174178877508b2 0x2ac36f40eb804a) (w 0xa3c46e86c9059e 0x116419581fd06f2 0x22411d805107a2 0xac083803d0116))) (q (q (w 0x2b402487bb01d6 0x1b401280f70d62 0x309201ec011000a 0x1f407881170282) (w 0x140368025000e 0x3ae164806c815b 0x174077c2f10a11 0x1c075804b015a)) (q (w 0x1401e8011003e 0x20c3df84c08097 0x4401e80ad0096 0x78c00f800500da) (w 0xd6201ec011000e 0x1f4083848f045e 0x1172025c005004a 0x1f40258c25124e)))) (q (q (q (w 0x12e5618005004a 0x144c11680270575 0x204054898f06b2 0x12c23185730b82) (w 0x1c002801f1586 0x62413b8c24804f 0x1ec03e80f1022e 0x12e0028109004a)) (q (w 0x25a458d81070341 0x94245870300b2 0x1c3b6804b01a2 0x12e008800500da) (w 0x126c3a6822d00c5 0x1db40128c25017a 0xf2a02cc005000e 0x12c02c8089169e))) (q (q (w 0x44002803d004e 0x134c0798874804f 0x21d201ec2d10eee 0x8ec0b781a9055e) (w 0x3b4041803d1076 0x46c03687bb0046 0x9c00f804900da 0x8201ec0050022)) (q (w 0xf40368021803e 0xf60088027000e 0x744024c01f01c1 0x9c036864f0e26) (w 0x8ec5eb404b8022 0x1c9a02cc2f108b2 0x1bd4198842b0986 0x10342df83150b2a)))))) (q (q (w 0x118c02c805d0056 0x37c008804b0f76 0x14003803d00da 0x1c01385528097) (w 0x9c08d803d0096 0x9e00f806d0022 0xeac284403d80a6 0x12e22c823b03fe)) (q (w 0x16615d8c81012d 0x14012886d0019 0x9c02582f1018e 0x1c74086803d000a) (w 0x20ea025c01102be 0x21d411d80f31276 0xf40138005082a 0x103))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6678442016945235763340),(1,9731162145),(2,15436529710),(3,15436873774),(4,1117024664419745907),(7,38884340952080835247458581007531507738),(8,235),(9,517972787932028935),(11,856725235101832721025060167706),(13,93469830881326),(14,1941675),(15,219),(16,9187532517479099777139),(17,1761313),(18,113811735502894),(19,15436300334),(20,1441288232415494176),(21,12282405043),(22,12148170899),(23,12685058205),(24,15771983918),(25,14698111115),(26,9150598432603804917792),(27,1053905541636079654),(29,136351656050720),(30,15436439598),(31,75264524655623514420068519),(32,75264524655623515628224627),(35,14698111123),(36,13356496678136182628394),(37,1117024664419950638),(38,911160140858074423098671046704),(39,1548443),(40,810742502336348206),(41,1400987),(42,10537361555),(43,8486511194034660122657),(44,824256599485014062),(45,8265123215508593377328),(46,103366039781530),(47,113813211979915),(49,16711606438),(50,15100747921),(51,7464223873909382567510261274902572),(53,1378131176279400466),(54,114),(56,9187564043226314358990),(57,99515668496417),(59,113259361722383),(60,1548459),(61,11611234350),(62,11476754478),(63,79724190720046),(64,41210733363348076436161770499573399584),(65,12282388627),(66,12684992669),(67,1085481321864765486),(68,113809051181102),(69,113811265773614),(70,136905372786857),(71,113259563843727),(72,712787),(73,990891434562527379),(74,1697298636805591089158),(76,6936795525814429106327),(77,113811064496174),(78,100067437387808),(79,6936795525814429106322),(80,15571148966),(81,132506654679086),(83,9150666047628023357472),(84,100617327837352),(85,1918668573440794230794),(88,428),(89,846825948315760501563214159942),(91,343),(95,9187564043226314096687),(97,63779392733266),(99,103366375325843),(100,227),(101,337600155340112704807024855384441403850784),(102,986385086827159598),(105,126115634181390342),(106,1121523314097201198),(107,10537361542),(108,136903090692231),(109,12684951709),(111,132506251018273),(113,4169450605496899067936),(115,8892154900677513232430),(116,4132543606551738818600),(119,131954080088096),(120,94018043166766),(122,1080992568060788778),(123,432),(125,463901001343385614),(126,117659959230615),(127,1121520016165290017),(129,15032762401),(130,10469359649),(133,74962034905763281720549409),(134,111230326070599012875354145),(135,74962256307204765497393206),(137,299616249887948637348582506528),(138,8486484176286730051672),(141,8634112174271495782515),(143,131951865495584),(175,413),(176,1747463179363278880),(177,10201727009),(179,15033565217),(183,96768433111086),(186,131957099659312),(192,36271907132028932963270696),(200,13208413748962376736809),(201,11142315362309238022189),(205,108207753240108960928555046),(209,127004935774254),(212,100616522227758),(213,127005875298350),(214,127004801294382),(217,1035920284480225327),(220,1612345298024603689),(227,74962256293718162583183475),(229,1040455770146414638),(233,8855491124144945102947),(242,15100780568),(250,70730425516595134570651674),(251,136343468826656),(253,132503030603822),(255,96768432914478),(260,103915459821614),(261,67704310532953211643822112),(262,1085497268072366281),(267,103370795438887662946811991),(272,1360149213027319846),(274,1360113478899384334),(275,4888640138428559196232951429267488),(276,97318256042030),(277,97318255845422),(279,94019452526638),(280,1049465720663236750),(294,16107307057),(297,97318121644078),(303,131953543487632),(307,1121528813870219417),(316,2434166482140456045197816488050720),(320,9187577554023921016974),(322,819754100241612915),(339,1396146674501828646),(341,1396146674501730326),(342,1396146124410372118),(344,15054128497742792220704),(365,59485386977857125768495071762244272166),(369,1035941725024346159),(382,15201202603551998869529),(391,66524144861216),(392,1441218405239021600),(395,12214804537),(396,12766200854575686836250),(403,175925887434784),(413,108203104088588605979025455),(416,212949263467218823329530314758),(421,8891848616315936186415),(425,1693481567559557236),(426,1040455773166034990),(427,8523413693231168536710),(441,8154379702874804502676),(443,16108044397),(448,1121520016703504534),(451,16107962512),(460,1053968764427460658),(469,113809185431598),(483,34760565381073707878440974),(487,113813011087375),(503,127007485648942),(512,9187523502031762809013),(515,1040428282355720238),(518,132503232192558),(521,981902380739747955),(522,792727003308638254),(530,15033663521),(534,9187564044321865908271),(537,9187564043226314006574),(545,117659959230487),(550,108208011521560239305146455),(556,4026925088),(578,1103481976277581939),(579,1121523315976249390),(580,1441237650249211936),(597,123709890822259),(602,1085494515199189038),(603,1040445324785672238),(604,127005875388462),(613,65894057930196371574030368),(624,1040455772629164078),(625,8855473083357954695207),(629,123709890822301),(631,113809922834465),(634,420),(635,63778184716348),(636,12618090910408166268998),(637,136904768389235),(642,972895730300936330),(644,131951059501088),(647,1040449725315293230),(648,128657490829387),(657,704545),(663,15705333875),(685,66196068168295132548989075),(698,9150666051479267508390),(708,53332421525578),(718,63779258458189),(723,72544072590571531473723507),(731,61964384938171274156474513),(737,32989040082969),(749,33853797224871843798065199),(752,53332488683552),(760,1117024661198209056),(762,517964540790104090),(764,136355885252723),(769,123708950970510),(793,66528171720760),(805,3449143),(807,424),(820,216057524879400),(822,522468138336845856),(831,1121528813870358728),(835,3547439),(836,3186995),(838,517972787932479526),(843,3547447),(847,8486470663288824971398),(852,175929981050912),(854,15100772385),(856,3547457),(863,224306009833544),(875,126457662332999),(876,3514711),(881,3514715),(885,409871001766641678),(887,3514721),(888,463901001410535438),(893,62126433886240),(895,3449191),(896,3481959),(903,16175136817),(905,3481963),(906,544998783407841367),(907,594278926746589194618074308696),(917,3449203),(924,126034796857422979273547858),(938,58830449360938),(942,15975704609030874193934),(949,123159933321309),(960,8265118744350733107257),(963,891425033308082321392344514600),(968,66497856869814173953056908),(976,62126165450784),(977,136905372786861),(992,136349643120727),(994,15201202550773159034905),(996,517973337956999210),(998,15100780697),(1011,69823509831548701609443443),(1012,1657456619972001840),(1018,15033630753),(1045,481935193209544730),(1047,16644489273),(1050,1121528813870022824),(1053,3758489632),(1057,1085494518957400233),(1062,1117010917370028089),(1065,136904768675864),(1071,30239925518358),(1075,950359589014364275),(1078,13892804747),(1083,1396207697397170198),(1088,1085464275340427320),(1089,1121520013012074529),(1094,104580717454789895864901658),(1111,3481903),(1115,66528171753532),(1117,136905573982361),(1122,416),(1124,34760011924705551143452694),(1125,127008023109774),(1126,15034171485),(1136,12618554794363924963398),(1138,128650578813027),(1148,10469376032),(1149,9150593986729276547159),(1158,1040455773166624934),(1165,1918659564040838266886),(1166,32340684347767820887670790),(1167,16643956851),(1176,13208332681418425950255),(1181,16644243513),(1185,3416427),(1186,1117010917370249273),(1219,1630365194696540234),(1225,1040449725517127830),(1252,13208413754460270772294),(1254,8560329705974331457736),(1256,1121530463808970968),(1264,136905372827879),(1271,27448025128),(1289,224858248552505),(1308,14020070494803673833564),(1319,127008761258150),(1333,132506856513737),(1342,136903762043084),(1343,1121523315976560841),(1346,136905372786904),(1366,1044962122311327951),(1370,127008090284239),(1371,1666395090622799925),(1379,1121528813870309583),(1381,1117015867454570701),(1392,1040449725315375251),(1405,1121528813870399686),(1409,136904768463029),(1416,136351656902713),(1425,113812741644303),(1426,127008760782983),(1443,1693419988063158328),(1444,93469629595694),(1459,16107962574),(1466,4543799557155107736773363735101585),(1469,127008760193063),(1493,1121530463741853863),(1597,136905574195431),(1599,127007485730951),(1611,136905574064281),(1624,136904298463389),(1628,3579087224650907131951),(1636,136904298438801),(1644,96768164479022),(1648,136905372278929),(1652,73752481730196617297141913),(1694,1121523315305406631),(1702,1040455771018895529),(1716,74962256293718160435380270),(1717,127005875372078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x20405c80c10d3d 0x6a408d8081804e 0x7c025802700b2 0x1c7408680050022) (w 0xe62025c01102be 0x12c1308097923e 0x89a025c06d0022 0x1eb419b8081128a)) (q (w 0x1ed447287150d1a 0x6a43d987af0f76 0x9c02c801f0316 0x4402580df00da) (w 0x105202cc007000a 0x1640158083081a 0x9c002803d0096 0x21b4063800c8057))) (q (q (w 0xf40138025009e 0x440158021000a 0x1eb2002c06d000e 0x4429781c7014e) (w 0xaaa003c0050206 0x110c58880b316f6 0x1a5c01487a70f9a 0x2c407b86d90d62)) (q (w 0x442978005038e 0x13ba010c007003e 0x1c010801f0216 0x8603680078022) (w 0x744012c01f01e9 0x860088021004f 0x43c0fb80db0209 0x32403682f10396)))) (q (q (q (w 0x14008802100ba 0xae08881628053 0xf6006809d0115 0xb40c4809b0be1) (w 0x12dc3dd81cb007a 0x14bc0108029000a 0x20bc153403d8022 0x142ba818b0f4e)) (q (w 0x1a5c297802904c2 0x23a025c01101ee 0x101c1428b4904a6 0xf402581850346) (w 0xf60108029000a 0x94c05a80bb0055 0x614203801b050a 0x1401e81550096))) (q (q (w 0x6e03680210052 0xd3c486822f07a5 0xa61188cd88043 0x110a015c8fb00b5) (w 0xac46480dd0232 0x1eb456581770ed6 0x144c67484a68057 0x17e43c8802b0c06)) (q (w 0xe741d98333075e 0xf4c19b83d106f2 0xe42df823b0456 0x7403c820d0042) (w 0x624043807d003e 0xfbc078807b0146 0x1400d80310a5e 0x6241f780f1005a))))) (q (q (q (q (w 0x1ec00d80050146 0x3c406585be8057 0xc4297800506aa 0x1cd201cc01b003a) (w 0x1e9c1628b4702be 0xe44e685490f76 0x6c002801d041a 0x7601580310a5e)) (q (w 0x74015c0df0205 0x1344336401d8036 0x20bc3d7891f0f1a 0x7c17880db0073) (w 0x1400d84b500ba 0x62c0b7403d803a 0xc3c34b823b054e 0x1e9c3dd82c501ee))) (q (q (w 0x7600e803d04c2 0xe63c683030071 0x1b400d802b0039 0x1ebc26885f48037) (w 0xae029801a803b 0x179441788cd0415 0x35c3c6403d8f76 0x22343d6882b06aa)) (q (w 0x1b8c3da87af0f56 0x14bc00f80070162 0x6c08e80050022 0x11c019800c800f) (w 0xe2019c005096e 0xcc00284b701ae 0xea019c01b0056 0x6c06680398476)))) (q (q (q (w 0xb1444040478056 0x30405c845f08ca 0x194007404b882a 0x1e9c02587ad007a) (w 0x10543dd8055011e 0xac00d811d03fe 0x11c0198011000e 0x37c0b3400f8072)) (q (w 0x7ec02a84148067 0x1c06f8033084a 0x1b4015801b001e 0x35a46a68d6a800f) (w 0x3e00280070192 0x14bc42180a90971 0x1c007803100f6 0x39c25c401b800a))) (q (q (w 0x1c00781ab0036 0x2382003c06d000a 0x1864007c465016e 0xa41e983370f5a) (w 0x14003801f0042 0x104a00dc0310a5e 0xb414f80c50bee 0x152412681748043)) (q (w 0x6c11783ab0a82 0x6e00280310a5e 0x9a014c1d101e9 0xa200dc0310036) (w 0x3c3d640278062 0xcd42db825e801f 0x8414f80fd0bee 0x1e400f80cf005a)))))) (q (q (q (q (q (w 0x121c0c480f111f2 0x8a4527823b00f6 0x1c46580310a5e 0x6e002801b0456) (w 0x6e00d801f004d 0x74400284e10049 0xa7a010c0310a5e 0xbc2ad8b750bee)) (q (w 0x29fc2128167019e 0xb4002800701fe 0xc039402582aa 0x62401080f10036) (w 0x1c018852f090e 0x1eb200dc07b000a 0x14c00d401d803a 0x1f9c2d380f88037))) (q (q (w 0x17424282808043 0x2d2406481cb01b6 0x22c11d88f90112 0x6c0028007001a) (w 0x2644338992804f 0x3540c4808500ba 0x26c1c34029869e 0x5bc0c5885e8057)) (q (w 0x13ac22181510422 0x2d401587cd0f4e 0x62406d805d04c2 0x4429781cb14fe) (w 0x6c00280070052 0x26c08f4029804e 0x4429781cb0312 0xa600d80050052)))) (q (q (q (w 0xae002850f0a11 0xcdc1e983ab01dd 0xa6c30a802b001e 0xa4016805d05e2) (w 0x7c00d8007004e 0x9e06d809e801f 0x54426185e10f61 0x122c232806f0053)) (q (w 0x214003845f14fa 0x11407280d28057 0x1e9c07a888d055a 0x2c407b86e30d2e) (w 0xac3d683570316 0x2641308867016a 0x2940c4808500ba 0x4429781cb004e))) (q (q (w 0x7c00d8005027e 0x3c5b34027801e 0x116403f824c8057 0xbc4185800d0412) (w 0x5bc69e85048063 0xc40058189041e 0x122c002852f0396 0x219c1c0400b800e)) (q (w 0xac005805d0132 0x44013801b000e 0x170c03287768017 0x1741788b67023e) (w 0x6c00780270f4e 0x22340228094804f 0xab405280e501ea 0x7f40138261050a))))) (q (q (q (q (w 0x1eb41ab818b0312 0x3dc00586e30d2e 0x14bc0e587a70162 0x7c00d80050022) (w 0x1a4014400b801e 0x11940068a7d0916 0x2d9a013c0070c2a 0x62c1568443093e)) (q (w 0x3dc34b802706ae 0xa5414b86150f4e 0xbc02e8261005a 0x2c0648005000e) (w 0x1e02013c00f0036 0x119445d848b0e2e 0x91c02280aa8053 0x1eb43db80f5111a))) (q (q (w 0x116419382c10052 0xa24178829b0c2a 0x1ac405886e30f4e 0x110c43b402981ee) (w 0x2d9c2458c9706ae 0x17413082970c2a 0x1e9c07b86970052 0x2c01380110192)) (q (w 0x14003801f001e 0x3e06b800b8036 0x1e32010cae10041 0x7c0078021003a) (w 0x47400280110a5e 0x134418c400f8016 0x1b8c00ec7af0f1a 0x47400880d70162)))) (q (q (q (w 0x2e005801f001e 0x6b45a480c91649 0x26c1d58050801f 0x8407f81668043) (w 0xaf40334021800e 0x1edc0018377049a 0x36c02e8261054e 0x3dc34b818b0f4e)) (q (w 0x4140fe815f0e3a 0x72c01083570312 0x17f429880110a5e 0x6c007800b0046) (w 0x1eba001c005000e 0x1b8c06b87ab002e 0x7c00880210162 0x2c2918003023a))) (q (q (w 0xe002801b001e 0x1fd40b380610001 0x9407f84ef001a 0xdca000c00702aa) (w 0x534221810309da 0xb414a82ad0202 0x554017805d04c2 0x41ab818b0f4e)) (q (w 0x414002852f0046 0x2c00180f70d2e 0x44002801b001e 0x35c44184248003) (w 0x3c00581550002 0x1b400280070036 0x1404688348003 0x2e14b8c7a8007))))))) (q (q (q (q (q (q (w 0x59c3b584cb03e9 0x35c01f804100b6 0x1194005805d023a 0x170411d8a8503f6) (w 0x10cc0d680031606 0x44297801f0142 0x1c000806d0abe 0x6ac0314001800a)) (q (w 0x600280070002 0xde4001c3cf0f55 0x261c19b83bf044a 0x654472868d0486) (w 0x22bc3d987a70f6a 0x44462864f1286 0x99415e82a6800b 0x64c16d8278800f))) (q (q (w 0x1c00881d31042 0x13d445787010c96 0x1f4c40d84e30c9e 0x242fe8001000a) (w 0xcdc59186d6800b 0x1a341218987044a 0x1ecc3da88e5032a 0x193c4a188af0022)) (q (w 0x1e9c2918001118a 0x3a2002c0050f6e 0xc44304860b06d2 0x1e16286a70e6a) (w 0x2613282bf054d 0x2e32787010335 0x4c2cd80431235 0x3e07d87c90eaa)))) (q (q (q (w 0x247400a870f0de1 0x242a4826d001e 0xcec0c889310b9a 0x1eec3da88e5032a) (w 0x193c38087b3123e 0x427a872b0c96 0x2600280110f4e 0x3ec0df81d50301)) (q (w 0x2c3d9400f8de2 0xf043d5400b80ea 0xd8c55b800f0016 0x23940ca833b1262) (w 0x1c0439587b30f6a 0x4008864f09ea 0x1400485fd0b5a 0xb0c42940058f4e))) (q (q (w 0x179400340099076 0x1734136891c800f 0x3ec00785e50322 0xd8c27a872b156e) (w 0x1c0419d81950d1a 0x64155400b8c9e 0x192c007800b062e 0xd8c27a872b156e)) (q (w 0x1c0419d81950d1a 0x2401d400b8c9e 0xf143d68583043e 0x1d41e987ab0dae) (w 0x239438985ad0016 0x193c380833b0a92 0x6543da868d066e 0xf1400140098f66))))) (q (q (q (q (w 0x90c4c386f106f2 0x1a3419b80090f6e 0x1ecc3da88e5032a 0x4008864f0e26) (w 0x8fc00340038f4e 0x1e3dd815f0076 0x14c43db837701c5 0x2600880010006)) (q (w 0x242d680bf000d 0x429780030a62 0x18a001c7a70022 0x1c740264007834e) (w 0x17f40af87a10df6 0x90c00887b50013 0xd429880010f6e 0x43db87ab16ce))) (q (q (w 0xf7466487b08017 0x1d72007c0010912 0x27243d683c101e6 0x3c3dd893b089a) (w 0x1ac437f83e10ec6 0x148407b84f50f42 0x1ed4121800b0f66 0x400887ab0f6e)) (q (w 0x1c1c3c3400b8006 0x6e4007c66900c6 0x116441d830105fe 0x5627a86ff0bfa) (w 0x182418e8cb9116d 0x57c39a83d90bb6 0x179407b86b10d52 0x1c42008834802f)))) (q (q (q (w 0x157c00380c915f6 0x20ea003c0030016 0xac400b84591426 0x14fa00bc0b10dde) (w 0x1bac19b851306a6 0x144c17e87768033 0x144400c807700ca 0x7c29784ab0f5e)) (q (w 0x5c3d8801114d6 0x1eec48f815f0e6a 0x2c2d68531000e 0xf1a003c0010f56) (w 0x1eac00f87af095e 0x332446640178f6a 0x7c3d7801d078e 0x1b8c3da80c3002e))) (q (q (w 0x5412087630162 0x1eac00387b311ca 0x400585ad0022 0x17ac00740178006) (w 0x8f427a86ff0bfa 0x122007c015047e 0x540078017043e 0x4447288c51286)) (q (w 0x4001800b0b5a 0x582005c0070f66 0x30c057806b0d12 0x1ac42f286a9012e) (w 0x1eec00880f711ca 0x400387b30016 0x18a003c0030542 0x61427d400b9756)))))) (q (q (q (q (q (w 0x56031842d0366 0x57c39a85e50c0d 0x2200bcab508ca 0x133435f40098486) (w 0x28e44f7859d0aaa 0x1eec167891f0fd2 0x1d1400f87af0012 0x57c3d086fb0e3a)) (q (w 0x43da87b70486 0x5a004c0110a62 0x2b1c55687bb0a92 0x24008852f000e) (w 0x178c4668738802f 0x13e423289d10a26 0x24433f87af066e 0x14bc53f801f15f6))) (q (q (w 0x1b6446287ad0012 0x443da80170162 0x1f140f24019800e 0x1ce43d884d10f1a) (w 0x7c3d783f50226 0x231400c87bb123e 0x2400b87ad02be 0x1ed400383bd0a62)) (q (w 0x4c1a040098022 0x884112854d03aa 0x4e12185350a72 0x62c031884d0571) (w 0x4e0dc843b0026 0x172c2f1800b123d 0x1eb400f87af07ea 0x1e8437d828f0026)))) (q (q (q (w 0x1a1c47283bd0f6e 0x13d439586ff01ee 0x443da80090f66 0x2e00180070002) (w 0x20ea009c0d90029 0x25c13089450696 0x4e3da87b30026 0xfd42e5800f123d)) (q (w 0x4c3d6801f0f5e 0x13d4395800b0b5a 0x4400487b311ca 0xe0008003000e) (w 0x17c1da80930019 0x27843d182670312 0x18a003cc7f19c2 0x85a004cce105c6))) (q (q (w 0x1ec42c483790a1a 0x1ebc1fa80b10db2 0x2d9c0018523003e 0x3606480708017) (w 0x7c3d7891f09ed 0x1eec2368633063e 0x148c011800d001f 0x4e4178632801b)) (q (w 0x5540068007001d 0x10940b387b10a46 0x1e00580030fea 0x18c008818b006d) (w 0x11b400f8114801b 0x1b5c002800d0f76 0x1c3d987b10046 0x12006c0030a46))))) (q (q (w 0x3400080070012 0x600181670016 0x1eec23680570025 0x1ec4003800d0002) (w 0x18ca000c0030a46 0x1f343dd893b0f82 0x55400086ad1962 0x3680030a46)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h40 h55 h59 h61 h79 h92 h95 h96 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4121,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1081 18),Z2091,Z3086⟩,⟨Z330,Z1274,Z2247,Z3538⟩,⟨(R Z564 u79 79),(R u62 (R u32 Z1515 32) 62),(R u63 Z2399 63),Z3789⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1867,(R (R Z2724 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1151 u55 55),(R u34 Z2131 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z404 u104 104),Z1341,Z2269,Z3595⟩,⟨Z626,(R u32 Z1620 32),Z2499,Z3828⟩,⟨Z949,Z1905,(R Z2776 u50 50),Z3958⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1190 32),Z2175,Z3321⟩,⟨(R u65 Z450 65),(R u32 Z1399 32),(R Z2324 u111 111),Z3642⟩,⟨Z694,(R Z1768 u33 33),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u18 Z985 18),(R u40 Z1965 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4025⟩⟩,⟨⟨Z275,Z1235,(R (R Z2221 u111 111) u123 123),Z3446⟩,⟨Z522,(R Z1473 u61 61),Z2356,Z3735⟩,⟨(R u32 Z793 32),(R u34 Z1801 34),Z2679,Z3896⟩,⟨(R Z1044 u17 17),(R u40 Z2021 40),(R Z2962 u123 123),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z2100,(R (R Z3093 u59 59) u64 64)⟩,⟨Z342,Z1288,Z2254,Z3553⟩,⟨Z598,(R (R Z1548 u96 96) u126 126),Z2448,Z3799⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1875 u33 33),(R u125 Z2735 125),Z3937⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,(R u98 Z2151 98),(R (R u125 Z3175 125) u126 126)⟩,⟨(R u1 Z421 1),(R Z1364 u59 59),Z2276,Z3615⟩,⟨(R Z639 u15 15),(R (R u32 Z1630 32) u64 64),Z2525,Z3835⟩,⟨Z960,(R u40 (R u34 Z1916 34) 40),(R (R Z2801 u114 114) u126 126),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1199 32),(R Z2191 u59 59),Z3331⟩,⟨Z486,Z1404,(R u62 Z2332 62),Z3684⟩,⟨Z718,Z1779,Z2647,Z3875⟩,⟨(R u82 Z1008 82),Z1997,Z2922,Z4038⟩⟩,⟨⟨Z282,Z1247,Z2226,Z3488⟩,⟨(R Z534 u15 15),(R u125 Z1491 125),Z2364,Z3758⟩,⟨(R Z799 u15 15),(R u34 Z1813 34),Z2690,Z3902⟩,⟨Z1052,(R u40 Z2029 40),(R u62 Z2971 62),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4135,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),Z2109,(R (R Z3118 u123 123) u128 128)⟩,⟨Z353,(R u18 Z1303 18),Z2258,Z3572⟩,⟨(R Z612 u92 92),(R u63 (R u32 Z1562 32) 63),Z2474,Z3805⟩,⟨Z926,Z1887,(R u125 Z2746 125),Z3945⟩⟩,⟨⟨Z176,(R Z1176 u95 95),(R u98 Z2158 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u65 Z434 65),(R (R Z1388 u92 92) u95 95),(R Z2297 u61 61),Z3619⟩,⟨Z652,(R u98 Z1736 98),Z2594,Z3849⟩,⟨(R Z964 u81 81),(R u98 Z1937 98),(R u40 Z2875 40),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z227 65),Z1212,(R Z2196 u59 59),Z3339⟩,⟨Z492,(R u32 Z1413 32),(R u62 Z2339 62),Z3716⟩,⟨Z722,Z1790,Z2655,Z3880⟩,⟨Z1023,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z4045⟩⟩,⟨⟨(R Z294 u66 66),(R Z1256 u17 17),Z2231,Z3496⟩,⟨Z547,Z1500,(R Z2378 u126 126),Z3763⟩,⟨Z821,(R u98 Z1839 98),(R Z2696 u114 114),Z3913⟩,⟨Z1064,Z2067,(R Z2989 u50 50),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R Z2115 u97 97),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z400,(R u82 Z1331 82),Z2265,Z3582⟩,⟨(R Z616 u92 92),(R u32 Z1607 32),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3816⟩,⟨Z937,Z1894,(R u62 Z2761 62),Z3952⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1181 u95 95) u119 119),Z2166,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z443 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u125 Z2308 125),Z3635⟩,⟨(R Z667 u79 79),Z1763,(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z237 65),Z1224,Z2211,Z3427⟩,⟨(R Z509 u66 66),Z1464,Z2344,Z3722⟩,⟨(R u32 Z789 32),(R Z1795 u97 97),(R Z2670 u50 50),Z3884⟩,⟨Z1037,(R u40 Z2016 40),Z2948,Z4054⟩⟩,⟨⟨Z316,Z1265,Z2240,Z3517⟩,⟨(R Z559 u79 79),(R u62 (R u32 Z1504 32) 62),(R u63 Z2388 63),Z3774⟩,⟨(R (R Z828 u79 79) u96 96),Z1852,Z2706,Z3923⟩,⟨(R Z1072 u81 81),Z2080,(R (R Z3012 u114 114) u126 126),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4122,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1083 18),Z2093,Z3087⟩,⟨Z332,Z1277,Z2250,Z3539⟩,⟨Z565,(R u62 (R u32 Z1516 32) 62),Z2435,Z3791⟩,⟨(R u82 Z906 82),Z1868,(R (R Z2726 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4159,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1153 u55 55),(R u34 Z2134 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨(R Z405 u104 104),Z1343,Z2270,Z3596⟩,⟨Z628,(R u32 Z1623 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3829⟩,⟨Z950,(R u40 (R u34 Z1906 34) 40),Z2782,Z3959⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1191 32),Z2177,Z3323⟩,⟨(R u65 Z452 65),(R u32 Z1400 32),Z2329,Z3644⟩,⟨Z707,(R Z1769 u33 33),(R Z2644 u123 123),Z3868⟩,⟨(R u82 Z997 82),Z1969,Z2912,Z4030⟩⟩,⟨⟨Z276,Z1236,(R (R Z2222 u111 111) u123 123),Z3447⟩,⟨Z528,(R u125 Z1480 125),Z2357,Z3739⟩,⟨(R u32 Z794 32),(R u34 Z1802 34),Z2680,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1046 u17 17),(R u40 Z2025 40),Z2965,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4129,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),Z2102,(R (R Z3094 u59 59) u64 64)⟩,⟨Z345,(R u18 Z1290 18),Z2255,Z3559⟩,⟨Z600,(R (R Z1552 u96 96) u126 126),(R u40 Z2450 40),Z3800⟩,⟨Z917,Z1880,Z2736,Z3938⟩⟩,⟨⟨⟨Z139,Z4165,Z139,Z139⟩,Z1158,(R u98 Z2152 98),(R u62 Z3194 62)⟩,⟨(R u1 Z423 1),(R Z1366 u59 59),Z2280,Z3616⟩,⟨(R Z640 u15 15),(R (R u32 Z1631 32) u64 64),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3837⟩,⟨Z961,(R u40 (R u34 Z1917 34) 40),(R (R Z2804 u114 114) u126 126),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1200 32),(R Z2193 u59 59),Z3333⟩,⟨Z488,(R u32 Z1406 32),Z2333,Z3686⟩,⟨Z719,Z1780,Z2652,Z3876⟩,⟨(R u82 Z1009 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4040⟩⟩,⟨⟨Z287,Z1248,Z2228,Z3489⟩,⟨Z541,(R u125 Z1492 125),Z2368,Z3759⟩,⟨Z814,(R u98 Z1827 98),Z2691,Z3906⟩,⟨Z1053,(R u40 Z2031 40),(R u62 Z2972 62),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4136,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),(R Z2111 u97 97),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u40 Z363 40),(R u82 Z1319 82),Z2259,Z3574⟩,⟨Z613,(R u63 Z1566 63),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3806⟩,⟨Z934,Z1888,(R Z2749 u119 119),Z3949⟩⟩,⟨⟨Z184,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u65 Z437 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2299 u61 61),Z3620⟩,⟨Z653,(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),(R u40 Z2878 40),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),Z1214,Z2198,Z3341⟩,⟨Z497,Z1418,(R u62 Z2341 62),Z3718⟩,⟨Z723,Z1791,Z2656,Z3881⟩,⟨Z1025,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u125 Z2943 125),Z4046⟩⟩,⟨⟨(R Z296 u66 66),(R Z1259 u17 17),Z2233,Z3498⟩,⟨Z548,(R u32 Z1501 32),(R Z2379 u126 126),Z3764⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1840 98),(R Z2697 u114 114),Z3914⟩,⟨Z1065,Z2070,Z2994,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R Z2116 u97 97),(R (R Z3123 u92 92) u128 128)⟩,⟨(R Z401 u104 104),(R u82 Z1332 82),Z2266,Z3589⟩,⟨(R Z617 u92 92),(R u32 Z1611 32),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3823⟩,⟨(R Z940 u17 17),(R Z1901 u97 97),(R u62 Z2762 62),Z3955⟩⟩,⟨⟨(R Z191 u66 66),Z1182,Z2170,Z3317⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),(R u125 Z2310 125),Z3637⟩,⟨(R Z668 u79 79),Z1764,Z2624,Z3861⟩,⟨(R u18 Z974 18),(R Z1955 u104 104),(R (R Z2907 u119 119) u128 128),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),Z1227,(R (R Z2217 u111 111) u123 123),Z3428⟩,⟨(R Z510 u66 66),(R Z1469 u61 61),(R u62 Z2345 62),Z3724⟩,⟨Z790,(R Z1796 u97 97),(R Z2671 u50 50),Z3885⟩,⟨Z1038,(R u40 Z2017 40),(R u125 Z2955 125),Z4055⟩⟩,⟨⟨Z319,Z1267,Z2241,Z3521⟩,⟨(R Z560 u79 79),(R u62 Z1507 62),(R u63 Z2390 63),Z3784⟩,⟨(R u18 Z890 18),Z1854,Z2710,Z3924⟩,⟨(R Z1074 u81 81),Z2083,(R (R Z3016 u114 114) u126 126),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4124,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1087 18),Z2094,Z3091⟩,⟨Z333,(R Z1285 u81 81),Z2252,Z3540⟩,⟨Z593,Z1532,(R u40 Z2440 40),Z3792⟩,⟨(R u82 Z907 82),Z1872,(R u125 Z2731 125),Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u55 55),(R u98 Z2145 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z406,Z1355,Z2271,Z3613⟩,⟨Z637,(R (R u32 Z1628 32) u64 64),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3830⟩,⟨Z951,(R u34 Z1910 34),Z2783,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1196 32),Z2181,Z3325⟩,⟨Z455,(R u32 Z1401 32),Z2330,Z3661⟩,⟨Z715,Z1777,(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨(R u82 Z999 82),Z1971,Z2920,Z4032⟩⟩,⟨⟨Z277,Z1239,Z2223,Z3458⟩,⟨Z532,(R u125 Z1482 125),Z2359,Z3741⟩,⟨(R u32 Z796 32),(R u40 (R u34 Z1810 34) 40),Z2681,Z3900⟩,⟨(R Z1048 u17 17),(R u40 Z2026 40),(R u62 Z2966 62),Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4130,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1109 82),Z2103,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z347 u79 79),(R u18 Z1297 18),Z2256,Z3560⟩,⟨Z604,(R u63 (R u32 Z1557 32) 63),(R u40 Z2453 40),Z3801⟩,⟨Z922,Z1881,(R u125 Z2744 125),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z172,Z1161,(R u98 Z2154 98),(R u62 Z3196 62)⟩,⟨(R u1 Z424 1),(R Z1367 u59 59),Z2281,Z3617⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3839⟩,⟨Z962,(R u34 Z1922 34),Z2859,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1202 32),(R Z2194 u59 59),Z3335⟩,⟨Z489,(R u32 Z1407 32),(R u62 Z2335 62),Z3697⟩,⟨Z720,Z1781,Z2653,Z3877⟩,⟨(R u82 Z1012 82),(R (R Z2006 u104 104) u111 111),(R (R Z2934 u59 59) u61 61),Z4041⟩⟩,⟨⟨Z288,Z1251,Z2229,Z3491⟩,⟨Z542,(R u125 Z1493 125),Z2370,Z3760⟩,⟨Z816,(R u98 Z1828 98),Z2692,Z3908⟩,⟨Z1057,Z2064,(R u62 Z2977 62),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4137,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),(R Z2112 u97 97),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z387,(R u82 Z1322 82),Z2261,Z3575⟩,⟨(R Z614 u92 92),(R u63 Z1568 63),(R (R Z2483 u104 104) u111 111),Z3809⟩,⟨Z935,Z1892,Z2753,Z3950⟩⟩,⟨⟨Z185,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u65 Z440 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2300 u61 61),Z3632⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R Z967 u81 81),(R u98 Z1948 98),(R (R Z2881 u55 55) u64 64),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),Z1215,Z2200,Z3384⟩,⟨Z498,Z1447,Z2342,Z3719⟩,⟨Z777,Z1792,Z2664,Z3882⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),(R u125 Z2945 125),Z4048⟩⟩,⟨⟨Z300,Z1262,Z2235,Z3500⟩,⟨Z554,(R u32 Z1502 32),(R Z2380 u126 126),Z3765⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1841 98),(R Z2699 u114 114),Z3916⟩,⟨(R Z1070 u81 81),Z2076,Z2995,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1130,(R u34 Z2122 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z402 u104 104),(R u82 Z1334 82),Z2267,Z3591⟩,⟨Z618,(R u32 Z1617 32),(R (R Z2487 u104 104) u128 128),Z3826⟩,⟨(R Z941 u17 17),(R Z1903 u97 97),(R u62 Z2767 62),Z3956⟩⟩,⟨⟨Z194,(R u32 Z1184 32),Z2171,Z3318⟩,⟨(R u65 Z447 65),(R u32 Z1395 32),(R u125 Z2319 125),Z3639⟩,⟨(R Z670 u79 79),Z1765,Z2630,Z3862⟩,⟨(R u18 Z981 18),Z1958,(R (R Z2908 u104 104) u119 119),Z4018⟩⟩,⟨⟨(R u65 Z239 65),(R Z1229 u96 96),(R Z2218 u111 111),Z3441⟩,⟨Z512,(R Z1470 u61 61),(R u62 Z2348 62),Z3726⟩,⟨(R u32 Z791 32),Z1799,(R Z2673 u50 50),Z3886⟩,⟨Z1039,(R u40 Z2019 40),(R u125 Z2957 125),Z4056⟩⟩,⟨⟨(R Z322 u15 15),Z1271,Z2242,Z3524⟩,⟨(R Z561 u79 79),(R u62 Z1510 62),(R u63 Z2394 63),Z3786⟩,⟨(R u18 Z891 18),Z1855,(R (R Z2721 u55 55) u61 61),Z3928⟩,⟨Z1076,(R Z2088 u33 33),Z3071,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4127,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2097,(R (R Z3092 u59 59) u64 64)⟩,⟨Z336,(R Z1286 u81 81),Z2253,Z3543⟩,⟨Z595,Z1534,(R u40 Z2446 40),Z3794⟩,⟨(R u82 Z910 82),(R Z1874 u33 33),(R u125 Z2734 125),Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1155 u55 55),(R u98 Z2148 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u1 Z417 1),(R Z1363 u59 59),Z2273,Z3614⟩,⟨Z638,(R (R u32 Z1629 32) u64 64),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3833⟩,⟨Z952,(R u34 Z1911 34),Z2795,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1197 32),Z2183,Z3328⟩,⟨Z478,Z1403,Z2331,Z3665⟩,⟨Z716,Z1778,(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),Z2921,Z4034⟩⟩,⟨⟨Z281,Z1242,Z2224,Z3473⟩,⟨(R Z533 u15 15),(R u125 Z1483 125),Z2362,Z3756⟩,⟨(R u32 Z797 32),(R u40 (R u34 Z1811 34) 40),Z2682,Z3901⟩,⟨Z1051,(R u40 Z2028 40),Z2969,Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u82 Z1113 82),Z2106,Z3111⟩,⟨(R Z348 u79 79),(R u18 Z1299 18),Z2257,Z3561⟩,⟨Z606,(R u63 (R u32 Z1560 32) 63),(R Z2458 u64 64),Z3803⟩,⟨Z924,Z1882,Z2745,Z3944⟩⟩,⟨⟨Z175,Z1167,(R u98 Z2157 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u1 Z426 1),Z1381,Z2283,Z3618⟩,⟨Z651,(R u98 Z1735 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3848⟩,⟨Z963,(R u98 Z1936 98),Z2872,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z226 65),Z1211,(R Z2195 u59 59),Z3337⟩,⟨Z491,(R u32 Z1412 32),(R u62 Z2337 62),Z3704⟩,⟨Z721,Z1789,Z2654,Z3879⟩,⟨(R Z1021 u92 92),(R (R Z2007 u104 104) u119 119),(R (R Z2935 u59 59) u61 61),Z4044⟩⟩,⟨⟨Z293,Z1254,Z2230,Z3495⟩,⟨Z546,(R Z1494 u95 95),(R Z2376 u126 126),Z3762⟩,⟨Z818,(R u98 Z1829 98),Z2693,Z3909⟩,⟨Z1063,Z2065,(R u62 Z2978 62),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R Z2114 u97 97),(R (R Z3121 u92 92) u123 123)⟩,⟨Z391,(R u82 Z1323 82),Z2262,Z3579⟩,⟨(R Z615 u92 92),(R u63 Z1571 63),(R (R Z2484 u111 111) u128 128),Z3813⟩,⟨Z936,Z1893,(R u62 Z2755 62),Z3951⟩⟩,⟨⟨Z186,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),(R u63 Z3246 63)⟩,⟨(R u65 Z441 65),(R (R Z1391 u92 92) u123 123),(R Z2302 u61 61),Z3633⟩,⟨Z664,Z1746,(R (R Z2619 u55 55) u59 59),Z3859⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z2898,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),Z1218,Z2205,Z3424⟩,⟨(R Z507 u66 66),Z1452,(R u62 Z2343 62),Z3721⟩,⟨Z788,(R Z1794 u97 97),Z2665,Z3883⟩,⟨Z1032,(R u40 Z2013 40),Z2947,Z4053⟩⟩,⟨⟨Z310,Z1264,Z2236,Z3505⟩,⟨Z558,(R u32 Z1503 32),(R u63 Z2385 63),Z3773⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1850 u104 104),Z2700,(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z1071 u81 81),Z2077,Z3007,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1132,(R u34 Z2128 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z403 u104 104),(R Z1337 u92 92),Z2268,Z3594⟩,⟨Z624,(R u32 Z1618 32),Z2488,Z3827⟩,⟨Z948,(R Z1904 u97 97),(R u62 Z2768 62),Z3957⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1187 32),Z2174,Z3319⟩,⟨(R u65 Z449 65),Z1398,(R u125 Z2321 125),Z3641⟩,⟨Z671,Z1766,(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨(R u18 Z983 18),(R u40 Z1959 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4023⟩⟩,⟨⟨Z244,(R Z1234 u96 96),(R (R Z2219 u111 111) u123 123),Z3445⟩,⟨Z521,(R Z1471 u61 61),(R u62 Z2349 62),Z3733⟩,⟨Z792,(R u40 (R u34 Z1800 34) 40),Z2678,Z3895⟩,⟨Z1043,(R u40 Z2020 40),Z2958,Z4059⟩⟩,⟨⟨Z329,Z1273,Z2243,Z3536⟩,⟨(R Z563 u79 79),(R u62 (R u32 Z1513 32) 62),(R u63 Z2396 63),Z3787⟩,⟨(R u18 Z894 18),Z1866,(R (R Z2722 u55 55) u61 61),Z3930⟩,⟨(R u18 Z1077 18),(R Z2089 u33 33),Z3085,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
